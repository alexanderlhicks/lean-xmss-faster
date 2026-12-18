"""Time a native Lean runner and optionally compare its outputs to leanVM (0.25.0 for the 160-bit parameters).

Run from the consumer's formal directory. Use only these disposable benchmark keys.
"""

import argparse
import ctypes as C
import hashlib
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

from .session import RunnerSession

SEED = bytes(32)
MESSAGE = bytes(range(40))


def time_calls(label, count, call, *, before=None):
    times, results = [], []
    for i in range(count):
        if before is not None:
            before()
        start = perf_counter_ns()
        result = call(i)
        times.append((perf_counter_ns() - start) / 1000)
        results.append(result)
    print(f"{label:32} n={count:4} median {median(times):10.1f} us "
          f"(min {min(times):.1f}, max {max(times):.1f})", flush=True)
    return results


def pruned_key():
    """The XMSS key pruned to the leaf indices below 2^10 (`keygen SEED 10`), built by the consumer's Python
    reference signer outside the timed section."""
    from Crypto.Hash import keccak

    sys.path.insert(0, str(Path("../evm").resolve()))
    import xmss

    xmss.keccak256 = lambda data: keccak.new(digest_bits=256, data=data).digest()
    xmss.shake256 = lambda data, n: hashlib.shake_256(data).digest(n)
    pk, (_, param, prf, root, _, _, levels, surrogate) = xmss.keygen_range(SEED, 0, 1023)
    upper = [[levels[z][0].hex(), surrogate(z, 1).hex()] for z in range(10, xmss.H)]
    upper.append([root.hex()])
    return pk, dict(seed=SEED.hex(), P=param.hex(), prf=prf.hex(), root=root.hex(), b=10, upper=upper)


class Buffer(C.Structure):
    _fields_ = [("data", C.c_void_p), ("len", C.c_size_t)]


def compare_native(args, pk, messages, signatures):
    """Call the C ABI. An XMSS key is pruned to the leaf indices 0 to 1023, and the signature carries its index."""
    lib = C.CDLL(str(args.leanvm.resolve()))
    xmss = args.scheme == "xmss"
    stem = f"lpq_{args.scheme}_secret_key_"
    key = C.c_void_p()
    blob = [C.c_char_p, C.c_size_t]
    index = [C.c_uint32] if xmss else []
    create = getattr(lib, stem + ("from_seed_pruned" if xmss else "from_seed"))
    create.argtypes = blob + index * 2 + [C.POINTER(C.c_void_p)]
    destroy = getattr(lib, stem + "destroy")
    destroy.argtypes, destroy.restype = [C.c_void_p], None
    public = getattr(lib, stem + "public_key")
    public.argtypes = [C.c_void_p, C.POINTER(Buffer)]
    sign = getattr(lib, stem + "sign")
    sign.argtypes = [C.c_void_p] + blob + index + [C.POINTER(Buffer)]
    verify = getattr(lib, f"lpq_{args.scheme}_verify")
    verify.argtypes = blob * 3
    lib.lpq_buffer_free.argtypes, lib.lpq_buffer_free.restype = [C.c_void_p, C.c_size_t], None

    def checked(fn, *params):
        if fn(*params) != 0:
            raise RuntimeError(f"{fn.__name__} failed")

    def read(fn, *params):
        out = Buffer()
        checked(fn, key, *params, C.byref(out))
        try:
            return C.string_at(out.data, out.len)
        finally:
            lib.lpq_buffer_free(out.data, out.len)

    def release():
        if key.value:
            destroy(key)
            key.value = None

    def generate(_):
        checked(create, SEED, len(SEED), *([0, 1023] if xmss else []), C.byref(key))

    def native_sign(i):
        return read(sign, messages[i], len(messages[i]), *([i] if xmss else []))

    try:
        time_calls("leanVM pruned keygen" if xmss else "leanVM keygen", args.keygens, generate, before=release)
        if read(public) != pk:
            raise ValueError("leanVM public key mismatch")
        native = time_calls("leanVM sign", args.runs, native_sign)
        for i, sig in enumerate(native):
            if sig != signatures[i]:
                raise ValueError(f"leanVM signature mismatch at sample {i}")
        time_calls("leanVM verify", args.runs, lambda i: checked(
            verify, pk, len(pk), messages[i], len(messages[i]), native[i], len(native[i])))
        print(f"Matched the signing fixture public key and all {args.runs} signatures.")
    finally:
        release()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scheme", choices=["xmss", "sphincs"])
    parser.add_argument("--runner", type=Path, default=Path(".lake/build/bin/fast"))
    parser.add_argument("--leanvm", type=Path, help="optional leanVM 0.25.0 shared library")
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--keygens", type=int, default=3)
    parser.add_argument("--cache-block", action="store_true",
                        help="XMSS only: report the first signature and subsequent block hits separately")
    args = parser.parse_args()
    xmss = args.scheme == "xmss"
    if not 1 <= args.runs <= (1024 if xmss else 256) or args.keygens < 1:
        parser.error("use positive counts and at most 1024 XMSS indices or 256 SPHINCS messages")
    if args.cache_block and (not xmss or args.runs < 2):
        parser.error("--cache-block requires xmss with at least two signatures")
    messages = [MESSAGE if xmss else bytes([i]) + MESSAGE[1:] for i in range(args.runs)]
    flags = ["--cache-block"] if args.cache_block else []
    with RunnerSession(args.runner, *flags) as runner:
        def request(op, **params):
            return runner.request(dict(op=op, **params))

        request("keccak", data="")
        time_calls("Lean empty Keccak round trip", 50, lambda _: request("keccak", data=""))
        if xmss:
            generated = time_calls("Lean keygen (b=10)", args.keygens, lambda _: request(
                "keygen", b=10, seed=SEED.hex()))[-1]
            pk, key = pruned_key()
            if generated != {"pk": pk.hex(), "key": key}:
                raise ValueError("Lean keygen differs from the Python reference key")
            trials = time_calls("Lean search (30000 attempts)", 3, lambda _: request(
                "randomizerTries", P=key["P"], root=key["root"], index=0, message=MESSAGE.hex(),
                base="ff" * 20, limit=30000, start=0))
            if any(row != trials[0] for row in trials) or trials[0]["found"] is not None:
                raise ValueError("unexpected fixed search result")

            def sign(i):
                return request("signBounded", key=key, index=i, message=messages[i].hex(), limit=2**32)

            if args.cache_block:
                signed = time_calls("Lean signBounded (cold)", 1, sign)
                signed += time_calls("Lean signBounded (warm)", args.runs - 1, lambda i: sign(i + 1))
            else:
                signed = time_calls("Lean signBounded", args.runs, sign)
            print("Attempts per signature", [r["tries"] for r in signed])
            signatures = [bytes.fromhex(r["signature"]) for r in signed]
        else:
            prepared = time_calls("Lean standard keygen", args.keygens, lambda _: request(
                "prepare", profile="standard", seed=SEED.hex()))[-1]
            pk = bytes.fromhex(prepared["pk"])
            signed = time_calls("Lean sign", args.runs, lambda i: request(
                "sign", key=prepared["key"], message=messages[i].hex()))
            signatures = [bytes.fromhex(sig) for sig in signed]
        for i, sig in enumerate(signatures):
            if not request("verify", pk=pk.hex(), message=messages[i].hex(), signature=sig.hex()):
                raise ValueError(f"Lean rejected signature {i}")
    if args.leanvm:
        compare_native(args, pk, messages, signatures)


if __name__ == "__main__":
    main()
