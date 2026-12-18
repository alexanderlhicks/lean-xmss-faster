"""Upstream's Python reference signer `evm/xmss.py`, with its pure-Python sponges replaced by
pycryptodome's Keccak-256 and hashlib's SHAKE256. Every other definition is xmss.py's own.

Importing this module checks the replacement sponges against xmss.py's on inputs around the
rate boundary, so a mismatch stops the caller instead of producing a wrong oracle."""

import hashlib
import sys
from pathlib import Path

from Crypto.Hash import keccak

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "evm"))
import xmss  # noqa: E402

_keccak256, _shake256 = xmss.keccak256, xmss.shake256


def keccak256(data):
    return keccak.new(digest_bits=256, data=bytes(data)).digest()


def shake256(data, length):
    return hashlib.shake_256(bytes(data)).digest(length)


for size in (0, 1, 135, 136, 137, 272):
    data = bytes(range(size % 256)) * (size // 256) + bytes(i % 256 for i in range(size % 256))
    assert keccak256(data) == _keccak256(data), "Keccak-256 replacement differs from xmss.py"
    for length in (0, 20, 136, 137):
        assert shake256(data, length) == _shake256(data, length), "SHAKE256 replacement differs from xmss.py"

xmss.keccak256, xmss.shake256 = keccak256, shake256

from xmss import ATTEMPTS, H, MSG_LEN, N, SIG, T, V, W  # noqa: E402,F401

CACHED = 10   # the key keeps the levels from CACHED up (formal/Scheme/Spec.lean)


def runner_key(S, b):
    """The key at leaf indices below 2^b, in the runners' JSON form: the levels from min(CACHED, b) up,
    each level's nodes above the kept leaves (node 0 and the surrogate of node 1 from b up), the root."""
    pk, sk = xmss.keygen_range(S, 0, 2 ** b - 1)
    _, P, prf, root, _, _, levels, surrogate = sk
    upper = []
    for z in range(min(CACHED, b), H):
        upper.append([x.hex() for x in levels[z]] if z < b else [levels[z][0].hex(), surrogate(z, 1).hex()])
    upper.append([root.hex()])
    key = dict(seed=S.hex(), P=P.hex(), prf=prf.hex(), root=root.hex(), b=b, upper=upper)
    return pk, sk, key
