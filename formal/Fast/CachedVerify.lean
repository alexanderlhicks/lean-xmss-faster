module

public import Fast.BatchVerify

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- All inputs to the last 22 parent hashes. The subtree index is the
leaf index after consuming the lower ten siblings. -/
structure UpperPath where
  seed : Bytes
  index : Nat
  value : Node
  siblings : ByteArray

def UpperPath.rootWith (p : UpperPath) (tree : Packed) : Bytes :=
  writeNode (climbBuffer p.siblings tree (H - CACHED) CACHED p.index p.value 0)

def UpperPath.root (p : UpperPath) : Bytes :=
  p.rootWith (verifyHeader p.seed TREE 0)

/-- Compare the complete suffix, including every byte supplied by the signer. -/
def UpperPath.same (p q : UpperPath) : Bool :=
  p.index == q.index && p.value.lo == q.value.lo && p.value.mid == q.value.mid &&
    p.value.hi == q.value.hi && p.seed == q.seed && p.siblings == q.siblings

/-- A cached result carries its equality proof, erased at runtime. -/
structure VerifiedPath where
  path : UpperPath
  root : Bytes
  valid : path.root = root

abbrev PathCache := Option VerifiedPath

namespace CachedVerify

@[specialize] def checkHeader (path : UpperPath) (tree : Packed) (h : tree = verifyHeader path.seed TREE 0)
    (accept : Bytes → Bool) (cache : PathCache) : Bool × PathCache :=
  match cache with
  | some old =>
    if path.same old.path then (accept old.root, cache)
    else store path tree h accept cache
  | none => store path tree h accept cache
where
  store (p : UpperPath) (tree : Packed) (h : tree = verifyHeader p.seed TREE 0)
      (accept : Bytes → Bool) (previous : PathCache) : Bool × PathCache :=
    let actual := p.rootWith tree
    if accept actual then (true, some ⟨p, actual, congrArg p.rootWith h.symm⟩) else (false, previous)

def checkWith (path : UpperPath) (accept : Bytes → Bool) (cache : PathCache) : Bool × PathCache :=
  checkHeader path (verifyHeader path.seed TREE 0) rfl accept cache

def check (path : UpperPath) (expected : Bytes) (cache : PathCache) : Bool × PathCache :=
  checkWith path (· == expected) cache

/-- Keep the existing cache format. Compare the packed public root with
the cached or newly computed root without serializing the public root. -/
def checkPacked (path : UpperPath) (expected : Node) (cache : PathCache) : Bool × PathCache :=
  checkWith path (matchesRoot expected) cache

def upperWith (seed : Bytes) (tree : Packed) (index : Nat) (leaf : Node) (sig : ByteArray)
    (offset : Nat) : UpperPath :=
  let v := climbBuffer sig tree CACHED 0 index leaf offset
  ⟨seed, index / 2 ^ CACHED, v, sig.extract (offset + CACHED * N) sig.size⟩

def upper (seed : Bytes) (index : Nat) (leaf : Node) (sig : ByteArray) (offset : Nat) : UpperPath :=
  upperWith seed (verifyHeader seed TREE 0) index leaf sig offset

end CachedVerify

/-- Start with none and thread the returned cache through successive checks.
Rejections preserve the previous entry. No pending batch or secret key is needed. -/
def verifyCached (x : Verification) (cache : PathCache) : Bool × PathCache :=
  verifyHeaders x.pk x.index x.message x.signature (false, cache) fun expected seed tree h input offset ↦
    let leaf := VerifyCompression.digest input
    let path := CachedVerify.upperWith seed tree x.index leaf x.signature offset
    CachedVerify.checkHeader path tree h (matchesRoot expected) cache

end leanXMSS.Fast
