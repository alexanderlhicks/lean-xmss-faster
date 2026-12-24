module

public import HashSigTools.Fast.Chains
public import HashSigTools.Fast.Chain8
public import HashSigTools.Fast.ShakeChains
public import Fast.Recover
public import Fast.Compression
public import Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The first lanes common to every chain of the same one-time key. -/
def chainHead (P : Bytes) (leaf : Nat) : Bytes :=
  headerPrefix P CHAIN leaf

def chainHeader (P : Bytes) (leaf : Nat) : Packed :=
  verifyHeader P CHAIN leaf

def chainPrefix (P : Bytes) (leaf chainIndex : Nat) : Bytes :=
  chainHead P leaf ++ be 4 chainIndex

/-- The chain index and step occupy the same address words as tree height and index. -/
def chainNodesWith (header : Packed) (chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  steps.foldl (chainStep (withHeight header chainIndex)) node

def chainNodes (P : Bytes) (leaf chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  chainNodesWith (chainHeader P leaf) chainIndex node steps

/-- A chain value has two full lanes followed by four bytes. -/
def readChainValue (value : Bytes) : Node :=
  let (lo, rest) := popWord value
  let (mid, tail) := popWord rest
  ⟨lo, mid, (tail.getD 0 0).toUInt64 ||| ((tail.getD 1 0).toUInt64 <<< 8) |||
    ((tail.getD 2 0).toUInt64 <<< 16) ||| ((tail.getD 3 0).toUInt64 <<< 24)⟩

def writeChainValue (node : Node) : Bytes :=
  prependWord node.lo (prependWord node.mid
    [node.hi.toUInt8, (node.hi >>> 8).toUInt8, (node.hi >>> 16).toUInt8, (node.hi >>> 24).toUInt8])

/-- The byte-level chain, including the reference behavior for unusual input lengths. -/
def chainWith (header : Packed) (P : Bytes) (leaf chainIndex : Nat)
    (value : Bytes) (start stop : Nat) : Bytes :=
  if P.length = N ∧ value.length = N then
    match List.range' start (stop - start) with
    | [] => value
    | first :: rest => writeChainValue (chainNodesWith header chainIndex (readChainValue value) (first :: rest))
  else
    Gen.chain (M := Id) keccak P leaf chainIndex value start stop

def chain (P : Bytes) (leaf chainIndex : Nat) (value : Bytes) (start stop : Nat) : Bytes :=
  chainWith (chainHeader P leaf) P leaf chainIndex value start stop

/-- Group the starting digits by their two high bits. Keep the chain address
from the signature even when its evaluation is moved to another batch. -/
def recoverFour (header : Packed) (ds : List Nat) (values : List Node) : List Node :=
  let digits := ds.toArray
  let chains := values.zipIdx.map fun (v, i) ↦
    FastKeccak.Chain.mk i (digits[i]?.getD 0) v
  FastKeccak.Chain.recover (withHeight header) chainStep Chain20.run (W - 1) (if ds.isEmpty then 0 else 2) 0 chains

def recoverNodes (header : Packed) (ds : List Nat) (values : List Node) : List Node :=
  if Chain8.eightChains then
    let digits := ds.toArray
    Recover.run header (fun i ↦ digits[i]?.getD 0) (W - 1) values
  else recoverFour header ds values

/-- Consume fixed-width nodes directly from one SHAKE or signature byte string. -/
def readNodes : Nat → Bytes → List Node
  | 0, _ => []
  | n + 1, data => readChainValue data :: readNodes n (data.drop N)

def wotsPkNode (P S : Bytes) (leaf : Nat) : Node :=
  let input := P ++ adrs WOTS_PRF leaf ++ S
  let header := chainHeader P leaf
  if P.length = N then
    let ends := Chain8.endpoints (withHeight header) (W - 1) (V / 4) input
    compress P leaf ends
  else
    let material := shakeRead input .chains
    let ends := (chunks material N).zipIdx.map fun (v, i) ↦
      chainWith header P leaf i v 0 (W - 1)
    hashNode (P ++ adrs WOTS_PK leaf ++ ends.flatten)

/-- Unpack four secret nodes from each ten SHAKE lanes. Only the
endpoints are serialized. Keep the general path for unusual public seeds. -/
def wotsValues (P S : Bytes) (leaf : Nat) (digits : List Nat) : Bytes :=
  let header := chainHeader P leaf
  if P.length = N then
    let ws := ShakeChains.lanes (P ++ adrs WOTS_PRF leaf ++ S) (V / 4)
    let starts := ShakeChains.consume (fun _ ↦ id) 0 (V / 4) ws
    let ds := digits.toArray
    let values := SignChains.run header (fun i ↦ ds[i]?.getD 0) starts
    values.flatMap writeChainValue
  else
    let starts := Id.run (Gen.wotsSecrets (M := Id) shakeRead P S leaf)
    starts.zipIdx.flatMap fun (x, i) ↦ chainWith header P leaf i x 0 (digits.getD i 0)

end leanXMSS.Fast
