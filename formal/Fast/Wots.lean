module

public import HashSigTools.Fast.Chains
public import Fast.Tree

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The first four lanes are common to every chain of the same one-time key. -/
def chainHead (P : Bytes) (leaf : Nat) : Bytes :=
  P ++ be 1 0 ++ be 8 0 ++ be 1 CHAIN ++ be 4 leaf

def chainHeader (P : Bytes) (leaf : Nat) : Packed :=
  singleInit (chainHead P leaf).toArray

def chainPrefix (P : Bytes) (leaf chainIndex : Nat) : Bytes :=
  chainHead P leaf ++ be 4 chainIndex

/-- The chain index and step occupy the same address words as tree height and index. -/
def chainNodesWith (header : Packed) (chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  steps.foldl (chainStep (withHeight header chainIndex)) node

def chainNodes (P : Bytes) (leaf chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  chainNodesWith (chainHeader P leaf) chainIndex node steps

/-- A chain value has two full lanes followed by two bytes. -/
def readChainValue (value : Bytes) : Node :=
  let (lo, rest) := popWord value
  let (mid, tail) := popWord rest
  ⟨lo, mid, ((tail.getD 0 0).toUInt64 ||| ((tail.getD 1 0).toUInt64 <<< 8)).toUInt16⟩

def writeChainValue (node : Node) : Bytes :=
  prependWord node.lo (prependWord node.mid [node.hi.toUInt8, (node.hi >>> 8).toUInt8])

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

/-- Run the common suffix of four chains on their original address templates. -/
def chainSteps4 (templates : Four Packed) (nodes : Four Node) (steps : List Nat) : Four Node :=
  steps.foldl (fun values step ↦
    let blocks := templates.zipWith (fun header value ↦ chainBlock header step value) values
    (permute4 blocks).map digestNode) nodes

/-- Group the starting digits by their two high bits. Keep the chain address
from the signature even when its evaluation is moved to another batch. -/
def recoverNodes (header : Packed) (ds : List Nat) (values : List Node) : List Node :=
  let digits := ds.toArray
  let chains := values.zipIdx.map fun (v, i) ↦
    FastKeccak.Chain.mk i (digits[i]?.getD 0) v
  FastKeccak.Chain.recover (withHeight header) chainStep chainSteps4 (W - 1) (if ds.isEmpty then 0 else 2) 0 chains

/-- Consume fixed-width nodes directly from one SHAKE or signature byte string. -/
def readNodes : Nat → Bytes → List Node
  | 0, _ => []
  | n + 1, data => readChainValue data :: readNodes n (data.drop N)

/-- Serialize the endpoints once, in the order required by WOTS compression. -/
def writeNodes : List Node → Bytes
  | [] => []
  | v :: vs => prependWord v.lo (prependWord v.mid
      (v.hi.toUInt8 :: (v.hi >>> 8).toUInt8 :: writeNodes vs))

def endpointBytes (P : Bytes) (leaf : Nat) (data : Bytes) (ds : List Nat) : Bytes :=
  let header := chainHeader P leaf
  if P.length = N ∧ data.length = V * N then
    writeNodes (recoverNodes header ds (readNodes V data))
  else
    ((chunks data N).zipIdx.map fun (v, i) ↦
      chainWith header P leaf i v (ds.getD i 0) (W - 1)).flatten

def wotsPkNode (P S : Bytes) (leaf : Nat) : Node :=
  let material := shakeRead (P ++ adrs WOTS_PRF leaf ++ S) .chains
  hashNode (P ++ adrs WOTS_PK leaf ++ endpointBytes P leaf material [])

end leanXMSS.Fast
