module

public import Fast.Hashes
public import HashSigTools.Fast.Compression

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

def counterLane (step : Nat) : UInt64 :=
  ((step >>> 24).toUInt8.toUInt64 <<< 32) |||
  ((step >>> 16).toUInt8.toUInt64 <<< 40) |||
  ((step >>> 8).toUInt8.toUInt64 <<< 48) |||
  (step.toUInt8.toUInt64 <<< 56)

/-- An 18-byte node in little-endian lanes. -/
abbrev Node := Node18

def readNode (value : Bytes) : Node :=
  let bytes := value.toArray
  ⟨readWord bytes 0, readWord bytes 8, (readWord bytes 16).toUInt16⟩

def writeNode (node : Node) : Bytes :=
  wordBytes node.lo ++ wordBytes node.mid ++
    [node.hi.toUInt8, (node.hi >>> 8).toUInt8]

/-- Keccak's initial block for an 18-byte input node. The template occupies lanes 0–4.
The counter fills the rest of lane 4 and the padding starts after byte 57. -/
def chainBlock (template : Packed) (step : Nat) (node : Node) : Packed :=
  { template with
    a04 := template.a04 ||| counterLane step
    a05 := node.lo
    a06 := node.mid
    a07 := node.hi.toUInt64 ||| 0x10000
    a16 := 0x8000000000000000 }

def digestNode (state : Packed) : Node :=
  ⟨state.a00, state.a01, state.a02.toUInt16⟩

def chainStep (template : Packed) (node : Node) (step : Nat) : Node :=
  digestNode (permute (chainBlock template step node))

def hashNode (data : Bytes) : Node :=
  let digest := keccak256Short data
  ⟨digest[0], digest[1], digest[2].toUInt16⟩

end leanXMSS.Fast
