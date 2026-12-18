module

public import Fast.Hashes
public import HashSigTools.Fast.Chain20

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

export FastKeccak.Chain20 (stepHigh stepLow chainBlock digestNode chainStep)

/-- A 20-byte node in little-endian lanes. -/
abbrev Node := Node20

def readNode (value : Bytes) : Node :=
  let bytes := value.toArray
  ⟨readWord bytes 0, readWord bytes 8, readWord bytes 16 &&& 0xFFFFFFFF⟩

def writeNode (node : Node) : Bytes :=
  wordBytes node.lo ++ wordBytes node.mid ++
    (wordBytes node.hi).take 4

def hashNode (data : Bytes) : Node :=
  let digest := keccak256Short data
  ⟨digest[0], digest[1], digest[2] &&& 0xFFFFFFFF⟩

end leanXMSS.Fast
