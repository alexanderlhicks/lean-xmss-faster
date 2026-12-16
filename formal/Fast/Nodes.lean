module

public import Fast.Hashes
public import HashSigTools.Fast.Chain18

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

export FastKeccak.Chain18 (counterLane chainBlock digestNode chainStep)

/-- An 18-byte node in little-endian lanes. -/
abbrev Node := Node18

def readNode (value : Bytes) : Node :=
  let bytes := value.toArray
  ⟨readWord bytes 0, readWord bytes 8, (readWord bytes 16).toUInt16⟩

def writeNode (node : Node) : Bytes :=
  wordBytes node.lo ++ wordBytes node.mid ++
    [node.hi.toUInt8, (node.hi >>> 8).toUInt8]

def hashNode (data : Bytes) : Node :=
  let digest := keccak256Short data
  ⟨digest[0], digest[1], digest[2].toUInt16⟩

end leanXMSS.Fast
