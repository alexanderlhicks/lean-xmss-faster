module

public import Fast.SingleBlock
public import HashSigTools.Fast.Shake
public import Scheme.Core.Concrete

@[expose] public section

namespace leanXMSS.Fast

def wordBytes (word : UInt64) : Spec.Bytes :=
  [word.toUInt8, (word >>> 8).toUInt8, (word >>> 16).toUInt8, (word >>> 24).toUInt8,
    (word >>> 32).toUInt8, (word >>> 40).toUInt8, (word >>> 48).toUInt8, (word >>> 56).toUInt8]

def digestBytes (digest : Keccak.Digest256) : Spec.Bytes := digest.toList.flatMap wordBytes

def keccak (data : Spec.Bytes) : Spec.Bytes :=
  digestBytes (FastKeccak.keccak256Short data)

def shake (data : Spec.Bytes) (length : Nat) : Spec.Bytes :=
  (FastKeccak.shake256 data length).toList

def shakeRead (data : Spec.Bytes) (read : HashSig.XofRead) : Spec.Bytes :=
  shake data read.bytes

end leanXMSS.Fast
