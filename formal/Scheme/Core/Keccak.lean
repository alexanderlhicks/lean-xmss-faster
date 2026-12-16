module

public import HashSigTools.Reference.Keccak

@[expose] public section

abbrev leanXMSS.KeccakState := Vector UInt64 25

namespace leanXMSS.Keccak

export HashSigTools.Keccak (keccakRC keccakRho keccakPi lane rot linear round keccakF1600
  Digest256 rate padFirst padLast littleEndianLane absorbBlockWith padBlock absorbWith
  keccak256With keccak256 wordBytes digestBytes)

end leanXMSS.Keccak
