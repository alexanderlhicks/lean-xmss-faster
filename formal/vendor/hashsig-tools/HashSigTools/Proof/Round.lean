module

public import HashSigTools.Fast.Keccak

@[expose] public section

open HashSigTools
namespace FastKeccak

private theorem range25 : List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] := rfl

private theorem roundLane0 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[0] = (Keccak.round (unpack a) rc)[0] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane1 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[1] = (Keccak.round (unpack a) rc)[1] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane2 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[2] = (Keccak.round (unpack a) rc)[2] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane3 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[3] = (Keccak.round (unpack a) rc)[3] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane4 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[4] = (Keccak.round (unpack a) rc)[4] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane5 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[5] = (Keccak.round (unpack a) rc)[5] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane6 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[6] = (Keccak.round (unpack a) rc)[6] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane7 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[7] = (Keccak.round (unpack a) rc)[7] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane8 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[8] = (Keccak.round (unpack a) rc)[8] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane9 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[9] = (Keccak.round (unpack a) rc)[9] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane10 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[10] = (Keccak.round (unpack a) rc)[10] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane11 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[11] = (Keccak.round (unpack a) rc)[11] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane12 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[12] = (Keccak.round (unpack a) rc)[12] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane13 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[13] = (Keccak.round (unpack a) rc)[13] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane14 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[14] = (Keccak.round (unpack a) rc)[14] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane15 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[15] = (Keccak.round (unpack a) rc)[15] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane16 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[16] = (Keccak.round (unpack a) rc)[16] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane17 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[17] = (Keccak.round (unpack a) rc)[17] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane18 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[18] = (Keccak.round (unpack a) rc)[18] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane19 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[19] = (Keccak.round (unpack a) rc)[19] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane20 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[20] = (Keccak.round (unpack a) rc)[20] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane21 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[21] = (Keccak.round (unpack a) rc)[21] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane22 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[22] = (Keccak.round (unpack a) rc)[22] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane23 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[23] = (Keccak.round (unpack a) rc)[23] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

private theorem roundLane24 (a : Packed) (rc : UInt64) :
    (unpack (round a rc))[24] = (Keccak.round (unpack a) rc)[24] := by
  simp [round, unpack, Keccak.round, Keccak.linear, Keccak.lane, Keccak.keccakPi,
    Keccak.keccakRho, Keccak.rot, range25]

theorem round_eq (a : Packed) (rc : UInt64) :
    unpack (round a rc) = Keccak.round (unpack a) rc := by
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact roundLane0 a rc
  · exact roundLane1 a rc
  · exact roundLane2 a rc
  · exact roundLane3 a rc
  · exact roundLane4 a rc
  · exact roundLane5 a rc
  · exact roundLane6 a rc
  · exact roundLane7 a rc
  · exact roundLane8 a rc
  · exact roundLane9 a rc
  · exact roundLane10 a rc
  · exact roundLane11 a rc
  · exact roundLane12 a rc
  · exact roundLane13 a rc
  · exact roundLane14 a rc
  · exact roundLane15 a rc
  · exact roundLane16 a rc
  · exact roundLane17 a rc
  · exact roundLane18 a rc
  · exact roundLane19 a rc
  · exact roundLane20 a rc
  · exact roundLane21 a rc
  · exact roundLane22 a rc
  · exact roundLane23 a rc
  · exact roundLane24 a rc

end FastKeccak
