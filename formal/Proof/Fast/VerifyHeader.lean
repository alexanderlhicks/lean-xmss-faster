module

public import Fast.VerifyHeader
public import Proof.Fast.Nodes
public import HashSigTools.Fast.Leaf8

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

private theorem be1 (n : Nat) : be 1 n = [n.toUInt8] := by
  change [(n / 1).toUInt8] = _
  rw [Nat.div_one]

private theorem be8 (n : Nat) :
    be 8 n = [(n >>> 56).toUInt8, (n >>> 48).toUInt8, (n >>> 40).toUInt8, (n >>> 32).toUInt8,
      (n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8] := by
  rw [be, show (List.range 8).reverse = [7,6,5,4,3,2,1,0] by rfl]
  simp [Nat.shiftRight_eq_div_pow]

set_option maxHeartbeats 600000 in
theorem verifyHeader_eq (P : Bytes) (kind keypair : Nat) :
    verifyHeader P kind keypair = singleInit (P ++ be 1 0 ++ be 8 0 ++ be 1 kind ++ be 4 keypair).toArray := by
  unfold verifyHeader
  split
  · rename_i hp
    simp only [VerifySeed.header, readVerifySeed, be1, be8, be4_bytes, List.append_assoc, List.cons_append, List.nil_append,
      popWord_eq, singleInit, loadBlock, readWord, byte_list, List.getElem?_append,
      List.getD_eq_getElem?_getD, List.getElem?_drop, hp, N]
    simp [Chain18.counterLane_eq, UInt64.or_assoc]
  · rfl

set_option maxHeartbeats 600000 in
theorem verifyHeader_pk (P : Bytes) (kind keypair : Nat) (hp : P.length = N) :
    verifyHeader P kind keypair = Leaf8.readHeader (P ++ adrs kind keypair) := by
  rw [verifyHeader_eq]
  let head := P ++ be 1 0 ++ be 8 0 ++ be 1 kind ++ be 4 keypair
  have hh : head.length = 32 := by simp [head, hp, N, be_length]
  have he : P ++ adrs kind keypair = head ++ List.replicate 8 0 := by
    simp only [head, adrs, List.append_assoc]
    rfl
  rw [he]
  change singleInit head.toArray = _
  have hout (i : Nat) (hi : 32 ≤ i) : head[i]? = none :=
    List.getElem?_eq_none (by omega)
  simp only [Leaf8.readHeader, popWord_eq, singleInit, loadBlock, readWord, byte_list,
    List.getElem?_drop, List.getElem?_append, hh]
  simp (disch := decide) [hout]

end leanXMSS.Fast
