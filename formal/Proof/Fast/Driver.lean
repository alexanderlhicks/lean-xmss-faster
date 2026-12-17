module

public import Fast.Driver
public import Proof.Fast.Search
public import Proof.Fast.VerifyPath
public import Proof.Fast.VerifyCompression
public import Proof.Fast.BlockTree
public import Proof.Fast.Wots
public import Proof.Fast.LeafBatch
public import Proof.Fast.Keccak
public import HashSigTools.Proof.Shake
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem keccak_eq : keccak = Ref.keccak Keccak.keccakF1600 := by
  funext data
  simp only [keccak, digestBytes_eq, keccak256Short_eq, keccak256Array_eq, keccakF1600_eq, Ref.keccak]

theorem shake_eq : shake = Ref.shake Keccak.keccakF1600 := by
  funext data size
  simp only [shake, shake256_eq, keccakF1600_eq, Ref.shake]

theorem shakeRead_eq : shakeRead = fun data read ↦ Ref.shake Keccak.keccakF1600 data read.bytes := by
  funext data read
  simp only [shakeRead, shake_eq]

section

attribute [local irreducible] keccak shakeRead Gen.digits Gen.randomizer Gen.wotsSecrets
  chainWith treeNodeWith wotsPkNode

private theorem treeNode_function_eq (P : Bytes) :
    (treeNodeWith (singleInit (treePrefix P).toArray) P : Nat → Nat → Bytes → Bytes) = Gen.treeNode (M := Id) keccak P :=
  funext fun z ↦ funext fun i ↦ funext fun v ↦ treeNode_eq P z i v

private theorem mapM_id {α β : Type} (xs : List α) (f : α → Id β) :
    List.mapM (m := Id) f xs = xs.map f :=
  List.idRun_mapM

private theorem chains_eq (P : Bytes) (e : Nat) (values : List Bytes) (ds : List Nat)
    (start stop : List Nat → Nat → Nat) :
    (values.zipIdx.map fun (v, i) ↦ chainWith (chainHeader P e) P e i v (start ds i) (stop ds i)) =
      (values.zipIdx.mapM (m := Id) fun (v, i) ↦ Gen.chain (M := Id) keccak P e i v (start ds i) (stop ds i)) := by
  rw [mapM_id]
  apply List.map_congr_left
  rintro ⟨v, i⟩ _
  exact chain_eq P v e i _ _

private theorem prependDigits_eq (b : UInt8) (tail : List Nat) :
    prependDigits b tail =
      b.toNat / 64 % 4 :: b.toNat / 16 % 4 :: b.toNat / 4 % 4 :: b.toNat / 1 % 4 :: tail := by
  simp only [prependDigits, UInt8.toNat_mod, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_one]
  rfl

private theorem digest_eta (d : Keccak.Digest256) : #v[d[0], d[1], d[2], d[3]] = d := by
  apply Vector.ext
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

private theorem digestDigits_eq (d : Keccak.Digest256) :
    digestDigits d = Gen.digitsOf (digestBytes d) := by
  conv => rhs; rw [← digest_eta d]
  simp only [digestDigits, wordDigits, prependDigits_eq]
  rfl

set_option maxRecDepth 8192 in
theorem digestDigit_eq (d : Keccak.Digest256) :
    digitsFrom (digestDigit d) 0 V = digestDigits d := by
  rfl

theorem VerifyCompression.recoveredDigest_eq (sig : ByteArray) (P : Bytes) (index offset : Nat)
    (d : Keccak.Digest256) :
    VerifyCompression.recoveredDigest sig P index offset d =
      VerifyCompression.recoveredBuffer sig P index offset (digestDigits d) := by
  unfold VerifyCompression.recoveredDigest
  split
  · rename_i hp
    unfold VerifyCompression.recoveredWithHeaders
    split
    case isFalse => rfl
    rename_i bounds
    simp only [VerifyCompression.recoveredBuffer, Signature.readWots, dite_eq_left bounds,
      Signature.readPairsWith_eq, show V / 2 * 2 = V by decide, digestDigit_eq,
      VerifyCompression.fromGroups, ite_eq_left hp, VerifyCompression.blocks,
      VerifyCompression.blocksWith, VerifyCompression.gatherWith_eq]
  · rfl

theorem checkedDigits_eq (P root : Bytes) (e : Nat) (m R : Bytes) :
    checkedDigits P root e m R =
      if (digits P root e m R).sum ≠ T then none else some (digits P root e m R) := by
  unfold checkedDigits checkedDigest checkWeight digits
  generalize messageDigest P root e m R = d
  rw [laneWeight_eq _ _ _ d[3], digest_eta, digestDigits_eq]
  split
  · rfl
  · exact congrArg some (digestDigits_eq d)

theorem joinSeed_eq (a b : UInt8) (P : Bytes) :
    joinSeed a b P = popWord (a :: b :: P) := by
  iterate 6
    cases P
    · rfl
    rename_i P
  rfl

theorem joinWord_eq (xs ys : Bytes) : joinWord xs ys = popWord (xs ++ ys) := by
  unfold joinWord
  split
  · exact joinSeed_eq _ _ _
  all_goals rfl

set_option maxHeartbeats 700000 in
theorem messageBlock_eq (P root : Bytes) (e : Nat) (m R : Bytes)
    (hr : R.length = N) (hp : P.length = N) (ht : root.length = N)
    (hf : FRAME.length = 28) (hm : m.length = MSG_LEN) :
    messageBlock P root e m R = sparseInit (R ++ (P ++ (root ++ (FRAME ++ (m ++ be 4 e))))) := by
  unfold messageBlock finishMessageBlock finishMessageTail
  generalize FRAME = frame at hf ⊢
  have push (xs : Bytes) : xs.toArray.push Keccak.padFirst = (xs ++ [Keccak.padFirst]).toArray := by
    apply Array.toList_inj.mp
    simp
  simp only [joinWord_eq, popWord_eq, sparseInit, push, loadBlock, List.size_toArray,
    List.length_append, List.length_cons, List.length_nil, hr, hp, ht, hf, hm, be_length,
    N, MSG_LEN, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
  simp only [be4_bytes, List.append_assoc, List.cons_append, List.nil_append, readWord, byte_list,
    List.getElem?_drop, List.getElem?_append, List.length_append, List.length_drop,
    hr, hp, ht, hf, hm, N, MSG_LEN, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
    Option.getD_some, Option.getD_none, UInt64.shiftLeft_zero,
    show (0 : UInt8).toUInt64 = 0 by rfl, UInt64.zero_shiftLeft, UInt64.or_zero,
    show Keccak.padFirst.toUInt64 <<< 16 = 65536 by rfl]

private theorem randomizer_tail (sig : ByteArray) (h : 18 ≤ sig.size) :
    ((sig.data.toList.take N).drop 8).drop 8 = [sig[16]'(by omega), sig[17]'(by omega)] := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_take, Array.length_toList, ByteArray.size_data,
      N, List.length_cons, List.length_nil]
    omega
  · intro i hi hj
    have : i = 0 ∨ i = 1 := by simp at hj; omega
    rcases this with rfl | rfl <;> simp only [List.getElem_drop, List.getElem_take, Array.getElem_toList] <;> rfl

theorem messageBlockBuffer_eq (P root : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray)
    (h : 18 ≤ sig.size) :
    messageBlockBuffer P root e m sig h = messageBlock P root e m (sig.data.toList.take N) := by
  simp only [messageBlockBuffer, messageBlockBufferWith, messageBlock, popWord_eq, randomizer_tail sig h, joinWord.eq_1]
  have atByte (i : Nat) (hi : i < 18) :
      (sig.data.toList.take N)[i]?.getD 0 = sig[i]'(by omega) := by
    have lt : i < (sig.data.toList.take N).length := by
      simp only [List.length_take, Array.length_toList, ByteArray.size_data, N]
      omega
    rw [List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_take, Array.getElem_toList]
    rfl
  simp (disch := decide) only [Signature.packNode, readWord, byte_list, List.getElem?_drop, atByte,
    Nat.reduceAdd, UInt64.shiftLeft_zero]
  rfl

theorem messageDigestBuffer_eq (P root : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) :
    messageDigestBuffer P root e m sig = messageDigest P root e m (sig.data.toList.take N) := by
  unfold messageDigestBuffer
  split
  · rename_i h
    have hr : (sig.data.toList.take N).length = N := by
      simp only [List.length_take, Array.length_toList, ByteArray.size_data, N]
      omega
    rw [messageBlockBuffer_eq, messageDigest, ite_eq_left ⟨hr, h.2⟩]
  · simp only [ByteArray.data_extract, Array.toList_extract, List.extract, List.drop_zero, Nat.sub_zero]

set_option maxHeartbeats 1500000 in
private theorem rootStart (a b c d : UInt8) (lo : UInt64) :
    a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) ||| (lo <<< 32) =
    a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
      (lo.toUInt8.toUInt64 <<< 32) ||| ((lo >>> 8).toUInt8.toUInt64 <<< 40) |||
      ((lo >>> 16).toUInt8.toUInt64 <<< 48) ||| ((lo >>> 24).toUInt8.toUInt64 <<< 56) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt64.toUInt64_toUInt8]

set_option maxHeartbeats 1500000 in
private theorem rootMiddle (lo mid : UInt64) :
    (lo >>> 32) ||| (mid <<< 32) =
    (lo >>> 32).toUInt8.toUInt64 ||| ((lo >>> 40).toUInt8.toUInt64 <<< 8) |||
      ((lo >>> 48).toUInt8.toUInt64 <<< 16) ||| ((lo >>> 56).toUInt8.toUInt64 <<< 24) |||
      (mid.toUInt8.toUInt64 <<< 32) ||| ((mid >>> 8).toUInt8.toUInt64 <<< 40) |||
      ((mid >>> 16).toUInt8.toUInt64 <<< 48) ||| ((mid >>> 24).toUInt8.toUInt64 <<< 56) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt64.toUInt64_toUInt8]

set_option maxHeartbeats 1500000 in
private theorem rootEnd (mid : UInt64) (hi : UInt16) :
    (mid >>> 32) ||| (hi.toUInt64 <<< 32) ||| ((0x1a00 : UInt64) <<< 48) =
    (mid >>> 32).toUInt8.toUInt64 ||| ((mid >>> 40).toUInt8.toUInt64 <<< 8) |||
      ((mid >>> 48).toUInt8.toUInt64 <<< 16) ||| ((mid >>> 56).toUInt8.toUInt64 <<< 24) |||
      (hi.toUInt8.toUInt64 <<< 32) ||| ((hi >>> 8).toUInt8.toUInt64 <<< 40) |||
      ((0 : UInt8).toUInt64 <<< 48) ||| ((0x1a : UInt8).toUInt64 <<< 56) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  interval_cases i <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt64.toUInt64_toUInt8,
    -UInt16.toUInt64_toUInt8, -UInt64.toUInt64_toUInt16]

theorem finishRootBlock_eq (w0 w1 w2 : UInt64) (p : Bytes) (root : Node) (e : Nat) (m : Bytes) :
    finishRootBlock w0 w1 w2 p root e m = finishMessageBlock w0 w1 w2 p (writeNode root) e m := by
  unfold finishRootBlock finishMessageBlock
  cases popWord p
  dsimp only
  split
  · unfold finishPackedRoot
    rw [rootStart, rootMiddle, rootEnd]
    rfl
  · rfl

theorem messageDigestRoot_eq (P : Bytes) (root : Node) (e : Nat) (m : Bytes) (sig : ByteArray) :
    messageDigestRoot P root e m sig = messageDigestBuffer P (writeNode root) e m sig := by
  unfold messageDigestRoot
  split
  · rename_i h
    rw [messageDigestBuffer, dite_eq_left ⟨h.1, h.2.1, writeNode_length root, h.2.2⟩]
    simp only [messageBlockBuffer, messageBlockBufferWith, finishRootBlock_eq]
  · rfl

set_option maxHeartbeats 2000000 in
private theorem seedStart (x y a b c d e f g h : UInt8) :
    x.toUInt64 ||| (y.toUInt64 <<< 8) |||
      ((a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) |||
      (d.toUInt64 <<< 24) ||| (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) |||
      (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56)) <<< 16) =
    x.toUInt64 ||| (y.toUInt64 <<< 8) ||| (a.toUInt64 <<< 16) |||
      (b.toUInt64 <<< 24) ||| (c.toUInt64 <<< 32) ||| (d.toUInt64 <<< 40) |||
      (e.toUInt64 <<< 48) ||| (f.toUInt64 <<< 56) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.shiftLeft_eq']

set_option maxHeartbeats 2000000 in
private theorem seedHigh (a b c d e f g h : UInt8) :
    (a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) |||
      (d.toUInt64 <<< 24) ||| (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) |||
      (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56)) >>> 48 =
    g.toUInt64 ||| (h.toUInt64 <<< 8) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

set_option maxHeartbeats 2000000 in
private theorem seedTail (a b c d : UInt8) :
    (a.toUInt64 ||| (b.toUInt64 <<< 8)) ||| ((c.toUInt64 ||| (d.toUInt64 <<< 8)) <<< 16) =
    a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) |||
      (d.toUInt64 <<< 24) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.shiftLeft_eq']

theorem messageBlockSeed_eq (P : Bytes) (root : Node) (e : Nat) (m : Bytes) (sig : ByteArray)
    (h : 18 ≤ sig.size) (hp : P.length = N) :
    messageBlockSeed (readVerifySeed P) root e m sig h =
      messageBlockBufferWith finishRootBlock P root e m sig h := by
  iterate 18
    cases P
    · simp [N] at hp
    rename_i P
  cases P
  · simp only [messageBlockSeed, readVerifySeed, popWord, messageBlockBufferWith, joinSeed,
      finishRootBlock, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, seedHigh, seedStart, seedTail]
  · simp [N] at hp

theorem messageDigestSeed_eq (P : Bytes) (root : Node) (e : Nat) (m : Bytes) (sig : ByteArray)
    (h : 18 ≤ sig.size) (hp : P.length = N) (hm : m.length = MSG_LEN) :
    messageDigestSeed (readVerifySeed P) root e m sig h = messageDigestRoot P root e m sig := by
  rw [messageDigestSeed, messageBlockSeed_eq _ _ _ _ _ h hp, messageDigestRoot,
    dite_eq_left ⟨h, hp, by decide +kernel, hm⟩]

theorem messageDigest_eq (P root : Bytes) (e : Nat) (m R : Bytes) :
    messageDigest P root e m R = keccak256Short (R ++ (P ++ (root ++ (FRAME ++ (m ++ be 4 e))))) := by
  unfold messageDigest
  split
  · rename_i h
    obtain ⟨hr, hp, ht, hf, hm⟩ := h
    rw [messageBlock_eq P root e m R hr hp ht hf hm, keccak256Short]
    simp only [List.length_append, hr, hp, ht, hf, hm, be_length, N, MSG_LEN, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceIte]
  · rfl

theorem digits_eq (P root : Bytes) (e : Nat) (m R : Bytes) :
    digits P root e m R = Gen.digits (M := Id) keccak P root e m R := by
  unfold digits
  rw [messageDigest_eq, digestDigits_eq]
  unfold Gen.digits keccak
  simp only [Gen.digestInput, List.append_assoc]
  rfl

private theorem climbStep_eq (P : Bytes) (value sibling : Node) (e z : Nat)
    (hp : P.length = N) :
    writeNode (climbStep (singleInit (treePrefix P).toArray) e value (sibling, z)) =
      Gen.treeNode (M := Id) keccak P (z + 1) (e / 2 ^ (z + 1))
        (if e / 2 ^ z % 2 = 0 then writeNode value ++ writeNode sibling
         else writeNode sibling ++ writeNode value) := by
  simp only [climbStep]
  split
  · simpa only [readNode_writeNode, Gen.treeNode] using
      parentHash_eq P _ _ (z + 1) (e / 2 ^ (z + 1)) hp (writeNode_length value) (writeNode_length sibling)
  · simpa only [readNode_writeNode, Gen.treeNode] using
      parentHash_eq P _ _ (z + 1) (e / 2 ^ (z + 1)) hp (writeNode_length sibling) (writeNode_length value)

private theorem climbFold_eq (P : Bytes) (e : Nat) (hp : P.length = N)
    (steps : List (Node × Nat)) (value : Node) :
    writeNode (steps.foldl (climbStep (singleInit (treePrefix P).toArray) e) value) =
      (steps.map (Prod.map writeNode id)).foldlM (m := Id) (fun value (sibling, z) ↦
        Gen.treeNode keccak P (z + 1) (e / 2 ^ (z + 1))
          (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) (writeNode value) := by
  induction steps generalizing value with
  | nil => rfl
  | cons entry steps ih =>
    rcases entry with ⟨sibling, z⟩
    rw [List.foldl_cons, List.map_cons, List.foldlM_cons, ih, climbStep_eq _ _ _ _ _ hp]
    rfl

theorem climb_eq (P : Bytes) (value : Node) (e : Nat) (path : Bytes)
    (hp : P.length = N) (hs : path.length = H * N) :
    climbWith popNode P value e path =
      Gen.climb (M := Id) (Gen.treeNode keccak P) (writeNode value) e (chunks path N) := by
  unfold climbWith Gen.climb
  dsimp only
  rw [climbPath_eq]
  have h := climbLoop_eq (singleInit (treePrefix P).toArray) e H 0 value path
  rw [Nat.pow_zero, Nat.div_one] at h
  unfold treePrefix at h
  rw [verifyHeader_eq, h, ← readNodes_eq _ _ hs, List.zipIdx_map]
  exact climbFold_eq P e hp _ value

theorem hasBytes_iff (n : Nat) (xs : Bytes) : hasBytes n xs = true ↔ xs.length = n := by
  induction n, xs using hasBytes.induct with
  | case1 n _ _ _ _ _ _ _ _ rest h =>
    rw [hasBytes, ite_eq_left h]
    simp only [List.length_cons]
    exact iff_of_false (by decide) (by omega)
  | case2 n _ _ _ _ _ _ _ _ rest h ih =>
    rw [hasBytes, ite_eq_right h, ih]
    simp only [List.length_cons]
    omega
  | case3 n tail short => rw [hasBytes.eq_2 n tail short, decide_eq_true_eq]

theorem matchesRoot_eq (value : Node) (expected : Bytes) :
    matchesRoot value expected = (writeNode value == expected) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  unfold matchesRoot
  split
  · rename_i h
    rw [hasBytes_iff] at h
    simp only [sameNode, popNode_eq, readChainValue_eq expected h, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨lo, mid⟩, hi⟩
      have he : value = readNode expected := by
        cases value
        cases he : readNode expected
        rw [he] at lo mid hi
        simp_all
      rw [he, writeNode_readNode expected h]
    · rintro rfl
      simp only [readNode_writeNode, and_self]
  · rename_i h
    rw [hasBytes_iff] at h
    exact iff_of_false (by decide) (fun he ↦ h (he ▸ writeNode_length value))

theorem checkPrepared_eq {α : Type} (pop : α → Node × α) (e : Nat)
    (root P : Bytes) (input : VerifyCompression.Input) (siblings : α) :
    checkPrepared pop e root P input siblings =
      (climbWith pop P (VerifyCompression.digest input) e siblings == root) :=
  matchesRoot_eq _ _

theorem checkBuffer_eq (sig : ByteArray) (e : Nat) (root P : Bytes)
    (input : VerifyCompression.Input) (siblings : Nat) :
    checkBuffer sig e root P input siblings =
      checkPrepared (Signature.pop sig) e root P input siblings := by
  unfold checkBuffer checkPrepared
  simp only [climbBuffer_eq]

theorem checkPackedRoot_eq (sig : ByteArray) (e : Nat) (root : Node) (P : Bytes)
    (input : VerifyCompression.Input) (siblings : Nat) :
    checkPackedRoot sig e root P input siblings = checkBuffer sig e (writeNode root) P input siblings := by
  have h := writeNode_length root
  simp only [checkPackedRoot, checkTree, checkBuffer, matchesRoot, (hasBytes_iff _ _).mpr h, ↓reduceIte,
    popNode_eq, readChainValue_eq _ h, readNode_writeNode]

theorem checkRoot_eq {α : Type} (pop : α → Node × α) (e : Nat)
    (root P : Bytes) (ends : List Node) (siblings : α) :
    checkRoot pop e root P ends siblings =
      (climbWith pop P (VerifyCompression.digest (VerifyCompression.prepare P e ends)) e siblings == root) :=
  matchesRoot_eq _ _

theorem verify_eq (pk : Bytes) (e : Nat) (m sig : Bytes) :
    verify pk e m sig = Ref.verify Keccak.keccakF1600 pk e m sig := by
  unfold verify verifyParts verifyPartsUsing Ref.verify Gen.verify
  simp only [ne_eq, hasBytes_iff]
  rw [← keccak_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure, Functor.map]
  split
  · rfl
  · rename_i h
    have hp : (pk.drop N).length = N := by rw [List.length_drop]; omega
    have hs : (sig.drop (N + V * N)).length = H * N := by
      rw [List.length_drop]; unfold SIG at h; omega
    have hd : V * N ≤ (sig.drop N).length := by
      rw [List.length_drop]; unfold SIG at h; omega
    unfold Gen.wotsPkFromSig
    rw [checkedDigits_eq, digits_eq]
    dsimp only [Id.run, Bind.bind, Pure.pure, Functor.map]
    generalize Gen.digits (M := Id) keccak (pk.drop N) (pk.take N) e m (sig.take N) = ds
    by_cases hw : List.sum ds ≠ T
    · simp only [ite_eq_left hw]
    · simp only [ite_eq_right hw, VerifyCompression.recovered_eq]
      rw [checkPrepared_eq, VerifyCompression.digest_prepare, endpointsAndPath_eq, climb_eq _ _ _ _ hp hs,
        compress_eq, endpoints_eq _ _ _ _ hp hd, mapM_id]

theorem verifyBufferPrepared_eq {β : Type} (pk : Bytes) (e : Nat) (m : Bytes)
    (sig : ByteArray) (reject : β) (finish : Bytes → Bytes → VerifyCompression.Input → Nat → β) :
    verifyBufferPrepared pk e m sig reject finish =
      verifyBufferUsing VerifyCompression.recovered pk e m sig reject finish := by
  unfold verifyBufferPrepared verifyBufferUsing verifyBufferDigest verifyBufferDigestWith verifyWithKey verifyAfterDigest verifyRequest
  simp only [VerifyCompression.recoveredDigest_eq, VerifyCompression.recoveredBuffer_eq]

theorem verifyHeaders_eq {β : Type} (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray)
    (reject : β) (finish : Node → (P : Bytes) → (tree : Packed) →
      tree = verifyHeader P TREE 0 → VerifyCompression.Input → Nat → β) :
    verifyHeaders pk e m sig reject finish =
      verifyPacked pk e m sig reject (fun root P ↦ finish root P (verifyHeader P TREE 0) rfl) := by
  unfold verifyHeaders verifyPacked verifyWithKey verifyAfterDigest verifyRequest
  split
  · rfl
  · rename_i h
    have hpk : pk.length = 2 * N := (hasBytes_iff _ _).mp (by by_contra hn; exact h (.inl hn))
    have hp : (pk.drop N).length = N := by rw [List.length_drop, hpk]; omega
    have hm : m.length = MSG_LEN := (hasBytes_iff _ _).mp (by by_contra hn; exact h (.inr (.inr (.inl hn))))
    simp only [popNode_eq, readPackedSeed_eq, messageDigestSeed_eq _ _ _ _ _ _ hp hm, dite_eq_left hp,
      VerifyCompression.recoveredDigest, ite_eq_left hp,
      verifyHeader]

theorem verifyBuffer_headers_eq (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) :
    verifyBuffer pk e m sig = verifyPacked pk e m sig false (checkPackedRoot sig e) := by
  unfold verifyBuffer
  rw [verifyHeaders_eq]
  rfl

theorem verifyBuffer_split_eq (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) :
    verifyBuffer pk e m sig = verifyBufferPrepared pk e m sig false (checkBuffer sig e) := by
  rw [verifyBuffer_headers_eq]
  unfold verifyPacked verifyBufferPrepared verifyBufferDigest verifyBufferDigestWith verifyWithKey verifyAfterDigest verifyRequest
  simp only [ne_eq, hasBytes_iff]
  split
  · rfl
  · rename_i h
    have hr : (pk.take N).length = N := by rw [List.length_take]; omega
    have key : popNode pk = (readNode (pk.take N), pk.drop N) := by
      rw [popNode_eq, readChainValue_take pk, readChainValue_eq _ hr]
    simp only [key, messageDigestRoot_eq, checkPackedRoot_eq, writeNode_readNode _ hr]

theorem verifyBuffer_eq (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) :
    verifyBuffer pk e m sig = verify pk e m sig.data.toList := by
  rw [verifyBuffer_split_eq, verifyBufferPrepared_eq]
  unfold verifyBufferUsing verifyBufferDigest verifyBufferDigestWith verifyWithKey verifyAfterDigest verifyRequest verify
  simp only [ne_eq, hasBytes_iff, Array.length_toList, ByteArray.size_data]
  split
  · rfl
  · simp only [messageDigestBuffer_eq, ← checkedDigest.eq_def]
    unfold verifyParts verifyPartsUsing checkedDigits
    dsimp only
    cases checkedDigest (pk.drop N) (pk.take N) e m (sig.data.toList.take N) with
    | none => rfl
    | some ds =>
      dsimp only
      simp only [Option.map_some, checkBuffer_eq, checkPrepared_eq, VerifyCompression.recovered_eq, endpointsAndPathWith, readEndpoints_eq, popNodes_eq, Signature.popNodes_eq,
        climbWith, climbPath_eq, Signature.climbLoop_eq, List.drop_drop]

/-- The full byte representation is used only to relate the two accessors
to the specification. -/
def TreeLevels.toBytes : TreeLevels → List (List Bytes)
  | .inl nodes => writeLevels nodes
  | .inr nodes => nodes

theorem TreeLevels.read_eq (tree : TreeLevels) (z i : Nat) :
    tree.read z i = (tree.toBytes.getD z []).getD i [] := by
  cases tree with
  | inl nodes => exact nodeAt_eq nodes z i
  | inr _ => rfl

theorem TreeLevels.upper_eq (tree : TreeLevels) (cached : Nat) :
    tree.upper cached = tree.toBytes.drop cached := by
  cases tree with
  | inl nodes => simp only [upper, toBytes, writeLevels, List.map_drop]
  | inr _ => rfl

theorem packedLevels_eq (P S : Bytes) (first count height : Nat) :
    packedLevels P S first count height =
      merkleNodes (singleInit (treePrefix P).toArray) first height
        (LeafBatch.generate P S first count).toArray := by
  unfold packedLevels
  split
  · rename_i h
    rw [BlockTree.full_eq, h.1, h.2]
  · rw [LeafBatch.generateTree_eq]

theorem levels_eq (P S : Bytes) (first count height : Nat) :
    (levels P S first count height).toBytes =
      Gen.merkle (M := Id) (Gen.treeNode keccak P) first height
        ((List.range count).map fun j ↦ Gen.wotsPk (M := Id) keccak shakeRead P S (first + j)) := by
  have leaves_eq :
      ((List.range count).map (fun j ↦ wotsPkNode P S (first + j))).map writeNode =
        (List.range count).map (fun j ↦ Gen.wotsPk (M := Id) keccak shakeRead P S (first + j)) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ ↦ wotsPkNode_eq P S (first + j)
  unfold levels
  simp only [packedLevels_eq, LeafBatch.generate_eq]
  split
  · rename_i h
    change writeLevels _ = _
    rw [merkleNodes_eq _ _ (fun z i l r ↦ treeParent_eq P z i l r h),
      List.toList_toArray, leaves_eq]
  · change Gen.merkle (M := Id) (treeNodeWith (singleInit (treePrefix P).toArray) P) first height _ = _
    rw [leaves_eq, treeNode_function_eq]

theorem levelsWith_eq (parallel : Bool) (P S : Bytes) (first count height : Nat) :
    levelsWith parallel P S first count height = levels P S first count height := by
  unfold levelsWith
  split
  · rename_i h
    obtain ⟨_, hp, hh, rfl⟩ := h
    unfold CACHED at hh
    simp only [BlockTree.parallel_eq, levels, hp, packedLevels_eq, ↓reduceIte,
      show height - 5 + 5 = height by omega]
  · rfl

theorem keygenUsing_eq (parallel : Bool) (count height cached : Nat) (S : Bytes) :
    keygenUsing parallel count height cached S = keygenWith count height cached S := by
  unfold keygenWith keygenUsing
  simp only [levelsWith_eq]

theorem keygenWith_eq (count height cached : Nat) (S : Bytes) :
    keygenWith count height cached S = Ref.keygenWith Keccak.keccakF1600 count height cached S := by
  unfold keygenWith keygenUsing Ref.keygenWith Gen.keygenWith
  rw [← keccak_eq, ← shakeRead_eq]
  simp only [levelsWith_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [TreeLevels.read_eq, TreeLevels.upper_eq, levels_eq]
  simp only [mapM_id, Nat.zero_add]

theorem keygen_eq (S : Bytes) : keygen S = Ref.keygen Keccak.keccakF1600 S :=
  keygenWith_eq _ _ _ S

theorem pathWith_full (cached height : Nat) (sk : SecretKey) (e : Nat) :
    pathWith cached height sk e =
      pathFrom cached height sk e (levels sk.P sk.S (blockStart cached e) (2 ^ cached) cached) := by
  unfold pathWith
  dsimp only
  split
  · rename_i h
    obtain ⟨hp, rfl⟩ := h
    simp only [BlockTree.opening_eq, pathFrom, levels, hp, packedLevels, ↓reduceIte,
      and_self, TreeLevels.read]
    apply List.map_congr_left
    intro z _
    split
    · rename_i hz
      simp only [BlockTree.path, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hz, Option.map_some, Option.getD_some, Nat.add_zero]
    · rfl
  · rfl

theorem pathWith_eq (cached height : Nat) (sk : SecretKey) (e : Nat) :
    pathWith cached height sk e = Gen.pathWith (M := Id) keccak shakeRead cached height sk e := by
  rw [pathWith_full]
  unfold pathFrom blockStart Gen.pathWith
  dsimp only [Bind.bind, Pure.pure]
  simp only [TreeLevels.read_eq, levels_eq, mapM_id]

theorem path_eq (sk : SecretKey) (e : Nat) :
    path sk e = Gen.pathWith (M := Id) keccak shakeRead CACHED H sk e :=
  pathWith_eq CACHED H sk e

theorem signatureBytes_eq (cached height : Nat) (sk : SecretKey) (e : Nat) (R : Bytes)
    (ds : List Nat) :
    signatureBytes cached height sk e R ds =
      Gen.signatureBytes (M := Id) keccak shakeRead cached height sk e R ds := by
  unfold signatureBytes signatureWithPath Gen.signatureBytes
  simp only [Id.run, Bind.bind, Pure.pure, ← pathWith_eq]
  rw [chains_eq (start := fun _ _ ↦ 0) (stop := fun ds i ↦ ds.getD i 0)]

theorem sign_eq (sk : SecretKey) (e : Nat) (m : Bytes) :
    sign sk e m = Ref.sign Keccak.keccakF1600 sk e m := by
  unfold sign Ref.sign Gen.sign
  rw [← keccak_eq, ← shakeRead_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure]
  split
  · rfl
  · rw [randomizerTries_fst]
    generalize Gen.randomizer (M := Id) keccak sk.P sk.root e m
      (toNat ((keccak (Gen.prfInput sk e m)).take N)) ATTEMPTS 0 = answer
    rcases answer with _ | ⟨R, ds⟩
    · rfl
    · simp only [Option.bind, Functor.map, signatureBytes_eq]

theorem randomizerTries_eq (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    randomizerTries P root e m base limit start =
      Ref.randomizerTries Keccak.keccakF1600 P root e m base limit start := by
  unfold Ref.randomizerTries
  rw [← keccak_eq, randomizerTries_gen]
  rfl

theorem signTriesWith_eq (limit cached height bound : Nat) (sk : SecretKey) (e : Nat)
    (m : Bytes) : signTriesWith limit cached height bound sk e m =
      Ref.signTriesWith Keccak.keccakF1600 limit cached height bound sk e m := by
  unfold signTriesWith Ref.signTriesWith Gen.signTriesWith
  rw [← keccak_eq, ← shakeRead_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure]
  split
  · rfl
  · rw [randomizerTries_eq]
    unfold Ref.randomizerTries
    rw [← keccak_eq]
    generalize Gen.randomizerTries (M := Id) keccak sk.P sk.root e m
      (toNat ((keccak (Gen.prfInput sk e m)).take N)) limit 0 = answer
    rcases answer with ⟨_ | ⟨R, ds⟩, tries⟩
    · rfl
    · change (some (signatureBytes cached height sk e R ds), tries) =
        (some (Gen.signatureBytes (M := Id) keccak shakeRead cached height sk e R ds), tries)
      rw [signatureBytes_eq]

end

end leanXMSS.Fast
