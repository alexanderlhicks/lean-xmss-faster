module

public import Fast.Driver
public import Proof.Fast.Message
public import Proof.Fast.Search
public import Proof.Fast.Signature
public import Proof.Fast.VerifyPath
public import Proof.Fast.VerifyCompression
public import Proof.Fast.BlockTree
public import Proof.Fast.Wots
public import Proof.Fast.LeafBatch
public import Proof.Fast.Keccak
public import HashSigTools.Proof.Shake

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
    (treeNodeWith (singleInit (treePrefix P).toArray) P : Nat → Nat → Bytes → Bytes) =
      Gen.treeNode (M := Id) keccak P :=
  funext fun z ↦ funext fun i ↦ funext fun v ↦ treeNode_eq P z i v

private theorem mapM_id {α β : Type} (xs : List α) (f : α → Id β) :
    List.mapM (m := Id) f xs = xs.map f :=
  List.idRun_mapM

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

theorem digestDigits_eq (d : Keccak.Digest256) :
    digestDigits d = Gen.digitsOf (digestBytes d) := by
  conv => rhs; rw [← digest_eta d]
  simp only [digestDigits, wordDigits, prependDigits_eq]
  rfl

theorem checkWeight_eq (d : Keccak.Digest256) :
    checkWeight d = if (Gen.digitsOf (digestBytes d)).sum ≠ T then none else some d := by
  unfold checkWeight
  rw [laneWeight_eq _ _ _ d[3], digest_eta]

theorem digits_eq (P root : Bytes) (e : Nat) (m R : Bytes) :
    Gen.digitsOf (digestBytes (messageDigest P root e m R)) =
      Gen.digits (M := Id) keccak P root e m R := by
  rw [messageDigest_eq]
  unfold Gen.digits keccak
  rfl

/-- The recovered endpoints, written out, are the reference's chains over the signature's
values. -/
theorem recover_eq (P : Bytes) (e : Nat) (ds : List Nat) (values : Bytes)
    (hp : P.length = N) (hv : values.length = V * N) :
    (recoverNodes (chainHeader P e) ds (readNodes V values)).flatMap writeNode =
      ((chunks values N).zipIdx.mapM (m := Id) fun x ↦
        Gen.chain (M := Id) keccak P e x.2 x.1 (ds.getD x.2 0) (W - 1)).flatten := by
  rw [recoverNodes_eq, mapM_id, ← readNodes_eq _ _ hv, List.zipIdx_map, List.map_map,
    List.flatMap_def, List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨v, i⟩ _
  exact chainNodes_eq P e i v (ds.getD i 0) (W - 1) hp

theorem verify_eq (pk m sig : Bytes) :
    verify pk m sig = Ref.verify Keccak.keccakF1600 pk m sig := by
  unfold verify verifyWith prepareWith Ref.verify Gen.verify
  simp only [Signature.listBody_eq, List.drop_zero, ne_eq, Signature.hasBytes_iff]
  rw [← keccak_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure, Functor.map]
  split
  · rfl
  · rename_i h
    have hp : (pk.take N).length = N := by rw [List.length_take]; omega
    have hs : (sig.drop (4 + N + V * N)).length = H * N := by
      rw [List.length_drop]; unfold SIG at h; omega
    have hv : ((sig.drop (4 + N)).take (V * N)).length = V * N := by
      rw [List.length_take, List.length_drop]; unfold SIG at h; omega
    unfold Gen.wotsPkFromSig
    rw [checkWeight_eq, digits_eq]
    dsimp only [Id.run, Bind.bind, Pure.pure, Functor.map]
    generalize hds : Gen.digits (M := Id) keccak (pk.take N) (pk.drop N) (toNat (sig.take 4)) m
      ((sig.drop 4).take N) = ds
    by_cases hw : List.sum ds ≠ T
    · simp only [ite_eq_left hw, Option.elim_none]
    · simp only [ite_eq_right hw, Option.elim_some, PendingPath.finish, VerifyCompression.leaf_eq]
      rw [digestDigits_eq, digits_eq, hds, ← readNodes_take V (sig.drop (4 + N)),
        ← recover_eq _ _ _ _ hp hv, ← compress_eq, ← climbNodes_eq _ _ _ _ hp hs]

/-- The verifier on a caller's buffer. -/
theorem verifyBuffer_eq (pk m : Bytes) (sig : ByteArray) :
    verifyBuffer pk m sig = Ref.verify Keccak.keccakF1600 pk m sig.data.toList := by
  rw [← verify_eq]
  simp only [verifyBuffer, verify, verifyWith, prepareWith, Signature.bufferBody_eq, Signature.slice_eq,
    Array.length_toList, ne_eq, Signature.hasBytes_iff, decide_eq_true_eq]
  rfl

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

theorem keygenUsing_eq (parallel : Bool) (S : Bytes) (b : Nat) :
    keygenUsing parallel S b = keygen S b := by
  unfold keygen keygenUsing
  simp only [levelsWith_eq]

private theorem merkle_length (node : Nat → Nat → Bytes → Id Bytes) (first : Nat) :
    ∀ height leaves, (Gen.merkle (M := Id) node first height leaves).length = height + 1
  | 0, _ => rfl
  | height + 1, leaves => by
    have ih := merkle_length node first height leaves
    simp only [Gen.merkle, Bind.bind, Pure.pure] at ih ⊢
    rw [List.length_append, ih, List.length_singleton]

private theorem upper_eq {α : Type} (kept sp : List α) (c : Nat) (hc : c < kept.length) :
    (kept.drop c).dropLast ++ sp = (kept.dropLast ++ sp).drop c := by
  rw [List.drop_append_of_le_length (by rw [List.length_dropLast]; omega)]
  congr 1
  simp only [List.dropLast_eq_take, List.length_drop, List.drop_take]
  congr 1
  omega

private theorem root_eq {α : Type} (l : List α) (c h : Nat) (d : α) (hc : c ≤ h) :
    (l.drop c).getD (h - c) d = l.getD h d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hc]

theorem keygen_eq (S : Bytes) (b : Nat) : keygen S b = Ref.keygen Keccak.keccakF1600 S b := by
  unfold keygen keygenUsing Ref.keygen Gen.keygen Gen.keygenWith
  rw [← keccak_eq, ← shakeRead_eq]
  simp only [levelsWith_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [TreeLevels.read_eq, TreeLevels.upper_eq, levels_eq]
  simp only [mapM_id, Nat.zero_add]
  generalize hk : Gen.merkle (M := Id) _ 0 b _ = kept
  have hlen : kept.length = b + 1 := hk ▸ merkle_length _ _ _ _
  have hc : min CACHED b ≤ H := by unfold CACHED H; omega
  rw [upper_eq kept _ _ (by rw [hlen]; omega), root_eq _ _ _ _ hc]

theorem path_full (sk : SecretKey) (e : Nat) :
    path sk e = pathFrom (min CACHED sk.b) sk e
      (levels sk.P sk.S (blockStart (min CACHED sk.b) e) (2 ^ min CACHED sk.b) (min CACHED sk.b)) := by
  unfold path
  dsimp only
  split
  · rename_i h
    obtain ⟨hp, hc⟩ := h
    rw [hc]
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

theorem path_eq (sk : SecretKey) (e : Nat) :
    path sk e = Gen.path (M := Id) keccak shakeRead sk e := by
  rw [path_full]
  unfold pathFrom blockStart Gen.path Gen.pathWith
  dsimp only [Bind.bind, Pure.pure]
  simp only [TreeLevels.read_eq, levels_eq, mapM_id]

/-- The signature bytes after the search: the leaf index, the randomizer, the opened chains and the
path, as the reference signer writes them. -/
theorem signatureWithPath_eq (sk : SecretKey) (e : Nat) (R : Bytes) (ds : List Nat) :
    signatureWithPath sk e R ds (path sk e) =
      be 4 e ++ R ++ ((Gen.wotsSecrets (M := Id) shakeRead sk.P sk.S e).zipIdx.mapM (m := Id)
          (fun x ↦ Gen.chain (M := Id) keccak sk.P e x.2 x.1 0 (ds.getD x.2 0))).flatten ++
        (Gen.path (M := Id) keccak shakeRead sk e).flatten := by
  unfold signatureWithPath
  rw [wotsValues_eq, path_eq, mapM_id]
  rfl

theorem sign_eq (sk : SecretKey) (e : Nat) (m : Bytes) :
    sign sk e m = Ref.sign Keccak.keccakF1600 sk e m := by
  unfold sign Ref.sign Gen.sign Gen.prfInput
  rw [← keccak_eq, ← shakeRead_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure]
  split
  · rfl
  · rw [randomizerTries_fst]
    generalize Gen.randomizer (M := Id) keccak sk.P sk.root e m
      (toNat ((keccak (sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e)).take N)) ATTEMPTS 0 = answer
    rcases answer with _ | ⟨R, ds⟩
    · rfl
    · simp only [Option.bind, signatureWithPath_eq]

theorem randomizerTries_eq (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    randomizerTries P root e m base limit start =
      Ref.randomizerTries Keccak.keccakF1600 P root e m base limit start := by
  unfold Ref.randomizerTries
  rw [← keccak_eq, randomizerTries_gen]
  rfl

theorem signTriesWith_eq (limit : Nat) (sk : SecretKey) (e : Nat) (m : Bytes) :
    signTriesWith limit sk e m = Ref.signTriesWith Keccak.keccakF1600 limit sk e m := by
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
    · change (some (signatureWithPath sk e R ds (path sk e)), tries) = _
      rw [signatureWithPath_eq]
      rfl

end

end leanXMSS.Fast
