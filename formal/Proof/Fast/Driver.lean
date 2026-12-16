module

public import Fast.Driver
public import Proof.Fast.Search
public import Proof.Fast.Tree
public import Proof.Fast.Wots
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

private theorem leaf_eq (P : Bytes) (e : Nat) (ends : List Bytes) :
    leaf P e ends = Gen.th (M := Id) keccak P (adrs WOTS_PK e) ends.flatten :=
  hashNode_eq P _ _

private theorem climbStep_eq (P value sibling : Bytes) (e z : Nat)
    (hp : P.length = N) (hv : value.length = N) (hs : sibling.length = N) :
    writeNode (climbStep (singleInit (treePrefix P).toArray) e (readChainValue value) (sibling, z)) =
      Gen.treeNode (M := Id) keccak P (z + 1) (e / 2 ^ (z + 1))
        (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value) := by
  simp only [climbStep, readChainValue_eq _ hv, readChainValue_eq _ hs]
  split
  · exact parentHash_eq _ _ _ _ _ hp hv hs
  · exact parentHash_eq _ _ _ _ _ hp hs hv

private theorem climbFold_eq (P : Bytes) (e : Nat) (hp : P.length = N)
    (steps : List (Bytes × Nat)) (value : Bytes) (hv : value.length = N)
    (hs : ∀ entry ∈ steps, entry.1.length = N) (hne : steps ≠ []) :
    writeNode (steps.foldl (climbStep (singleInit (treePrefix P).toArray) e) (readChainValue value)) =
      steps.foldlM (m := Id) (fun value (sibling, z) ↦
        Gen.treeNode keccak P (z + 1) (e / 2 ^ (z + 1))
          (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value := by
  induction steps generalizing value with
  | nil => contradiction
  | cons entry steps ih =>
    rcases entry with ⟨sibling, z⟩
    rw [List.foldl_cons, List.foldlM_cons]
    dsimp only [Bind.bind]
    rw [← climbStep_eq P value sibling e z hp hv (hs (sibling, z) (by simp))]
    cases steps with
    | nil => rfl
    | cons hd tl =>
      have h := ih _ (writeNode_length (climbStep (singleInit (treePrefix P).toArray)
        e (readChainValue value) (sibling, z))) (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)) (by simp)
      rw [readChainValue_eq _ (writeNode_length _), readNode_writeNode] at h
      exact h

theorem climb_eq (P value : Bytes) (e : Nat) (path : List Bytes) :
    climb P value e path = Gen.climb (M := Id) (Gen.treeNode keccak P) value e path := by
  unfold climb
  split
  · rename_i h
    have hs : ∀ entry ∈ path.zipIdx, entry.1.length = N := by
      intro entry he
      exact eq_of_beq (List.all_eq_true.mp h.2.2 entry.1 (List.fst_mem_of_mem_zipIdx he))
    unfold Gen.climb
    generalize path.zipIdx = steps at *
    cases steps with
    | nil => rfl
    | cons hd tl => exact climbFold_eq P e h.1 _ value h.2.1 hs (by simp)
  · unfold treeNode
    rw [treeNode_function_eq]
    rfl

theorem verify_eq (pk : Bytes) (e : Nat) (m sig : Bytes) :
    verify pk e m sig = Ref.verify Keccak.keccakF1600 pk e m sig := by
  unfold verify Ref.verify Gen.verify
  rw [← keccak_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure, Functor.map]
  split
  · rfl
  · unfold Gen.wotsPkFromSig digits endpoints
    dsimp only [Id.run, Bind.bind, Pure.pure, Functor.map]
    generalize Gen.digits (M := Id) keccak (pk.drop N) (pk.take N) e m (sig.take N) = ds
    split
    · rfl
    · rw [climb_eq, leaf_eq, chains_eq (start := fun ds i ↦ ds.getD i 0) (stop := fun _ _ ↦ W - 1)]

theorem levels_eq (P S : Bytes) (first count height : Nat) :
    levels P S first count height =
      Gen.merkle (M := Id) (Gen.treeNode keccak P) first height
        ((List.range count).map fun j ↦ Gen.wotsPk (M := Id) keccak shakeRead P S (first + j)) := by
  have leaves_eq :
      ((List.range count).map (fun j ↦ wotsPkNode P S (first + j))).map writeNode =
        (List.range count).map (fun j ↦ Gen.wotsPk (M := Id) keccak shakeRead P S (first + j)) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ ↦ wotsPkNode_eq P S (first + j)
  unfold levels
  split
  · rename_i h
    change writeLevels _ = _
    rw [merkleNodes_eq _ _ (fun z i l r ↦ treeParent_eq P z i l r h),
      List.toList_toArray, leaves_eq]
  · change Gen.merkle (M := Id) (treeNodeWith (singleInit (treePrefix P).toArray) P) first height _ = _
    rw [leaves_eq, treeNode_function_eq]

theorem keygenWith_eq (count height cached : Nat) (S : Bytes) :
    keygenWith count height cached S = Ref.keygenWith Keccak.keccakF1600 count height cached S := by
  unfold keygenWith Ref.keygenWith Gen.keygenWith
  rw [← keccak_eq, ← shakeRead_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [levels_eq]
  simp only [mapM_id, Nat.zero_add]

theorem keygen_eq (S : Bytes) : keygen S = Ref.keygen Keccak.keccakF1600 S :=
  keygenWith_eq _ _ _ S

theorem pathWith_eq (cached height : Nat) (sk : SecretKey) (e : Nat) :
    pathWith cached height sk e = Gen.pathWith (M := Id) keccak shakeRead cached height sk e := by
  unfold pathWith pathFrom blockStart Gen.pathWith
  dsimp only [Bind.bind, Pure.pure]
  rw [levels_eq]
  simp only [mapM_id]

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
