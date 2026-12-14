module

public import Fast.Driver
public import Proof.Fast.Tree
public import Proof.Fast.Wots
public import Proof.Fast.Keccak

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem keccak_eq : keccak = Ref.keccak Keccak.keccakF1600 := by
  funext data
  simp only [keccak, digestBytes_eq, keccak256Short_eq, keccak256Array_eq, keccakF1600_eq, Ref.keccak]

theorem shake_eq : shake = Ref.shake Keccak.keccakF1600 := by
  unfold shake
  rw [keccakF1600_eq]

theorem shakeRead_eq : shakeRead = fun data read ↦ Ref.shake Keccak.keccakF1600 data read.bytes := by
  funext data read
  simp only [shakeRead, shake_eq]

section

attribute [local irreducible] keccak shakeRead Gen.digits Gen.randomizer Gen.wotsSecrets
  chain treeNode wotsPkNode

private theorem treeNode_function_eq (P : Bytes) :
    (treeNode P : Nat → Nat → Bytes → Bytes) = Gen.treeNode (M := Id) keccak P :=
  funext fun z ↦ funext fun i ↦ funext fun v ↦ treeNode_eq P z i v

private theorem mapM_id {α β : Type} (xs : List α) (f : α → Id β) :
    List.mapM (m := Id) f xs = xs.map f :=
  List.idRun_mapM

private theorem chains_eq (P : Bytes) (e : Nat) (values : List Bytes) (ds : List Nat)
    (start stop : List Nat → Nat → Nat) :
    (values.zipIdx.map fun (v, i) ↦ chain P e i v (start ds i) (stop ds i)) =
      (values.zipIdx.mapM (m := Id) fun (v, i) ↦ Gen.chain (M := Id) keccak P e i v (start ds i) (stop ds i)) := by
  rw [mapM_id]
  apply List.map_congr_left
  rintro ⟨v, i⟩ _
  exact chain_eq P v e i _ _

private theorem leaf_eq (P : Bytes) (e : Nat) (ends : List Bytes) :
    leaf P e ends = Gen.th (M := Id) keccak P (adrs WOTS_PK e) ends.flatten :=
  hashNode_eq P _ _

theorem verify_eq (pk : Bytes) (e : Nat) (m sig : Bytes) :
    verify pk e m sig = Ref.verify Keccak.keccakF1600 pk e m sig := by
  unfold verify Ref.verify Gen.verify
  rw [← keccak_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure, Functor.map]
  split
  · rfl
  · unfold Gen.wotsPkFromSig digits endpoints climb
    dsimp only [Id.run, Bind.bind, Pure.pure, Functor.map]
    generalize Gen.digits (M := Id) keccak (pk.drop N) (pk.take N) e m (sig.take N) = ds
    split
    · rfl
    · rw [leaf_eq, chains_eq (start := fun ds i ↦ ds.getD i 0) (stop := fun _ _ ↦ W - 1),
        treeNode_function_eq]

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
  · change Gen.merkle (M := Id) (treeNode P) first height _ = _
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

theorem path_eq (sk : SecretKey) (e : Nat) :
    path sk e = Gen.pathWith (M := Id) keccak shakeRead CACHED H sk e := by
  unfold path Gen.pathWith
  dsimp only [Bind.bind, Pure.pure]
  generalize 2 ^ CACHED = count
  rw [levels_eq]
  simp only [mapM_id]

theorem sign_eq (sk : SecretKey) (e : Nat) (m : Bytes) :
    sign sk e m = Ref.sign Keccak.keccakF1600 sk e m := by
  unfold sign Ref.sign Gen.sign
  rw [← keccak_eq, ← shakeRead_eq]
  dsimp only [Id.run, Bind.bind, Pure.pure]
  split
  · rfl
  · generalize Gen.randomizer (M := Id) keccak sk.P sk.root e m
      (toNat ((keccak (Gen.prfInput sk e m)).take N)) ATTEMPTS 0 = answer
    rcases answer with _ | ⟨R, ds⟩
    · rfl
    · simp only [Option.bind, Gen.signatureBytes, Functor.map, Bind.bind, Pure.pure]
      rw [← path_eq, chains_eq (start := fun _ _ ↦ 0) (stop := fun ds i ↦ ds.getD i 0)]

end

end leanXMSS.Fast
