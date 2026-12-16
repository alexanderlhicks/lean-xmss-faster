module

public import HashSigTools.Proof.Chains
public import HashSigTools.Proof.Chain18
public import HashSigTools.Proof.ShakeChains
public import Fast.Wots
public import Proof.Fast.Tree
public import Proof.Fast.Compression

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem chainTemplate_eq (P : Bytes) (leaf chainIndex : Nat) (hP : P.length = N) :
    withHeight (chainHeader P leaf) chainIndex =
      singleInit (chainPrefix P leaf chainIndex).toArray := by
  apply withHeight_eq
  simp [chainHead, hP, be_length, N]

private theorem chainPrefix_length (P : Bytes) (leaf chainIndex : Nat) (h : P.length = N) :
    (chainPrefix P leaf chainIndex).length = 36 := by
  simp [chainPrefix, chainHead, h, be_length, N]

private theorem chainPrefix_append (P value : Bytes) (leaf chainIndex step : Nat) :
    chainPrefix P leaf chainIndex ++ be 4 step ++ value =
      P ++ adrs CHAIN leaf chainIndex step ++ value := by
  simp [chainPrefix, chainHead, adrs, List.append_assoc]

private theorem chainStep_eq (P value : Bytes) (leaf chainIndex step : Nat)
    (hP : P.length = N) (hv : value.length = N) :
    writeNode (chainStep (singleInit (chainPrefix P leaf chainIndex).toArray)
      (readNode value) step) = Gen.th (M := Id) keccak P (adrs CHAIN leaf chainIndex step) value := by
  have hh := chainPrefix_length P leaf chainIndex hP
  unfold chainStep
  rw [chainBlock_eq _ _ _ hh hv, writeNode_digest]
  change (Keccak.digestBytes (singleDigest (_ ++ be 4 step ++ value))).take N = _
  rw [chainPrefix_append]
  have hs : (P ++ adrs CHAIN leaf chainIndex step ++ value).length < Keccak.rate := by
    simp [hP, hv, adrs, be_length, N, Keccak.rate]
  simp only [Gen.th, keccak, digestBytes_eq, keccak256Short_eq, ← singleDigest_eq _ hs]
  rfl

private theorem foldChain_eq (P : Bytes) (leaf chainIndex : Nat) (hP : P.length = N)
    (steps : List Nat) (node : Node) :
    writeNode (steps.foldl (chainStep (singleInit (chainPrefix P leaf chainIndex).toArray)) node) =
      steps.foldlM (fun value step ↦ Gen.th (M := Id) keccak P (adrs CHAIN leaf chainIndex step) value)
        (writeNode node) := by
  induction steps generalizing node with
  | nil => rfl
  | cons step steps ih =>
    rw [List.foldl_cons, List.foldlM_cons,
      ← chainStep_eq _ _ _ _ _ hP (writeNode_length node), readNode_writeNode]
    exact ih _

theorem chainNodes_eq (P : Bytes) (leaf chainIndex : Nat) (node : Node)
    (start stop : Nat) (hP : P.length = N) :
    writeNode (chainNodes P leaf chainIndex node (List.range' start (stop - start))) =
      Gen.chain (M := Id) keccak P leaf chainIndex (writeNode node) start stop :=
  by
    rw [chainNodes, chainNodesWith, chainTemplate_eq P leaf chainIndex hP]
    exact foldChain_eq P leaf chainIndex hP _ node

theorem readChainValue_eq (value : Bytes) (h : value.length = N) :
    readChainValue value = readNode value := by
  have hout (i : Nat) (hi : 18 ≤ i) : value[i]? = none :=
    List.getElem?_eq_none (by simpa only [h, N] using hi)
  simp (disch := decide) [readChainValue, popWord_eq, readNode, readWord, byte_list,
    List.getD_eq_getElem?_getD, List.getElem?_drop, hout]

theorem writeChainValue_eq (node : Node) : writeChainValue node = writeNode node := rfl

/-- The fast chain implements the reference for arbitrary parameters and byte strings. -/
theorem chain_eq (P value : Bytes) (leaf chainIndex start stop : Nat) :
    chain P leaf chainIndex value start stop =
      Gen.chain (M := Id) keccak P leaf chainIndex value start stop := by
  unfold chain chainWith
  split
  · rename_i h
    unfold Gen.chain
    generalize (List.range' start (stop - start)) = steps
    cases steps with
    | nil => rfl
    | cons step steps =>
      dsimp only
      rw [writeChainValue_eq, readChainValue_eq value h.2]
      dsimp only [chainNodesWith, List.foldl_cons]
      rw [chainTemplate_eq P leaf chainIndex h.1]
      rw [List.foldlM_cons, foldChain_eq _ _ _ h.1,
        chainStep_eq _ _ _ _ _ h.1 h.2]
      rfl
  · rfl

theorem recoverNodes_eq (header : Packed) (ds : List Nat) (values : List Node) :
    recoverNodes header ds values = values.zipIdx.map fun (v, i) ↦
      chainNodesWith header i v (List.range' (ds.getD i 0) (W - 1 - ds.getD i 0)) := by
  unfold recoverNodes
  dsimp only
  rw [FastKeccak.Chain.recover_eq _ _ _ Chain18.run_eq, List.map_map]
  simp only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_toArray]
  rfl

private theorem readChainValue_take (data : Bytes) :
    readChainValue data = readChainValue (data.take N) := by
  simp (disch := decide) [readChainValue, popWord_eq, readWord, byte_list, N,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem readNodes_eq (n : Nat) (data : Bytes) (h : data.length = n * N) :
    (readNodes n data).map writeNode = chunks data N := by
  induction n generalizing data with
  | zero =>
    have : data = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst data
    simp [readNodes, chunks]
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have hl : (data.take N).length = N := by rw [List.length_take, h]; omega
    rw [readNodes, List.map_cons, readChainValue_take, readChainValue_eq _ hl,
      writeNode_readNode _ hl, ih _ (by rw [List.length_drop, h]; omega)]
    cases data with
    | nil => simp [N] at h
    | cons b bs =>
      conv => rhs; rw [chunks.eq_def]
      rfl

theorem readNodes_take (n : Nat) (data : Bytes) :
    readNodes n (data.take (n * N)) = readNodes n data := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul, readNodes, readNodes, List.drop_take, Nat.add_sub_cancel, ih]
    rw [readChainValue_take (data.take _), List.take_take, Nat.min_eq_left (by omega),
      ← readChainValue_take]

theorem endpoints_eq (P : Bytes) (leaf : Nat) (data : Bytes) (ds : List Nat)
    (hp : P.length = N) (hd : V * N ≤ data.length) :
    (endpoints P leaf data ds).flatMap writeNode =
      ((chunks (data.take (V * N)) N).zipIdx.map fun (v, i) ↦
        Gen.chain (M := Id) keccak P leaf i v (ds.getD i 0) (W - 1)).flatten := by
  have ht : (data.take (V * N)).length = V * N := by rw [List.length_take, Nat.min_eq_left hd]
  rw [endpoints, List.flatMap_def, recoverNodes_eq, ← readNodes_eq _ _ ht,
    readNodes_take, List.zipIdx_map, List.map_map, List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨v, i⟩ _
  dsimp only [Function.comp, Prod.map, id]
  exact chainNodes_eq P leaf i v _ _ hp

private theorem chunks_starts (input : Bytes) :
    chunks (shakeRead input .chains) N =
      (ShakeChains.starts input (V / 4)).map writeNode := by
  change chunks (shake256 input (V / 4 * 72)).toList N = _
  rw [← ShakeChains.starts_eq]
  generalize ShakeChains.starts input (V / 4) = xs
  induction xs with
  | nil => simp [chunks]
  | cons v vs ih =>
    rw [List.flatMap_cons, List.map_cons, ← ih]
    conv => lhs; rw [chunks.eq_def]
    rfl

theorem wotsPkNode_eq (P S : Bytes) (leaf : Nat) :
    writeNode (wotsPkNode P S leaf) = Gen.wotsPk (M := Id) keccak shakeRead P S leaf := by
  unfold wotsPkNode Gen.wotsPk
  simp only [Gen.wotsSecrets, Bind.bind, Functor.map]
  rw [show ∀ {α β : Type} (xs : List α) (f : α → Id β),
    (xs.mapM f : List β) = xs.map f from fun _ _ ↦ List.idRun_mapM]
  split
  · rename_i hp
    rw [compress_eq, List.flatMap_def, ShakeChains.endpoints_eq, chunks_starts,
      List.zipIdx_map, List.map_map, List.map_map]
    congr 1
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨v, i⟩ _
    dsimp only [Function.comp, Prod.map, id]
    exact chainNodes_eq P leaf i v 0 (W - 1) hp
  · rw [hashNode_eq]
    simp only [chain_eq]

end leanXMSS.Fast
