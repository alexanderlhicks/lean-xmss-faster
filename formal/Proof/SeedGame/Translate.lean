module

public import Proof.Rom.Game
public import Proof.Generic.OverPermutation
public import Proof.Generic.SequenceFin

set_option linter.constructorNameAsVariable false

section

@[expose] public section

/-!
# The real scheme in the model's terms

`leanXmss.Generic` and the model hash the same bytes, the model's inputs tagged. Each hash call,
decoding step and verification routine of `leanXmss.Generic`, its hashes answered by the model's
oracle (`tagHash`), equals the model's, with the leaf index of a signature moved to the request.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

open leanXmss.Generic (SchemeHashSpec)

set_option backward.isDefEq.respectTransparency false

/-! ## Hash inputs -/

/-- A model hash domain as the statement's. -/
def toGenericDomain : HashDomain → leanXmss.Generic.HashDomain
  | .chain leafIndex chain step => .chain leafIndex chain step
  | .leaf leafIndex => .leaf leafIndex
  | .merkle level node => .node (level.val + 1) node.val

theorem tweakable_input (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    tweakableHashInput parameter domain payload =
      keccakTag ++ leanXmss.Generic.thInput parameter
        (leanXmss.Generic.hashDomainFields (toGenericDomain domain)) payload := by
  cases domain <;>
    simp only [tweakableHashInput, leanXmss.Generic.thInput, leanXmss.HashSig.hasherInput,
      List.append_assoc] <;> rfl

theorem encoding_input (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) :
    Concrete.encodingHashInput parameter root leafIndex message randomness =
      keccakTag ++ leanXmss.Generic.digestInput randomness parameter root message leafIndex := by
  simp only [Concrete.encodingHashInput, leanXmss.Generic.digestInput, List.append_assoc]
  rfl

theorem truncate_keccakAnswer (output : HashOutput) :
    leanXmss.HashSig.truncateHash (keccakAnswer output) = truncateHash output := by
  show (output.extractLsb' 0 256).extractLsb' 0 144 = output.extractLsb' 0 144
  ext i hi
  simp [BitVec.getElem_extractLsb']

/-! ## Hashing routines -/

theorem tag_oracleHash (x : HashInput) :
    simulateQ tagHash (leanXmss.Generic.Verification.oracleHashWithHash
        (m := OracleComp SchemeHashSpec) x) =
      keccakAnswer <$> (Concrete.oracleHash (keccakTag ++ x) : OracleComp HashSpec HashOutput) := by
  change simulateQ tagHash (liftM (SchemeHashSpec.query (.inl x))) = _
  rw [simulateQ_spec_query]
  rfl

theorem tag_xof (y : HashInput) (read : leanXmss.HashSig.XofRead) :
    simulateQ tagHash (leanXmss.Generic.KeyGenerationAndSigning.xofWithHash
        (m := OracleComp SchemeHashSpec) y read) =
      (fun output => leanXmss.HashSig.xofPrefix read (xofAnswer output)) <$>
        (Concrete.oracleHash (xofTag ++ y) : OracleComp HashSpec HashOutput) := by
  change simulateQ tagHash (liftM (SchemeHashSpec.query (.inr (y, read)))) = _
  rw [simulateQ_spec_query]
  rfl

theorem tag_th (parameter : PublicParameter) (fields : leanXmss.Generic.AddressFields)
    (payload : HashInput) :
    simulateQ tagHash (leanXmss.Generic.Verification.thWithHash (m := OracleComp SchemeHashSpec)
        parameter fields payload) =
      truncateHash <$> (Concrete.oracleHash
        (keccakTag ++ leanXmss.Generic.thInput parameter fields payload) :
          OracleComp HashSpec HashOutput) := by
  simp only [leanXmss.Generic.Verification.thWithHash, simulateQ_bind, simulateQ_pure,
    tag_oracleHash, truncate_keccakAnswer, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind]

theorem tag_tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    simulateQ tagHash (leanXmss.Generic.Verification.tweakableHashWithHash
        (m := OracleComp SchemeHashSpec) parameter (toGenericDomain domain) payload) =
      (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  rw [leanXmss.Generic.Verification.tweakableHashWithHash, tag_th, Concrete.tweakableHash,
    tweakable_input, map_eq_bind_pure_comp]
  rfl

theorem tag_chainWalk (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    simulateQ tagHash (leanXmss.Generic.Verification.chainWalkWithHash
        (m := OracleComp SchemeHashSpec) parameter key chain start steps value) =
      (Concrete.chainWalk parameter key chain start steps value : OracleComp HashSpec Digest) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [leanXmss.Generic.Verification.chainWalk_eq_succ, simulateQ_bind, ih, Concrete.chainWalk]
      refine bind_congr fun previous => ?_
      by_cases h : start + steps < chainLength - 1
      · rw [dite_eq_left (show start + steps < leanXmss.HashSig.chainLength - 1 from h),
          dite_eq_left h]
        exact tag_tweakableHash parameter (.chain key chain ⟨start + steps, h⟩) _
      · rw [dite_eq_right (show ¬start + steps < leanXmss.HashSig.chainLength - 1 from h),
          dite_eq_right h, simulateQ_pure]

theorem tag_recoverChain (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) :
    simulateQ tagHash (leanXmss.Generic.Verification.recoverChainWithHash
        (m := OracleComp SchemeHashSpec) parameter key chain digit value) =
      (Concrete.recoverChain parameter key chain digit value : OracleComp HashSpec Digest) :=
  tag_chainWalk parameter key chain _ _ value

theorem tag_leafHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    simulateQ tagHash (leanXmss.Generic.Verification.leafHashWithHash
        (m := OracleComp SchemeHashSpec) parameter key endpoints) =
      (Concrete.leafHash parameter key endpoints : OracleComp HashSpec Digest) :=
  tag_tweakableHash parameter (.leaf key) _

theorem tag_messageDigest (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomness) :
    simulateQ tagHash (leanXmss.Generic.Verification.messageDigestWithHash
        (m := OracleComp SchemeHashSpec) parameter root key message randomness) =
      (Concrete.encodingHash parameter root key message randomness : OracleComp HashSpec Digest) := by
  simp only [leanXmss.Generic.Verification.messageDigestWithHash, simulateQ_bind, simulateQ_pure,
    tag_oracleHash, truncate_keccakAnswer, Concrete.encodingHash, encoding_input,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

theorem tag_nodeHash (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) :
    simulateQ tagHash (leanXmss.Generic.Verification.tweakableHashWithHash
        (m := OracleComp SchemeHashSpec) parameter (.node (level.val + 1) node.val)
        (leanXmss.HashSig.OverPermutation.nodePayload left right)) =
      (Concrete.nodeHash parameter level node left right : OracleComp HashSpec Digest) :=
  tag_tweakableHash parameter (.merkle level node) _

/-! ## The codeword -/

theorem encoding_eq (digest : Digest) :
    (leanXmss.HashSig.digestDigits digest : leanXmss.Generic.Encoding) =
      TargetSum.digestEncoding digest := rfl

theorem valid_iff (digest : Digest) :
    leanXmss.Generic.Codeword.Valid digest ↔ TargetSum.Valid (TargetSum.digestEncoding digest) := by
  unfold leanXmss.Generic.Codeword.Valid TargetSum.Valid leanXmss.HashSig.digitSum TargetSum.sum
  exact Iff.rfl

theorem decode_eq (digest : Digest) :
    leanXmss.Generic.Codeword.decode digest = TargetSum.decodeDigest digest := by
  unfold leanXmss.Generic.Codeword.decode TargetSum.decodeDigest
  by_cases h : TargetSum.Valid (TargetSum.digestEncoding digest)
  · rw [ite_eq_left ((valid_iff digest).2 h), ite_eq_left h, encoding_eq]
  · rw [ite_eq_right (mt (valid_iff digest).1 h), ite_eq_right h]

/-! ## Verification -/

theorem sequenceFin_eq {m : Type → Type} [Monad m] {α : Type} {n : Nat} (c : Fin n → m α) :
    leanXmss.HashSig.OverPermutation.sequenceFin c = Concrete.sequenceFin c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [leanXmss.Transfer.sequenceFin_succ, Concrete.sequenceFin, ih]

theorem tag_sequenceFin {α : Type} {n : Nat} (c : Fin n → OracleComp SchemeHashSpec α) :
    simulateQ tagHash (leanXmss.HashSig.OverPermutation.sequenceFin c) =
      Concrete.sequenceFin fun i => simulateQ tagHash (c i) := by
  rw [leanXmss.Generic.simulateQ_sequenceFin, sequenceFin_eq]

theorem tag_treeFold (parameter : PublicParameter) (key : LeafIndex) (signature : Signature)
    (leaf : Digest) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    simulateQ tagHash (leanXmss.Generic.Verification.treeFoldWithHash
        (m := OracleComp SchemeHashSpec) parameter key signature.authPath levels leaf) =
      (Concrete.authenticationRoot parameter key signature levels leaf :
        OracleComp HashSpec Digest) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
      have h : levels < treeHeight := by omega
      rw [leanXmss.Generic.Verification.treeFold_eq_succ, simulateQ_bind, ih (by omega),
        Concrete.authenticationRoot]
      refine bind_congr fun current => ?_
      simp only [Concrete.authenticationNodeHash, Concrete.signaturePath, dite_eq_left h,
        dite_eq_left (show levels < leanXmss.Generic.logLifetime from h)]
      by_cases hb : key.val.testBit levels
      · simp only [hb, ite_true]
        exact tag_nodeHash parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _
      · simp only [hb, Bool.false_eq_true, ite_false]
        exact tag_nodeHash parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _

/-- A model signature at a leaf index as the real scheme's. -/
def toRealSig (index : LeafIndex) (signature : Signature) : leanXmss.Generic.Signature :=
  ⟨index, signature.randomness, signature.chainValue, signature.authPath⟩

/-- A real signature as the model's, its leaf index dropped. -/
def toModelSig (signature : leanXmss.Generic.Signature) : Signature where
  randomness := signature.randomizer
  chainValue := signature.chainValues
  authPath := signature.authenticationPath

def toRealPk (publicKey : PublicKey) : leanXmss.HashSig.PublicKey :=
  ⟨publicKey.root, publicKey.parameter⟩

def toModelPk (publicKey : leanXmss.HashSig.PublicKey) : PublicKey :=
  ⟨publicKey.root, publicKey.parameter⟩

@[simp] theorem toRealSig_leafIndex (index : LeafIndex) (signature : Signature) :
    (toRealSig index signature).leafIndex = index := rfl

@[simp] theorem toModelSig_toRealSig (index : LeafIndex) (signature : Signature) :
    toModelSig (toRealSig index signature) = signature := rfl

@[simp] theorem toRealSig_toModelSig (signature : leanXmss.Generic.Signature) :
    toRealSig signature.leafIndex (toModelSig signature) = signature := rfl

theorem tag_verify (publicKey : PublicKey) (index : LeafIndex) (message : Message)
    (signature : Signature) :
    simulateQ tagHash (leanXmss.Generic.Verification.verifyWithHash
        (m := OracleComp SchemeHashSpec) (toRealPk publicKey) message (toRealSig index signature)) =
      (Concrete.verify publicKey index message signature : OracleComp HashSpec Bool) := by
  unfold leanXmss.Generic.Verification.verifyWithHash Concrete.verify Concrete.verifyAfterLeaf
    leanXmss.Generic.Verification.otsLeafWithHash
  simp only [toRealSig, toRealPk, bind_assoc, simulateQ_bind, tag_messageDigest]
  refine bind_congr fun digest => ?_
  rw [decode_eq]
  cases TargetSum.decodeDigest digest with
  | none => simp
  | some encoding =>
      simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, tag_sequenceFin,
        tag_recoverChain, tag_leafHash, Concrete.recoverEndpoints]
      refine bind_congr fun endpoints => bind_congr fun leaf => ?_
      rw [tag_treeFold publicKey.parameter index signature leaf leanXmss.Generic.logLifetime le_rfl]
      rfl

theorem tag_verify_real (publicKey : leanXmss.HashSig.PublicKey) (message : Message)
    (signature : leanXmss.Generic.Signature) :
    simulateQ tagHash (leanXmss.Generic.Verification.verifyWithHash
        (m := OracleComp SchemeHashSpec) publicKey message signature) =
      (Concrete.verify (toModelPk publicKey) signature.leafIndex message (toModelSig signature) :
        OracleComp HashSpec Bool) := by
  conv_lhs => rw [← toRealSig_toModelSig signature]
  exact tag_verify (toModelPk publicKey) signature.leafIndex message (toModelSig signature)

end leanXmss.Security.Bridge
end

end
