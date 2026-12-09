module

public import Proof.Scheme.Basic
public import Proof.Security.ConsistentQueryBound
import Proof.Generic.SequenceFin
public import Proof.Security.BoundedFirstLaneCoupling
public import Proof.Security.ChainTableTrajectories
public import VCVio.OracleComp.QueryTracking.SubSpec
public import Proof.Classification.ForgeryCases
public import Proof.Security.Bridge.Naturality
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# The real scheme in the model's terms

`leanXmss.Generic` and the model hash the same bytes. Each hash call, decoding step and verification routine
of `leanXmss.Generic` equals the model's, with the leaf index of a signature moved to the request.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

set_option backward.isDefEq.respectTransparency false

/-! ## Hash inputs -/

theorem hash_eq {parameter : PublicParameter} {domain : leanXmss.Generic.HashDomain} {domain' : HashDomain}
    {payload payload' : HashInput}
    (h : leanXmss.Generic.tweakableHashInput parameter domain payload =
      tweakableHashInput parameter domain' payload') :
    (leanXmss.Generic.Verification.tweakableHashWithHash parameter domain payload :
        OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) =
      (Concrete.tweakableHash parameter domain' payload' : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash leanXmss.Generic.Verification.tweakableHashWithHash
      leanXmss.Generic.Verification.thWithHash
  rw [leanXmss.Generic.thInput_hashDomainFields, h]
  rfl

theorem chain_input (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) :
    leanXmss.Generic.tweakableHashInput parameter (.chain key step)
        (leanXmss.Generic.Verification.chainPayload chain value) =
      tweakableHashInput parameter (.chain key chain step) (paddedBytes value) := by
  simp only [leanXmss.Generic.tweakableHashInput, tweakableHashInput, leanXmss.Generic.tweakBytes, tweakBytes,
    leanXmss.Generic.hashDomainFields, hashDomainFields, leanXmss.Generic.Verification.chainPayload, domainSuffix,
    List.append_assoc]
  rfl

theorem leaf_input (parameter : PublicParameter) (key : LeafIndex) (payload : HashInput) :
    leanXmss.Generic.tweakableHashInput parameter (.leaf key) payload =
      tweakableHashInput parameter (.leaf key) payload := by
  simp only [leanXmss.Generic.tweakableHashInput, tweakableHashInput, leanXmss.Generic.tweakBytes, tweakBytes,
    leanXmss.Generic.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil]
  rfl

theorem node_input (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (payload : HashInput) :
    leanXmss.Generic.tweakableHashInput parameter (.node (level.val + 1) node.val) payload =
      tweakableHashInput parameter (.merkle level node) payload := by
  simp only [leanXmss.Generic.tweakableHashInput, tweakableHashInput, leanXmss.Generic.tweakBytes, tweakBytes,
    leanXmss.Generic.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil]
  rfl

theorem message_input (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomness : Randomness) :
    leanXmss.Generic.tweakableHashInput parameter (.message key)
        (leanXmss.HashSig.littleEndianBytes 32 message ++ leanXmss.HashSig.padDigest randomness) =
      tweakableHashInput parameter (.encoding key) (Concrete.encodingPayload message randomness) := by
  simp only [leanXmss.Generic.tweakableHashInput, tweakableHashInput, leanXmss.Generic.tweakBytes, tweakBytes,
    leanXmss.Generic.hashDomainFields, hashDomainFields, domainSuffix, List.append_nil,
    Concrete.encodingPayload]
  rfl

/-! ## Hashing routines -/

theorem chainWalk_eq (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    (leanXmss.Generic.Verification.chainWalkWithHash parameter key chain start steps value :
        OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) =
      (Concrete.chainWalk parameter key chain start steps value : OracleComp HashSpec Digest) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [leanXmss.Generic.Verification.chainWalk_eq_succ, Concrete.chainWalk, ih]
      apply bind_congr
      intro previous
      by_cases h : start + steps < chainLength - 1
      · conv_lhs => rw [dite_eq_left (show start + steps < leanXmss.HashSig.chainLength - 1 from h)]
        conv_rhs => rw [dite_eq_left h]
        exact hash_eq (chain_input parameter key chain ⟨start + steps, h⟩ previous)
      · conv_lhs => rw [dite_eq_right (show ¬start + steps < leanXmss.HashSig.chainLength - 1 from h)]
        conv_rhs => rw [dite_eq_right h]

theorem leafHash_eq (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    (leanXmss.Generic.Verification.leafHashWithHash parameter key endpoints :
        OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) =
      (Concrete.leafHash parameter key endpoints : OracleComp HashSpec Digest) :=
  hash_eq (leaf_input parameter key _)

theorem messageDigest_eq (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomness : Randomness) :
    (leanXmss.Generic.Verification.messageDigestWithHash parameter key message
        randomness : OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) =
      (Concrete.encodingHash parameter key message randomness : OracleComp HashSpec Digest) :=
  hash_eq (message_input parameter key message randomness)

theorem nodeHash_eq (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) :
    (leanXmss.Generic.Verification.tweakableHashWithHash parameter (.node (level.val + 1) node.val)
        (leanXmss.HashSig.OverPermutation.nodePayload left right) : OracleComp leanXmss.Generic.HashSpec
            leanXmss.HashSig.Digest) =
      (Concrete.nodeHash parameter level node left right : OracleComp HashSpec Digest) :=
  hash_eq (node_input parameter level node _)

/-! ## The codeword -/

theorem encoding_eq (digest : Digest) :
    (leanXmss.HashSig.digestDigits digest : leanXmss.Generic.Encoding) = TargetSum.digestEncoding digest := rfl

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

theorem treeFold_eq (parameter : PublicParameter) (key : LeafIndex) (signature : Signature)
    (leaf : Digest) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    (leanXmss.Generic.Verification.treeFoldWithHash parameter key signature.authPath levels leaf :
        OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) =
      (Concrete.authenticationRoot parameter key signature levels leaf : OracleComp HashSpec Digest) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
      have h : levels < treeHeight := by omega
      rw [leanXmss.Generic.Verification.treeFold_eq_succ, Concrete.authenticationRoot, ih (by omega)]
      apply bind_congr
      intro current
      simp only [Concrete.authenticationNodeHash, Concrete.signaturePath, dite_eq_left h,
        dite_eq_left (show levels < leanXmss.Generic.logLifetime from h)]
      by_cases hb : key.val.testBit levels
      · simp only [hb, ite_true]
        exact nodeHash_eq parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _
      · simp only [hb, Bool.false_eq_true, ite_false]
        exact nodeHash_eq parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _

/-- A model signature at a leaf index as the real scheme's. -/
def toRealSig (index : LeafIndex) (signature : Signature) : leanXmss.Generic.Signature :=
  ⟨index, signature.randomness, signature.chainValue, signature.authPath⟩

/-- A real signature as the model's, its leaf index dropped. -/
def toModelSig (signature : leanXmss.Generic.Signature) : Signature where
  randomness := signature.randomizer
  chainValue := signature.chainValues
  authPath := signature.authenticationPath

def toRealPk (publicKey : PublicKey) : leanXmss.HashSig.PublicKey := ⟨publicKey.root, publicKey.parameter⟩

def toModelPk (publicKey : leanXmss.HashSig.PublicKey) : PublicKey := ⟨publicKey.root, publicKey.parameter⟩

@[simp] theorem toRealSig_leafIndex (index : LeafIndex) (signature : Signature) :
    (toRealSig index signature).leafIndex = index := rfl

@[simp] theorem toModelSig_toRealSig (index : LeafIndex) (signature : Signature) :
    toModelSig (toRealSig index signature) = signature := rfl

@[simp] theorem toRealSig_toModelSig (signature : leanXmss.Generic.Signature) :
    toRealSig signature.leafIndex (toModelSig signature) = signature := rfl

theorem recoverChain_eq (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) :
    (leanXmss.Generic.Verification.recoverChainWithHash parameter key chain digit
        value :
        OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) =
      (Concrete.recoverChain parameter key chain digit value : OracleComp HashSpec Digest) :=
  chainWalk_eq parameter key chain _ _ value

theorem verify_eq (publicKey : PublicKey) (index : LeafIndex) (message : Message)
    (signature : Signature) :
    (leanXmss.Generic.Verification.verifyWithHash (toRealPk publicKey) message (toRealSig index signature) :
        OracleComp leanXmss.Generic.HashSpec Bool) =
      (Concrete.verify publicKey index message signature : OracleComp HashSpec Bool) := by
  unfold leanXmss.Generic.Verification.verifyWithHash Concrete.verify Concrete.verifyAfterLeaf
    leanXmss.Generic.Verification.otsLeafWithHash
  simp only [toRealSig, toRealPk, bind_assoc]
  rw [messageDigest_eq]
  apply bind_congr
  intro digest
  rw [decode_eq]
  cases TargetSum.decodeDigest digest with
  | none => simp
  | some encoding =>
      simp only [bind_assoc, pure_bind, sequenceFin_eq, recoverChain_eq, leafHash_eq,
        Concrete.recoverEndpoints]
      apply bind_congr
      intro endpoints
      apply bind_congr
      intro leaf
      rw [treeFold_eq publicKey.parameter index signature leaf leanXmss.Generic.logLifetime le_rfl]
      rfl

theorem verify_eq' (publicKey : PublicKey) (message : Message) (signature : leanXmss.Generic.Signature) :
    (leanXmss.Generic.Verification.verifyWithHash (toRealPk publicKey) message signature :
        OracleComp leanXmss.Generic.HashSpec Bool) =
      (Concrete.verify publicKey signature.leafIndex message (toModelSig signature) :
        OracleComp HashSpec Bool) := by
  conv_lhs => rw [← toRealSig_toModelSig signature]
  exact verify_eq publicKey signature.leafIndex message (toModelSig signature)

theorem verify_real (publicKey : leanXmss.HashSig.PublicKey) (message : Message) (signature : leanXmss.Generic.Signature) :
    (leanXmss.Generic.Verification.verifyWithHash publicKey message signature : OracleComp leanXmss.Generic.HashSpec Bool) =
      (Concrete.verify (toModelPk publicKey) signature.leafIndex message (toModelSig signature) :
        OracleComp HashSpec Bool) :=
  verify_eq' (toModelPk publicKey) message signature

end leanXmss.Security.Bridge
end

end
