module

public import Fast.Message
public import Proof.Fast.Nodes
public import HashSigTools.Proof.LeafInput

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

private theorem popFive_append (xs ys : Bytes) (h : xs.length = 40) :
    popFive (xs ++ ys) = ((popFive xs).1, ys) := by
  iterate 40
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] from by
      intro he; rw [he] at h; contradiction)
    simp only [List.length_cons, Nat.succ.injEq] at h
  cases xs <;> first | rfl | contradiction

private def popLayout (data : Bytes) : Packed :=
  let ((a,b,c,d,f), xs) := popFive data
  let ((g,h,i,j,k), ys) := popFive xs
  let ((l,n,o,p,q), zs) := popFive ys
  let (r, ts) := popWord zs
  let (s, _) := popWord ts
  ⟨a,b,c,d,f,g,h,i,j,k,l,n,o,p,q,r,s,0,0,0,0,0,0,0,0⟩

set_option maxRecDepth 8192 in
private theorem messageBlock_eq (x y m : Bytes) (e : Nat)
    (hx : x.length = 40) (hy : y.length = 40) (hm : m.length = 40) :
    messageBlock x y m e = sparseInit (x ++ y ++ m ++ be 4 e) := by
  have h : (x ++ y ++ m).length = 120 := by simp [hx,hy,hm]
  have hb : (be 4 e).length = 4 := be_length _ _
  have layout (data : Bytes) : singleInit data.toArray = popLayout data := by
    rw [← show (popRate data).1 = singleInit data.toArray from congrArg Prod.fst (popRate_eq data)]
    rfl
  rw [sparseInit_eq _ (by rw [List.length_append, h, hb]; decide), padSingle_eq, layout,
    Leaf8.padBlock_append _ _ _ (by rw [h,hb, Keccak.rate]; decide), h, hb, be4_bytes,
    List.append_assoc, List.append_assoc, popLayout, popFive_append _ _ hx]
  simp only [popFive_append _ _ hy, popFive_append _ _ hm]
  rfl

theorem messageDigest_eq (P root : Bytes) (e : Nat) (m R : Bytes) :
    messageDigest P root e m R = keccak256Short (Gen.digestInput P root e m R) := by
  unfold messageDigest
  split
  · rename_i h
    obtain ⟨hR,hP,hr,hm⟩ := h
    have hf : FRAME.length = 20 := by decide +kernel
    have hlen : (Gen.digestInput P root e m R).length < 128 := by
      simp only [Gen.digestInput, List.length_append, hR, hP, hr, hm, hf, be_length, N, MSG_LEN]
      decide
    rw [messageBlock_eq _ _ _ _ (by rw [List.length_append,hR,hP]; rfl)
        (by rw [List.length_append,hr,hf]; rfl) hm, keccak256Short, ite_eq_left hlen]
    simp only [Gen.digestInput, List.append_assoc]
  · rfl

end leanXMSS.Fast
