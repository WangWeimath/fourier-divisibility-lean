module

public import PaperLean.OldDeterminant
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-!
# Reversed characteristic polynomials of subquotients

A split injection and a split surjection both give determinant
divisibility. Over a field any injection or surjection splits.
This proves the divisibility needed for an equivariant
subquotient without a choice of invariant complement.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Transfer

open Matrix Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {R : Type} [CommRing R]

theorem rev_product (A : Matrix I J R) (B : Matrix J I R) :
    (A*B).charpolyRev = (B*A).charpolyRev := by
  rw [charpolyRev,charpolyRev,Matrix.map_mul,Matrix.map_mul,← Matrix.smul_mul,
    det_one_sub_mul_comm,Matrix.mul_smul]

theorem rev_sum {A B : Matrix I I R} (h : A*B = 0) :
    (A+B).charpolyRev = A.charpolyRev * B.charpolyRev := by
  rw [charpolyRev,charpolyRev,charpolyRev,← det_mul]
  congr 1
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,← Matrix.map_mul,h]
  have hsum : (A+B).map C = A.map C + B.map C := by ext; simp
  rw [hsum,smul_add]
  simp
  abel

theorem rev_blocks (A : Matrix I I R) (T : Matrix I J R) (B : Matrix J J R) :
    (fromBlocks A T 0 B).charpolyRev = A.charpolyRev * B.charpolyRev := by
  have he : 1 - (X : R[X]) • (fromBlocks A T 0 B).map C =
      fromBlocks (1 - (X : R[X]) • A.map C) (-(X : R[X]) • T.map C) 0
        (1 - (X : R[X]) • B.map C) := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [Matrix.smul_apply,Matrix.one_apply]
  rw [charpolyRev,he,det_fromBlocks_zero₂₁,charpolyRev,charpolyRev]

theorem rev_of_section {A : Matrix I I R} {B : Matrix J J R}
    {u : Matrix I J R} {v : Matrix J I R} (hu : v*u = 1)
    (he : A*u = u*B) : B.charpolyRev ∣ A.charpolyRev := by
  let D := A-u*B*v
  have hz : D*u = 0 := by
    rw [show D=A-u*B*v from rfl,Matrix.sub_mul,Matrix.mul_assoc,hu,Matrix.mul_one,he,sub_self]
  have h : D*(u*B*v) = 0 := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.zero_mul,Matrix.zero_mul]
  have hf := rev_sum h
  rw [show D+u*B*v=A from sub_add_cancel _ _,rev_product,← Matrix.mul_assoc,
    hu,one_mul] at hf
  exact ⟨D.charpolyRev,hf.trans (mul_comm _ _)⟩

theorem rev_of_retraction {A : Matrix I I R} {B : Matrix J J R}
    {u : Matrix I J R} {v : Matrix J I R} (hu : v*u = 1)
    (he : v*A = B*v) : B.charpolyRev ∣ A.charpolyRev := by
  let D := A-u*B*v
  have hz : v*D = 0 := by
    rw [show D=A-u*B*v from rfl,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
      hu,Matrix.one_mul,he,sub_self]
  have h : u*B*v*D = 0 := by rw [Matrix.mul_assoc,hz,Matrix.mul_zero]
  have hf := rev_sum h
  rw [show u*B*v+D=A from add_sub_cancel _ _,rev_product,← Matrix.mul_assoc,
    hu,one_mul] at hf
  exact ⟨D.charpolyRev,hf⟩

variable {E : Type} [Field E]

/-- A matrix for an invariant subspace, an equivariant inclusion,
and an equivariant surjection onto the requested quotient. -/
def Subquotient (B : Matrix J J E) (A : Matrix I I E) : Prop :=
  ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n) E) (i : Matrix I (Fin n) E) (q : Matrix J (Fin n) E),
    Function.Injective i.mulVec ∧ A*i=i*D ∧ Function.Surjective q.mulVec ∧ q*D=B*q

theorem Subquotient.divides {B : Matrix J J E} {A : Matrix I I E} (h : Subquotient B A) :
    B.charpolyRev ∣ A.charpolyRev := by
  obtain ⟨n,D,i,q,hi,ha,hq,hb⟩ := h
  obtain ⟨v,hv⟩ := i.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective i.toLin' from hi))
  have hi' := congrArg LinearMap.toMatrix' hv
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] at hi'
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hq
  exact dvd_trans (rev_of_retraction hu hb) (rev_of_section hi' ha)

end PaperLean.Transfer
