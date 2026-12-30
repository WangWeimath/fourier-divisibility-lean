module

public import PaperLean.GaussTransfer
import Mathlib.Tactic.Ring

/-!
# The old determinant without splitting the tame operator

Homogenizing the reversed characteristic polynomial allows a
Schur complement computation over any field. The identity can
then be used at a nonarchimedean Gauss norm without choosing
individual eigenvalues.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Transfer

open Matrix Finset Polynomial

variable {R S : Type*} [Field R] [CommRing S] {I : Type} [DecidableEq I] [Fintype I]

def homogeneous (P : R[X]) (n : ℕ) (f : R[X]) :=
  ∑ j ∈ P.support, C (P.coeff j)*X^j*f^(n-j)

theorem eval_rev (T : Matrix I I R) (σ : R →+* S) (t : S) :
    T.charpolyRev.eval₂ σ t = det (1 - t • T.map σ) := by
  rw [← coe_eval₂RingHom,charpolyRev,RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases h : i=j <;> simp [h, Matrix.smul_apply] <;> exact mul_comm _ _

theorem homogeneous_det (T : Matrix I I R) {f : R[X]} (hf : f ≠ 0) :
    det (f • (1 : Matrix I I R[X]) - (X : R[X]) • T.map C) =
      homogeneous T.charpolyRev (Fintype.card I) f := by
  let K := FractionRing R[X]
  let σ : R[X] →+* K := algebraMap R[X] K
  have hi : Function.Injective σ := IsFractionRing.injective _ _
  have hz : σ f ≠ 0 := (map_ne_zero_iff σ hi).mpr hf
  let t := σ X / σ f
  have he : σ.mapMatrix (f • (1 : Matrix I I R[X]) - (X : R[X]) • T.map C) =
      σ f • (1 - t • T.map (σ.comp C)) := by
    dsimp only [t]
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ hz]
    apply Matrix.ext
    intro i j
    by_cases h : i=j <;> simp [h,Matrix.smul_apply] <;> exact mul_comm _ _
  apply hi
  rw [RingHom.map_det,he,det_smul,← eval_rev,eval₂_eq_sum,Polynomial.sum_def,
    homogeneous,map_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hh : j ≤ Fintype.card I := by
    apply le_trans (le_natDegree_of_mem_supp j hj)
    rw [← reverse_charpoly,← T.charpoly_natDegree_eq_dim]
    exact reverse_natDegree_le _
  dsimp only [t,RingHom.comp_apply]
  rw [map_mul,map_mul,map_pow,map_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
    div_eq_iff (pow_ne_zero j hz)]
  rw [mul_assoc _ (σ f ^ _) (σ f ^ j),← pow_add,Nat.sub_add_cancel hh]
  ring

theorem scale_rev (z : R) (T : Matrix I I R) :
    (z • T).charpolyRev = T.charpolyRev.comp (C z * X) := by
  rw [Polynomial.comp, eval_rev, charpolyRev]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,map_mul]
  ring

/-- In the basis f,Vₚf the old action has columns (Tf,−zf) and (f,0). -/
def old (T : Matrix I I R) (z : R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks T 1 ((-z) • (1 : Matrix I I R)) 0

theorem old_det (T : Matrix I I R) (z : R) :
    (old T z).charpolyRev =
      homogeneous T.charpolyRev (Fintype.card I) (1+C z*X^2) := by
  have hf : 1+C z*X^2 ≠ (0 : R[X]) := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have he : 1 - (X : R[X]) • (old T z).map C =
      fromBlocks (1 - (X : R[X]) • T.map C) ((-(X : R[X])) • (1 : Matrix I I R[X]))
        ((C z * X) • (1 : Matrix I I R[X])) 1 := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j <;>
      by_cases h : i=j <;> simp [h,old, Matrix.smul_apply]
  rw [charpolyRev,he,det_fromBlocks_one₂₂,← homogeneous_det T hf,Matrix.smul_mul,
    Matrix.one_mul,smul_smul]
  congr 1
  rw [show (-X : R[X]) * (C z * X) = -(C z * X^2) by ring,neg_smul,sub_neg_eq_add,
    add_smul,one_smul]
  abel

end PaperLean.Transfer
