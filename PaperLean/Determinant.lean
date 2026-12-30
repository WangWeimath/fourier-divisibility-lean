module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Appendix A.4, the determinant after reduction

The two alternatives are precisely the relations RV = 0 or YR = 0 in the
residue field. We start with the three-block display in lemma_local-determinant.
No hypotheses about the unspecified upper right entries are required.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Truncation

open Matrix Polynomial
variable {m n h : Type*} [Fintype m] [Fintype n] [Fintype h]
  [DecidableEq m] [DecidableEq n] [DecidableEq h]

/-- Either a block column or a block row operation gives the same factorization.
No inverse of I-R is needed. -/
theorem two_blocks {S : Type*} [CommRing S]
    (R : Matrix m m S) (V : Matrix m n S) (Y : Matrix n m S) (D : Matrix n n S)
    (hz : R * V = 0 ∨ Y * R = 0) :
    (fromBlocks (1 - R) V Y D).det = (1 - R).det * (D - Y*V).det := by
  rcases hz with hz | hz
  · let U := fromBlocks (1 : Matrix m m S) (-V) 0 (1 : Matrix n n S)
    have hu : U.det = 1 := by simp [U]
    have hm : fromBlocks (1-R) V Y D * U =
        fromBlocks (1-R) 0 Y (D-Y*V) := by
      simp [U, fromBlocks_multiply, Matrix.sub_mul, hz]
      simp [sub_eq_add_neg, add_comm]
    rw [← mul_one (fromBlocks (1-R) V Y D).det, ← hu, ← det_mul, hm, det_fromBlocks_zero₁₂]
  · let L := fromBlocks (1 : Matrix m m S) 0 (-Y) (1 : Matrix n n S)
    have hl : L.det = 1 := by simp [L]
    have hm : L * fromBlocks (1-R) V Y D =
        fromBlocks (1-R) V 0 (D-Y*V) := by
      simp [L, fromBlocks_multiply, Matrix.mul_sub, hz]
      simp [sub_eq_add_neg, add_comm]
    rw [← one_mul (fromBlocks (1-R) V Y D).det, ← hl, ← det_mul, hm, det_fromBlocks_zero₂₁]

variable {K : Type*} [Field K]

theorem constant_one (R : Matrix m m K[X]) :
    eval (0 : K) (1 - (X : K[X]) • R).det = 1 := by
  change evalRingHom (0 : K) _ = _
  rw [RingHom.map_det, map_sub, map_one]
  have he : (evalRingHom (0 : K)).mapMatrix ((X : K[X]) • R) = 0 := by
    ext i j
    change eval 0 (X * R i j) = 0
    simp
  rw [he, sub_zero, det_one]

/-- The other diagonal factors are affine matrix pencils with invertible
leading coefficient. Factor out B and use monicity of the characteristic polynomial. -/
theorem pencil_ne_zero (D B : Matrix n n K) (hb : B.det ≠ 0) :
    (D.map C - (X : K[X]) • B.map C).det ≠ 0 := by
  have hm : D.map C - (X : K[X]) • B.map C = -(B.map C * (B⁻¹ * D).charmatrix) := by
    rw [charmatrix, scalar_apply, ← smul_one_eq_diagonal, RingHom.mapMatrix_apply,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.map_mul,
      B.mul_nonsing_inv_cancel_left D (isUnit_iff_ne_zero.mpr hb), neg_sub]
  rw [hm, det_neg, det_mul]
  have hbc : (B.map C).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, C_ne_zero]
    exact hb
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero hbc (B⁻¹ * D).charpoly_monic.ne_zero)

/-- Explicit normalized residue matrix. We group the first two blocks
together, so the final block may even have size zero. -/
def reduced (R : Matrix m m K) (V : Matrix m n K) (Y : Matrix n m K)
    (D B : Matrix n n K) (E : Matrix h h K) (tail : Matrix (m ⊕ n) h K[X]) :=
  fromBlocks (fromBlocks (1 - (X : K[X]) • R.map C) (V.map C) (Y.map C) (D.map C - (X : K[X]) • B.map C))
    tail 0 (-((X : K[X]) • E.map C))

theorem reduced_det (R : Matrix m m K) (V : Matrix m n K) (Y : Matrix n m K)
    (D B : Matrix n n K) (E : Matrix h h K) (tail : Matrix (m ⊕ n) h K[X])
    (hz : R * V = 0 ∨ Y * R = 0) :
    (reduced R V Y D B E tail).det =
      (1 - (X : K[X]) • R.map C).det * ((D - Y*V).map C - (X : K[X]) • B.map C).det *
        (-((X : K[X]) • E.map C)).det := by
  have hpoly : ((X : K[X]) • R.map C) * V.map C = 0 ∨ Y.map C * ((X : K[X]) • R.map C) = 0 := by
    rcases hz with hz | hz
    · left
      rw [Matrix.smul_mul, ← Matrix.map_mul, hz, Matrix.map_zero _ C_0, smul_zero]
    · right
      rw [Matrix.mul_smul, ← Matrix.map_mul, hz, Matrix.map_zero _ C_0, smul_zero]
  rw [reduced, det_fromBlocks_zero₂₁, two_blocks _ _ _ _ hpoly,
    ← Matrix.map_mul, Matrix.map_sub _ (map_sub C), sub_right_comm (D.map C)]

/-- Nonvanishing as a polynomial, even over a finite residue field. -/
theorem reduced_det_ne_zero (R : Matrix m m K) (V : Matrix m n K) (Y : Matrix n m K)
    (D B : Matrix n n K) (E : Matrix h h K) (tail : Matrix (m ⊕ n) h K[X])
    (hz : R * V = 0 ∨ Y * R = 0) (hb : B.det ≠ 0) (he : E.det ≠ 0) :
    (reduced R V Y D B E tail).det ≠ 0 := by
  rw [reduced_det _ _ _ _ _ _ _ hz]
  refine mul_ne_zero (mul_ne_zero ?_ (pencil_ne_zero _ B hb)) ?_
  · intro hzero
    have hc := constant_one (R.map C)
    rw [hzero, eval_zero] at hc
    exact zero_ne_one hc
  · simpa only [Matrix.map_zero _ C_0, zero_sub] using pencil_ne_zero 0 E he

end PaperLean.Truncation

