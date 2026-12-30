module

public import PaperLean.Normalizer

/-!
# The second basis and the double-coset matrices

Write W = g₀ diag(p,1). The second basis is the pushforward
of the first along adj(W). The conjugation equivalence permutes
the orbit indices without changing the coefficient group.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

def diagonalP (p : ℕ) : IntMat2 := !![(p : ℤ),0;0,1]

namespace Setup
variable (u : Setup L p)

def W : IntMat2 := (u.rep (some 0)).mat * diagonalP p

def sigma (a : K) : IntMat2 := (u.rep (some a))⁻¹.mat * u.W

include u in
theorem p_odd : (p : ZMod 2) = 1 := by
  have h : Nat.Coprime 2 p :=
    u.coprime.of_dvd_left (dvd_trans (by decide : 2 ∣ 4) u.four)
  have hn := (ZMod.isUnit_iff_coprime p 2).mpr h.symm
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a=1) _ hn.ne_zero

theorem atkin : Atkin L p u.W := by
  constructor
  · rw [W, det_mul, Level.det, diagonalP, det_fin_two_of]
    ring
  · simp [W,diagonalP,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [Nat.cast_mul]
    simp only [W,diagonalP,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,add_zero]
    exact mul_dvd_mul (u.rep _).lower (dvd_refl _)
  · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (u.finite_bottom 0)
    simpa [W,diagonalP,Matrix.mul_apply,Fin.sum_univ_two] using h

theorem preservesW : Preserves u.W := by
  apply Preserves.mul (u.rep _).preserves
  constructor <;> simp [diagonalP, u.p_odd]

theorem preservesAdj : Preserves u.W.adjugate := by
  rw [W, adjugate_mul_distrib, ← Level.inv_mat]
  apply Preserves.mul _ (Level.preserves _)
  constructor <;> simp [diagonalP, adjugate_fin_two]

theorem preservesSigma (a : K) : Preserves (u.sigma a) :=
  (u.rep (some a))⁻¹.preserves.mul u.preservesW

theorem sigma_lower (a : K) : (L : ℤ) ∣ u.sigma a 1 0 := by
  rw [sigma, W, ← Matrix.mul_assoc, ← Level.mul_mat, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [diagonalP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero]
  exact (Level.lower _).mul_right _

theorem sigma_character (a : K) : (L : ℤ) ∣ u.sigma a 1 1 - 1 := by
  have h := (u.inv_rep_level (some a)).mul (u.rep_level (some 0))
  rw [sigma, W, ← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
  simpa [diagonalP] using h.bottom

theorem sigma_det (a : K) : (u.sigma a).det = (p : ℤ) := by
  rw [sigma, det_mul, Level.det, u.atkin.det, one_mul]

theorem second_translate (D : Divisor) (g : Level (L*p)) :
    translate (push u.preservesAdj D) g =
      push u.preservesAdj (translate D (u.atkin.conjugate u.four g)) := by
  unfold translate
  rw [← push_mul, ← push_mul]
  apply push_congr
  exact (u.atkin.reverse (u.atkin.conjugate_inv u.four g)).symm

/-- The orbit basis after the Atkin–Lehner transformation. -/
def second {I : Type*} (b : Frame (L*p) I) : Frame (L*p) I where
  base i := push u.preservesAdj (b.base i)
  orbit := (b.orbit.map (pushEquiv u.preservesW u.preservesAdj).symm).reindex
    (Equiv.prodCongr (Equiv.refl I) (u.atkin.conjugate u.four).symm)
  orbit_eq := by
    intro i g
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change push u.preservesAdj (b.orbit (i,u.atkin.conjugate u.four g)) = _
    rw [b.orbit_eq, second_translate]

end Setup

end PaperLean.Symbols
