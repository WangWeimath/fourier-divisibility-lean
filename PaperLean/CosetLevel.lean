module

public import PaperLean.IntegralRepresentatives
public import PaperLean.Projective
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Level of the change of coset representatives

The product used to reindex equation values belongs to Γ₁(L) and fixes
infinity modulo p. Coprimality puts its lower left entry in Lpℤ.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix
variable {p L : ℕ} [Fact p.Prime]

private theorem diagonal_congruence {a b d : ℤ} (ha : (L : ℤ) ∣ a - 1)
    (hb : (L : ℤ) ∣ b - 1) (hd : (L : ℤ) ∣ d) : (L : ℤ) ∣ a * b + d - 1 := by
  rw [show a * b + d - 1 = (a - 1) * b + (b - 1) + d by ring]
  exact dvd_add (dvd_add (ha.mul_right _) hb) hd

theorem GammaOne.mul {g h : IntMat2} (hg : GammaOne L g) (hh : GammaOne L h) :
    GammaOne L (g * h) := by
  constructor
  · rw [Matrix.det_mul, hg.det, hh.det, one_mul]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact diagonal_congruence hg.top hh.top (hh.lower.mul_left _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (hg.lower.mul_right _) (hh.lower.mul_left _)
  · rw [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    exact diagonal_congruence hg.bottom hh.bottom (hg.lower.mul_right _)

/-- The change of representatives at the point indexed by u. -/
def cosetChange (L s : ℕ) (v : ZMod p → ℤ_[p]) (c : Option (ZMod p)) (u : ZMod p) :
    IntMat2 :=
  integralInverse L s v (point c u) * integralFamily L s v c * integralFamily L s v (some u)

theorem cosetChange_level (L s : ℕ) (v : ZMod p → ℤ_[p]) (c : Option (ZMod p)) (u : ZMod p) :
    GammaOne L (cosetChange L s v c u) :=
  ((integralInverse_level L s v _).mul (integralFamily_level L s v _)).mul
    (integralFamily_level L s v _)

/-- The integral change of representatives belongs to Γ₁(L) ∩ Γ₀(Lp). -/
theorem cosetChange_stabilizer {s : ℕ} {v : ZMod p → ℤ_[p]} (hs : 1 ≤ s)
    (hv : ∀ b, PadicInt.toZMod (v b) = b) (hz : v 0 = 0) (hpL : Nat.Coprime L p)
    (c : Option (ZMod p)) (u : ZMod p) :
    (cosetChange L s v c u).det = 1 ∧ GammaOne L (cosetChange L s v c u) ∧
      ((L * p : ℕ) : ℤ) ∣ cosetChange L s v c u 1 0 := by
  have h := cosetChange_level L s v c u
  refine ⟨h.det, h, ?_⟩
  rw [Nat.cast_mul]
  refine hpL.isCoprime.mul_dvd h.lower ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he := (integralFamily_at s v hz hpL).stabilizer hs hv c u
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply] at he
  simpa [cosetChange] using he

end PaperLean.LocalMatrix
