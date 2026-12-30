module

public import PaperLean.RowMoments
public import PaperLean.Reciprocal
public import PaperLean.DenominatorSeries
import Mathlib.Tactic.Ring

/-!
# The integral row at infinity in Appendix A.3

Multiplication by X^P clears the negative powers in the reciprocal
series. Division by the same monomial extracts the polynomial part.
The first-order correction is identified before taking moments.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Untwisted

open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Twice the integral row at infinity in the original variable.
The negative sign is the one from the reciprocal denominator. -/
def infinityRow (a : ℕ) (V : K → R[X]) (f g : R[X]) : R[X] :=
  -(2 * ((∑ b : K, V b * (f + C (Reciprocal.lift b) * g)) /ₘ X^(p^(a+1))))

private theorem scalar_quotient {S : Type*} [CommRing S] (c : S) (w v : S[X]) :
    (C c * w) /ₘ v = C c * (w /ₘ v) := by
  rw [← smul_eq_C_mul, ← divByMonicHom_apply, map_smul, smul_eq_C_mul, divByMonicHom_apply]

/-- Reorder the first-order double sum and absorb the signed factor of two. -/
private theorem infinity_correction (q : ℕ) (f g : K[X]) :
    C (-(2 : K)) * (∑ b : K, (∑ i ∈ Icc 1 (p-1), C (b^i / (i : K)) * X^(q*(p-i))) *
      (f + C b * g)) =
    ∑ i ∈ Icc 1 (p-1), C (-(2 : K) / (i : K)) * X^(q*(p-i)) *
      ∑ b : K, C (b^i) * (f + C b * g) := by
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have he : C (-(2 : K)) * C (b^i / (i : K)) = C (-(2 : K) / (i : K)) * C (b^i) := by
    rw [← map_mul, ← map_mul, div_eq_mul_inv, div_eq_mul_inv]
    congr 1
    ring
  rw [← mul_assoc, ← mul_assoc, he]
  ac_rfl

/-- The constant contribution and the divided correction at infinity.
Only the residue of each correction is specified. -/
theorem infinity_row (a : ℕ) (V : K → R[X]) (f g : R[X])
    (hV : ∀ b : K, ∃ E : R[X], V b = X^(p^(a+1)) + C (p : R)*E ∧
      E.map ρ = ∑ i ∈ Icc 1 (p-1), C (b^i / (i : K)) * X^(p^a*(p-i))) :
    ∃ h : R[X], infinityRow a V f g = 2 * infinityConstant Reciprocal.lift f g + C (p : R)*h ∧
      h.map ρ = RawShifts.infinity (p^a) (f.map ρ) (g.map ρ) := by
  choose E hE hred using hV
  let w := ∑ b : K, E b * (f + C (Reciprocal.lift b) * g)
  refine ⟨(C (-(2 : R)) * w) /ₘ X^(p^(a+1)), ?_, ?_⟩
  · have he : (∑ b : K, V b * (f + C (Reciprocal.lift b) * g)) =
        X^(p^(a+1)) * (∑ b : K, (f + C (Reciprocal.lift b) * g)) + C (p : R) * w := by
      unfold w
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [hE, add_mul, mul_assoc]
    rw [infinityRow, he, add_divByMonic, mul_divByMonic_cancel_left _ (monic_X_pow _),
      scalar_quotient, scalar_quotient, infinityConstant, map_neg, map_ofNat]
    ring
  · unfold w
    rw [map_divByMonic ρ (monic_X_pow _)]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_add, Reciprocal.lift_red, hred, map_neg ρ, map_ofNat ρ]
    rw [infinity_correction, pow_succ' p a, RawShifts.infinity]

/-- The binomial reciprocal series supplies the required integral input. -/
theorem infinity_series_row (a : ℕ) (f g : R[X]) :
    ∃ h : R[X],
      infinityRow a (fun b : K => Denominator.infinitySeries a (Reciprocal.lift b)) f g =
        2 * infinityConstant Reciprocal.lift f g + C (p : R)*h ∧
      h.map ρ = RawShifts.infinity (p^a) (f.map ρ) (g.map ρ) := by
  apply infinity_row
  intro b
  simpa only [Reciprocal.lift_red] using
    Denominator.infinity_expansion a (Reciprocal.lift b)

end PaperLean.Untwisted
