module

public import PaperLean.RowMoments
public import PaperLean.Reciprocal
public import PaperLean.DenominatorSeries
import Mathlib.Tactic.Ring

/-!
# The integral row at a finite point in Appendix A.3

Taylor truncation is linear over the p-adic integers and commutes with
reduction at each lifted center. The constant term of the reciprocal
series leaves the affine input unchanged by truncation. The remaining
terms yield the finite shifts after division by p and reduction.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Untwisted

open Polynomial Finset Reciprocal
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The doubled row at a finite point, truncated at the lifted center. -/
def finiteRow (a n : ℕ) (c : K) (f g : R[X]) : R[X] :=
  2 * ((g + ∑ b : K, C (weight a (b-c)) *
    Denominator.series a (lift ((b-c)⁻¹)) (X-C (lift c)) *
      (f + C (lift b)*g)) %ₘ (X-C (lift c))^n)

private theorem mod_scalar (a : R) (P Q : R[X]) :
    modByMonicHom Q (C a * P) = C a * modByMonicHom Q P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private theorem mod_constant (a n : ℕ) (c : K) (f g : R[X])
    (hf : f.degree < n) (hg : g.degree < n) :
    modByMonicHom ((X-C (lift c))^n) (finiteConstant lift (weight a) f g c) =
      finiteConstant lift (weight a) f g c := by
  have he (w : R[X]) (hw : w.degree < n) :
      modByMonicHom ((X-C (lift c))^n) w = w := by
    rw [modByMonicHom_apply, modByMonic_eq_self_iff ((monic_X_sub_C _).pow _),
      degree_pow, degree_X_sub_C]
    simpa using hw
  simp only [finiteConstant, map_add, map_sum, mod_scalar, he f hf, he g hg]

private theorem correction (a : ℕ) (c : K) (f g : R[X]) (E : K → R[X])
    (he : ∀ b : K, (E b).map ρ =
      ∑ i ∈ Icc 1 (p-1), C (((b-c)⁻¹)^i / (i : K)) * (X-C c)^(p^a*i)) :
    (2 * ∑ b : K, C (weight a (b-c)) * E b * (f + C (lift b)*g)).map ρ =
      ∑ i ∈ Icc 1 (p-1), C (2 / (i : K)) * (X-C c)^(p^a*i) *
        ∑ b : K, C (((b-c)^(i+1))⁻¹) * (f.map ρ + C b*g.map ρ) := by
  have h2 : (2 : R[X]).map ρ = 2 := map_ofNat (Polynomial.mapRingHom ρ) 2
  simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_add, map_C, lift_red,
    weight_red, he, h2, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  have hc : (2 : K[X]) * (C ((b-c)⁻¹) * C (((b-c)⁻¹)^i / (i : K))) =
      C (2 / (i : K)) * C (((b-c)^(i+1))⁻¹) := by
    rw [← map_ofNat C 2, ← map_mul, ← map_mul, ← map_mul, ← inv_pow, pow_succ]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  rw [← mul_assoc] at hc
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc]
  ac_rfl

/-- The finite row is a doubled constant contribution plus p times an
integral polynomial whose reduction is the finite shift sum. -/
theorem finite_row (a n : ℕ) (c : K) (f g : R[X]) (hf : f.degree < n) (hg : g.degree < n) :
    ∃ h : R[X], finiteRow a n c f g = 2 * finiteConstant lift (weight a) f g c +
      C (p : R) * h ∧ h.map ρ = RawShifts.finite (p^a) n c (f.map ρ) (g.map ρ) := by
  choose E he hr using fun b : K =>
    Denominator.series_expansion a (lift ((b-c)⁻¹)) (X-C (lift c))
  simp only [lift_red, Polynomial.map_sub, Polynomial.map_X, map_C] at hr
  let w := ∑ b : K, C (weight a (b-c)) * E b * (f + C (lift b)*g)
  have hsum : (g + ∑ b : K, C (weight a (b-c)) *
      Denominator.series a (lift ((b-c)⁻¹)) (X-C (lift c)) * (f + C (lift b)*g)) =
      finiteConstant lift (weight a) f g c + C (p : R)*w := by
    unfold w finiteConstant
    rw [add_assoc, mul_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [he]
    ring
  refine ⟨(2*w) %ₘ (X-C (lift c))^n, ?_, ?_⟩
  · rw [finiteRow, hsum, ← modByMonicHom_apply, ← modByMonicHom_apply, map_add,
      mod_constant a n c f g hf hg, mod_scalar, two_mul w, map_add]
    ring
  · rw [map_modByMonic ρ ((monic_X_sub_C _).pow _), Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, map_C, lift_red, RawShifts.finite, Graded.cut]
    rw [show (2*w).map ρ = _ from correction a c f g E hr]

end PaperLean.Untwisted
