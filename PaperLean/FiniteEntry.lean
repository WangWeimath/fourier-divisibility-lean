module

public import PaperLean.LocalMatrix
public import PaperLean.NegativeBinomial
import Mathlib.Tactic.Ring

/-!
# The finite off-diagonal coefficient in equation local

The actual denominator is the difference of the two chosen lifts.
Its inverse need only agree modulo p with the lift of the inverse
residue. Every nonconstant Taylor coefficient already contains p.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Finset Matrix Coordinates Untwisted Connecting Denominator
variable {p : ℕ} [hp : Fact p.Prime] {r n a t : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

theorem series_mod_sq (a : ℕ) {u v : R} (hu : ρ u = ρ v) (T : R[X]) :
    (series a u T).map ρ₂ = (series a v T).map ρ₂ := by
  rw [series, series, Polynomial.map_sum, Polynomial.map_sum]
  apply sum_congr rfl
  intro i hi
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C]
  have he : ρ₂ ((binom (p^(a+1)) i : R)*u^i) =
      ρ₂ ((binom (p^(a+1)) i : R)*v^i) := by
    by_cases hz : i = 0
    · rw [hz, pow_zero, pow_zero]
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton, ← mul_sub, pow_two]
    exact mul_dvd_mul (Nat.cast_dvd_cast (dvd_binom (Nat.pos_of_ne_zero hz) (mem_range.mp hi)))
      ((zero_iff_dvd _).mp (by rw [map_sub, map_pow, map_pow, hu, sub_self]))
  rw [he]

theorem series_subst (a : ℕ) (u c : R) :
    (series a u (X-C c)).comp (C c-X) = negSeries (p^(a+1)) (p^(a+1)) (-u) := by
  rw [series, Polynomial.sum_comp, negSeries]
  apply sum_congr rfl
  intro i _
  rw [mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp,
    show C c-X-C c = -X by ring, neg_eq_neg_one_mul (X : R[X]), mul_pow,
    neg_eq_neg_one_mul u, mul_pow]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- Multiplication by a column (D+z)^h shortens the exponent of
the reciprocal from P to P-h, without loss below the cutoff. -/
theorem finite_entry {S : Type*} [CommRing S] {P N h i : ℕ}
    (hh : h < P) (hi : i < N) {D u : S} (hu : D*u = 1) :
    (C (u^P) * negSeries P N (-u) * (C D+X)^h).coeff i =
      (binom (P-h) i : S) * (-1)^i * u^(P-h+i) := by
  have hf : C D + X = C D * (1-C (-u)*X) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, hu, map_neg, map_one]
    ring
  have he : u^P * D^h = u^(P-h) := by
    calc
      _ = (u^(P-h)*u^h)*D^h := by rw [← pow_add, Nat.sub_add_cancel hh.le]
      _ = _ := by rw [mul_assoc, ← mul_pow, mul_comm u D, hu, one_pow, mul_one]
  rw [hf, mul_pow, ← map_pow, mul_mul_mul_comm, ← map_mul, he, coeff_C_mul,
    cancel_power hh hi, neg_eq_neg_one_mul u, mul_pow, pow_add]
  ring

/-- The comparison also works after multiplying the off-diagonal
coefficients by a character. The input w includes this weight. -/
theorem weighted_comparison (a : ℕ) {h i : ℕ} (hh : h < p^(a+1)) (hi : i < p^(a+1))
    {u w χ : K → R} (hu : ∀ z, ρ (u z) = z) {b c : K} (hne : b ≠ c)
    (hw : ρ₂ (w (b-c)) = ρ₂ (χ (b-c)*(Ring.inverse (u b-u c))^(p^(a+1)))) :
    ρ₂ (((C (w (b-c)) * series a (u ((b-c)⁻¹)) (X-C (u c)) *
      (C (u b)-X)^h).comp (C (u c)-X)).coeff i) =
    ρ₂ (χ (b-c) * ((binom (p^(a+1)-h) i : R) * (-1)^i *
      (Ring.inverse (u b-u c))^(p^(a+1)-h+i))) := by
  let D := u b - u c
  let v := Ring.inverse D
  have hv : D*v = 1 := Ring.mul_inverse_cancel _ ((unit_iff D).mpr
    (by simp [D, hu, sub_ne_zero.mpr hne]))
  have hr : ρ v = (b-c)⁻¹ := inverse_red hu hne
  have hs := series_mod_sq a ((hu ((b-c)⁻¹)).trans hr.symm) (X-C (u c))
  rw [← finite_entry hh hi hv]
  have he : C (u b) - (C (u c)-X) = C D + X := by
    unfold D
    rw [map_sub]
    ring
  rw [mul_comp, mul_comp, C_comp, pow_comp, sub_comp, C_comp, X_comp, he,
    ← series_subst a v (u c), ← coeff_C_mul, ← coeff_map, ← coeff_map]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_comp, hs, hw, map_mul, mul_assoc,
    v, D]

theorem finite_comparison (a : ℕ) {h i : ℕ} (hh : h < p^(a+1)) (hi : i < p^(a+1))
    {b c : K} (hne : b ≠ c) :
    ρ₂ (((C (Reciprocal.weight a (b-c)) *
      series a (Reciprocal.lift ((b-c)⁻¹)) (X-C (Reciprocal.lift c)) *
      (C (Reciprocal.lift b)-X)^h).comp (C (Reciprocal.lift c)-X)).coeff i) =
    ρ₂ ((binom (p^(a+1)-h) i : R) * (-1)^i *
      (Ring.inverse (Reciprocal.lift b-Reciprocal.lift c))^(p^(a+1)-h+i)) := by
  have hr := inverse_red Reciprocal.lift_red hne
  simpa only [one_mul] using weighted_comparison a hh hi
    (w := Reciprocal.weight a) (χ := fun _ => 1) Reciprocal.lift_red hne
    (by rw [one_mul]; exact Reciprocal.weight_mod_sq a (b-c) hr)

/-- The original finite columns agree with the Taylor matrix modulo p². -/
theorem canonical_finite_entry (a : ℕ) (hn : n ≤ p^(a+1)) (ht : n-1+t = p^(a+1))
    (α β : Fin r) (i j : Fin n) (c b : K) :
    ρ₂ (canonical p r n a (α,i,some c) (β,j,some b)) =
      ρ₂ (T p r n t (α,i,some c) (β,j,some b)) := by
  have hh := finite_action a (Pi.single (β,j,some b) 1) α c i
  rw [mulVec_single_one] at hh
  change canonical p r n a (α,i,some c) (β,j,some b) = _ at hh
  rw [hh, T, block, of_apply]
  by_cases ha : α = β
  · simp only [H_single, top_single, ha, true_and, reduceCtorEq, ↓reduceIte, zero_add,
      Option.some.injEq, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, entry, one_mul]
    by_cases hb : b = c
    · simp [hb]
    rw [ite_eq_right hb, ← show p^(a+1)-(n-1-j.val) = t+j.val by omega]
    exact finite_comparison a (by omega) (i.isLt.trans_le hn) hb
  · simp [ha, H_single, top_single]

end PaperLean.LocalMatrix
