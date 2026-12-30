module

public import PaperLean.Connecting
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# Representatives of reciprocal powers in Appendix A.3

Choosing the shorter of the two signed representatives makes the lift odd
for odd primes. Repeated powering increases the precision of a congruence,
so the associated reciprocal weights agree modulo p² with the weights
computed from any integral lifts of the nonzero denominators.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Reciprocal

open Connecting
variable {p : ℕ} [hp : Fact p.Prime]
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The integer representative of least absolute value, with ties resolved
in favor of the nonnegative representative. -/
def lift (x : K) : R :=
  if x.val ≤ (-x).val then (x.val : R) else -((-x).val : R)

@[simp] theorem lift_red (x : K) : ρ (lift x) = x := by
  unfold lift
  split <;> simp

@[simp] theorem lift_zero : lift (0 : K) = 0 := by simp [lift]

theorem lift_neg (hp5 : 5 ≤ p) (x : K) : lift (-x) = -lift x := by
  by_cases h : x = 0
  · simp [h]
  have hne : x.val ≠ (-x).val := by
    intro he
    have hx : x = -x := ZMod.val_injective p he
    have h2 : (2 : K) ≠ 0 := by
      have hz : ((2 : ℕ) : K) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
      simpa using hz
    exact mul_ne_zero h2 h (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hx)
  unfold lift
  rw [neg_neg]
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · rw [ite_eq_right hlt.not_ge, ite_eq_left hlt.le]
  · rw [ite_eq_left hlt.le, ite_eq_right hlt.not_ge, neg_neg]

/-- The reciprocal kernel, extended by zero on the diagonal. -/
def weight (a : ℕ) (x : K) : R := (lift x⁻¹)^(p^(a+1))

@[simp] theorem weight_zero (a : ℕ) : weight a (0 : K) = 0 := by
  rw [weight, inv_zero, lift_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

theorem weight_neg (hp5 : 5 ≤ p) (a : ℕ) (x : K) : weight a (-x) = -weight a x := by
  have hodd : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left (by omega))
  rw [weight, weight, inv_neg, lift_neg hp5, hodd.pow.neg_pow]

@[simp] theorem weight_red (a : ℕ) (x : K) : ρ (weight a x) = x⁻¹ := by
  rw [weight, map_pow, lift_red, ZMod.pow_card_pow]

/-- Every p-th powering gains at least one digit of precision. -/
theorem pow_congr {u v : ℤ_[p]} (h : ρ u = ρ v) (a : ℕ) :
    (p : R)^(a+1) ∣ u^(p^a) - v^(p^a) := by
  induction a with
  | zero =>
    rw [pow_zero, pow_one, pow_one, pow_one, ← zero_iff_dvd, map_sub, h, sub_self]
  | succ a ih =>
    rw [pow_succ p, pow_mul u, pow_mul v]
    have h₁ : (p : R)^(a+1+1) ∣ (u^(p^a)-v^(p^a))^p := by
      refine dvd_trans ?_ (pow_dvd_pow_of_dvd ih p)
      rw [← pow_mul]
      apply pow_dvd_pow
      have hle := Nat.mul_le_mul_left (a+1) hp.out.two_le
      omega
    have h₂ : (p : R)^(a+1+1) ∣ (p : R) * (u^(p^a)-v^(p^a)) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ ih
    simpa only [sub_add_cancel] using
      hp.out.dvd_add_pow_sub_pow_of_dvd (u^(p^a)-v^(p^a)) (v^(p^a)) h₁ h₂

/-- For every lift of the inverse residue the reciprocal weight agrees
with its P-th power modulo p², where P = p^(a+1). -/
theorem weight_congr (a : ℕ) (x : K) {u : ℤ_[p]} (hu : ρ u = x⁻¹) :
    (p : R)^2 ∣ weight a x - u^(p^(a+1)) := by
  exact dvd_trans (pow_dvd_pow _ (show 2 ≤ a+1+1 by omega))
    (pow_congr ((lift_red x⁻¹).trans hu.symm) (a+1))

theorem weight_mod_sq (a : ℕ) (x : K) {u : ℤ_[p]} (hu : ρ u = x⁻¹) :
    PadicInt.toZModPow 2 (weight a x) = PadicInt.toZModPow 2 (u^(p^(a+1))) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  exact weight_congr a x hu

end PaperLean.Reciprocal
