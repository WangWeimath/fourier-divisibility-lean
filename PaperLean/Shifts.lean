module

public import PaperLean.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Summing the reciprocal shifts before Taylor truncation (A.3)

We keep the sums over b and all 1 ≤ r ≤ p-1 in the input. At a finite
point b=c the negative power is interpreted as zero. At infinity the
negative shifts are implemented by multiplying by X^(p-r) and taking
the upper part after division by X^p.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Graded

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p

private theorem sum_pow_edge (hp5 : 5 ≤ p) {i : ℕ} (hi : i ≤ p) :
    (∑ x : K, x^i) = if i = p-1 then -1 else 0 := by
  by_cases h : i = p-1
  · rw [ite_eq_left h,h]
    calc
      _ = ∑ x : K, ((1 : K) - if x = 0 then 1 else 0) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx, zero_pow (show p-1 ≠ 0 by omega)]
        rw [ite_eq_right hx, sub_zero]
        simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx
      _ = -1 := by simp
  rw [ite_eq_right h]
  by_cases he : i = p
  · subst i
    simp_rw [ZMod.pow_card]
    simpa only [pow_one] using FiniteField.sum_pow_lt_card_sub_one K 1
      (by rw [ZMod.card]; omega)
  exact FiniteField.sum_pow_lt_card_sub_one K i (by rw [ZMod.card]; omega)

private theorem sum_inv_edge (hp5 : 5 ≤ p) {i : ℕ} (hi : i ≤ p) (c : K) :
    (∑ b : K, ((b-c)^i)⁻¹) = if i = p-1 then -1 else 0 := by
  rw [← sum_pow_edge hp5 hi]
  calc
    _ = ∑ x : K, x⁻¹^i := by
      rw [← Equiv.sum_comp (Equiv.addRight c) (fun b => ((b-c)^i)⁻¹)]
      refine sum_congr rfl fun x _ => ?_
      change (((x+c)-c)^i)⁻¹ = _
      rw [add_sub_cancel_right, inv_pow]
    _ = _ := Equiv.sum_comp (Equiv.inv K) (fun x => x^i)

private theorem sum_b_inv (hp5 : 5 ≤ p) {r : ℕ} (hr : 0 < r) (hrp : r < p) (c : K) :
    (∑ b : K, ((b-c)^(r+1))⁻¹ * b) =
      (if r+1 = p-1 then -1 else 0) * c + (if r = p-1 then -1 else 0) := by
  have he (b : K) :
      ((b-c)^(r+1))⁻¹ * b = ((b-c)^(r+1))⁻¹ * c + ((b-c)^r)⁻¹ := by
    by_cases h : b = c
    · simp [h, zero_pow hr.ne']
    have hx : b-c ≠ 0 := sub_ne_zero.mpr h
    rw [pow_succ]
    field_simp
    ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, sum_inv_edge hp5 (by omega), sum_inv_edge hp5 hrp.le]

def finiteShift (c : K) (r : ℕ) (f g : K[X]) : K[X] :=
  C (2 / (r : K)) * (X-C c)^r *
    ∑ b : K, C (((b-c)^(r+1))⁻¹) * (f + C b * g)

def infinityShift (r : ℕ) (f g : K[X]) : K[X] :=
  C (-(2 : K) / (r : K)) * X^(p-r) *
    ∑ b : K, C (b^r) * (f + C b * g)

private theorem weighted (w : K → K) (f g : K[X]) :
    (∑ b, C (w b) * (f + C b * g)) =
      C (∑ b, w b) * f + C (∑ b, w b * b) * g := by
  simp_rw [mul_add, ← mul_assoc, ← map_mul]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, map_sum, map_sum]

private theorem sum_two_shifts (hp5 : 5 ≤ p) (u : ℕ → K[X])
    (hz : ∀ r, 1 ≤ r → r < p → r ≠ p-2 → r ≠ p-1 → u r = 0) :
    (∑ r ∈ Icc 1 (p-1), u r) = u (p-2) + u (p-1) := by
  have h₁ : p-2 ∈ Icc 1 (p-1) := mem_Icc.mpr (by omega)
  have h₂ : p-1 ∈ (Icc 1 (p-1)).erase (p-2) :=
    mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  rw [← add_sum_erase _ _ h₁, sum_eq_single_of_mem _ h₂]
  intro r hr h
  obtain ⟨hr',hm⟩ := mem_erase.mp hr
  obtain ⟨ha,hb⟩ := mem_Icc.mp hm
  exact hz r ha (by omega) hr' h

private theorem constants (hp5 : 5 ≤ p) :
    (2 : K) / ((p-2 : ℕ) : K) = -1 ∧ (2 : K) / ((p-1 : ℕ) : K) = -2 := by
  have h : (2 : K) ≠ 0 := by
    have h' : ((2 : ℕ) : K) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff 2 p).not.mpr (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega)
    simpa using h'
  rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]
  simp [div_neg, h]

theorem finite_shifts (hp5 : 5 ≤ p) (c : K) (f g : K[X]) :
    (∑ r ∈ Icc 1 (p-1), finiteShift c r f g) = W f g c := by
  have hu (r : ℕ) (hr : 1 ≤ r) (hrp : r < p) :
      finiteShift c r f g = C (2 / (r : K)) * (X-C c)^r *
        (C (if r+1 = p-1 then -1 else 0) * f +
         C ((if r+1 = p-1 then -1 else 0) * c + (if r = p-1 then -1 else 0)) * g) := by
    rw [finiteShift, weighted (fun b => ((b-c)^(r+1))⁻¹), sum_inv_edge hp5 (by omega),
      sum_b_inv hp5 hr hrp]
  rw [sum_two_shifts hp5]
  · rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega),
      (constants hp5).1, (constants hp5).2, W]
    have he : (X-C c)^(p-1) = (X-C c)^(p-2)*(X-C c) := by
      rw [← pow_succ, show p-2+1 = p-1 by omega]
    rw [he]
    simp [map_ofNat, show p-2+1 = p-1 by omega, show p-2 ≠ p-1 by omega]
    ring
  · intro r hr hrp h₂ h₁
    rw [hu _ hr hrp]
    simp [h₁, show r+1 ≠ p-1 by omega]

theorem infinity_shifts (hp5 : 5 ≤ p) (f g : K[X]) :
    (∑ r ∈ Icc 1 (p-1), infinityShift r f g) = -(2*X*f + X^2*g) := by
  have hu (r : ℕ) (hrp : r < p) :
      infinityShift r f g = C (-(2 : K) / (r : K)) * X^(p-r) *
        (C (if r = p-1 then -1 else 0) * f +
         C (if r+1 = p-1 then -1 else 0) * g) := by
    rw [infinityShift, weighted (fun b => b^r)]
    simp_rw [← pow_succ]
    rw [sum_pow_edge hp5 hrp.le, sum_pow_edge hp5 (by omega)]
  rw [sum_two_shifts hp5]
  · rw [hu _ (by omega), hu _ (by omega), neg_div, neg_div,
      (constants hp5).1, (constants hp5).2]
    simp [map_ofNat, show p-2+1 = p-1 by omega, show p-2 ≠ p-1 by omega,
      show p-(p-1) = 1 by omega, show p-(p-2) = 2 by omega]
  · intro r _ hrp h₂ h₁
    rw [hu _ hrp]
    simp [h₁, show r+1 ≠ p-1 by omega]

/-- Two times the graded map, expressed before summing over b or r.
The leading pair comes from the constant terms of the denominators. -/
def unsummed (k : ℕ) (f g : K[X]) : K[X] × K[X] :=
  let V (c : K) := cut k c (∑ r ∈ Icc 1 (p-1), finiteShift c r f g)
  (2*g + ∑ c, V c, -(2*f) + (∑ c, C c * V c) +
    high p (∑ r ∈ Icc 1 (p-1), infinityShift r f g))

theorem unsummed_eq (hp5 : 5 ≤ p) (k : ℕ) (f g : K[X]) :
    unsummed k f g = total k f g := by
  simp only [unsummed, finite_shifts hp5, infinity_shifts hp5, total, map_neg, sub_eq_add_neg]

theorem unsummed_kernel (hp5 : 5 ≤ p) (k : ℕ) (hk : k = p ∨ k = p-1)
    (f g : degreeLT K k) (h : unsummed k f.val g.val = 0) : f = 0 ∧ g = 0 := by
  rw [unsummed_eq hp5] at h
  exact total_kernel hp5 k hk f g h

end PaperLean.Graded

