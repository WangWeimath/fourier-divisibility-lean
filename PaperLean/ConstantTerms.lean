module

public import PaperLean.Bases
import Mathlib.Tactic.Ring

/-!
# The constant terms of the untwisted boundary calculation

The finite terms cancel before division by p. Odd representatives make
this cancellation exact over the p-adic integers. Column sums, row sums
and the skew-symmetric double sum are handled separately.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Untwisted

open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]

private theorem eq_zero {u : R} (h : u = -u) : u = 0 := by
  have h2 : (2 : R) ≠ 0 := by norm_num
  apply (mul_eq_zero.mp (show (2 : R) * u = 0 from by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h)).resolve_left h2

theorem odd_sum (w : K → R) (hw : ∀ x, w (-x) = -w x) : ∑ x, w x = 0 := by
  apply eq_zero
  conv_lhs => rw [← Equiv.sum_comp (Equiv.neg K) w]
  simp only [Equiv.neg_apply, hw, sum_neg_distrib]

theorem rows_zero (w : K → R) (hw : ∀ x, w (-x) = -w x) (c : K) :
    ∑ b, w (b-c) = 0 := by
  rw [← Equiv.sum_comp (Equiv.addRight c) (fun b => w (b-c))]
  simpa using odd_sum w hw

theorem columns_zero (w : K → R) (hw : ∀ x, w (-x) = -w x) (b : K) :
    ∑ c, w (b-c) = 0 := by
  have he (c : K) : w (b-c) = -w (c-b) := by rw [← hw, neg_sub]
  simp_rw [he, sum_neg_distrib, rows_zero w hw, neg_zero]

theorem skew_sum (u w : K → R) (hw : ∀ x, w (-x) = -w x) :
    (∑ c, ∑ b, u c * (w (b-c) * u b)) = 0 := by
  apply eq_zero
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← neg_sub b c, hw]
  ring

/-- Constant part at a finite point, including the infinity column. -/
def finiteConstant (u w : K → R) (f g : R[X]) (c : K) : R[X] :=
  g + ∑ b, C (w (b-c)) * (f + C (u b)*g)

/-- Constant part of the row at infinity. -/
def infinityConstant (u : K → R) (f g : R[X]) : R[X] := -∑ b, (f + C (u b)*g)

private theorem row_eq (u w : K → R) (hw : ∀ x, w (-x) = -w x) (f g : R[X]) (c : K) :
    finiteConstant u w f g c = g + C (∑ b, w (b-c) * u b) * g := by
  unfold finiteConstant
  simp_rw [mul_add, ← mul_assoc, ← map_mul]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← map_sum, ← map_sum, rows_zero w hw,
    map_zero, zero_mul, zero_add]

theorem constant_moments (u w : K → R) (hu : ∀ x, u (-x) = -u x)
    (hw : ∀ x, w (-x) = -w x) (f g : R[X]) :
    (∑ c, finiteConstant u w f g c) = C (p : R)*g ∧
    (∑ c, C (u c)*finiteConstant u w f g c) + infinityConstant u f g = -(C (p : R)*f) := by
  have hc : (∑ c, ∑ b, w (b-c) * u b) = 0 := by
    rw [sum_comm]
    simp_rw [← sum_mul, columns_zero w hw, zero_mul, sum_const_zero]
  have hs (v : R[X]) : (∑ _ : K, v) = C (p : R)*v := by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, map_natCast]
  have hh := odd_sum u hu
  constructor
  · simp_rw [row_eq u w hw]
    rw [sum_add_distrib, hs, ← sum_mul, ← map_sum, hc, map_zero, zero_mul, add_zero]
  · simp_rw [row_eq u w hw, mul_add, ← mul_assoc, ← map_mul, mul_sum]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← map_sum, ← map_sum,
      hh, skew_sum u w hw, map_zero, zero_mul, add_zero, zero_add,
      infinityConstant, sum_add_distrib, hs, ← sum_mul, ← map_sum, hh, map_zero,
      zero_mul, add_zero]

end PaperLean.Untwisted
