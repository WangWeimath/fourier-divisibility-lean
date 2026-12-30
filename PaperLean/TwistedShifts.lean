module

public import PaperLean.QuadraticMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The nonconstant shifts of the quadratic system

On a graded piece in Appendix B.2, the input in column j has finite
components b^j f. We sum over the points and the shifts 1 ≤ r < p
before Taylor truncation. At infinity, division by X^p extracts the
polynomial part of the shifted input.
-/
@[expose] public section
noncomputable section
namespace PaperLean.TwistedShifts

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {d j r a : ℕ}
local notation "K" => ZMod p

/-- The finite shifts multiplier of f. At b = c the summand is zero. -/
def finite (d j : ℕ) (c : K) : K[X] :=
  ∑ r ∈ Icc 1 (p-1), C ((∑ b : K, b^j / (b-c)^(d+r)) / (r : K)) * (X-C c)^r

/-- The signed shifts at infinity, including the polynomial part. -/
def infinity (d j : ℕ) (f : K[X]) : K[X] :=
  Graded.high p (∑ r ∈ Icc 1 (p-1),
    C (((-1 : K)^d * ∑ b : K, b^r * b^j) / (r : K)) * X^(p-r) * f)

private theorem power_sum {m : ℕ} (hm : 0 < m) (hlt : m < 2*(p-1)) :
    (∑ b : K, b^m) = if m = p-1 then -1 else 0 := by
  let f : Kˣ ↪ K := ⟨fun x => x, Units.val_injective⟩
  have hmap : univ.map f = univ \ {(0 : K)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and,
      mem_sdiff, mem_singleton, f] using! isUnit_iff_ne_zero
  have he : p-1 ∣ m ↔ m = p-1 := by
    constructor
    · rintro ⟨k,hk⟩
      by_cases hl : 2 ≤ k
      · have h := Nat.mul_le_mul_left (p-1) hl
        omega
      rcases show k=0 ∨ k=1 by omega with h|h <;> simp [h] at hk <;> omega
    · rintro rfl
      exact dvd_refl _
  rw [← sum_sdiff ({0} : Finset K).subset_univ, sum_singleton, zero_pow hm.ne',
    add_zero, ← hmap, sum_map]
  change (∑ x : Kˣ, (x : K)^m) = _
  rw [FiniteField.sum_pow_units K m, ZMod.card]
  simp only [he]

/-- The exponent d+r-a lies strictly between 0 and 2(p-1). Hence the
unique surviving shift in the a-th term is r = p-1-d+a. -/
theorem surviving_shift (hd : d < p-1) (ha : a ≤ d)
    (hr : r ∈ Icc 1 (p-1)) :
    (∑ x : K, x^a / x^(d+r)) = if r = p-1-d+a then -1 else 0 := by
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
  calc
    _ = ∑ x : K, x⁻¹^(d+r-a) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · simp [hx, zero_pow (by omega : d+r ≠ 0), zero_pow (by omega : d+r-a ≠ 0)]
      rw [inv_pow, pow_sub₀ _ hx (by omega : a ≤ d+r)]
      field_simp
    _ = ∑ x : K, x^(d+r-a) := Equiv.sum_comp (Equiv.inv K) (fun x => x^(d+r-a))
    _ = _ := by
      rw [power_sum (by omega) (by omega)]
      simp only [show d+r-a = p-1 ↔ r = p-1-d+a by omega]

private theorem sum_over_divisor (f : ℕ → K) (a : K) (n : ℕ) :
    (∑ i ∈ range n, f i) / a = ∑ i ∈ range n, f i / a := by
  simp only [div_eq_mul_inv, sum_mul]

/-- Expand b^j around c and separate the binomial coefficient from the
power sum over the translated variable. -/
theorem finite_row (c : K) (j k : ℕ) :
    (∑ b : K, b^j / (b-c)^k) =
      ∑ a ∈ range (j+1), (j.choose a : K) * c^(j-a) * ∑ x : K, x^a / x^k := by
  rw [← Equiv.sum_comp (Equiv.addRight c) (fun b => b^j / (b-c)^k)]
  change (∑ x : K, (x+c)^j / (x+c-c)^k) = _
  simp_rw [add_sub_cancel_right, add_pow, sum_over_divisor]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- The complete finite shifts yield the polynomial R_c of lemma anti. -/
theorem finite_eq (hd₀ : 0 < d) (hd : d < p-1) (hj : j ≤ d) (c : K) :
    finite d j c = Quadratic.R d j c := by
  unfold finite Quadratic.R
  simp_rw [finite_row, sum_over_divisor, map_sum, sum_mul]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  have haj := mem_range.mp ha
  have ht : p-1-d+a ∈ Icc 1 (p-1) := mem_Icc.mpr (by omega)
  rw [sum_eq_single_of_mem _ ht]
  · rw [surviving_shift hd (by omega : a ≤ d) ht, ite_eq_left rfl, mul_neg_one,
      neg_div, map_neg, neg_mul]
  · intro r hr hne
    rw [surviving_shift hd (by omega : a ≤ d) hr, ite_eq_right hne,
      mul_zero, zero_div, map_zero, zero_mul]

/-- The surviving shift r = p-1-j contributes a minus sign from the
power sum, cancelled by the denominator r = -(j+1) in the field. -/
theorem infinity_eq (hd₀ : 0 < d) (hd : d < p-1) (hj : j ≤ d) (f : K[X]) :
    infinity d j f = Quadratic.infinity d j f := by
  have ht : p-1-j ∈ Icc 1 (p-1) := mem_Icc.mpr (by omega)
  have hsum (r : ℕ) (hr : r ∈ Icc 1 (p-1)) :
      (∑ b : K, b^r * b^j) = if r=p-1-j then -1 else 0 := by
    obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
    simp_rw [← pow_add]
    rw [power_sum (by omega) (by omega)]
    simp only [show r+j = p-1 ↔ r=p-1-j by omega]
  rw [infinity, Quadratic.infinity, sum_eq_single_of_mem _ ht]
  · have hn : ((p-1-j : ℕ) : K) = -((j+1 : ℕ) : K) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show p-1-j+(j+1)=p by omega,
        ZMod.natCast_self]
    rw [hsum _ ht, ite_eq_left rfl, mul_neg_one, hn, neg_div_neg_eq,
      show p-(p-1-j)=j+1 by omega]
  · intro r hr hne
    rw [hsum _ hr, ite_eq_right hne, mul_zero, zero_div, map_zero, zero_mul, zero_mul]

end PaperLean.TwistedShifts
