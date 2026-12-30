module

public import PaperLean.NegativeBinomial
public import PaperLean.Canonical
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The entry at infinity in the integral Taylor matrix

Reflection at the degree bound P+h turns the numerator at infinity
into a truncated reciprocal series times (bX-1)^h. Its coefficient of
degree i-j gives the entry in row i and column j.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "R" => ℤ_[p]

private theorem coeff_div_X_pow (f : R[X]) (P k : ℕ) :
    (f /ₘ X^P).coeff k = f.coeff (k+P) := by
  have hd := degree_modByMonic_lt f (monic_X_pow P)
  rw [degree_X_pow] at hd
  conv_rhs => rw [← modByMonic_add_div f (X^P)]
  rw [coeff_add, coeff_X_pow_mul, (degree_lt_iff_coeff_zero _ _).mp hd _ (by omega),
    zero_add]

private theorem degree_at_infinity (a : ℕ) (b : R) :
    (Denominator.infinitySeries a b).natDegree ≤ p^(a+1) := by
  unfold Denominator.infinitySeries
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

private theorem reflect_series (a : ℕ) (b : R) :
    reflect (p^(a+1)) (Denominator.infinitySeries a b) = negSeries (p^(a+1)) (p^(a+1)) b := by
  ext k : 2
  rw [coeff_reflect, Denominator.infinitySeries, negSeries, finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have h := (mem_range.mp hi).le
  rw [← coeff_reflect, reflect_C_mul_X_pow, revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self h]

private theorem degree_factor (h : ℕ) (b : R) : ((C b-X)^h).natDegree ≤ h := by
  have hs : (C b-X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  simpa using natDegree_pow_le_of_le h hs

private theorem reflect_factor (h : ℕ) (b : R) :
    reflect h ((C b-X)^h) = (C b*X-1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs : (C b-X).natDegree ≤ 1 := by simpa using degree_factor 1 b
    rw [pow_succ, reflect_mul _ _ (degree_factor h b) hs, ih, reflect_sub, reflect_C,
      reflect_one_X, pow_one, pow_succ]

private theorem sign_at_infinity {P h : ℕ} (hP : Odd P) (hh : h < P) :
    (-1 : R)^(P-h) = -((-1 : R)^h) := by
  calc
    _ = (-1 : R)^(P-h) * ((-1 : R)^2)^h := by simp
    _ = _ := by
      rw [← pow_mul, ← pow_add, show P-h + 2*h = P+h by omega, pow_add, hP.neg_one_pow,
        neg_one_mul]

/-- The reversed coefficient of the signed polynomial part at infinity.
The bound n ≤ P keeps every required coefficient in the truncated series. -/
theorem infinity_entry {a n j i : ℕ} (hp5 : 5 ≤ p) (hn : n ≤ p^(a+1))
    (hj : j < n) (hi : i < n) (b : R) :
    (-((Denominator.infinitySeries a b * (C b-X)^(n-1-j)) /ₘ X^(p^(a+1)))).coeff (n-1-i) =
      if j ≤ i then (-1 : R)^(p^(a+1)-(n-1-j)) *
        (Denominator.binom (p^(a+1)-(n-1-j)) (i-j) : R) * b^(i-j) else 0 := by
  rw [coeff_neg, coeff_div_X_pow]
  have hd := degree_at_infinity a b
  have hf := degree_factor (n-1-j) b
  split
  · rename_i hji
    have hodd : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left (by omega))
    have hh : n-1-j < p^(a+1) := by omega
    have hk : i-j < p^(a+1) := by omega
    have he : n-1-i+p^(a+1) = revAt (p^(a+1)+(n-1-j)) (i-j) := by
      rw [revAt_le (by omega)]
      omega
    rw [he, ← coeff_reflect, reflect_mul _ _ hd hf, reflect_series, reflect_factor,
      ← neg_sub, neg_pow, show (-1 : R[X])^(n-1-j) = C ((-1 : R)^(n-1-j)) by simp,
      mul_left_comm, coeff_C_mul, cancel_power hh hk, sign_at_infinity hodd.pow hh,
      neg_mul, neg_mul, mul_assoc]
  · rw [coeff_eq_zero_of_natDegree_lt, neg_zero]
    exact natDegree_mul_le.trans_lt (by omega)

end PaperLean.LocalMatrix
