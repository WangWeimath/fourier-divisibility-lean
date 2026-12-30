module

public import PaperLean.DenominatorSeries

/-!
# Cancelling powers in a truncated reciprocal series

The Taylor rows in both charts use the same coefficient identity.
Multiplication by 1 - uX subtracts two consecutive terms of the series.
Pascal's identity lowers the exponent by one, over any commutative ring.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Finset
variable {R : Type*} [CommRing R]

/-- The expansion of (1 - uX)⁻ᴾ through degree N - 1. -/
def negSeries (P N : ℕ) (u : R) : R[X] :=
  ∑ i ∈ range N, C ((Denominator.binom P i : R) * u^i) * X^i

theorem negSeries_coeff {P N i : ℕ} (hi : i < N) (u : R) :
    (negSeries P N u).coeff i = (Denominator.binom P i : R) * u^i := by
  simp only [negSeries, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [hi]

theorem degree_negSeries (P N : ℕ) (u : R) : (negSeries P N u).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  simp only [negSeries, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [not_lt.mpr hi]

private theorem pascal {P h : ℕ} (hp : h + 1 < P) (i : ℕ) :
    Denominator.binom (P-h) (i+1) =
      Denominator.binom (P-h) i + Denominator.binom (P-(h+1)) (i+1) := by
  unfold Denominator.binom
  rw [show P-h + (i+1) - 1 = (P-h + i - 1) + 1 by omega,
    Nat.choose_succ_succ', show P-(h+1) + (i+1) - 1 = P-h + i - 1 by omega]

/-- Each factor of 1 - uX cancels one power of the denominator.
Coefficients below the truncation length are unaffected by the omitted tail. -/
theorem cancel_power {P N h i : ℕ} (hp : h < P) (hi : i < N) (u : R) :
    (negSeries P N u * (1 - C u * X)^h).coeff i =
      (Denominator.binom (P-h) i : R) * u^i := by
  induction h generalizing i with
  | zero => simpa using negSeries_coeff (P := P) hi u
  | succ h ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, ← mul_assoc, coeff_sub]
    cases i with
    | zero =>
      rw [coeff_mul_X_zero, sub_zero, ih (by omega) hi]
      simp [Denominator.binom]
    | succ i =>
      rw [coeff_mul_X, coeff_mul_C, ih (by omega) hi, ih (by omega) (by omega),
        pascal hp i, Nat.cast_add, add_mul, pow_succ, mul_assoc, add_sub_cancel_left]

end PaperLean.LocalMatrix
