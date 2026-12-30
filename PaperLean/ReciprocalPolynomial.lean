module

public import PaperLean.NegativeBinomial
import Mathlib.Tactic.Ring

/-!
# Clearing a negative exponent in the polynomial weight action

The truncated reciprocal is a polynomial inverse modulo X^N.
Multiplication by an arbitrary numerator therefore allows us to
compare the original nonnegative weight exponent with the negative
one used in the local matrix.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial
variable {R : Type*} [CommRing R] {N m i : ℕ}

theorem cancel_all (hm : 0 < m) (hi : i < N) (u : R) :
    (negSeries m N u * (1-C u*X)^m).coeff i = (1 : R[X]).coeff i := by
  have h (l : ℕ) (hl : l < N) :
      (negSeries m N u * (1-C u*X)^(m-1)).coeff l = u^l := by
    rw [cancel_power (by omega) hl, show m-(m-1)=1 by omega]
    simp [Denominator.binom, Nat.add_comm 1 l]
  rw [show (1-C u*X)^m = (1-C u*X)^(m-1)*(1-C u*X) by
    rw [← pow_succ, Nat.sub_add_cancel hm], ← mul_assoc, mul_sub, mul_one, ← mul_assoc,
    coeff_sub, h i hi]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_mul_X, coeff_mul_C, h i (by omega), pow_succ, sub_self]
    exact (coeff_eq_zero_of_natDegree_lt (by simp)).symm

/-- The normalized inverse expansion of (D+cX)^m. -/
def reciprocal (m N : ℕ) (u c : R) : R[X] :=
  C (u^m) * negSeries m N (-(u*c))

theorem reciprocal_coeff (m : ℕ) (u c : R) (hi : i < N) :
    (reciprocal m N u c).coeff i =
      (Denominator.binom m i : R) * (-1)^i * u^(m+i) * c^i := by
  rw [reciprocal, coeff_C_mul, negSeries_coeff hi, neg_eq_neg_one_mul (u*c),
    mul_pow, mul_pow, pow_add]
  ring

theorem reciprocal_inverse (N : ℕ) (hm : 0 < m) {D u : R} (hu : D*u=1) (c : R) :
    X^N ∣ (C D+C c*X)^m * reciprocal m N u c - 1 := by
  have he : (C D+C c*X)*C u = 1-C (-(u*c))*X := by
    rw [add_mul, ← map_mul, hu, map_one, map_neg, map_mul]
    ring
  rw [reciprocal, ← mul_assoc, map_pow, ← mul_pow, he, mul_comm, X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub, cancel_all hm hi, sub_self]

theorem clear_weight {w k : ℕ} (hw : w=k+m) (hm : 0 < m) (hi : i < N)
    {D u : R} (hu : D*u=1) (c : R) (f : R[X]) :
    ((C D+C c*X)^w * (reciprocal m N u c * f)).coeff i =
      ((C D+C c*X)^k * f).coeff i := by
  have h := dvd_mul_of_dvd_right (reciprocal_inverse N hm hu c) ((C D+C c*X)^k*f)
  have he := X_pow_dvd_iff.mp h i hi
  rw [mul_sub, mul_one, coeff_sub, sub_eq_zero] at he
  rw [hw, pow_add, ← he]
  congr 1
  ac_rfl

end PaperLean.LocalMatrix
