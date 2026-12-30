module

public import PaperLean.Slash
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

/-!
# A finite-precision form of Bol's identity

Translate the variable by an indeterminate. Clearing the denominator
before expanding gives a binomial sum. The terms below the order h
vanish when the weight satisfies the required binomial congruences.
This argument uses no division by h! in the coefficient ring.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix Polynomial

namespace Bol
variable {R : Type*} [CommRing R] {n j h : ℕ}

def shift (f : R[X]) : R[X][X] := taylor X (f.map C)

theorem shift_coeff (f : R[X]) (h : ℕ) :
    (shift f).coeff h = hasseDeriv h f := by
  rw [shift,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]

theorem shift_form (M : Two R) (i : Fin 2) :
    shift (form M i) = C (C (M i 0))*X + C (form M i) := by
  simp [shift, form, taylor_mul, taylor_X]
  ring

theorem shift_power (M : Two R) (j n : ℕ) :
    shift (actionPolynomial M n j) =
      shift (form M 0)^j * shift (form M 1)^(n-j) := by
  simp only [shift,actionPolynomial,form, Polynomial.map_mul, Polynomial.map_pow,
    taylor_mul, taylor_pow]

theorem shift_cross (M : Two R) :
    C (form M 1) * shift (form M 0) =
      C (C M.det)*X + C (form M 0) * shift (form M 1) := by
  rw [shift_form,shift_form]
  simp only [form, det_fin_two, map_add, map_mul, map_sub]
  ring

def term (M : Two R) (n j l : ℕ) : R[X][X] :=
  C ((j.choose l : R[X]) * C M.det ^ l * form M 0 ^ (j-l)) *
    (shift (form M 1)^(n-l) * X^l)

theorem expansion (M : Two R) (hj : j ≤ n) :
    C (form M 1)^j * shift (actionPolynomial M n j) =
      ∑ l ∈ range (j+1), term M n j l := by
  rw [shift_power, ← mul_assoc, ← mul_pow, shift_cross, add_pow, sum_mul]
  apply sum_congr rfl
  intro l hl
  have hl' : l ≤ j := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [term, show n-l = (j-l)+(n-j) by omega, pow_add, mul_pow, mul_pow,
    map_mul, map_mul, map_natCast, map_pow, map_pow]
  ring

theorem affine_coeff (a b : R) (k l : ℕ) :
    ((C a * X + C b)^k).coeff l = (b^(k-l) * (k.choose l : R)) * a^l := by
  have he : (C a * X + C b)^k = ((X + C b)^k).comp (C a * X) := by
    rw [pow_comp, add_comp, X_comp, C_comp]
  rw [he, comp_C_mul_X_coeff, coeff_X_add_C_pow]

theorem term_zero (M : Two R) {l : ℕ} (hl : l ≠ h)
    (hz : ∀ l < h, ((n-l).choose (h-l) : R) = 0) :
    (term M n j l).coeff h = 0 := by
  rw [term, coeff_C_mul, coeff_mul_X_pow']
  split
  · rename_i hle
    have he : ((n-l).choose (h-l) : R[X]) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg C (hz l (lt_of_le_of_ne hle hl))
    rw [shift_form, affine_coeff, he, mul_zero, zero_mul, mul_zero]
  · rw [mul_zero]

theorem main_term (M : Two R) (n j h : ℕ) :
    (term M n j h).coeff h =
      (j.choose h : R[X]) * C M.det^h * form M 0^(j-h) * form M 1^(n-h) := by
  rw [term, coeff_C_mul, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, shift_form, affine_coeff]
  simp

/-- The divided derivative annihilates the low columns and intertwines
the other columns with the action at the reflected weight. -/
theorem identity (M : Two R) (hu : IsUnit (form M 1))
    (hj : j+h ≤ n) (hz : ∀ l < h, ((n-l).choose (h-l) : R) = 0) :
    hasseDeriv h (actionPolynomial M n j) =
      C ((j.choose h : R) * M.det^h) * actionPolynomial M (n-2*h) (j-h) := by
  apply (hu.pow j).mul_left_cancel
  have he := congrArg (fun f : R[X][X] => f.coeff h) (expansion M (j := j) (n := n) (by omega))
  rw [← map_pow,coeff_C_mul,shift_coeff,finsetSum_coeff] at he
  rw [he]
  by_cases hl : h ≤ j
  · rw [sum_eq_single_of_mem h (mem_range.mpr (by omega))
        (fun l _ hne => term_zero M hne hz), main_term]
    change _ = form M 1 ^ j * (C ((j.choose h : R) * M.det^h) *
      (form M 0 ^ (j-h) * form M 1 ^ (n-2*h-(j-h))))
    rw [show n-h=j+(n-2*h-(j-h)) by omega, pow_add, map_mul, map_natCast, map_pow]
    ring
  · rw [sum_eq_zero (fun l hl' => term_zero M
      (by have := mem_range.mp hl'; omega : l ≠ h) hz), Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem coefficients (M : Two R) (hu : IsUnit (form M 1))
    (hj : j+h ≤ n) (hz : ∀ l < h, ((n-l).choose (h-l) : R) = 0) (i : ℕ) :
    ((i+h).choose h : R) * (actionPolynomial M n j).coeff (i+h) =
      (j.choose h : R) * M.det^h * (actionPolynomial M (n-2*h) (j-h)).coeff i := by
  rw [← hasseDeriv_coeff, identity M hu hj hz, coeff_C_mul]

end Bol

end PaperLean.Symbols
