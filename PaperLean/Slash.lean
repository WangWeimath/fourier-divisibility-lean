module

public import PaperLean.Representatives
public import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Tactic.Ring

/-!
# Composition of the polynomial slash operators

The formulas are polynomial identities over any commutative ring.
Homogenization keeps track of the coefficient in degree κ, even when
a matrix is singular. Columns represent monomials. The matrices
therefore compose in the order appropriate to a right action.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix Polynomial

variable {R : Type*} [CommRing R] {κ : ℕ}

abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R

def form (M : Two R) (i : Fin 2) : R[X] := C (M i 0)*X + C (M i 1)

theorem form_bound (M : Two R) (i : Fin 2) (n : ℕ) :
    ((form M i)^n).natDegree ≤ n := by
  have h : (form M i).natDegree ≤ 1 := by
    unfold form
    exact natDegree_add_le_of_degree_le
      ((natDegree_mul_le).trans (by simpa using (natDegree_X_le (R := R)))) (by simp)
  exact (natDegree_pow_le).trans ((Nat.mul_le_mul_left _ h).trans (by simp))

theorem action_bound (M : Two R) (j : Fin (κ+1)) :
    (actionPolynomial M κ j.val).natDegree ≤ κ := by
  refine natDegree_mul_le.trans ?_
  exact (Nat.add_le_add (form_bound M 0 j.val) (form_bound M 1 (κ-j.val))).trans (by omega)

private theorem hom_pow (M : Two R) (i : Fin 2) (n : ℕ) :
    ((form M i)^n).homogenize n = ((form M i).homogenize 1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, homogenize_mul _ _ (form_bound M i n) (by simpa using form_bound M i 1),
      ih, pow_succ]

private theorem form_eval (M N : Two R) (i : Fin 2) :
    MvPolynomial.aeval (form N) ((form M i).homogenize 1) = form (M*N) i := by
  simp [form, Matrix.mul_apply, Fin.sum_univ_two, homogenize_X, algebraMap_eq]
  ring

theorem slash_eval (M N : Two R) (j : Fin (κ+1)) :
    MvPolynomial.aeval (form N) ((actionPolynomial M κ j.val).homogenize κ) =
      actionPolynomial (M*N) κ j.val := by
  have he := homogenize_mul _ _ (form_bound M 0 j.val) (form_bound M 1 (κ-j.val))
  rw [Nat.add_sub_of_le (show j.val ≤ κ by omega), hom_pow, hom_pow] at he
  change MvPolynomial.aeval (form N)
    (((form M 0)^j.val*(form M 1)^(κ-j.val)).homogenize κ) = _
  rw [he, map_mul, map_pow, map_pow, form_eval, form_eval]
  rfl

theorem eval_sum (f : R[X]) (hf : f.natDegree ≤ κ) (N : Two R) :
    MvPolynomial.aeval (form N) (f.homogenize κ) =
      ∑ j : Fin (κ+1), C (f.coeff j.val) * actionPolynomial N κ j.val := by
  have he := f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)
  rw [← Fin.sum_univ_eq_sum_range] at he
  conv_lhs => rw [he, homogenize_finsetSum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [homogenize_C_mul, homogenize_X_pow (by omega : j.val ≤ κ), map_mul, MvPolynomial.aeval_C,
    algebraMap_eq, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

/-- The polynomial part of the action, with the output coefficient first. -/
def symPower (κ : ℕ) (M : Two R) : Matrix (Fin (κ+1)) (Fin (κ+1)) R :=
  Matrix.of fun i j => (actionPolynomial M κ j.val).coeff i.val

theorem symPower_mul (κ : ℕ) (M N : Two R) :
    symPower κ (M*N) = symPower κ N * symPower κ M := by
  apply Matrix.ext
  intro i j
  rw [symPower, of_apply, ← slash_eval M N j, eval_sum _ (action_bound M j),
    finsetSum_coeff, Matrix.mul_apply]
  exact sum_congr rfl fun l _ => by rw [coeff_C_mul, mul_comm]; rfl

theorem symPower_one (κ : ℕ) : symPower κ (1 : Two R) = 1 := by
  apply Matrix.ext
  intro i j
  simp [symPower, actionPolynomial, coeff_X_pow, Matrix.one_apply, Fin.ext_iff, eq_comm]

end PaperLean.Symbols
