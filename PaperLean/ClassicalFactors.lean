module

public import PaperLean.OldNew
import Mathlib.Tactic.Ring

/-!
# Two copies from the classical determinant factorization

After the old and new terms, the residual factor has bounded
degree. Integrality of the full symbol determinant forces every
coefficient of the residual factor to have norm at most one.
This gives a uniform error without any assumption on Gauss norms
of the classical matrices.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Transfer

open Matrix Finset Polynomial

variable {p κ s n : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]
local notation "normQ" => (NormedField.toAbsoluteValue ℚ_[p])
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]


/-- The algebraic information from the classical theory at one weight.
The parameter b bounds the difference in dimensions. The transfer
needs neither a bound on heights nor a choice of eigenvalues. -/
structure Factors (κ b : ℕ) (T : Matrix I I Q) (S : Q[X]) where
  twist : Q
  parameter : Q
  scalar : Q
  size : ℕ
  quotient : Matrix (Fin size) (Fin size) Q
  rest : Q[X]
  unit : ‖twist‖ = 1
  parameter_norm : ‖parameter‖ = (p : ℝ)^(-((κ+1 : ℕ) : ℤ))
  scalar_norm : ‖scalar‖ = (p : ℝ)^(-(κ : ℤ))
  square : quotient * quotient = scalar • (1 : Matrix (Fin size) (Fin size) Q)
  degree : rest.natDegree ≤ b
  identity : S = ((twist • old T parameter).charpolyRev * quotient.charpolyRev)^2 * rest

variable {b : ℕ} {T : Matrix I I ℚ_[p]} {S : ℚ_[p][X]}

namespace Factors
variable (D : Factors κ b T S)

theorem rest_constant (hs : S.coeff 0 = 1) : D.rest.coeff 0 = 1 := by
  rw [D.identity,coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_mul,eval_charpolyRev,
    eval_charpolyRev,one_mul,one_pow,one_mul] at hs
  rwa [coeff_zero_eq_eval_zero]

theorem rest_integral (hn : G 0 S ≤ 1) (j : ℕ) :
    ‖D.rest.coeff j‖ ≤ 1 := by
  have hu := one_le 0 (constant_rev (D.twist • old T D.parameter))
  have hv := one_le 0 (constant_rev D.quotient)
  rw [D.identity,product,power,product] at hn
  have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
    (one_le_mul_of_one_le_of_one_le hu hv) 2
  rw [one_pow] at ht
  have hr := (le_mul_of_one_le_left (nonneg 0 D.rest) ht).trans hn
  simpa using (bound 0 D.rest j).trans hr

theorem rest_log (hs : S.coeff 0 = 1) (hn : G 0 S ≤ 1) (s : ℕ) :
    0 ≤ Symbols.logGauss D.rest s ∧ Symbols.logGauss D.rest s ≤ (b : ℝ)*s := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hr := one_le s (D.rest_constant hs)
  have hp₀ := zero_lt_one.trans_le hr
  have he : G s D.rest ≤ ((p : ℝ)^s)^b := by
    obtain ⟨i,hi⟩ := D.rest.exists_eq_gaussNorm normQ ((p : ℝ)^s)
    have hz : D.rest.coeff i ≠ 0 := by
      intro hh
      rw [hh,map_zero,zero_mul] at hi
      exact hp₀.ne' hi
    have hh := (le_natDegree_of_mem_supp i (mem_support_iff.mpr hz)).trans D.degree
    rw [G,hi]
    exact (mul_le_of_le_one_left (by positivity) (D.rest_integral hn i)).trans
      (pow_le_pow_right₀ (one_le_pow₀ hp'.le) hh)
  rw [Symbols.logGauss]
  change 0 ≤ Real.logb p (G s D.rest) ∧ Real.logb p (G s D.rest) ≤ _
  refine ⟨Real.logb_nonneg hp' hr,?_⟩
  have hh := Real.logb_le_logb_of_le hp' hp₀ he
  rwa [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one hp',mul_one] at hh

theorem gauss (h : 2*s < κ) : G s S = (G s T.charpolyRev)^2 * G s D.rest := by
  refine (congrArg (G s) D.identity).trans ?_
  rw [product,power,product,old_norm T D.unit D.parameter_norm h,
    new_norm _ D.square D.scalar_norm h,mul_one]

include D in
theorem compare (hs : S.coeff 0 = 1) (hn : G 0 S ≤ 1) (h : 2*s < κ) :
    0 ≤ Symbols.logGauss S s - 2*Symbols.logGauss T.charpolyRev s ∧
    Symbols.logGauss S s - 2*Symbols.logGauss T.charpolyRev s ≤ (b : ℝ)*s := by
  have hr := D.rest_log hs hn s
  have hv := zero_lt_one.trans_le (one_le s (D.rest_constant hs))
  have ht := rev_pos s T
  rw [log_eq,log_eq,D.gauss h,Real.logb_mul (pow_ne_zero 2 ht.ne') hv.ne',Real.logb_pow]
  rw [log_eq] at hr
  push_cast
  constructor <;> linarith

end Factors

end PaperLean.Transfer
