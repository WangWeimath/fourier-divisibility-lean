module

public import PaperLean.OldDeterminant
import Mathlib.Tactic.Ring

/-!
# Local norms of the old and new operators

The quadratic term in each old factor has norm strictly below one.
A homogeneous determinant identity controls the sum even in the
presence of cancellations. On the new quotient the square of the
operator is a scalar of known norm.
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


theorem constant_rev (A : Matrix I I Q) : A.charpolyRev.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,eval_charpolyRev]

theorem rev_pos (s : ℕ) (A : Matrix I I Q) : 0 < G s A.charpolyRev :=
  zero_lt_one.trans_le (one_le s (constant_rev A))

theorem scale_norm (s : ℕ) (P : Q[X]) {z : Q} (hz : ‖z‖ = 1) :
    G s (P.comp (C z * X)) = G s P := by
  have h (i : ℕ) : normQ ((P.comp (C z*X)).coeff i) = normQ (P.coeff i) := by
    rw [comp_C_mul_X_coeff,map_mul,map_pow]
    change _ * ‖z‖^i = _
    rw [hz,one_pow,mul_one]
  apply le_antisymm
  · obtain ⟨i,hi⟩ := (P.comp (C z*X)).exists_eq_gaussNorm normQ ((p : ℝ)^s)
    rw [G,hi,h]
    exact bound s P i
  · obtain ⟨i,hi⟩ := P.exists_eq_gaussNorm normQ ((p : ℝ)^s)
    rw [G,hi,← h]
    exact bound s _ i

theorem unit_twist (s : ℕ) (T : Matrix I I Q) {z : Q} (hz : ‖z‖ = 1) :
    G s (z • T).charpolyRev = G s T.charpolyRev := by
  rw [scale_rev,scale_norm s _ hz]

theorem homogeneous_norm (P E : Q[X]) (n : ℕ) (hP : 0 < G s P) (he : G s E < 1) :
    G s (homogeneous P n (1+E)) = G s P := by
  let f := fun j => C (P.coeff j)*X^j*((1+E)^(n-j)-1)
  have hh : homogeneous P n (1+E) = P + ∑ j ∈ P.support, f j := by
    unfold homogeneous
    conv => rhs; lhs; rw [P.as_sum_support_C_mul_X_pow]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [f]
    ring
  rw [hh]
  apply stable
  apply sum_lt _ _ hP
  intro j _
  dsimp [f]
  rw [product,product,G_const,power,variable_norm]
  have h₁ := stable_pow he (n-j)
  exact (mul_le_mul_of_nonneg_right (bound s P j) (nonneg _ _)).trans_lt
    (mul_lt_of_lt_one_right hP h₁)

/-- The old block has the same logarithmic height as the tame operator. -/
theorem old_norm (T : Matrix I I Q) {u z : Q} (hu : ‖u‖ = 1)
    (hz : ‖z‖ = (p : ℝ)^(-((κ+1 : ℕ) : ℤ))) (hs : 2*s < κ) :
    G s (u • old T z).charpolyRev = G s T.charpolyRev := by
  rw [unit_twist s _ hu, old_det]
  exact homogeneous_norm _ _ _ (rev_pos s T) (small_quadratic hz (by omega))

theorem squared_rev (B : Matrix J J Q) {z : Q} (hb : B*B=z • (1 : Matrix J J Q)) :
    B.charpolyRev * (-B).charpolyRev = (1+C (-z)*X^2)^Fintype.card J := by
  have hh : B.map C * B.map C = C z • (1 : Matrix J J Q[X]) := by
    rw [← Matrix.map_mul,hb]
    apply Matrix.ext
    intro i j
    by_cases h : i=j <;> simp [Matrix.smul_apply,h]
  rw [charpolyRev,charpolyRev, Matrix.map_neg _ (map_neg _),smul_neg,
    sub_neg_eq_add,← det_mul,sub_mul, Matrix.one_mul, mul_add, Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,hh,smul_smul,smul_smul]
  have he : (1 : Matrix J J Q[X]) + (X : Q[X]) • B.map C -
      ((X : Q[X]) • B.map C + (X * X * C z) • (1 : Matrix J J Q[X])) =
      (1+C (-z)*X^2) • (1 : Matrix J J Q[X]) := by
    rw [add_smul,one_smul,
      show C (-z)*X^2 = -(X*X*C z) by rw [map_neg]; ring,neg_smul]
    abel
  rw [he,det_smul,det_one,mul_one]

/-- The new quotient contributes height zero in the strict range. -/
theorem new_norm (B : Matrix J J Q) {z : Q} (hb : B*B=z • (1 : Matrix J J Q))
    (hz : ‖z‖ = (p : ℝ)^(-(κ : ℤ))) (hs : 2*s < κ) :
    G s B.charpolyRev = 1 := by
  have he := congrArg (G s) (squared_rev B hb)
  have hn : G s (-B).charpolyRev = G s B.charpolyRev := by
    simpa only [neg_one_smul] using unit_twist s B (z := -1) (by simp)
  have hs' := small_quadratic (z := -z) (by rw [norm_neg,hz]) hs
  rw [product,hn,power,stable_one hs',one_pow] at he
  nlinarith [rev_pos s B]

end PaperLean.Transfer
