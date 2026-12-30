module

public import PaperLean.GaussHeight
import Mathlib.Tactic.Ring

/-!
# Nonarchimedean estimates for the old and new subspaces

The radius is p^s. The estimates use the absolute value of the
base field directly, so the matrices need not split into
eigenvalues over a larger field.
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


def G (s : ℕ) (P : Q[X]) := P.gaussNorm normQ ((p : ℝ)^s)

theorem log_eq (P : Q[X]) (s : ℕ) : Symbols.logGauss P s = Real.logb p (G s P) := rfl

theorem positive (s : ℕ) : 0 < (p : ℝ)^s := by
  exact pow_pos (by exact_mod_cast hp.out.pos) _

theorem ultrametric : IsNonarchimedean normQ := Padic.nonarchimedean

theorem nonneg (s : ℕ) (P : Q[X]) : 0 ≤ G s P := P.gaussNorm_nonneg _ (positive s).le

theorem bound (s : ℕ) (P : Q[X]) (j : ℕ) :
    ‖P.coeff j‖ * ((p : ℝ)^s)^j ≤ G s P := P.le_gaussNorm normQ (positive s).le j

theorem one_le (s : ℕ) {P : Q[X]} (h : P.coeff 0 = 1) : 1 ≤ G s P := by
  simpa [h] using bound s P 0

theorem submax (s : ℕ) (P R : Q[X]) : G s (P+R) ≤ max (G s P) (G s R) :=
  Polynomial.isNonarchimedean_gaussNorm normQ ultrametric (positive s).le P R

theorem product (s : ℕ) (P R : Q[X]) : G s (P*R) = G s P * G s R :=
  Polynomial.gaussNorm_mul ultrametric (positive s) P R

@[simp] theorem G_const (s : ℕ) (z : Q) : G s (C z) = ‖z‖ := by
  rw [G,Polynomial.gaussNorm_C]
  rfl

@[simp] theorem G_zero (s : ℕ) : G s (0 : Q[X]) = 0 := Polynomial.gaussNorm_zero _ _

@[simp] theorem G_one (s : ℕ) : G s (1 : Q[X]) = 1 := by
  simpa using G_const s (1 : Q)

theorem G_neg (s : ℕ) (P : Q[X]) : G s (-P) = G s P := by
  rw [← neg_one_mul P,product,← C_1,← map_neg,G_const,norm_neg,norm_one,one_mul]

theorem power (s : ℕ) (P : Q[X]) (k : ℕ) : G s (P^k) = G s P ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_succ,product,ih]

theorem variable_norm (s : ℕ) : G s (X : Q[X]) = (p : ℝ)^s := by
  have he := Polynomial.gaussNorm_monomial normQ ((p : ℝ)^s) 1 (1 : Q)
  rw [← X_pow_eq_monomial, pow_one,map_one,one_mul,pow_one] at he
  exact he

theorem stable {P R : Q[X]} (h : G s R < G s P) : G s (P+R) = G s P := by
  apply le_antisymm
  · exact (submax _ _ _).trans (max_le le_rfl h.le)
  · have he := submax s (P+R) (-R)
    rw [add_neg_cancel_right,G_neg] at he
    exact (le_max_iff.mp he).resolve_right (not_le_of_gt h)

theorem stable_one {E : Q[X]} (he : G s E < 1) : G s (1+E) = 1 :=
  (stable (P := 1) (he.trans_eq (G_one _).symm)).trans (G_one _)

theorem stable_pow {E : Q[X]} (he : G s E < 1) (k : ℕ) :
    G s ((1+E)^k - 1) < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show (1+E)^k*(1+E)-1 = ((1+E)^k-1)+(1+E)^k*E by ring]
    refine (submax _ _ _).trans_lt (max_lt ih ?_)
    rwa [product,power,stable_one he,one_pow,one_mul]

theorem sum_lt {α : Type*} (u : Finset α) (f : α → Q[X]) {M : ℝ}
    (hM : 0 < M) (h : ∀ i ∈ u, G s (f i) < M) : G s (∑ i ∈ u, f i) < M := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa
  | @insert i u hi ih =>
    rw [sum_insert hi]
    exact (submax _ _ _).trans_lt (max_lt (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

theorem small_quadratic {z : Q} (hz : ‖z‖ = (p : ℝ)^(-(κ : ℤ))) (hs : 2*s < κ) :
    G s (C z * X^2) < 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [product,G_const,hz,power,variable_norm,← pow_mul,← zpow_natCast,
    ← zpow_add₀ (by linarith : (p : ℝ) ≠ 0)]
  exact zpow_lt_one_of_neg₀ hp' (by omega)

end PaperLean.Transfer
