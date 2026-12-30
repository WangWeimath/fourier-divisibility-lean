module

public import PaperLean.PolynomialEntries
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# From coset representatives to the three local columns

The sign in Appendix A.1 acts by right multiplication by diag(1,-1).
After this multiplication the last representative reduces to the matrix
interchanging the coordinates. We evaluate the three off-diagonal cases
modulo p^s before extracting any coefficients. Precision two is used in
Appendices A and B.2, and precision four is available at five.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Matrix
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

abbrev Mat2 (p : ℕ) [Fact p.Prime] := Matrix (Fin 2) (Fin 2) ℤ_[p]

/-- The polynomial part of the weight κ action on the monomial X^j. -/
def actionPolynomial {S : Type*} [CommRing S] (M : Matrix (Fin 2) (Fin 2) S)
    (κ j : ℕ) : S[X] :=
  (C (M 0 0) * X + C (M 0 1))^j * (C (M 1 0) * X + C (M 1 1))^(κ-j)

/-- The representative at infinity is the identity modulo p^s. Only a
left inverse of each chosen matrix is needed. -/
structure RepresentativesAt (s : ℕ) (u : K → R) (g ginv : Option K → Mat2 p) : Prop where
  zero : u 0 = 0
  infinity : (g none).map (PadicInt.toZModPow s) = 1
  finite : ∀ b, (g (some b)).map (PadicInt.toZModPow s) =
    !![PadicInt.toZModPow s (u b), -1; 1, 0]
  inverse : ∀ b, ginv b * g b = 1

/-- The precision-two comparison used in the ordinary truncation. -/
abbrev Representatives (u : K → R) (g ginv : Option K → Mat2 p) : Prop :=
  RepresentativesAt 2 u g ginv

variable {s : ℕ}
local notation "ρₛ" => (PadicInt.toZModPow (p := p) s)

variable {u : ZMod p → ℤ_[p]} {g ginv : Option (ZMod p) → Mat2 p}

private theorem action_map (M : Mat2 p) (κ j : ℕ) :
    (actionPolynomial M κ j).map ρₛ = actionPolynomial (M.map ρₛ) κ j := by
  simp [actionPolynomial]

/-- Right multiplication by the diagonal sign matrix gives precisely
the row signs (-1)^(κ+i) on polynomial coefficients. -/
theorem action_sign (M : Mat2 p) {κ j : ℕ} (hj : j ≤ κ) (i : ℕ) :
    (actionPolynomial (M * !![1, 0; 0, -1]) κ j).coeff i =
      (-1 : R)^(κ+i) * (actionPolynomial M κ j).coeff i := by
  have he : actionPolynomial (M * !![1, 0; 0, -1]) κ j =
      C ((-1 : R)^κ) * (actionPolynomial M κ j).comp (C (-1) * X) := by
    have hf (a b : R) :
        (C a * X + C (-b)) = -((C a * X + C b).comp (C (-1) * X)) := by
      rw [add_comp, mul_comp, C_comp, X_comp, C_comp, map_neg, map_neg, map_one]
      ring
    conv_lhs => rw [Matrix.eta_fin_two M, Matrix.mul_fin_two]
    simp only [actionPolynomial, mul_one, mul_zero, zero_add, add_zero, mul_neg_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hf, hf, neg_pow, neg_pow _ (κ-j), mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hj,
      map_pow, map_neg, map_one, mul_comp, pow_comp, pow_comp]
  rw [he, coeff_C_mul, comp_C_mul_X_coeff, pow_add]
  ac_rfl

namespace RepresentativesAt

variable (h : RepresentativesAt s u g ginv)
include h

private theorem inverse_mod (b : Option K) : (ginv b).map ρₛ * (g b).map ρₛ = 1 := by
  rw [← Matrix.map_mul, h.inverse, Matrix.map_one _ (map_zero _) (map_one _)]

theorem inverse_infinity : (ginv none).map ρₛ = 1 := by
  simpa only [h.infinity, Matrix.mul_one] using h.inverse_mod none

theorem inverse_finite (b : K) :
    (ginv (some b)).map ρₛ = !![0, 1; -1, ρₛ (u b)] := by
  have hr : (g (some b)).map ρₛ * !![0, 1; -1, ρₛ (u b)] = 1 := by
    rw [h.finite, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  exact left_inv_eq_right_inv (h.inverse_mod (some b)) hr

/-- The signed final representative interchanges the two coordinates. -/
theorem swap : (g (some 0) * !![1, 0; 0, -1]).map ρₛ = !![0, 1; 1, 0] := by
  have hm : (!![1, 0; 0, -1] : Mat2 p).map ρₛ = !![1, 0; 0, -1] := by
    rw [Matrix.eta_fin_two ((!![1, 0; 0, -1] : Mat2 p).map ρₛ)]
    simp
  rw [Matrix.map_mul, h.finite, h.zero, map_zero, hm, Matrix.mul_fin_two]
  simp

/-- The signed matrices give the three positive-exponent polynomials
of the local action, with no truncation in the output degree. -/
theorem positive_map (κ j : ℕ) {b c : Option K} (hbc : b ≠ c) :
    (actionPolynomial (ginv b * g c * g (some 0) * !![1, 0; 0, -1]) κ j).map ρₛ =
      (positive u κ c b j).map ρₛ := by
  rw [action_map, Matrix.mul_assoc (ginv b * g c), Matrix.map_mul, h.swap, Matrix.map_mul]
  cases b with
  | none =>
    cases c with
    | none => exact (hbc rfl).elim
    | some c =>
      rw [h.inverse_infinity, Matrix.one_mul, h.finite, Matrix.mul_fin_two]
      simp [actionPolynomial, positive, sub_eq_add_neg, add_comm]
  | some b =>
    cases c with
    | none =>
      rw [h.inverse_finite, h.infinity, Matrix.mul_one, Matrix.mul_fin_two]
      simp [actionPolynomial, positive, sub_eq_add_neg]
      exact mul_comm _ _
    | some c =>
      have hn : b ≠ c := fun he => hbc (congrArg some he)
      rw [h.inverse_finite, h.finite, Matrix.mul_fin_two, Matrix.mul_fin_two]
      simp [actionPolynomial, positive, hn, sub_eq_add_neg, add_comm]

theorem positive_coeff (κ i j : ℕ) {b c : Option K} (hbc : b ≠ c) :
    ρₛ ((actionPolynomial (ginv b * g c * g (some 0) * !![1, 0; 0, -1]) κ j).coeff i) =
      ρₛ ((positive u κ c b j).coeff i) := by
  rw [← coeff_map, ← coeff_map, h.positive_map κ j hbc]

/-- Entry comparison in the original row-sign convention. -/
theorem signed_coeff {κ j : ℕ} (hj : j ≤ κ) (i : ℕ) {b c : Option K} (hbc : b ≠ c) :
    ρₛ ((-1 : R)^(κ+i) * (actionPolynomial (ginv b * g c * g (some 0)) κ j).coeff i) =
      ρₛ ((positive u κ c b j).coeff i) := by
  rw [← action_sign _ hj i, h.positive_coeff κ i j hbc]

end RepresentativesAt

namespace Representatives

variable (h : Representatives u g ginv)
include h

theorem inverse_infinity : (ginv none).map ρ₂ = 1 :=
  RepresentativesAt.inverse_infinity h

theorem inverse_finite (b : K) :
    (ginv (some b)).map ρ₂ = !![0, 1; -1, ρ₂ (u b)] :=
  RepresentativesAt.inverse_finite h b

theorem swap : (g (some 0) * !![1, 0; 0, -1]).map ρ₂ = !![0, 1; 1, 0] :=
  RepresentativesAt.swap h

theorem positive_map (κ j : ℕ) {b c : Option K} (hbc : b ≠ c) :
    (actionPolynomial (ginv b * g c * g (some 0) * !![1, 0; 0, -1]) κ j).map ρ₂ =
      (positive u κ c b j).map ρ₂ :=
  RepresentativesAt.positive_map h κ j hbc

theorem positive_coeff (κ i j : ℕ) {b c : Option K} (hbc : b ≠ c) :
    ρ₂ ((actionPolynomial (ginv b * g c * g (some 0) * !![1, 0; 0, -1]) κ j).coeff i) =
      ρ₂ ((positive u κ c b j).coeff i) :=
  RepresentativesAt.positive_coeff h κ i j hbc

/-- Entry comparison modulo p² in the original row-sign convention. -/
theorem signed_coeff {κ j : ℕ} (hj : j ≤ κ) (i : ℕ) {b c : Option K} (hbc : b ≠ c) :
    ρ₂ ((-1 : R)^(κ+i) * (actionPolynomial (ginv b * g c * g (some 0)) κ j).coeff i) =
      ρ₂ ((positive u κ c b j).coeff i) :=
  RepresentativesAt.signed_coeff h hj i hbc

end Representatives
end PaperLean.LocalMatrix
