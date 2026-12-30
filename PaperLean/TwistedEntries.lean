module

public import PaperLean.TwistedMatrix
public import PaperLean.UntwistedMatrix

/-!
# Comparing the twisted Taylor matrix to the local entries

The column and row at infinity agree over the p-adic integers. For a
finite off-diagonal entry we compare the weighted reciprocal power
modulo p², using the actual difference of the two lifts.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Matrix Coordinates
open Untwisted (Input)
variable {p a n t : ℕ} [Fact p.Prime] {r : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

/-- Undo the target substitution before reading a finite coefficient. -/
private theorem finite_action (a : ℕ) (u w : K → R) (σ : R)
    (x : Input p r n) (α : Fin r) (c : K) (i : Fin n) :
    (matrix a r n u w σ *ᵥ x) (α,i,some c) =
      ((top u x α + ∑ b : K, C (w (b-c)) *
        Denominator.series a (u ((b-c)⁻¹)) (X-C (u c)) * H u x α b).comp
          (C (u c)-X)).coeff i.val := by
  rw [← LocalMatrix.coeff_cut (u c) _ i.isLt]
  change _ = ((finiteRow a n u w (H u x α) (top u x α) c).comp (C (u c)-X)).coeff i.val
  rw [← matrix_finite a u w σ x α c]
  exact (congrFun (substitute_inv (u c)
    (fun j : Fin n => (matrix a r n u w σ *ᵥ x) (α,j,some c))) i).symm

private theorem infinity_action (a : ℕ) (u w : K → R) (σ : R)
    (x : Input p r n) (α : Fin r) (i : Fin n) :
    (matrix a r n u w σ *ᵥ x) (α,i,none) =
      (infinityRow a u σ (H u x α)).coeff (n-1-i.val) := by
  rw [← matrix_infinity a u w σ x α,
    ← show i.rev.val = n-1-i.val by simp [Nat.sub_sub, Nat.add_comm 1], poly_coeff]
  change _ = (matrix a r n u w σ *ᵥ x) (α,i.rev.rev,none)
  rw [Fin.rev_rev]

private theorem H_single (u : K → R) (α β : Fin r) (j : Fin n) (z : Option K) (b : K) :
    H u (Pi.single (β,j,z) 1) α b =
      if α = β ∧ some b = z then (C (u b)-X)^(n-1-j.val) else 0 := by
  rw [H, source_finite]
  by_cases h : α = β <;> by_cases hb : some b = z <;>
    simp [Pi.single_apply, h, hb, Nat.sub_sub, Nat.add_comm 1]

private theorem top_single (u : K → R) (α β : Fin r) (j : Fin n) (z : Option K) :
    top u (Pi.single (β,j,z) 1) α = if α = β ∧ none = z then X^j.val else 0 := by
  rw [top, source_infinity]
  by_cases h : α = β <;> by_cases hb : none = z <;> simp [Pi.single_apply, h, hb]

variable {u w χ : ZMod p → ℤ_[p]} {σ : ℤ_[p]}

/-- The input at infinity contributes just the original column polynomial. -/
private theorem last_column (a : ℕ) (α β : Fin r) (i j : Fin n) (c : Option K) :
    matrix a r n u w σ (α,i,c) (β,j,none) =
      LocalMatrix.block u χ t r n (α,i,c) (β,j,none) := by
  cases c with
  | none =>
    have hh := infinity_action a u w σ (Pi.single (β,j,none) 1) α i
    rw [mulVec_single_one] at hh
    simpa [col, infinityRow, H_single, LocalMatrix.block, LocalMatrix.entry] using hh
  | some c =>
    have hh := finite_action a u w σ (Pi.single (β,j,none) 1) α c i
    rw [mulVec_single_one] at hh
    by_cases h : α = β <;>
      simpa [col, H_single, top_single, LocalMatrix.block, LocalMatrix.entry, h, pow_comp] using hh

/-- The sign at infinity converts the signed reciprocal expansion into
the factor χ(-1) in the coefficient formula. -/
private theorem last_row (hp5 : 5 ≤ p) (hn : n ≤ p^(a+1)) (ht : n-1+t = p^(a+1))
    (hs : σ = -χ (-1)) (α β : Fin r) (i j : Fin n) (b : K) :
    matrix a r n u w σ (α,i,none) (β,j,some b) =
      LocalMatrix.block u χ t r n (α,i,none) (β,j,some b) := by
  have hh := infinity_action a u w σ (Pi.single (β,j,some b) 1) α i
  rw [mulVec_single_one] at hh
  change matrix a r n u w σ (α,i,none) (β,j,some b) = _ at hh
  rw [hh, LocalMatrix.block, of_apply]
  by_cases ha : α = β
  · simp only [infinityRow, H_single, ha, true_and, Option.some.injEq, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LocalMatrix.entry]
    rw [hs, ← smul_eq_C_mul, ← divByMonicHom_apply, map_smul, divByMonicHom_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, neg_mul, ← mul_neg, ← coeff_neg,
      LocalMatrix.infinity_entry hp5 hn j.isLt i.isLt,
      show p^(a+1)-(n-1-j.val) = t+j.val by omega, mul_ite, mul_zero]
  · simp [ha, H_single, infinityRow]

private theorem finite_congr (a : ℕ) (hn : n ≤ p^(a+1)) (ht : n-1+t = p^(a+1))
    (hu : ∀ z, ρ (u z) = z)
    (hw : ∀ b c, b ≠ c → ρ₂ (w (b-c)) = ρ₂ (χ (b-c)*(Ring.inverse (u b-u c))^(p^(a+1))))
    (hw0 : w 0 = 0) (α β : Fin r) (i j : Fin n) (c b : K) :
    ρ₂ (matrix a r n u w σ (α,i,some c) (β,j,some b)) =
      ρ₂ (LocalMatrix.block u χ t r n (α,i,some c) (β,j,some b)) := by
  have hh := finite_action a u w σ (Pi.single (β,j,some b) 1) α c i
  rw [mulVec_single_one] at hh
  change matrix a r n u w σ (α,i,some c) (β,j,some b) = _ at hh
  rw [hh, LocalMatrix.block, of_apply]
  by_cases ha : α = β
  · simp only [H_single, top_single, ha, true_and, reduceCtorEq, ↓reduceIte, zero_add,
      Option.some.injEq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, LocalMatrix.entry]
    by_cases hb : b = c
    · simp [hb, hw0]
    rw [ite_eq_right hb, ← show p^(a+1)-(n-1-j.val) = t+j.val by omega]
    exact LocalMatrix.weighted_comparison a (by omega) (i.isLt.trans_le hn) hu hb (hw b c hb)
  · simp [ha, H_single, top_single]

/-- The original twisted low block agrees with the integral Taylor
matrix modulo p² for any lifts and weights satisfying the indicated laws. -/
theorem matrix_congr (hp5 : 5 ≤ p)
    (hn : n ≤ p^(a+1)) (ht : n-1+t = p^(a+1)) (r : ℕ)
    {u w χ : K → R} {σ : R} (hu : ∀ z, ρ (u z) = z)
    (hw : ∀ b c, b ≠ c → ρ₂ (w (b-c)) = ρ₂ (χ (b-c)*(Ring.inverse (u b-u c))^(p^(a+1))))
    (hw0 : w 0 = 0) (hs : σ = -χ (-1)) :
    (LocalMatrix.block u χ t r n).map ρ₂ = (matrix a r n u w σ).map ρ₂ := by
  apply Matrix.ext
  rintro ⟨α,i,c⟩ ⟨β,j,b⟩
  rw [Matrix.map_apply, Matrix.map_apply]
  symm
  cases b with
  | none => exact congrArg ρ₂ (last_column a α β i j c)
  | some b =>
    cases c with
    | none => rw [last_row hp5 hn ht hs]
    | some c => exact finite_congr a hn ht hu hw hw0 α β i j c b

end PaperLean.Twisted
