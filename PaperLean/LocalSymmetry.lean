module

public import PaperLean.UntwistedMatrix
public import PaperLean.QuadraticWeights

/-!
# Transposition of the local matrix through the cutoff

For t = 1, reduction of the integral coefficients gives the entries used
in the symmetry argument. A comparison modulo p² on any common indexing
of the low and middle degrees therefore supplies the first cutoff test.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Matrix
variable {p r : ℕ} [Fact p.Prime] {I J H : Type*}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

/-- Compare an arbitrary rectangular submatrix with the original
coefficients modulo p². Entries between different copies vanish. -/
def EntryComparison (M : Matrix I J R) (u χ : K → R) (t : ℕ)
    (rows : I → Fin r × Symmetry.Index p) (cols : J → Fin r × Symmetry.Index p) : Prop :=
  ∀ i j, ρ₂ (M i j) = if (rows i).1 = (cols j).1 then
    ρ₂ (entry u χ t (rows i).2 (cols j).2) else 0

variable {u χ : ZMod p → ℤ_[p]}

/-- Reduction of the three types of entries at t = 1. The coefficient
in the column at infinity comes from substituting -X in (X+c)^j. -/
theorem entry_reduction (k : ℕ) (hu : ∀ b, ρ (u b) = b) (hc : ∀ b, ρ (χ b) = b^k)
    (x y : Symmetry.Index p) :
    ρ (entry u χ 1 x y) = Symmetry.entry (fun b => b^k) x y := by
  rcases x with ⟨i, _ | c⟩ <;> rcases y with ⟨j, _ | b⟩
  · simp [entry, Symmetry.entry]
  · rw [entry, Symmetry.entry, Symmetry.atInfinity]
    by_cases h : j ≤ i
    · have hb : Denominator.binom (1+j) (i-j) = i.choose j := by
        rw [Denominator.binom, show 1+j+(i-j)-1 = i by omega, Nat.choose_symm h]
      rw [ite_eq_left h, hb, Nat.add_comm 1 j, pow_succ]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hc, hu]
      simp only [one_mul, neg_mul, mul_neg, mul_assoc]
    · simp [h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  · have he : (C (u c)-X)^j = ((X + C (u c))^j).comp (C (-1 : R) * X) := by
      rw [pow_comp, add_comp, X_comp, C_comp, map_neg, map_one, neg_one_mul,
        add_comm, sub_eq_add_neg]
    rw [entry, Symmetry.entry, Symmetry.atInfinity, he, comp_C_mul_X_coeff, coeff_X_add_C_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hu]
    ac_rfl
  · by_cases h : b = c
    · subst b
      simp [entry]
    rw [entry, Symmetry.entry, ite_eq_right h, Denominator.binom,
      show 1+j+i-1 = i+j by omega, show 1+j+i = i+j+1 by omega]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hc, inverse_red hu h, mul_assoc]

/-- The reduced block retains exactly the given row and column labels. -/
theorem EntryComparison.reduce {M : Matrix I J R}
    {rows : I → Fin r × Symmetry.Index p} {cols : J → Fin r × Symmetry.Index p}
    (h : EntryComparison M u χ 1 rows cols) (k : ℕ)
    (hu : ∀ b, ρ (u b) = b) (hc : ∀ b, ρ (χ b) = b^k) :
    M.map ρ = Symmetry.block (fun b => b^k) rows cols := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, ← Twisted.Weights.reduce_twice, h i j, Symmetry.block, Matrix.of_apply]
  split
  · rw [Twisted.Weights.reduce_twice, entry_reduction k hu hc]
  · exact map_zero _

local notation "Ω" => ((I ⊕ J) ⊕ H)

/-- A single comparison through degree n gives the symmetry alternative
for both the untwisted and the quadratic determinant arguments. -/
theorem symmetry_cutoff [Fintype I] (V : Matrix Ω Ω R) (e : Ω → ℕ) (n k : ℕ)
    (idx : (I ⊕ J) → Fin r × Symmetry.Index p)
    (hu : ∀ b, ρ (u b) = b) (hc : ∀ b, ρ (χ b) = b^k)
    (h : EntryComparison (V.submatrix Sum.inl Sum.inl) u χ 1 idx idx) :
    Truncation.CutoffTest V e n :=
  Symmetry.cutoffTest k idx V e n (h.reduce k hu hc)

end PaperLean.LocalMatrix
