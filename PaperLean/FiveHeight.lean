module

public import PaperLean.FiveScale

/-!
# The height identity at the exceptional radius

The scaled block calculation applies to all remaining degrees at once.
We account for the row factors and the valuation of the normalized
determinant in the coefficient definition of height.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.Integral

open Matrix Polynomial Truncation Connecting Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "R" => ℤ_[5]
local notation "k" => ZMod 5
local notation "ρ" => (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)
local notation "σ" => (Polynomial.mapRingHom (PadicInt.toZMod : ℤ_[5] →+* ZMod 5))
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "Ω" => (I ⊕ J)

variable {U B V : Matrix (I ⊕ J) (I ⊕ J) R}
variable {n : ℕ} {a : I → ℕ} {b : J → ℕ}

def degreeAt (n : ℕ) (a : I → ℕ) (b : J → ℕ) : Ω → ℕ :=
  Sum.elim a (fun j => n+b j)

def removed (n : ℕ) (a : I → ℕ) (J : Type*) : (I ⊕ J) → ℕ :=
  Sum.elim a (fun _ => n)

private theorem power_low {i n : ℕ} (hi : i < n) (x : R) :
    (5 : R)^(n+1-i) * x = 25 * (5^(n-1-i) * x) := by
  rw [show n+1-i = 2+(n-1-i) by omega, pow_add, mul_assoc]
  norm_num

theorem division (ha : ∀ i, a i < n)
    (hu : B * U = diagonal (fun i => (5 : R)^(degreeAt n a b i)) * V) :
    RowDivision U B (n+1) (removed n a J)
      (original B V (lowWeight n a) (highWeight b)) := by
  have hw : ∀ i, removed n a J i ≤ degreeAt n a b i ∧ removed n a J i ≤ n+1 := by
    rintro (i|j)
    · exact ⟨le_rfl,(ha i).le.trans (Nat.le_succ _)⟩
    · exact ⟨Nat.le_add_right _ _,Nat.le_succ _⟩
  have he := divide_rows hu hw
  suffices hh : divided B V (degreeAt n a b) (removed n a J) (n+1) =
      original B V (lowWeight n a) (highWeight b) from hh ▸ he
  apply Matrix.ext
  rintro (i|j) (l|m) <;>
    simp [divided, original, pencil, intercept, slope, lowWeight, highWeight, degreeAt,
      removed, Matrix.smul_apply, diagonal_mul, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  all_goals rw [← map_pow, ← map_mul, power_low (ha i), map_mul, map_mul, map_pow]

omit [DecidableEq I] [DecidableEq J] in
theorem total (ha : ∀ i, a i < n) :
    Fintype.card Ω * (n+1) =
      (∑ i, removed n a J i) + Fintype.card J + ∑ i, (n+1-a i) := by
  have hi : (∑ i, a i) + (∑ i, (n+1-a i)) = Fintype.card I * (n+1) := by
    rw [← sum_add_distrib]
    simp only [fun i => Nat.add_sub_of_le ((ha i).le.trans (Nat.le_succ _)),
      sum_const, card_univ, smul_eq_mul]
  rw [Fintype.card_sum, Nat.add_mul, Fintype.sum_sum_type, ← hi]
  simp only [removed, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul,
    Nat.mul_add, Nat.mul_one]
  omega

/-- The exceptional case of equation target. -/
theorem height (ha : ∀ i, a i < n) (h : Early n a b V) (hc : Crosses b B)
    (hb : IsUnit B.det)
    (hu : B * U = diagonal (fun i => (5 : R)^(degreeAt n a b i)) * V)
    {D : Matrix I I R} (hd : V.toBlocks₁₁ * D = (25 : R) • (1 : Matrix I I R)) :
    Height U (n+1) ((↑(∑ i, (n+1-a i)) : ℤ) - V.toBlocks₁₁.det.valuation) ∧
      V.toBlocks₁₁.det.valuation ≤ 2 * Fintype.card I := by
  obtain ⟨hn,hv,hi⟩ := inverse_bound hd
  obtain ⟨d⟩ := factors_exist h hc hb hi
  have he := height_of_rows hb (division ha hu) (d.gauss hn)
  rw [total ha] at he
  refine ⟨?_,hv⟩
  convert he using 1
  push_cast
  omega

end PaperLean.Five.Integral
