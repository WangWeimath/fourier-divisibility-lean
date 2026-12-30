module

public import PaperLean.FiveFactors
import Mathlib.Tactic.Ring

/-!
# Integral row estimates at the exceptional cutoff

The first five high rows use the terminal and corner congruences.
All later rows have enough factors of five in their degree weights.
The formulation allows arbitrary multiplicities of the degrees.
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

def scale (b : ℕ) : R := if b = 0 then 1 else 5

def lowWeight (n : ℕ) (a : I → ℕ) : Matrix I I R :=
  diagonal fun i => (5 : R)^(n-1-a i)

def highWeight (b : J → ℕ) : Matrix J J R := diagonal fun j => (5 : R)^b j

def highScale (b : J → ℕ) : Matrix J J R := diagonal fun j => scale (b j)

theorem scale_dvd (b : ℕ) : scale b ∣ (5 : R)^b := by
  by_cases h : b=0
  · simp [scale,h]
  · rw [scale, ite_eq_right h]
    exact dvd_pow_self _ h

/-- Rowwise form of the output of lemma five-large. -/
def Early (n : ℕ) (a : I → ℕ) (b : J → ℕ) (V : Matrix Ω Ω R) : Prop :=
  ∀ j, b j < 5 → ∃ y : I → R,
    y ᵥ* V.toBlocks₁₁ = V.toBlocks₂₁ j ∧
    (∀ i, n ≤ a i + 2 → (25 : R) ∣ y i) ∧
    (∀ l, b l = 0 → (5 : R) ∣ V.toBlocks₂₂ j l - (y ᵥ* V.toBlocks₁₂) l)

variable {n : ℕ} {a : I → ℕ} {b : J → ℕ}
variable {V : Matrix (I ⊕ J) (I ⊕ J) R} {D : Matrix I I R}

omit [Fintype I] [DecidableEq I] in
private theorem early_dvd {y : I → R} (hy : ∀ i, n ≤ a i + 2 → (25 : R) ∣ y i) (i : I) :
    (25 : R) ∣ y i * 5^(n-1-a i) := by
  by_cases h : n ≤ a i + 2
  · exact dvd_mul_of_dvd_left (hy i h) _
  · rw [show (25 : R) = 5^2 by norm_num]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

private theorem late_dvd {m : ℕ} (hm : 5 ≤ m) : (125 : R) ∣ (5 : R)^(m-2) := by
  rw [show (125 : R) = 5^3 by norm_num]
  exact pow_dvd_pow _ (by omega)

omit [Fintype J] [DecidableEq J] in
theorem weighted_row (h : Early n a b V)
    (hd : D * V.toBlocks₁₁ = (25 : R) • (1 : Matrix I I R)) (j : J) :
    ∃ y : I → R,
      y ᵥ* V.toBlocks₁₁ = (5 : R)^b j • V.toBlocks₂₁ j ∧
      (∀ i, (25 : R) * scale (b j) ∣ y i * 5^(n-1-a i)) ∧
      (∀ l, (5 : R) * scale (b j) ∣
        (5^b j * V.toBlocks₂₂ j l - (y ᵥ* V.toBlocks₁₂) l) * scale (b l)) := by
  by_cases hj : b j < 5
  · obtain ⟨y,hy,ht,hc⟩ := h j hj
    refine ⟨(5 : R)^b j • y, by rw [smul_vecMul, hy], ?_, ?_⟩
    · intro i
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (25 : R)]
      exact mul_dvd_mul (scale_dvd _) (early_dvd ht i)
    · intro l
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc, mul_comm (5 : R)]
      apply mul_dvd_mul (scale_dvd _)
      by_cases hl : b l = 0
      · exact dvd_mul_of_dvd_left (hc l hl) _
      · rw [scale, ite_eq_right hl]
        exact dvd_mul_left _ _
  · have hm : 5 ≤ b j := by omega
    have he : (5 : R)^(b j-2) * 25 = 5^b j := by
      rw [show (25 : R) = 5^2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [scale, ite_eq_right (by omega : b j ≠ 0)]
    refine ⟨(5 : R)^(b j-2) • (V.toBlocks₂₁ j ᵥ* D), ?_, ?_, ?_⟩
    · rw [smul_vecMul, vecMul_vecMul, hd, vecMul_smul, vecMul_one, smul_smul, he]
    · intro i
      rw [Pi.smul_apply, smul_eq_mul, show (25 : R)*5 = 125 by norm_num]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (late_dvd hm) _) _
    · intro l
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, ← he, mul_assoc, ← mul_sub]
      apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_left (dvd_trans (⟨5,by norm_num⟩ : (5 : R)*5 ∣ 125)
        (late_dvd hm)) _

/-- The three identities involving the rows of the integral elimination. -/
theorem elimination (h : Early n a b V)
    (hd : D * V.toBlocks₁₁ = (25 : R) • (1 : Matrix I I R)) :
    ∃ (Y K : Matrix J I R) (W : Matrix J J R),
      Y * V.toBlocks₁₁ = highWeight b * V.toBlocks₂₁ ∧
      Y * lowWeight n a = (25 : R) • (highScale b * K) ∧
      (highWeight b * V.toBlocks₂₂ - Y * V.toBlocks₁₂) * highScale b =
        (5 : R) • (highScale b * W) := by
  choose y hy ht hc using weighted_row h hd
  choose u hu using ht
  choose w hw using hc
  refine ⟨Matrix.of y, Matrix.of u, Matrix.of w, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro j i
    rw [highWeight, diagonal_mul]
    exact congrFun (hy j) i
  · apply Matrix.ext
    intro j i
    rw [lowWeight, highScale, mul_diagonal, Matrix.smul_apply, diagonal_mul,
      Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hu, mul_assoc]
  · apply Matrix.ext
    intro j l
    rw [highScale, mul_diagonal, Matrix.sub_apply, highWeight, diagonal_mul,
      Matrix.smul_apply, diagonal_mul, Matrix.of_apply, smul_eq_mul, ← mul_assoc]
    exact hw j l

end PaperLean.Five.Integral
