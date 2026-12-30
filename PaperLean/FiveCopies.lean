module

public import PaperLean.FiveLarge
public import PaperLean.FiveHeight

/-!
# The exceptional bound for repeated copies

For the first five high degrees, restrict to the rows and columns
used in the finite certificate. All further entries are unrestricted.
Each low degree occurs six times in every copy.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Finset Matrix Truncation LocalMatrix
local notation "S" => ZMod 625
local notation "O" => ℤ_[5]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)

variable {a t r n m κ L : ℕ}
local notation "q" => (5^a)
local notation "N" => (length q t)

set_option synthInstance.maxSize 1024

abbrev Copies (r n : ℕ) := Σ _ : Fin r, Low n
abbrev Partition (r n m : ℕ) := Copies r n ⊕ Copies r m

def indexDegree (x : Copies r n) : ℕ := x.2.1.val

def degree (r n m : ℕ) : Partition r n m → ℕ :=
  Integral.degreeAt n indexDegree indexDegree

def omittedIndex (hm : 5 ≤ m) (j : ComponentOmitted r) : Copies r m :=
  ⟨j.1,Fin.castLE hm j.2.1,j.2.2⟩

def extraIndex (hm : 5 ≤ m) (j : ComponentPoint r) : Copies r m :=
  ⟨j.1,⟨0,by omega⟩,j.2⟩

def terminalBlock (r n : ℕ) : Matrix (Copies r n) (ComponentLast r) O :=
  blockDiagonal' fun _ : Fin r => H n

theorem terminal_select (Y : Matrix (ComponentOmitted r) (Copies r n) O)
    (j : ComponentOmitted r) (i : Copies r n) (hi : n ≤ indexDegree i + 2) :
    (Y * terminalBlock r n) j ⟨i.1,⟨indexDegree i+2-n,by unfold indexDegree; omega⟩,i.2.2⟩ =
      Y j i := by
  rcases i with ⟨u,i⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single_of_mem u (mem_univ _)]
  · simp only [terminalBlock, blockDiagonal'_apply_eq]
    exact H_mul (Matrix.of (fun j k => Y j ⟨u,k⟩)) j i hi
  · intro v _ hv
    exact sum_eq_zero fun l _ => by rw [terminalBlock, blockDiagonal'_apply_ne _ _ _ hv, mul_zero]

def slice (hm : 5 ≤ m) (V : Matrix (Partition r n m) (Partition r n m) O) : Prop :=
  ∃ Y : Matrix (ComponentOmitted r) (Copies r n) O,
    Y * V.toBlocks₁₁ = V.toBlocks₂₁.submatrix (omittedIndex hm) id ∧
    (∀ j i, n ≤ indexDegree i + 2 → (25 : O) ∣ Y j i) ∧
    ∀ j l, (5 : O) ∣ V.toBlocks₂₂ (omittedIndex hm j) (extraIndex hm l) -
      (Y j ᵥ* V.toBlocks₁₂) (extraIndex hm l)

variable {V : Matrix (Partition r n m) (Partition r n m) O}

theorem early_of_slice (hm : 5 ≤ m) (h : slice hm V) :
    Integral.Early n indexDegree indexDegree V := by
  obtain ⟨Y,hy,ht,hc⟩ := h
  rintro ⟨u,i,c⟩ hi
  let j : ComponentOmitted r := ⟨u,⟨i.val,hi⟩,c⟩
  refine ⟨Y j, ?_, ht j, ?_⟩
  · exact congrArg (fun M : Matrix (ComponentOmitted r) (Copies r n) O => M j) hy
  · rintro ⟨v,l,b⟩ hl
    have he : l = ⟨0,lt_of_lt_of_le (by decide : 0 < 5) hm⟩ := Fin.ext hl
    subst l
    exact hc j ⟨v,b⟩

/-- The exact finite part of a full matrix at precision four. -/
abbrev Window (hm : 5 ≤ m) (V : Matrix (Partition r n m) (Partition r n m) O) :=
  Certificate (V.toBlocks₁₁.map φ)
    ((V.toBlocks₁₂.submatrix id (extraIndex hm)).map φ) ((terminalBlock r n).map φ)
    ((V.toBlocks₂₁.submatrix (omittedIndex hm) id).map φ)
    ((V.toBlocks₂₂.submatrix (omittedIndex hm) (extraIndex hm)).map φ)

theorem slice_of_window (hm : 5 ≤ m) (w : Window hm V) : slice hm V := by
  let C₀ := V.toBlocks₁₂.submatrix id (extraIndex hm)
  let R₀ := V.toBlocks₂₁.submatrix (omittedIndex hm) id
  let E₀ := V.toBlocks₂₂.submatrix (omittedIndex hm) (extraIndex hm)
  obtain ⟨_,_,_,Y,Z,W,hy,hz,hw⟩ := Five.five_large C₀ (terminalBlock r n) R₀ E₀
    w.inverse w.rows w.extra w.terminal
  refine ⟨Y,hy,?_,?_⟩
  · intro j i hi
    rw [← terminal_select Y j i hi, hz, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro j l
    refine ⟨W j l,?_⟩
    exact congrArg (fun M => M j l) hw

theorem sum_copies (r n : ℕ) (f : ℕ → ℕ) :
    ∑ i : Copies r n, f (indexDegree i) = 6*r * ∑ j ∈ range n, f j := by
  have he : Fintype.card Point = 6 := by change Fintype.card (Option (ZMod 5)) = 6; rw [Fintype.card_option, ZMod.card]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, indexDegree, sum_const, card_univ,
    he, smul_eq_mul, ← Finset.mul_sum, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  ring

theorem copies_card (r n : ℕ) : Fintype.card (Copies r n) = 6*r*n := by
  simp only [Copies, Fintype.card_sigma, low_card, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Exact height at n+1 and the explicit loss bound from Appendix B.3. -/
theorem height_of_window (hm : 5 ≤ m) (w : Window hm V)
    {B U : Matrix (Partition r n m) (Partition r n m) O}
    (hb : IsUnit B.det) (hc : Integral.Crosses indexDegree B)
    (hu : B * U = diagonal (fun i => (5 : O)^degree r n m i) * V) :
    Height U (n+1) ((↑(6*r * ∑ j ∈ range n, (n+1-j)) : ℤ) - V.toBlocks₁₁.det.valuation) ∧
      V.toBlocks₁₁.det.valuation ≤ 2*(6*r)*n := by
  obtain ⟨D,hd⟩ := lift_inverse w.inverse
  have he := Integral.height (fun i => i.2.1.isLt) (early_of_slice hm (slice_of_window hm w))
    hc hb hu hd
  rw [sum_copies r n (fun j => n+1-j), copies_card, ← Nat.mul_assoc] at he
  exact he

end PaperLean.Five.System
