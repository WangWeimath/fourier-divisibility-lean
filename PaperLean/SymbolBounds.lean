module

public import PaperLean.SymbolFamily

/-!
# General bounds and the change of weight on symbols

These bounds hold for every frame. For the shift, the congruence
precision and the dimension bound are independent of the characters
and of the representatives.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset Radius Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {h t a : ℕ} {x y : ℤ}


theorem card_place (p r : ℕ) [Fact p.Prime] : Fintype.card (Place p r) = (p+1)*r := by
  simp [Place, ZMod.card, mul_comm]

namespace OperatorHeight
variable {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] {U : Module.End ℤ_[p] M}

theorem mono (hx : OperatorHeight U n x) (hy : OperatorHeight U s y) (hn : n ≤ s) : x ≤ y := by
  obtain ⟨I,hi,hd,c,hu⟩ := hx
  have hv := (height_iff _ c _ _).mp hy
  obtain ⟨k,hk,rfl⟩ := hu.2
  refine le_trans ?_ (hv.1 k hk)
  exact sub_le_sub (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hn)) le_rfl

theorem unique (hx : OperatorHeight U s x) (hy : OperatorHeight U s y) : x=y :=
  le_antisymm (hx.mono hy le_rfl) (hy.mono hx le_rfl)

theorem nonneg (hx : OperatorHeight U s x) : 0 ≤ x := by
  obtain ⟨I,hi,hd,c,hu⟩ := hx
  exact Radius.nonneg hu

end OperatorHeight

private theorem cost_le (I : Type) [Fintype I] (n s : ℕ) :
    Cost (deg : Rect I n → ℕ) s ≤ Fintype.card I * (s*(s+1)/2) := by
  simp only [Cost,deg,Fintype.sum_prod_type,sum_const,card_univ,smul_eq_mul]
  apply Nat.mul_le_mul_left
  rw [Fin.sum_univ_eq_sum_range, ← triangle]
  by_cases h : n ≤ s
  · exact sum_le_sum_of_subset (range_mono h)
  · have he : ∑ j ∈ range s, (s-j) = ∑ j ∈ range n, (s-j) := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range] at hj
      omega
    exact he.ge

namespace Setup
variable (u : Setup L p) (b : Frame L (Fin r)) (χ : ZMod L →* ℤ_[p])

include b in
theorem exists_height (κ s : ℕ) : ∃ x, OperatorHeight (u.hecke χ κ) s x := by
  simp_rw [u.family_height (u.first b)]
  exact height_exists _ _

include b in
theorem row_upper (hx : OperatorHeight (u.hecke χ κ) s x) :
    x ≤ (↑((p+1)*r * (s*(s+1)/2)) : ℤ) := by
  have hv := (u.family_height (u.first b) χ κ s x).mp hx
  refine (Radius.row_upper ((u.family (u.first b) χ).window_rows _ _) hv).trans ?_
  have hc := cost_le (Place p r) (κ+1) s
  rw [card_place] at hc
  exact_mod_cast hc

open Family

def shiftExponent (p : ℕ) [Fact p.Prime] (r h s : ℕ) :=
  exponent p (Place p r) h (depth ((p+1)*r) h s) s

include b in
theorem weight_shift
    (hw : p^shiftExponent p r h s ∣ κ+1-h)
    (hn : depth ((p+1)*r) h s + 2*h ≤ κ+1)
    (hk : 2*h ≤ κ) (hy : OperatorHeight (u.hecke χ (κ-2*h)) s y) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ (↑((p+1)*r) : ℤ)*h*(s+h : ℕ) ∧
      OperatorHeight (u.hecke χ κ) (s+h) (x+y) := by
  rw [u.family_height (u.first b)] at hy
  simp_rw [u.family_height (u.first b)]
  unfold shiftExponent at hw
  rw [← card_place p r] at hw hn ⊢
  exact (u.family (u.first b) χ).weight_shift hw hn hk hy

end Setup


end PaperLean.Symbols
