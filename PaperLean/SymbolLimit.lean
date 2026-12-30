module

public import PaperLean.SharpBounds
public import PaperLean.Approach

/-!
# Weight reduction along either branch

First fix a radius. The approach then supplies the finite
congruence and size bounds needed in the derivative calculation.
The remaining error is uniform over the radii.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Filter Finset Radius Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {h t a ε : ℕ} {w : ℤ}
variable {ι : Type*} {l : Filter ι} {J : ι → ℕ}

variable (u : Setup L p) (b : Frame L (Fin r)) (χ : ZMod L →* ℤ_[p])
variable (hp5 : 5 ≤ p)
local notation "d" => ((p+1)*r)

include b hp5

/-- The shifted estimate from the first subsection of Appendix B.
The cost of the low block lies in the explicit interval [0,d*h*(s+h)]. -/
theorem symbol_shift (hj : Approach p ε l J) (w : ℤ) (s : ℕ) :
    ∀ᶠ i in l, ∀ y, OperatorHeight (u.hecke χ (weightIndex p w ε (J i) - 2*order w)) s y →
      ∃ x : ℤ, 0 ≤ x ∧ x ≤ (↑d : ℤ)*(order w)*(s+order w : ℕ) ∧
        OperatorHeight (u.hecke χ (weightIndex p w ε (J i))) (s+order w) (x+y) := by
  by_cases hz : order w = 0
  · apply Eventually.of_forall
    intro i y hy
    refine ⟨0,le_rfl,by simp [hz],?_⟩
    rw [hz,mul_zero,Nat.sub_zero] at hy
    rw [hz,zero_add y]
    exact hy
  let h := order w
  let n := Family.depth d h s
  filter_upwards [hj.power hp5 w (Setup.shiftExponent p r h s),
    (hj.index_large hp5 w).eventually (eventually_ge_atTop (n+2*h))] with i hi hn
  intro y hy
  have he : weightIndex p w ε (J i) + 1 - h =
      weightIndex p w ε (J i) - 2*order w + distance w := by
    rw [distance_order (by omega)]
    dsimp [h] at *
    omega
  apply u.weight_shift b χ _ _ _ hy
  · change p^Setup.shiftExponent p r h s ∣ weightIndex p w ε (J i) + 1 - h
    rw [he]
    exact hi
  · exact le_trans hn (Nat.le_succ _)
  · exact le_trans (Nat.le_add_left _ _) hn

/-- A local calculation at n supplies the lower bound at any radius
S between n+h and n+t. Monotonicity handles the final increase. -/
theorem sharp_of_local (hj : Approach p ε l J) (w : ℤ)
    (hn : n + order w ≤ s) (hs : s ≤ n + distance w)
    (hl : ∀ᶠ i in l, LocalLoss (u.hecke χ (weightIndex p w ε (J i) - 2*order w)) d n) :
    ∀ᶠ i in l, Sharp (u.hecke χ (weightIndex p w ε (J i))) d (distance w) s := by
  filter_upwards [symbol_shift u b χ hp5 hj w n,hl] with i hshift hloss
  obtain ⟨y,hy,hlow⟩ := hloss.lower
  obtain ⟨x,hx,_,hxy⟩ := hshift y hy
  obtain ⟨z,hz⟩ := u.exists_height b χ (weightIndex p w ε (J i)) s
  exact sharp_of_bounds (n := n) hz (u.row_upper b χ hz) (by have := hxy.mono hz hn; omega)
    (by omega) hs


end PaperLean.Symbols
