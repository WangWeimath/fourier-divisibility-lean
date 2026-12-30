module

public import PaperLean.TwoCopies

/-!
# Sharpness results at the classical weights

The hypothesis TwoCopies isolates the comparison with cusp forms.
All estimates on symbols, including the exceptional calculations,
are proved in this library. The constant is independent of the
chosen radius and of the approach to the weight.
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
variable (hp5 : 5 ≤ p) (w : ℤ)
variable {F : ℕ → ℕ → ℝ} {C : ℝ}
variable (hc : TwoCopies u χ F C)

include b hp5 hc

/-- The sharp part of Proposition classical on the whole power sequence. -/
theorem classsharp (hj : Approach p 0 l J) (hχ : Parity p χ w 0) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      |F (weightIndex p w 0 (J i)+2) (p^j) - leading p r * (↑(p^j) : ℝ)^2| ≤
        linearConstant p r w C * ↑(p^j) := by
  filter_upwards [symbolsharp u b χ hp5 w hj] with j h
  exact hc.eventually hp5 hj hχ h

/-- Proposition quadratic with both the sequence and constant explicit. -/
theorem quadratic_bound (hj : Approach p 1 l J) (hχ : Parity p χ w 1) (j : ℕ) :
    ∀ᶠ i in l, |F (weightIndex p w 1 (J i)+2) (quadraticRadius p w j) -
        leading p r * (↑(quadraticRadius p w j) : ℝ)^2| ≤
      linearConstant p r w C * ↑(quadraticRadius p w j) := by
  exact hc.eventually hp5 hj hχ (quadratic_symbols u b χ hp5 w hj j)

/-- Proposition quadratic. The sequence starts late enough that every
index has the asserted estimate, eventually in the weight. -/
theorem proposition_quadratic (hj : Approach p 1 l J) (hχ : Parity p χ w 1) :
    ∃ (S : ℕ → ℕ) (A : ℝ), Tendsto S atTop atTop ∧ 0 ≤ A ∧
      ∀ j, ∀ᶠ i in l, |F (weightIndex p w 1 (J i)+2) (S j) -
        leading p r * (↑(S j) : ℝ)^2| ≤ A * S j := by
  refine ⟨quadraticRadius p w,linearConstant p r w C,radius_large p w,?_,
    quadratic_bound u b χ hp5 w hc hj hχ⟩
  have h := hc.1
  unfold linearConstant
  positivity


end PaperLean.Symbols
