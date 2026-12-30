module

public import PaperLean.AppendixSymbols

/-!
# Proposition quadratic at the classical weights

The only comparison with cusp forms is the main text's two-copies
inequality, given here for the logarithmic Gauss norms themselves.
The two character branches are distinguished by parity and by the
real and p-adic limits of J.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Appendix

open Symbols Symbols.LevelIndex Filter Topology

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]

variable {ι : Type*} {l : Filter ι} {J : ι → ℕ}
variable {ε t a : ℕ}
variable (u : Setup L p) (ψ : DirichletCharacter ℤ_[p] L)
variable (hp5 : 5 ≤ p) (w : ℤ)

/-- Uniform comparison from the main text. F takes the classical
weight k and the radius exponent s as arguments. -/
def Comparison (F : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ κ s : ℕ, ψ (-1) = (-1 : O)^κ → 2*s < κ →
    0 ≤ symbolHeight u ψ κ s - 2*F (κ+2) s ∧
      symbolHeight u ψ κ s - 2*F (κ+2) s ≤ C*s

variable {F : ℕ → ℕ → ℝ} {C : ℝ}

theorem comparison_iff (hψ : ψ.IsQuadratic) :
    Comparison u ψ F C ↔ TwoCopies u (inverseFactor ψ) F C := by
  constructor
  · refine fun h => ⟨h.1,fun κ s he hk x hx => ?_⟩
    rw [quadratic_factor hψ] at he
    rw [← height_eq u ψ hx]
    exact h.2 κ s he hk
  · refine fun h => ⟨h.1,fun κ s he hk => ?_⟩
    obtain ⟨x,hx⟩ := u.exists_height (generators u) (inverseFactor ψ) κ s
    rw [height_eq u ψ hx]
    apply h.2 _ _ _ hk _ hx
    rw [quadratic_factor hψ]
    exact he

/-- The constant in the final O(s), independent of the radius and
the weight along the chosen branch. -/
def error (p L : ℕ) (w : ℤ) (C : ℝ) :=
  linearConstant p (LevelIndex.rank L) w C

variable (hψ : ψ.IsQuadratic) (hc : Comparison u ψ F C)
include hψ hc

theorem classupper (he : ψ (-1) = (-1 : O)^κ) (hk : 2*s < κ) :
    F (κ+2) s ≤ c p L * s^2 + c p L * s := by
  rw [← leading_eq p u.four]
  apply ((comparison_iff u ψ hψ).mp hc).upper (generators u) _ hk
  rw [quadratic_factor hψ]
  exact he

include hp5

theorem classsharp (he : Parity p ψ.toMonoidHom w 0)
    (hr : Tendsto (fun i => (J i : ℝ)) l atTop)
    (hq : Tendsto (fun i => (J i : Q)) l (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      |F (weightIndex p w 0 (J i)+2) (p^j) - c p L * (↑(p^j) : ℝ)^2| ≤
        error p L w C * ↑(p^j) := by
  have hj : Approach p 0 l J := Approach.of_limits (by simpa using hr) (by simpa using hq)
  rw [← leading_eq p u.four]
  exact Symbols.classsharp u (generators u) (inverseFactor ψ) hp5 w
    ((comparison_iff u ψ hψ).mp hc) hj (by rw [quadratic_factor hψ]; exact he)

theorem quadratic_bound (he : Parity p ψ.toMonoidHom w 1)
    (hr : Tendsto (fun i => (J i : ℝ)+1/2) l atTop)
    (hq : Tendsto (fun i => (J i : Q)+1/2) l (𝓝 0)) (j : ℕ) :
    ∀ᶠ i in l, |F (weightIndex p w 1 (J i)+2) (quadraticRadius p w j) -
        c p L * (↑(quadraticRadius p w j) : ℝ)^2| ≤
      error p L w C * ↑(quadraticRadius p w j) := by
  have hj : Approach p 1 l J := Approach.of_limits (by simpa using hr) (by simpa using hq)
  rw [← leading_eq p u.four]
  exact Symbols.quadratic_bound u (generators u) (inverseFactor ψ) hp5 w
    ((comparison_iff u ψ hψ).mp hc) hj (by rw [quadratic_factor hψ]; exact he) j

/-- Proposition quadratic. For J=Jᵢ+1/2, k=w+(p−1)J is eventually
weightIndex p w 1 Jᵢ + 2. The estimate holds for every radius in a
single sequence tending to infinity. -/
theorem proposition_quadratic (he : Parity p ψ.toMonoidHom w 1)
    (hr : Tendsto (fun i => (J i : ℝ)+1/2) l atTop)
    (hq : Tendsto (fun i => (J i : Q)+1/2) l (𝓝 0)) :
    ∃ (S : ℕ → ℕ) (A : ℝ), Tendsto S atTop atTop ∧ 0 ≤ A ∧
      ∀ j, ∀ᶠ i in l, |F (weightIndex p w 1 (J i)+2) (S j) -
        c p L * (↑(S j) : ℝ)^2| ≤ A * S j := by
  have hj : Approach p 1 l J := Approach.of_limits (by simpa using hr) (by simpa using hq)
  rw [← leading_eq p u.four]
  exact Symbols.proposition_quadratic u (generators u) (inverseFactor ψ) hp5 w
    ((comparison_iff u ψ hψ).mp hc) hj (by rw [quadratic_factor hψ]; exact he)

end PaperLean.Appendix
