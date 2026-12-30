module

public import PaperLean.ClassicalComparison
public import PaperLean.TraceSystem

/-!
# From a Hecke-equivariant subquotient to the two branches

The inputs are linear maps, trace identities and a dimension
bound. The determinant divisor and the scalar-square relation on
the quotient follow from these inputs. No bound on any classical
height is part of this interface.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Appendix

open Symbols Symbols.LevelIndex Filter Topology Transfer Matrix Polynomial

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]


variable (u : Setup L p) (ψ : DirichletCharacter ℤ_[p] L)

/-- The actual partial-symbol matrix in the chosen orbit coordinates. -/
def symbolMatrix (κ : ℕ) :=
  inBasis (coordinates u ψ κ) (u.hecke (factor ψ) κ)

/-- Algebraic inputs from the theory of classical cusp forms.
The invariant subspace and its quotient are given after a field
extension, as allowed by the main-text comparison. -/
def CuspData (T : Tame p) (b : ℕ) : Prop :=
  ∀ κ : ℕ, 0 < κ → ψ (-1) = (-1 : O)^κ →
    ∃ (m : ℕ) (D : TraceSystem κ (tameUnit ψ) (T.matrix (κ+2)) m),
      d p L * (κ+1) ≤ 2*Fintype.card (LevelSpace (Fin (T.dim (κ+2))) m) + b ∧
      ∃ (E : Type) (_ : Field E) (σ : Q →+* E),
        Subquotient (D.twoCopies.map σ) ((symbolMatrix u ψ κ).map σ)

variable {T : Tame p} {b : ℕ}

theorem classical_of_cusp_data (hd : CuspData u ψ T b) : ClassicalData u ψ T b := by
  intro k hk hψ
  obtain ⟨m,D,hsize,E,hE,σ,hq⟩ := hd k hk hψ
  refine ⟨m,D.quotient,D.quotient_square,?_,E,hE,σ,?_⟩
  · simpa only [LevelSpace,Fintype.card_sum,Fintype.card_fin,two_mul] using hsize
  · have h := hq.divides
    rw [← change_charpolyRev,← change_charpolyRev,D.twoCopies_series,Polynomial.map_pow] at h
    exact h

theorem comparison_of_cusp_data (hd : CuspData u ψ T b) : Comparison u ψ T.height b :=
  two_copies u ψ (classical_of_cusp_data u ψ hd)

variable {ι : Type*} {l : Filter ι} {J : ι → ℕ}
variable (hp5 : 5 ≤ p) (w : ℤ) (hψ : ψ.IsQuadratic)
variable (hd : CuspData u ψ T b)
include hp5 hψ hd

/-- The sharpness statement of Appendix B from the classical maps. -/
theorem quadratic_of_cusp_data (he : Parity p ψ.toMonoidHom w 1)
    (hr : Tendsto (fun i => (J i : ℝ)+1/2) l atTop)
    (hq : Tendsto (fun i => (J i : Q)+1/2) l (𝓝 0)) :
    ∃ (S : ℕ → ℕ) (A : ℝ), Tendsto S atTop atTop ∧ 0 ≤ A ∧
      ∀ j, ∀ᶠ i in l, |T.height (weightIndex p w 1 (J i)+2) (S j) -
        c p L * (↑(S j) : ℝ)^2| ≤ A * S j :=
  quadratic_of_classical_data u ψ hp5 w hψ (classical_of_cusp_data u ψ hd) he hr hq

theorem sharp_of_cusp_data (he : Parity p ψ.toMonoidHom w 0)
    (hr : Tendsto (fun i => (J i : ℝ)) l atTop)
    (hq : Tendsto (fun i => (J i : Q)) l (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      |T.height (weightIndex p w 0 (J i)+2) (p^j) - c p L * (↑(p^j) : ℝ)^2| ≤
        error p L w b * ↑(p^j) :=
  sharp_of_classical_data u ψ hp5 w hψ (classical_of_cusp_data u ψ hd) he hr hq

end PaperLean.Appendix
