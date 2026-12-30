module

public import PaperLean.AppendixTheorems
public import PaperLean.DegreeTransfer

/-!
# Comparison from classical factors and a dimension bound

The inputs in this module contain no asymptotic height estimate.
They state the old and new determinant data, the subquotient
divisibility after extension of scalars, and the bounded dimension
difference used in the main text.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Appendix

open Symbols Symbols.LevelIndex Filter Topology Transfer Matrix Polynomial

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]


variable (u : Setup L p) (ψ : DirichletCharacter ℤ_[p] L)

/-- A matrix for T(p) in each classical weight k. -/
structure Tame (p : ℕ) [Fact p.Prime] where
  dim : ℕ → ℕ
  matrix : ∀ k : ℕ, Matrix (Fin (dim k)) (Fin (dim k)) ℚ_[p]

def Tame.height (T : Tame p) (k s : ℕ) := logGauss (T.matrix k).charpolyRev s

def tameUnit := (↑(ψ (p : ZMod L)) : Q)

include u in
theorem unit_norm : ‖tameUnit ψ‖ = 1 := by
  rw [tameUnit,PadicInt.norm_coe,← PadicInt.isUnit_iff]
  exact ((ZMod.isUnit_iff_coprime p L).mpr u.coprime.symm).map ψ.toMonoidHom

theorem series_degree (κ : ℕ) :
    (symbolSeries u ψ κ).natDegree ≤ d p L * (κ+1) := by
  refine (degree_le _).trans ?_
  rw [Fintype.card_prod,card_place,Fintype.card_fin,d]

theorem integral_series (κ : ℕ) : G 0 (symbolSeries u ψ κ) ≤ 1 := by
  let b := u.first (generators u)
  let e := Equiv.refl (Place p (LevelIndex.rank L) × Fin (κ+1))
  let A := matrixIn b e (u.hecke (inverseFactor ψ) κ)
  have he : symbolSeries u ψ κ = A.charpolyRev.map PadicInt.Coe.ringHom :=
    (change_determinant PadicInt.Coe.ringHom (inverseFactor ψ) u b e).symm
  rw [he,G]
  obtain ⟨i,hi⟩ := (A.charpolyRev.map PadicInt.Coe.ringHom).exists_eq_gaussNorm
    (NormedField.toAbsoluteValue Q) ((p : ℝ)^0)
  rw [hi,pow_zero,one_pow,mul_one,coeff_map]
  change ‖(↑(A.charpolyRev.coeff i) : Q)‖ ≤ 1
  rw [PadicInt.norm_coe]
  exact PadicInt.norm_le_one _

/-- The algebraic comparison at all weights. The square on the
quotient is the Atkin–Lehner relation. The divisor accounts for two
copies of the whole level-Lp cusp space. -/
def ClassicalData (T : Tame p) (b : ℕ) : Prop :=
  ∀ κ : ℕ, 0 < κ → ψ (-1) = (-1 : O)^κ →
    ∃ (m : ℕ) (B : Matrix (Fin m) (Fin m) Q),
      B * B = ((tameUnit ψ)⁻¹*(p : Q)^κ) • (1 : Matrix (Fin m) (Fin m) Q) ∧
      d p L * (κ+1) ≤ 2*(2*T.dim (κ+2)+m)+b ∧
      ∃ (E : Type) (_ : Field E) (σ : Q →+* E),
        ((levelSeries κ (tameUnit ψ) (T.matrix (κ+2)) B).map σ)^2 ∣ (symbolSeries u ψ κ).map σ

variable {T : Tame p} {b : ℕ}

/-- Lemma twocopies from its algebraic inputs. In particular
no bound on the residual coefficients is required from the caller. -/
theorem two_copies (hd : ClassicalData u ψ T b) : Comparison u ψ T.height b := by
  refine ⟨by positivity,?_⟩
  intro κ s he hs
  obtain ⟨m,B,hB,hsize,E,hE,σ,hdvd⟩ := hd κ (by omega) he
  have hdeg := (series_degree u ψ κ).trans hsize
  have hs₀ : (symbolSeries u ψ κ).coeff 0 = 1 := constant_rev _
  have hn : symbolSeries u ψ κ ≠ 0 := rev_ne _
  rw [← Fintype.card_fin (T.dim (κ+2))] at hdeg
  obtain ⟨D⟩ := factors_of_dvd σ (T.matrix (κ+2)) B (unit_norm u ψ) hB hn hdeg hdvd
  exact D.compare hs₀ (integral_series u ψ κ) hs

variable {ι : Type*} {l : Filter ι} {J : ι → ℕ}
variable (hp5 : 5 ≤ p) (w : ℤ) (hψ : ψ.IsQuadratic)
variable (hd : ClassicalData u ψ T b)
include hp5 hψ hd

/-- Proposition quadratic for the given family of classical matrices. -/
theorem quadratic_of_classical_data (he : Parity p ψ.toMonoidHom w 1)
    (hr : Tendsto (fun i => (J i : ℝ)+1/2) l atTop)
    (hq : Tendsto (fun i => (J i : Q)+1/2) l (𝓝 0)) :
    ∃ (S : ℕ → ℕ) (A : ℝ), Tendsto S atTop atTop ∧ 0 ≤ A ∧
      ∀ j, ∀ᶠ i in l, |T.height (weightIndex p w 1 (J i)+2) (S j) -
        c p L * (↑(S j) : ℝ)^2| ≤ A * S j :=
  proposition_quadratic u ψ hp5 w hψ (two_copies u ψ hd) he hr hq

theorem sharp_of_classical_data (he : Parity p ψ.toMonoidHom w 0)
    (hr : Tendsto (fun i => (J i : ℝ)) l atTop)
    (hq : Tendsto (fun i => (J i : Q)) l (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      |T.height (weightIndex p w 0 (J i)+2) (p^j) - c p L * (↑(p^j) : ℝ)^2| ≤
        error p L w b * ↑(p^j) :=
  classsharp u ψ hp5 w hψ (two_copies u ψ hd) he hr hq

end PaperLean.Appendix
