module

public import PaperLean.FreeFrame
public import PaperLean.GaussHeight
public import PaperLean.SymbolSigns
public import PaperLean.ClassicalBounds

/-!
# Canonical partial-symbol heights

The field-valued symbol operator uses the inverse character and the
full orbit of the divisor [∞]−[1/2]. The scalar extension theorem
identifies the resulting height with any integral coefficient
calculation. Neither the basis nor the lift choices affect the value.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Appendix

open Symbols Symbols.LevelIndex Filter Topology Matrix Polynomial

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]


/-- The standing coprimality condition already excludes level zero. -/
theorem level_nonzero (u : Setup L p) : NeZero L := by
  constructor
  intro he
  have h := u.coprime
  rw [he,Nat.coprime_zero_left] at h
  exact hp.out.ne_one h

def generators (u : Setup L p) : Frame L (Fin (LevelIndex.rank L)) :=
  letI := level_nonzero u
  LevelIndex.frame u.four

def d (p L : ℕ) := (p+1)*LevelIndex.rank L

/-- The exact constant of the paper. -/
def c (p L : ℕ) : ℝ :=
  (↑p + 1) * (CongruenceSubgroup.Gamma0 L).index / 24

theorem leading_eq (p : ℕ) (hL : 4 ∣ L) :
    leading p (LevelIndex.rank L) = c p L := by
  unfold leading c
  rw [← rank_mul hL]
  push_cast
  ring

variable (u : Setup L p) (ψ : DirichletCharacter ℤ_[p] L)

/-- The slash coefficient ψ⁻¹ with values in the field. -/
def factor := changeCharacter PadicInt.Coe.ringHom (inverseFactor ψ)

theorem factor_apply (x : ZMod L) : factor ψ x = (↑(ψ x) : Q)⁻¹ := field_character ψ x

def coordinates (κ : ℕ) :
    Symbol (factor ψ) p κ ≃ₗ[Q] (Place p (LevelIndex.rank L) × Fin (κ+1) → Q) :=
  (u.first (generators u)).coordinates (Equiv.refl _) _

def symbolSeries (κ : ℕ) : Q[X] :=
  (inBasis (coordinates u ψ κ) (u.hecke (factor ψ) κ)).charpolyRev

theorem series_eq (v : Setup L p) (κ : ℕ)
    {I : Type} [Fintype I] [DecidableEq I]
    (e : Symbol (factor ψ) p κ ≃ₗ[Q] (I → Q)) :
    symbolSeries u ψ κ = (inBasis e (v.hecke (factor ψ) κ)).charpolyRev := by
  rw [symbolSeries,u.hecke_eq v,invariant (coordinates u ψ κ) e]

/-- The logarithmic Gauss norm of det(1−Z U′ₚ), at radius p^s.
The classical weight is κ+2. -/
def symbolHeight (κ s : ℕ) := logGauss (symbolSeries u ψ κ) s

theorem height_independent (v : Setup L p) (κ s : ℕ) :
    symbolHeight u ψ κ s = symbolHeight v ψ κ s := by
  rw [symbolHeight,symbolHeight,series_eq u ψ v κ (coordinates v ψ κ)]
  rfl

theorem height_eq {x : ℤ} (hx : OperatorHeight (u.hecke (inverseFactor ψ) κ) s x) :
    symbolHeight u ψ κ s = (x : ℝ) :=
  symbol_logGauss u (inverseFactor ψ) (u.first (generators u)) hx (coordinates u ψ κ)

theorem height_iff {x : ℤ} :
    OperatorHeight (u.hecke (inverseFactor ψ) κ) s x ↔ symbolHeight u ψ κ s = (x : ℝ) := by
  refine ⟨height_eq u ψ,fun hx => ?_⟩
  obtain ⟨y,hy⟩ := u.exists_height (generators u) (inverseFactor ψ) κ s
  have he : (y : ℝ) = (x : ℝ) := (height_eq u ψ hy).symm.trans hx
  have he' : y=x := by exact_mod_cast he
  exact he' ▸ hy

theorem symbol_upper (κ s : ℕ) : symbolHeight u ψ κ s ≤
    (↑(d p L) : ℝ) * s * (s+1) / 2 := by
  obtain ⟨x,hx⟩ := u.exists_height (generators u) (inverseFactor ψ) κ s
  rw [height_eq u ψ hx]
  have hb := u.row_upper (generators u) _ hx
  have ht := mul_le_mul_of_nonneg_left hb (by decide : (0 : ℤ) ≤ 2)
  rw [triangle_twice,TwiceMain] at ht
  have he : 2*(x : ℝ) ≤ (↑(d p L) : ℝ)*s*s + (↑(d p L) : ℝ)*s := by
    unfold d
    exact_mod_cast ht
  linarith

end PaperLean.Appendix
