module

public import PaperLean.ChangeScalars
public import PaperLean.RowBounds
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The logarithmic Gauss norm over the p-adic field

The integral coefficient inequalities and their witness compute the
Gauss norm after extending scalars to the field. We apply Mathlib's
polynomial Gauss norm and base-p logarithm at radius p^s.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Polynomial Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]


variable {I : Type} [Fintype I] [DecidableEq I] {x : ℤ}
local notation "Q" => ℚ_[p]
local notation "ι" => (PadicInt.Coe.ringHom (p := p))
local notation "v" => (SeminormedRing.toRingSeminorm ℚ_[p])

def logGauss (f : Q[X]) (s : ℕ) := Real.logb p (f.gaussNorm v ((p : ℝ)^s))

theorem weighted (f : O[X]) (j s : ℕ) (hj : f.coeff j ≠ 0) :
    v ((f.map ι).coeff j) * ((p : ℝ)^s)^j =
      (p : ℝ)^((↑(j*s) : ℤ) - (f.coeff j).valuation) := by
  rw [coeff_map]
  change ‖(↑(f.coeff j) : Q)‖ * _ = _
  have hz : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [PadicInt.norm_coe,PadicInt.norm_eq_zpow_neg_valuation hj,← pow_mul,
    mul_comm s,sub_eq_add_neg,zpow_add₀ hz,zpow_natCast,mul_comm]

theorem gauss_eq {A : Matrix I I O} (hx : Height A s x) :
    (A.charpolyRev.map ι).gaussNorm v ((p : ℝ)^s) = (p : ℝ)^x := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hr : (0 : ℝ) ≤ (p : ℝ)^s := by positivity
  apply le_antisymm
  · obtain ⟨i,hi⟩ := (A.charpolyRev.map ι).exists_eq_gaussNorm v ((p : ℝ)^s)
    rw [hi]
    by_cases he : A.charpolyRev.coeff i = 0
    · rw [coeff_map,he,map_zero,map_zero,zero_mul]
      positivity
    rw [weighted _ i s he]
    exact (zpow_le_zpow_iff_right₀ hp').mpr (hx.1 i he)
  · obtain ⟨i,hi,he⟩ := hx.2
    have h := (A.charpolyRev.map ι).le_gaussNorm v hr i
    rwa [weighted _ i s hi,he] at h

theorem logGauss_eq {A : Matrix I I O} (hx : Height A s x) :
    logGauss (A.charpolyRev.map ι) s = (x : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [logGauss,gauss_eq hx,← Real.rpow_intCast,Real.logb_rpow (by linarith) hp'.ne']

variable (u : Setup L p) (χ : ZMod L →* ℤ_[p])

/-- The characteristic series of the field-valued symbol operator in
any chosen coordinates. -/
theorem symbol_logGauss
    (b : Frame (L*p) I) (hx : OperatorHeight (u.hecke χ κ) s x)
    {J : Type} [Fintype J] [DecidableEq J]
    (c : Symbol (changeCharacter ι χ) p κ ≃ₗ[Q] (J → Q)) :
    logGauss (inBasis c (u.hecke (changeCharacter ι χ) κ)).charpolyRev s = (x : ℝ) := by
  let e := Equiv.refl (I × Fin (κ+1))
  rw [invariant c (b.coordinates e _)]
  change logGauss (matrixIn b e (u.hecke (changeCharacter ι χ) κ)).charpolyRev _ = _
  rw [← change_determinant]
  exact logGauss_eq ((height_iff _ (b.coordinates e χ) _ _).mp hx)


end PaperLean.Symbols
