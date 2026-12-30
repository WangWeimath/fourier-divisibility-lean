module

public import PaperLean.Slash
public import PaperLean.IntegralRepresentatives

/-!
# Polynomial coefficients with character

The parameter χ is the character factor in the slash formula.
For a quadratic character this is the same as its inverse on
units. The matrix and action formulas are valid over any
commutative coefficient ring.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {L κ : ℕ} {R : Type*} [CommRing R]

abbrev Power (R : Type*) (κ : ℕ) := Fin (κ+1) → R

def slash (χ : ZMod L →* R) (κ : ℕ) (M : IntMat2) :
    Matrix (Fin (κ+1)) (Fin (κ+1)) R :=
  χ (M 1 1 : ZMod L) • symPower κ (M.map (Int.castRingHom R))

theorem slash_mul (χ : ZMod L →* R) (κ : ℕ) (M N : IntMat2) (h : (L : ℤ) ∣ M 1 0) :
    slash χ κ (M*N) = slash χ κ N * slash χ κ M := by
  have hz : (M 1 0 : ZMod L) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have he : ((M*N) 1 1 : ZMod L) = (N 1 1 : ZMod L)*(M 1 1 : ZMod L) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hz, mul_comm]
  rw [slash, he, map_mul, Matrix.map_mul, symPower_mul, slash, slash, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

@[simp] theorem slash_one (χ : ZMod L →* R) (κ : ℕ) : slash χ κ 1 = 1 := by
  simp [slash, symPower_one]

theorem slash_trivial (χ : ZMod L →* R) (κ : ℕ) {M : IntMat2}
    (h : (L : ℤ) ∣ M 1 1 - 1) :
    slash χ κ M = symPower κ (M.map (Int.castRingHom R)) := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at he
  rw [slash, he, map_one, one_smul]

def act (χ : ZMod L →* R) (M : IntMat2) : Power R κ →ₗ[R] Power R κ :=
  Matrix.mulVecLin (slash χ κ M)

theorem act_apply (χ : ZMod L →* R) (M : IntMat2) (v : Power R κ) :
    act χ M v = slash χ κ M *ᵥ v := rfl

theorem act_mul (χ : ZMod L →* R) (M N : IntMat2) (h : (L : ℤ) ∣ M 1 0)
    (v : Power R κ) : act χ (M*N) v = act χ N (act χ M v) := by
  simp only [act_apply, slash_mul χ κ M N h, mulVec_mulVec]

@[simp] theorem act_one (χ : ZMod L →* R) (v : Power R κ) : act χ 1 v = v := by
  rw [act_apply, slash_one, one_mulVec]

end PaperLean.Symbols
