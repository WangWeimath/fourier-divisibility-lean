module

public import PaperLean.FiveFactors

/-!
# The exceptional determinant modulo five

The lower left block vanishes after reduction. The first diagonal
block has invertible constant term and the second has invertible
leading coefficient. This makes the normalized determinant primitive.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.Integral

open Matrix Polynomial Truncation Connecting Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "R" => ℤ_[5]
local notation "k" => ZMod 5
local notation "ρ" => (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)
local notation "σ" => (Polynomial.mapRingHom (PadicInt.toZMod : ℤ_[5] →+* ZMod 5))
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "Ω" => (I ⊕ J)

variable {B V : Matrix (I ⊕ J) (I ⊕ J) R} {E : Matrix I I R} {F H : Matrix J J R}
variable (d : Factors B V E F H)

namespace Factors

private theorem reduce_pencil {ι : Type*} (M L : Matrix ι ι R) :
    (pencil M L).map σ = (M.map ρ).map C - (X : k[X]) • (L.map ρ).map C := by
  ext i j
  simp [pencil, Matrix.smul_apply, Polynomial.coe_mapRingHom]

private theorem reduce_factor {ι ν : Type*} (M : Matrix ι ν R) :
    ((5 : R) • M).map ρ = 0 := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat,
    show (5 : k) = 0 by decide, zero_mul, Matrix.zero_apply]

theorem primitive : Polynomial.map ρ d.normalized.det ≠ 0 := by
  let L := (E * B.toBlocks₁₁ * d.D).map ρ
  let T := (V.toBlocks₁₂ * H).map ρ
  have he : d.normalized.map σ = fromBlocks
      (1 - (X : k[X]) • L.map C) (T.map C) 0
      ((d.W.map ρ).map C - (X : k[X]) • (d.P.map ρ).map C) := by
    rw [normalized, reduce_pencil]
    have h₁ : ((25 : R) • (E * B.toBlocks₁₂ * H)).map ρ = 0 := by
      rw [show (25 : R) = 5*5 by norm_num, ← smul_smul, reduce_factor]
    have h₂ : ((125 : R) • (d.K * B.toBlocks₁₂ * H)).map ρ = 0 := by
      rw [show (125 : R) = 5*25 by norm_num, ← smul_smul, reduce_factor]
    simp only [constant, linear, fromBlocks_map, Matrix.map_sub _ (map_sub ρ), h₁, h₂,
      reduce_factor, sub_zero, Matrix.map_zero _ (map_zero ρ), Matrix.map_zero _ C_0,
      Matrix.map_one _ (map_zero ρ) (map_one ρ), Matrix.map_one _ C_0 C_1]
    ext i j
    cases i <;> cases j <;> simp [L, T, Matrix.smul_apply]
  have hp : (d.P.map ρ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (unit_iff _).mp d.unit
  change σ d.normalized.det ≠ 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, he, det_fromBlocks_zero₂₁]
  refine mul_ne_zero ?_ (pencil_ne_zero _ _ hp)
  intro hz
  have hc := constant_one (L.map C)
  rw [hz, eval_zero] at hc
  exact zero_ne_one hc

include d in
/-- Removing the extra power of five per high row gives precisely
the valuation of the low block. -/
theorem gauss (ha : V.toBlocks₁₁.det ≠ 0) :
    GaussExact (original B V E F).det (Fintype.card J + V.toBlocks₁₁.det.valuation) := by
  rw [d.det_original]
  have hn : (5 : R)^Fintype.card J ≠ 0 := pow_ne_zero _ (by norm_num)
  have hv : ((5 : R)^Fintype.card J).valuation = Fintype.card J := by
    rw [PadicInt.valuation_pow, show (5 : R).valuation = 1 by
      simpa using PadicInt.valuation_p (p := 5), mul_one]
  simpa only [hv] using (gauss_scale_iff hn _ _).mpr (gauss_mul_constant ha d.primitive)

end Factors

end PaperLean.Five.Integral
