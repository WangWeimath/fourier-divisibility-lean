module

public import PaperLean.FiveLift
public import PaperLean.FivePowers
public import PaperLean.Gauss
import Mathlib.Tactic.Ring

/-!
# Appendix B.3, the final two-block determinant

The integral representative of the transformed matrix and its residue
are explicit comparison inputs. Cancellation of the determinants of H
and H⁻¹ takes place in the fraction field before returning to ℤ₅[u].
-/
@[expose] public section
noncomputable section
namespace PaperLean.Five
open Matrix Polynomial Truncation
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "R" => ℤ_[5]
local notation "Q" => ℚ_[5]
local notation "K" => ZMod 5
local notation "ι" => (algebraMap ℤ_[5] ℚ_[5])
local notation "τ" => (Polynomial.mapRingHom (algebraMap ℤ_[5] ℚ_[5]))
local notation "σ" => (Polynomial.mapRingHom (PadicInt.toZMod : ℤ_[5] →+* ZMod 5))
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Matrices after and before the block operations of B.3. -/
def changes (A : Matrix I I R) (M N : Matrix (I ⊕ J) (I ⊕ J) R[X])
    (Z : Matrix J I Q[X]) (H : Matrix J J Q) : Prop :=
  N.map τ = fromBlocks 1 0 Z (H⁻¹.map C) * M.map τ *
    fromBlocks ((A.map ι)⁻¹.map C) 0 0 (H.map C)

theorem changes_det {A : Matrix I I R} {M N : Matrix (I ⊕ J) (I ⊕ J) R[X]}
    {Z : Matrix J I Q[X]} {H : Matrix J J Q}
    (ha : A.det ≠ 0) (hh : IsUnit H.det) (he : changes A M N Z H) :
    M.det = N.det * C A.det := by
  have hu : IsUnit (A.map ι).det := by
    rw [isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact PadicInt.coe_ne_zero.mpr ha
  have hc (B : Matrix J J Q) : (B.map C).det = C B.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hci (B : Matrix I I Q) : (B.map C).det = C B.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  apply Polynomial.map_injective ι (fun _ _ h => PadicInt.coe_inj.mp h)
  change τ M.det = τ (N.det * C A.det)
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, he, det_mul, det_mul, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁, det_one, one_mul, hc, hc, hci]
  have hτ : τ (C A.det) = C (A.map ι).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Polynomial.map_C ι
  rw [hτ]
  symm
  calc
    _ = C (H⁻¹.det * H.det) * C ((A.map ι)⁻¹.det * (A.map ι).det) * (M.map τ).det := by
      rw [map_mul, map_mul]; ring
    _ = _ := by rw [H.det_nonsing_inv_mul_det hh, Matrix.det_nonsing_inv_mul_det _ hu,
      map_one, one_mul, one_mul]

/-- The local estimate in equation target at the exceptional prime.
T is arbitrary. The first block has constant term 1 and the second
has invertible leading coefficient. -/
theorem gauss_bound {A : Matrix I I R} {M N : Matrix (I ⊕ J) (I ⊕ J) R[X]}
    {Z : Matrix J I Q[X]} {H : Matrix J J Q} {B : Matrix I I (ZMod 625)}
    (hB : A.map φ * B = (25 : ZMod 625) • (1 : Matrix I I (ZMod 625)))
    (hh : IsUnit H.det) (he : changes A M N Z H)
    (L : Matrix I I K[X]) (T : Matrix I J K[X]) (D E : Matrix J J K) (hE : E.det ≠ 0)
    (hN : N.map σ = fromBlocks (1 - (X : K[X]) • L) T 0
      (D.map C - (X : K[X]) • E.map C)) :
    GaussExact M.det A.det.valuation ∧ A.det.valuation ≤ 2 * Fintype.card I := by
  obtain ⟨U,hU⟩ := lift_inverse hB
  obtain ⟨ha,hv,_⟩ := inverse_bound hU
  refine ⟨?_,hv⟩
  rw [changes_det ha hh he]
  apply gauss_mul_constant ha
  change σ N.det ≠ 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hN, det_fromBlocks_zero₂₁]
  refine mul_ne_zero ?_ (pencil_ne_zero D E hE)
  intro h
  have hc := constant_one L
  rw [h, eval_zero] at hc
  exact zero_ne_one hc

end PaperLean.Five
