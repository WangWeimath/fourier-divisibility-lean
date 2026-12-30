module

public import PaperLean.SymbolSpace

/-!
# Projective-line representatives at arbitrary precision

The chosen lifts give a transversal for the subgroup of level Lp
inside the group of level L. The choice of precision is independent
of the proof of the coset decomposition.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

/-- Common input for both the untwisted and twisted local matrices. -/
structure Setup (L p : ℕ) [Fact p.Prime] where
  four : 4 ∣ L
  coprime : Nat.Coprime L p
  precision : ℕ
  pos : 1 ≤ precision
  lift : ZMod p → ℤ_[p]
  zero : lift 0 = 0
  red : ∀ b, PadicInt.toZMod (lift b) = b

namespace Setup

variable (u : Setup L p)

def rep (b : Option K) : Level L :=
  Level.ofGammaOne u.four (integralFamily_level L u.precision u.lift b)

@[simp] theorem rep_infinity : u.rep none = 1 := Level.ext rfl

theorem rep_level (b : Option K) : GammaOne L (u.rep b).mat :=
  integralFamily_level L u.precision u.lift b

theorem inv_rep_mat (b : Option K) :
    (u.rep b)⁻¹.mat = integralInverse L u.precision u.lift b := by
  have hi : integralInverse L u.precision u.lift b * (u.rep b).mat = 1 :=
    integralFamily_inverse L u.precision u.lift b
  rw [← Matrix.one_mul (u.rep b)⁻¹.mat, ← hi, Matrix.mul_assoc, Level.mul_inv_mat,
    Matrix.mul_one]

theorem inv_rep_level (b : Option K) : GammaOne L (u.rep b)⁻¹.mat := by
  rw [inv_rep_mat]
  exact integralInverse_level L u.precision u.lift b

private theorem lower_mod :
    (lowerEntry L p u.precision : K) = 1 := by
  have hd := dvd_pow_self p (show u.precision ≠ 0 by have := u.pos; omega)
  simpa only [map_intCast, map_one] using
    congrArg (ZMod.castHom hd K) (lowerEntry_mod u.precision u.coprime)

private theorem point_mod (b : K) : (integralPoint u.precision u.lift b : K) = b := by
  let f := PadicInt.toZModPow (p := p) u.precision
  have he : f (u.lift b - (integralPoint u.precision u.lift b : O)) = 0 := by
    rw [map_sub, integralPoint, Int.cast_natCast, map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  rw [← RingHom.mem_ker, show RingHom.ker f = _ from PadicInt.ker_toZModPow _,
      Ideal.mem_span_singleton] at he
  have h := (Connecting.zero_iff_dvd _).mpr
    ((dvd_pow_self _ (show u.precision ≠ 0 by have := u.pos; omega)).trans he)
  rw [map_sub, u.red, map_intCast, sub_eq_zero] at h
  exact h.symm

theorem finite_top (b : K) : ((u.rep (some b)).mat 0 0 : K) = b := by
  change ((1+(integralPoint u.precision u.lift b-1)*lowerEntry L p u.precision : ℤ) : K) = _
  simp [u.lower_mod,u.point_mod]

theorem finite_lower (b : K) : ((u.rep (some b)).mat 1 0 : K) = 1 := u.lower_mod

theorem finite_bottom (b : K) : ((u.rep (some b)).mat 1 1 : K) = 0 := by
  change ((1-lowerEntry L p u.precision : ℤ) : K) = _
  simp [u.lower_mod]

/-- The image of infinity under an integral group element. -/
def label (p : ℕ) [Fact p.Prime] (g : Level L) : Option (ZMod p) :=
  if (g.mat 1 0 : ZMod p) = 0 then none else some ((g.mat 0 0 : ZMod p) / g.mat 1 0)

theorem lower_zero (h : Level (L*p)) : (h.mat 1 0 : K) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left p L)).trans h.lower

theorem top_ne (h : Level (L*p)) : (h.mat 0 0 : K) ≠ 0 := by
  have h₁ := h.det
  rw [Matrix.det_fin_two] at h₁
  have he := congrArg (Int.castRingHom K) h₁
  intro hz
  simp [lower_zero h,hz] at he

theorem label_coset (c : Option K) (h : Level (L*p)) :
    label p (u.rep c * h.forget) = c := by
  cases c with
  | none =>
    rw [rep_infinity, one_mul]
    exact ite_eq_left (lower_zero h)
  | some c =>
    simp only [label, Level.mul_mat, Matrix.mul_apply, Fin.sum_univ_two, Level.forget, Level.down,
      Int.cast_add, Int.cast_mul, finite_top, finite_lower, lower_zero, mul_zero, one_mul,
      add_zero, ite_eq_right (top_ne h), mul_div_cancel_right₀ _ (top_ne h)]

theorem residual (g : Level L) :
    (p : ℤ) ∣ ((u.rep (label p g))⁻¹*g).mat 1 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, label]
  split
  · rename_i h
    rw [rep_infinity, inv_one, one_mul, h]
  · rename_i h
    rw [Level.mul_mat, Level.inv_mat, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
    simp [finite_top, finite_lower, div_mul_cancel₀ _ h]

def residualElement (g : Level L) : Level (L*p) :=
  Level.upgrade u.coprime _ (u.residual g)

theorem factor (g : Level L) :
    u.rep (label p g) * (u.residualElement g).forget = g :=
  mul_inv_cancel_left _ _

def cosets : (Option K × Level (L*p)) ≃ Level L where
  toFun x := u.rep x.1 * x.2.forget
  invFun g := (label p g,u.residualElement g)
  left_inv x := by
    rcases x with ⟨c,h⟩
    dsimp
    rw [label_coset]
    apply congrArg (Prod.mk c)
    apply Level.forget_injective
    have he := u.factor (u.rep c * h.forget)
    rw [label_coset] at he
    exact mul_left_cancel he
  right_inv := u.factor

/-- Restriction of scalars from the level-L basis to the level-Lp basis. -/
def first {I : Type*} (b : Frame L I) : Frame (L*p) (I × Option K) where
  base i := translate (b.base i.1) (u.rep i.2)
  orbit := b.orbit.reindex
    ((Equiv.prodCongr (Equiv.refl I) u.cosets.symm).trans (Equiv.prodAssoc _ _ _).symm)
  orbit_eq := by
    rintro ⟨i,c⟩ g
    rw [Module.Basis.reindex_apply]
    change b.orbit (i, u.rep c * g.forget) = _
    rw [b.orbit_eq, translate_mul]
    rfl

end Setup

end PaperLean.Symbols
