module

public import PaperLean.Representatives
import Mathlib.Tactic.Ring

/-!
# Integral coset representatives at prescribed precision

For x divisible by L and congruent to 1 modulo p^s, the product of
upper, lower and upper unipotent matrices with parameters z-1, x and
-1 belongs to Γ₁(L). It reduces to the desired finite representative
whenever z lifts the chosen point modulo p^s. The point at infinity
uses the identity matrix.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix
variable {p L : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

abbrev IntMat2 := Matrix (Fin 2) (Fin 2) ℤ

/-- Entry conditions for Γ₁(L) on an integral matrix. -/
structure GammaOne (L : ℕ) (g : IntMat2) : Prop where
  det : g.det = 1
  top : (L : ℤ) ∣ g 0 0 - 1
  lower : (L : ℤ) ∣ g 1 0
  bottom : (L : ℤ) ∣ g 1 1 - 1

theorem GammaOne.one (L : ℕ) : GammaOne L 1 := by
  constructor <;> simp

/-- The lower left entry satisfies the two congruences simultaneously. -/
def lowerEntry (L p s : ℕ) : ℤ :=
  (L : ℤ) * (((L : ZMod (p^s))⁻¹).val : ℤ)

theorem lowerEntry_mod (s : ℕ) (hpL : Nat.Coprime L p) :
    (lowerEntry L p s : ZMod (p^s)) = 1 := by
  rw [lowerEntry, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (hpL.pow_right s))

def finiteRepresentative (x z : ℤ) : IntMat2 :=
  !![1+(z-1)*x, z-2-(z-1)*x; x, 1-x]

def finiteRepresentativeInv (x z : ℤ) : IntMat2 :=
  !![1-x, -(z-2-(z-1)*x); -x, 1+(z-1)*x]

theorem finiteRepresentative_level {x : ℤ} (hx : (L : ℤ) ∣ x) (z : ℤ) :
    GammaOne L (finiteRepresentative x z) := by
  constructor
  · rw [finiteRepresentative, det_fin_two_of]
    ring
  · change (L : ℤ) ∣ 1+(z-1)*x-1
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right hx _
  · exact hx
  · change (L : ℤ) ∣ 1-x-1
    rw [sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr hx

private theorem matrix_eq {S : Type*} {a b c d a' b' c' d' : S}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by rw [ha,hb,hc,hd]

theorem finiteRepresentative_inverse (x z : ℤ) :
    finiteRepresentativeInv x z * finiteRepresentative x z = 1 := by
  rw [finiteRepresentativeInv, finiteRepresentative, Matrix.mul_fin_two, Matrix.one_fin_two]
  apply matrix_eq <;> ring

theorem finiteRepresentativeInv_level {x : ℤ} (hx : (L : ℤ) ∣ x) (z : ℤ) :
    GammaOne L (finiteRepresentativeInv x z) := by
  have h := finiteRepresentative_level hx z
  refine ⟨?_, h.bottom, dvd_neg.mpr h.lower, h.top⟩
  rw [finiteRepresentativeInv, det_fin_two_of]
  ring

def integralPoint (s : ℕ) (u : K → O) (b : K) : ℤ :=
  ((PadicInt.toZModPow s (u b)).val : ℤ)

/-- A family of integer matrices with the prescribed lower left entry. -/
def integralFamily (L s : ℕ) (u : K → O) : Option K → IntMat2
  | none => 1
  | some b => finiteRepresentative (lowerEntry L p s) (integralPoint s u b)

def integralInverse (L s : ℕ) (u : K → O) : Option K → IntMat2
  | none => 1
  | some b => finiteRepresentativeInv (lowerEntry L p s) (integralPoint s u b)

theorem integralFamily_level (L s : ℕ) (u : K → O) (b : Option K) :
    GammaOne L (integralFamily L s u b) := by
  cases b with
  | none => exact GammaOne.one L
  | some b => exact finiteRepresentative_level (dvd_mul_right _ _) _

theorem integralInverse_level (L s : ℕ) (u : K → O) (b : Option K) :
    GammaOne L (integralInverse L s u b) := by
  cases b with
  | none => exact GammaOne.one L
  | some b => exact finiteRepresentativeInv_level (dvd_mul_right _ _) _

theorem integralFamily_inverse (L s : ℕ) (u : K → O) (b : Option K) :
    integralInverse L s u b * integralFamily L s u b = 1 := by
  cases b with
  | none => exact Matrix.one_mul _
  | some b => exact finiteRepresentative_inverse _ _

theorem integralFamily_finite (s : ℕ) (u : K → O) (hpL : Nat.Coprime L p) (b : K) :
    ((integralFamily L s u (some b)).map (Int.castRingHom O)).map (PadicInt.toZModPow s) =
      !![PadicInt.toZModPow s (u b), -1; 1, 0] := by
  let f := (PadicInt.toZModPow (p := p) s).comp (Int.castRingHom O)
  have hx : f (lowerEntry L p s) = 1 := by
    rw [show f (lowerEntry L p s) = (lowerEntry L p s : ZMod (p^s)) by simp [f]]
    exact lowerEntry_mod s hpL
  have hz : f (integralPoint s u b) = PadicInt.toZModPow s (u b) := by
    rw [integralPoint, map_natCast, ZMod.natCast_zmod_val]
  change (finiteRepresentative (lowerEntry L p s) (integralPoint s u b)).map f = _
  rw [Matrix.eta_fin_two ((finiteRepresentative _ _).map f)]
  simp only [Matrix.map_apply, finiteRepresentative, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_add, map_mul, map_one, map_sub, map_ofNat, hx, hz]
  apply matrix_eq <;> ring

/-- These explicit representatives satisfy both the integral level
conditions above and the matrix comparison used in the local action. -/
theorem integralFamily_at (s : ℕ) (u : K → O) (hu : u 0 = 0) (hpL : Nat.Coprime L p) :
    RepresentativesAt s u
      (fun b => (integralFamily L s u b).map (Int.castRingHom O))
      (fun b => (integralInverse L s u b).map (Int.castRingHom O)) where
  zero := hu
  infinity := by
    rw [integralFamily, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  finite := integralFamily_finite s u hpL
  inverse b := by
    rw [← Matrix.map_mul, integralFamily_inverse, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Existence for arbitrary point lifts at the precision of either appendix. -/
theorem integral_representatives (s : ℕ) (u : K → O) (hu : u 0 = 0) (hpL : Nat.Coprime L p) :
    ∃ g ginv : Option K → IntMat2, g none = 1 ∧ ginv none = 1 ∧
      (∀ b, GammaOne L (g b)) ∧ (∀ b, ginv b * g b = 1) ∧
      RepresentativesAt s u (fun b => (g b).map (Int.castRingHom O))
        (fun b => (ginv b).map (Int.castRingHom O)) :=
  ⟨integralFamily L s u, integralInverse L s u, rfl, rfl, integralFamily_level L s u,
    integralFamily_inverse L s u, integralFamily_at s u hu hpL⟩

end PaperLean.LocalMatrix
