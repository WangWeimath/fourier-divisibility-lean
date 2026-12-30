module

public import PaperLean.QuadraticDigit
public import PaperLean.LocalMatrix

/-!
# Teichmüller representatives and the Legendre twist in equation model

All entries are over the p-adic integers. The point representatives
are the least nonnegative representatives of the Teichmüller lifts
modulo p². The character takes its integer values 0 and ±1.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Twisted
variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "S" => ZMod (p^2)
local notation "D" => ((p+1)/2)
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

/-- Teichmüller points at the precision needed in B.2. -/
def teich (x : K) : R := ((Pairing.lift x).val : R)

def chi (x : K) : R := (legendreSym p (x.val : ℤ) : R)

def weight (x : K) : R := teich ((x^D)⁻¹)

/-- The quadratic block of Appendix B.1 at a power truncation. -/
def Tchi (p r n t : ℕ) [Fact p.Prime] : Untwisted.Square p r n :=
  block teich chi t r n

theorem teich_sq (x : K) : ρ₂ (teich x) = Pairing.lift x := by
  rw [teich, map_natCast, ZMod.natCast_zmod_val]

theorem chi_sq (hp5 : 5 ≤ p) (x : K) : ρ₂ (chi x) = Pairing.lift (x^((p-1)/2)) := by
  rw [chi, map_intCast, Pairing.legendre_lift (by omega), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem chi_red (hp5 : 5 ≤ p) (x : K) : ρ (chi x) = x^((p-1)/2) := by
  rw [← Weights.reduce_twice, chi_sq hp5, Pairing.red_lift]

theorem weights (hp5 : 5 ≤ p) : Weights teich weight (-chi (-1 : K)) D where
  points := teich_sq
  reciprocal _ := teich_sq _
  sign := by
    rw [map_neg, chi_sq hp5, Pairing.lift_pow, Pairing.lift_neg_one (by omega),
      show D = (p-1)/2+1 by omega, pow_succ (-1 : S) ((p-1)/2), mul_neg_one]

theorem weight_zero (hp5 : 5 ≤ p) : weight (0 : K) = 0 := by
  simp [weight, teich, Pairing.lift, zero_pow (by omega : D ≠ 0), zero_pow hp.out.ne_zero]

/-- The weight is the character times the true reciprocal power,
even though the difference of the Teichmüller lifts need not itself be
Teichmüller. -/
theorem weight_sq (hp5 : 5 ≤ p) (a : ℕ) (b c : K) (hbc : b ≠ c) :
    ρ₂ (weight (b-c)) =
      ρ₂ (chi (b-c) * (Ring.inverse (teich b-teich c))^(p^(a+1))) := by
  have hr := inverse_red (weights hp5).points_red hbc
  rw [weight, teich_sq, map_mul, chi_sq hp5, map_pow, Pairing.prime_power,
    Weights.reduce_twice, hr, ← Pairing.lift_mul]
  have hodd := hp.out.eq_two_or_odd
  congr 1
  have hx := sub_ne_zero.mpr hbc
  apply mul_left_cancel₀ (pow_ne_zero D hx)
  rw [mul_inv_cancel₀ (pow_ne_zero D hx), ← mul_assoc, ← pow_add,
    show D+(p-1)/2 = p by omega, ZMod.pow_card, mul_inv_cancel₀ hx]

end PaperLean.LocalMatrix
