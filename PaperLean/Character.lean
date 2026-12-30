module

public import PaperLean.Pairing
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# The quadratic character in the constant pairing

The integer Legendre symbol has values in {0, 1, -1}. We identify its
image modulo p² with the Teichmüller lift used in the pairing and
compute the finite and infinite weights with their original signs.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Pairing

variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ZMod (p^2)
local notation "π" => (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) :
    ZMod (p^2) →+* ZMod p)

theorem lift_neg_one (hp3 : 3 ≤ p) : lift (-1 : K) = (-1 : R) := by
  have hodd := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left (by omega))
  simpa only [Nat.zero_add, pow_one, map_neg, map_one, hodd.neg_one_pow] using
    (prime_power (-1 : R) 0).symm

/-- Euler's criterion followed by Teichmüller lifting, including zero. -/
theorem legendre_lift (hp3 : 3 ≤ p) (z : ℤ) :
    (legendreSym p z : R) = lift ((z : K)^((p-1)/2)) := by
  have hodd := hp.out.eq_two_or_odd
  rw [show (p-1)/2 = p/2 by omega, ← legendreSym.eq_pow]
  by_cases hz : (z : K) = 0
  · rw [(legendreSym.eq_zero_iff p z).mpr hz, Int.cast_zero, Int.cast_zero, lift,
      ZMod.val_zero, Nat.cast_zero, zero_pow hp.out.ne_zero]
  rcases legendreSym.eq_one_or_neg_one p hz with h|h
  · rw [h, Int.cast_one, Int.cast_one, lift_one]
  · rw [h, Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one, lift_neg_one hp3]

/-- The difference of representatives can be any lift of b-c.
We clear its P-th power in the finite off-diagonal coefficient. -/
theorem legendre_weight (hp3 : 3 ≤ p) (z : ℤ) (a : R)
    (ha : π a = (z : K)) (hz : (z : K) ≠ 0) (m : ℕ) :
    lift (((z : K)^((p+1)/2))⁻¹) * a^(p^(m+1)) = (legendreSym p z : R) := by
  have hodd := hp.out.eq_two_or_odd
  rw [legendre_lift hp3, ← ha]
  exact quadratic_weight (by omega) a (ha.symm ▸ hz) m

/-- The infinity row has an additional minus sign from the denominator. -/
theorem legendre_infinity (hp3 : 3 ≤ p) :
    -(legendreSym p (-1) : R) = (-1 : R)^((p+1)/2) := by
  have hodd := hp.out.eq_two_or_odd
  rw [legendre_lift hp3, Int.cast_neg, Int.cast_one, lift_pow, lift_neg_one hp3,
    show (p+1)/2 = (p-1)/2+1 by omega, pow_succ (-1 : R) ((p-1)/2), mul_neg_one]

/-- The inverse P-th power of any nonzero difference is independent of
the chosen lifts of the two points. -/
theorem inverse_power (a : R) (ha : π a ≠ 0) (m : ℕ) :
    lift ((π a)⁻¹) * a^(p^(m+1)) = 1 := by
  rw [prime_power a m, ← lift_mul, inv_mul_cancel₀ ha, lift_one]

/-- Constant finite coefficient of the twisted Taylor row, allowing
the diagonal by extension by zero. -/
theorem legendre_finite (hp3 : 3 ≤ p) (z : ℤ) :
    (legendreSym p z : R) * lift ((z : K)⁻¹) = lift (((z : K)^((p+1)/2))⁻¹) := by
  have hodd := hp.out.eq_two_or_odd
  rw [legendre_lift hp3, ← lift_mul]
  congr 1
  by_cases hz : (z : K) = 0
  · rw [hz, inv_zero, mul_zero, zero_pow (by omega : (p+1)/2 ≠ 0), inv_zero]
  apply mul_left_cancel₀ (pow_ne_zero ((p+1)/2) hz)
  rw [← mul_assoc, ← pow_add, show (p+1)/2+(p-1)/2 = p by omega, ZMod.pow_card,
    mul_inv_cancel₀ hz, mul_inv_cancel₀ (pow_ne_zero _ hz)]

/-- The full constant pairing, with the character in both original
positions and with the inverse denominators of the finite row. -/
theorem legendre_form (hp3 : 3 ≤ p) (u v : Points p) :
    (∑ c, u.1 c * ((∑ b, v.1 b *
      ((legendreSym p (↑b.val - ↑c.val) : R) * lift ((b-c)⁻¹))) + v.2)) +
      u.2 * (-(legendreSym p (-1) : R) * ∑ b, v.1 b) =
    form p ((p+1)/2) u v := by
  have h (b c : K) : (legendreSym p (↑b.val - ↑c.val) : R) * lift ((b-c)⁻¹) =
      lift (((b-c)^((p+1)/2))⁻¹) := by
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using
      legendre_finite hp3 (↑b.val - ↑c.val)
  simp only [h, legendre_infinity hp3]
  rfl

end PaperLean.Pairing
