module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Appendix B.3. Denominators for D = 250 Q in characteristic 625

All identities are over the nonreduced coefficient ring. No cancellation
of a nonunit scalar or division by a polynomial is used.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Five

open Polynomial Finset
local notation "S" => ZMod 625

section
variable {R : Type*} [CommRing R]

private theorem fifth {a b t : R} (h : 5*t ∣ a-b) : 5*(5*t) ∣ a^5-b^5 := by
  obtain ⟨z,hz⟩ := h
  rw [sub_eq_iff_eq_add'.mp hz]
  refine ⟨b^4*z + 10*t*z^2*b^3 + 50*t^2*z^3*b^2 + 125*t^3*z^4*b + 125*t^4*z^5, ?_⟩
  ring

private theorem pow125 {a b : R} (h625 : (625 : R) = 0) (h : 5 ∣ a-b) :
    a^125 = b^125 := by
  have h₀ : 5*(1 : R) ∣ a-b := by simpa
  have he := fifth (fifth (fifth h₀))
  rw [show (5 : R)*(5*(5*(5*1))) = 625 by norm_num, h625, zero_dvd_iff,
    sub_eq_zero, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at he
  exact he

private theorem pow_step (h625 : (625 : R) = 0) (x y : R) :
    (x-y)^(5*125) = (x^5-y^5)^125 := by
  rw [pow_mul]
  apply pow125 h625
  exact ⟨-x^4*y + 2*x^3*y^2 - 2*x^2*y^3 + x*y^4, by ring⟩

theorem denominator_power (h625 : (625 : R) = 0) (x y : R) (a : ℕ) :
    (x-y)^(250*5^a) = (x^(5^a)-y^(5^a))^250 := by
  induction a generalizing x y with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', show 250*(5*5^a) = (5*125)*(2*5^a) by ring,
      pow_mul (x-y), pow_step h625, ← pow_mul, show 125*(2*5^a) = 250*5^a by ring,
      ih, pow_mul x, pow_mul y]

theorem fifth_dvd (h625 : (625 : R) = 0) (x y : R) {Q : ℕ} (hQ : 625 ∣ Q) :
    (x-y)^5 ∣ x^Q-y^Q := by
  have he : (x^5)^125 = (y^5+(x-y)^5)^125 := by
    apply pow125 h625
    exact ⟨x^4*y - 2*x^3*y^2 + 2*x^2*y^3 - x*y^4, by ring⟩
  obtain ⟨m,rfl⟩ := hQ
  rw [pow_mul x, pow_mul y]
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow (x^625) (y^625) m)
  rw [show (625 : ℕ) = 5*125 by decide, pow_mul, pow_mul, he]
  have hv := sub_dvd_pow_sub_pow (y^5+(x-y)^5) (y^5) 125
  rw [show y^5+(x-y)^5-y^5=(x-y)^5 by ring] at hv
  exact hv

theorem teich_power {b : R} (hb : b^5 = b) (a : ℕ) : b^(5^a) = b := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, ih, hb]

/-- The reciprocal identity with both denominators cleared. -/
theorem geometric {b : R} (hb : b^5 = b) (x : R) (a : ℕ) :
    (b-x) * (∑ i ∈ range (5^a), b^(5^a-1-i) * x^i) = b-x^(5^a) := by
  have h := geom_sum₂_mul x b (5^a)
  rw [teich_power hb] at h
  simp_rw [mul_comm (b^_) (x^_)]
  rw [mul_comm, ← neg_sub x b, mul_neg, h, neg_sub]

end

private theorem zero625 : (625 : S[X]) = 0 := by
  have h : (625 : S) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (C : S →+* S[X]) h

theorem component_denominators {b : S} (hb : b^5 = b) (x : S[X]) (a : ℕ) :
    (C b-x)^(250*5^a) = (C b-x^(5^a))^250 ∧
    (1-C b*x)^(250*5^a) = (1-C b*x^(5^a))^250 := by
  have hb' : (C b : S[X])^5 = C b := by rw [← map_pow, hb]
  constructor
  · rw [denominator_power zero625, teich_power hb']
  · rw [denominator_power zero625, one_pow, mul_pow, teich_power hb']

theorem terminal_powers {b : S} (hb : b^5 = b) {a : ℕ} (ha : 4 ≤ a) :
    (X-C b)^5 ∣ (X : S[X])^(5^a)-C b ∧
    ((X : S[X])^(5^a)-C b)^249 ∣ (X-C b)^(250*5^a-5) := by
  have hb' : (C b : S[X])^5 = C b := by rw [← map_pow, hb]
  have h := fifth_dvd zero625 X (C b) (Q := 5^a) (pow_dvd_pow (5 : ℕ) ha)
  rw [teich_power hb'] at h
  refine ⟨h, ?_⟩
  obtain ⟨T,hT⟩ := h
  refine ⟨T, ?_⟩
  apply ((monic_X_sub_C b).pow 5).isRegular.left
  dsimp only
  have hpos : 0 < (5:ℕ)^a := by positivity
  rw [← pow_add, Nat.add_sub_of_le (by omega : 5 ≤ 250 * 5^a),
    denominator_power zero625, teich_power hb', ← mul_assoc, mul_comm ((X-C b)^5),
    mul_assoc, ← hT, ← pow_succ]

end PaperLean.Five
