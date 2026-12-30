module

public import PaperLean.QuadraticRows
import Mathlib.Tactic.Abel

/-!
# The divided moment of one column

The shifts are computed modulo p, whereas the constant term needs the
point representatives and weights modulo p². Taking the moment before
division identifies the constant term with the second digit of the
bilinear pairing.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "S" => ZMod (p^2)
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
local notation "π" => (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) :
    ZMod (p^2) →+* ZMod p)

/-- Representatives of the points, reciprocal factors and infinity sign
at the precision of the constant pairing. -/
structure Weights (u w : K → R) (σ : R) (d : ℕ) : Prop where
  points : ∀ b, ρ₂ (u b) = Pairing.lift b
  reciprocal : ∀ b, ρ₂ (w b) = Pairing.lift ((b^d)⁻¹)
  sign : ρ₂ σ = (-1 : S)^d

namespace Weights

variable {u w : ZMod p → ℤ_[p]} {σ : ℤ_[p]} {d j k n a : ℕ}

theorem reduce_twice (z : R) : π (ρ₂ z) = ρ z := by
  have h : (p : R) ∣ z - ((ρ z).val : R) := by
    rw [← Connecting.zero_iff_dvd, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have h' := map_dvd (RingHom.comp π ρ₂) h
  rwa [map_natCast, ZMod.natCast_self, zero_dvd_iff, map_sub, map_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero, RingHom.comp_apply] at h'

theorem points_red (h : Weights u w σ d) (b : K) : ρ (u b) = b := by
  rw [← reduce_twice, h.points, Pairing.red_lift]

theorem reciprocal_red (h : Weights u w σ d) (b : K) : ρ (w b) = (b^d)⁻¹ := by
  rw [← reduce_twice, h.reciprocal, Pairing.red_lift]

theorem sign_red (h : Weights u w σ d) : ρ σ = (-1 : K)^d := by
  rw [← reduce_twice, h.sign, map_pow, map_neg, map_one]

/-- The constant numerator is divisible by p, and its quotient reduces
to the digit of the corresponding entry of the pairing. -/
private theorem divided_constant (h : Weights u w σ d) (hd₀ : 0 < d) (hd : d < p-1)
    (hk : k ≤ d) (j : ℕ) :
    ∃ t : R,
      (∑ c : K, (u c)^k * ((∑ b : K, (u b)^j * w (b-c)) + (if j = d then 1 else 0))) +
        (if k = d then 1 else 0) * (σ * ∑ b : K, (u b)^j) = (p : R) * t ∧
      ρ t = Pairing.digit (Pairing.entry p d k j) := by
  let z := (∑ c : K, (u c)^k * ((∑ b : K, (u b)^j * w (b-c)) + (if j = d then 1 else 0))) +
    (if k = d then 1 else 0) * (σ * ∑ b : K, (u b)^j)
  have hz : ρ₂ z = Pairing.entry p d k j := by
    simp only [z, Pairing.entry, Pairing.form, Pairing.basisPt, LinearMap.mk₂_apply,
      map_add, map_mul, map_pow, map_sum, apply_ite (ρ₂), map_one, map_zero,
      h.points, h.reciprocal, h.sign]
  have hdvd : (p : R) ∣ z := by
    rw [← Connecting.zero_iff_dvd, ← reduce_twice, hz, Pairing.entry_divided hd₀ hd hk,
      map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, ht, ?_⟩
  rw [← reduce_twice]
  apply (Pairing.digit_of_mul (ρ₂ t) _).symm
  rw [← hz, ht, map_mul, map_natCast]

/-- Taking the k-th moment of the divided rows recovers the full
polynomial column, with its constant term and both families of shifts. -/
theorem monomial (h : Weights u w σ d) (hd₀ : 0 < d) (hd : d < p-1)
    (_hj : j ≤ d) (hk : k ≤ d) {f : R[X]} (hf : f.degree < n)
    {Y : K → R[X]} {Z : R[X]}
    (hY : ∀ c, C (p : R) * Y c =
      finiteRow a n u w (fun b => C ((u b)^j) * f) (C (if j = d then 1 else 0) * f) c)
    (hZ : C (p : R) * Z = infinityRow a u σ (fun b => C ((u b)^j) * f)) :
    (∑ c : K, C (c^k) * (Y c).map ρ) + (if k = d then Z.map ρ else 0) =
      polynomialColumn (p^a) n d j k (f.map ρ) := by
  choose E he hr using fun c : K =>
    finite_monomial a n d j u w c f h.points_red h.reciprocal_red hf
  obtain ⟨F, hF, hs⟩ := infinity_monomial a d j u σ f h.points_red h.sign_red
  obtain ⟨t, ht, htred⟩ := h.divided_constant hd₀ hd hk j
  have hm : (∑ c : K, C ((u c)^k) * (Y c - E c)) +
      C (if k = d then 1 else 0) * (Z - F) = C t * f := by
    apply mul_left_cancel₀ (show (C (p : R) : R[X]) ≠ 0 by
      simp [(Fact.out (p := p.Prime)).ne_zero])
    rw [mul_add, mul_sum, ← mul_assoc _ (C t), ← map_mul, ← ht, map_add, map_sum, add_mul,
      sum_mul]
    congr 1
    · refine sum_congr rfl fun c _ => ?_
      rw [mul_left_comm, mul_sub, hY, he, add_sub_cancel_right, map_mul, mul_assoc]
    · rw [mul_left_comm, mul_sub, hZ, hF, add_sub_cancel_right, ← mul_assoc, ← map_mul]
  have hred := congrArg (Polynomial.map ρ) hm
  simp only [Polynomial.map_sum, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    map_C, map_pow ρ, h.points_red, htred, hr, hs, mul_sub, sum_sub_distrib] at hred
  rw [polynomialColumn, ← sub_eq_iff_eq_add]
  by_cases hkd : k = d
  · simp only [ite_eq_left hkd, map_one, one_mul] at hred ⊢
    rw [← hred]
    abel
  · simp only [ite_eq_right hkd, map_zero, zero_mul, sub_zero, add_zero] at hred ⊢
    exact hred

end Weights
end PaperLean.Twisted
