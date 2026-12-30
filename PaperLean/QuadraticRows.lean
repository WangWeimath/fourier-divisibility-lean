module

public import PaperLean.OriginalMoments
public import PaperLean.Character
public import PaperLean.Canonical
import Mathlib.Tactic.Ring

/-!
# Integral rows of the quadratic Taylor system

The constant terms are kept over the p-adic integers. The other terms
are divisible by p, and the reduction of the quotient depends only on
the residues of the points and weights. We treat one monomial in the
point label at a time.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Finite output at c, with point lifts u and twisted weights w. -/
def finiteRow (a n : ℕ) (u w : K → R) (v : K → R[X]) (top : R[X]) (c : K) : R[X] :=
  (top + ∑ b : K, C (w (b-c)) *
    Denominator.series a (u ((b-c)⁻¹)) (X-C (u c)) * v b) %ₘ (X-C (u c))^n

/-- Polynomial part at infinity, including the twisted sign σ. -/
def infinityRow (a : ℕ) (u : K → R) (σ : R) (v : K → R[X]) : R[X] :=
  (C σ * ∑ b : K, Denominator.infinitySeries a (u b) * v b) /ₘ X^(p^(a+1))

/-- Collect the terms of each shift before applying the row truncation. -/
private theorem collect_shifts (v t : K → K) (F : ℕ → K[X]) :
    (∑ b : K, C (v b) * ∑ i ∈ Icc 1 (p-1), C ((t b)^i / (i : K)) * F i) =
      ∑ i ∈ Icc 1 (p-1), C ((∑ b : K, v b * (t b)^i) / (i : K)) * F i := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv, sum_mul, map_sum, ← mul_assoc, ← map_mul]

private theorem finite_shifts (a d j : ℕ) (c : K) :
    (∑ b : K, C (b^j * ((b-c)^d)⁻¹) *
      ∑ i ∈ Icc 1 (p-1), C (((b-c)⁻¹)^i / (i : K)) * (X-C c)^(p^a*i)) =
        expand K (p^a) (TwistedShifts.finite d j c) := by
  rw [collect_shifts (fun b => b^j * ((b-c)^d)⁻¹) (fun b => (b-c)⁻¹)
    (fun i => (X-C c)^(p^a*i)), TwistedShifts.finite, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, expand_C, Graded.expand_center, Nat.mul_comm i]
  simp only [div_eq_mul_inv, pow_add, mul_inv, inv_pow, mul_assoc]

/-- Constant and divided terms of one input column at a finite point. -/
theorem finite_monomial (a n d j : ℕ) (u w : K → R) (c : K) (f : R[X])
    (hu : ∀ b, ρ (u b) = b) (hw : ∀ b, ρ (w b) = (b^d)⁻¹) (hf : f.degree < n) :
    ∃ E : R[X],
      finiteRow a n u w (fun b => C ((u b)^j) * f) (C (if j = d then 1 else 0) * f) c =
        C ((∑ b : K, (u b)^j * w (b-c)) + (if j = d then 1 else 0)) * f + C (p : R) * E ∧
      E.map ρ = Graded.cut n c (expand K (p^a) (TwistedShifts.finite d j c) * f.map ρ) := by
  choose E he hr using fun b : K =>
    Denominator.series_expansion a (u ((b-c)⁻¹)) (X-C (u c))
  simp only [hu, Polynomial.map_sub, Polynomial.map_X, map_C] at hr
  let D := (∑ b : K, C ((u b)^j * w (b-c)) * E b) * f
  have hsum : C (if j = d then 1 else 0) * f + ∑ b : K, C (w (b-c)) *
      Denominator.series a (u ((b-c)⁻¹)) (X-C (u c)) * (C ((u b)^j) * f) =
      C ((∑ b : K, (u b)^j * w (b-c)) + (if j = d then 1 else 0)) * f + C (p : R) * D := by
    unfold D
    rw [map_add, add_mul, add_comm (C (∑ b : K, (u b)^j * w (b-c)) * f), add_assoc,
      map_sum, sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [he, map_mul]
    ring
  have hmod : modByMonicHom ((X-C (u c))^n) f = f := by
    rw [modByMonicHom_apply, modByMonic_eq_self_iff ((monic_X_sub_C _).pow _),
      degree_pow, degree_X_sub_C]
    simpa using hf
  refine ⟨D %ₘ (X-C (u c))^n, ?_, ?_⟩
  · rw [finiteRow, hsum, ← modByMonicHom_apply, ← modByMonicHom_apply, map_add]
    simp only [← smul_eq_C_mul, map_smul, hmod]
  · rw [map_modByMonic ρ ((monic_X_sub_C _).pow _), Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, map_C, hu, Graded.cut]
    simp only [D, Polynomial.map_mul, Polynomial.map_sum, map_C, map_mul ρ, map_pow ρ,
      hu, hw, hr, finite_shifts]

private theorem infinity_shifts (a d j : ℕ) :
    (∑ b : K, C ((-1 : K)^d * b^j) *
      ∑ i ∈ Icc 1 (p-1), C (b^i / (i : K)) * X^(p^a*(p-i))) =
        expand K (p^a) (infinitySymbol p d j) := by
  rw [collect_shifts (fun b => (-1 : K)^d * b^j) (fun b => b)
    (fun i => X^(p^a*(p-i))), infinitySymbol, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, mul_sum]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- At infinity the polynomial part is taken after clearing the negative
powers. The degree of f is unrestricted. -/
theorem infinity_monomial (a d j : ℕ) (u : K → R) (σ : R) (f : R[X])
    (hu : ∀ b, ρ (u b) = b) (hs : ρ σ = (-1 : K)^d) :
    ∃ E : R[X],
      infinityRow a u σ (fun b => C ((u b)^j) * f) =
        C (σ * ∑ b : K, (u b)^j) * f + C (p : R) * E ∧
      E.map ρ = (expand K (p^a) (infinitySymbol p d j) * f.map ρ) /ₘ X^(p*p^a) := by
  choose E he hr using fun b : K => Denominator.infinity_expansion a (u b)
  simp only [hu] at hr
  let D := (∑ b : K, C (σ * (u b)^j) * E b) * f
  have hsum : C σ * (∑ b : K, Denominator.infinitySeries a (u b) * (C ((u b)^j) * f)) =
      X^(p^(a+1)) * (C (σ * ∑ b : K, (u b)^j) * f) + C (p : R) * D := by
    unfold D
    simp only [mul_sum, map_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [he, map_mul]
    ring
  refine ⟨D /ₘ X^(p^(a+1)), ?_, ?_⟩
  · rw [infinityRow, hsum, add_divByMonic, mul_divByMonic_cancel_left _ (monic_X_pow _)]
    simp only [← divByMonicHom_apply, ← smul_eq_C_mul, map_smul]
  · rw [map_divByMonic ρ (monic_X_pow _), Polynomial.map_pow, Polynomial.map_X, pow_succ' p a]
    simp only [D, Polynomial.map_mul, Polynomial.map_sum, map_C, map_mul ρ, map_pow ρ,
      hu, hs, hr, infinity_shifts]

end PaperLean.Twisted
