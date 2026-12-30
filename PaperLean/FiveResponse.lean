module

public import PaperLean.FiveNumerators
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Reconstruction of the first n+5 output rows

The response of one finite input is compared after clearing one
common unit denominator. This proves a polynomial congruence in
each output chart, with the extra input included. Evaluating in
the quotient by X^(n+5) suffices for every coefficient used below.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {a Q t n : ℕ}
local notation "q" => (5^a)
local notation "N" => (length q t)

/-- Extra input to each of the component systems. -/
def distributed (t : ℕ) (z : Point → S) (r : Fin Q) (b : Point) := extra t r b * z b

theorem combine_add (t : ℕ) (c : Point) (f g : Fin Q → S[X]) :
    combine t c (fun r => f r + g r) = combine t c f + combine t c g := by
  simp only [combine, add_comp, mul_add, Finset.sum_add_distrib]

theorem response_diagonal (t : ℕ) (x : Low n → S) (z : Point → S) (c : Point) :
    response t x z c c = 0 := by simp [response, column]

theorem response_top (t : ℕ) (x : Low n → S) (z : Point → S) (c : K) :
    response t x z (some c) none =
      (series x none).comp (C (rep c)-X) + C (z none)*(C (rep c)-X)^n := by
  simp [response, column, series_sum, Polynomial.sum_comp, mul_comp, pow_comp]

theorem combine_top (ht : t=1 ∨ t=2) (hQ : 0 < Q)
    (x : Low (length Q t) → S) (z : Point → S) (c : K) :
    response t x z (some c) none =
      combine t (some c) (fun r =>
        response (componentType t r) (piece (separate source ht hQ x) r)
          (distributed t z r) (some c) none) := by
  have hl := join_series source ht hQ x none
  simp only [series_source_top] at hl
  have he := congrArg (fun f : S[X] => f.comp (C (rep c)-X)) (extra_top ht hQ)
  simp only [Polynomial.sum_comp, mul_comp, pow_comp, X_comp, C_comp] at he
  simp_rw [response_top]
  rw [combine_add, hl, he]
  congr 1
  · simp only [combine, multiplier, localVariable, Polynomial.sum_comp, mul_comp, embed_comp,
      pow_comp, comp_assoc, X_comp, sub_comp, C_comp, sub_sub_cancel]
  · rw [Finset.mul_sum, combine]
    refine sum_congr rfl fun r _ => ?_
    simp only [multiplier, distributed, map_mul, mul_comp, C_comp, pow_comp, localVariable,
      sub_comp, X_comp, sub_sub_cancel]
    ring

section Substitution

variable {R : Type*} [CommRing R] {F : S[X] →+* R}

theorem common_denominator (ht : t=1 ∨ t=2)
    (hF : F X ^ (N+5) = 0) (x : Low N → S) (z : Point → S)
    {c : Point} {b : K} (h : some b ≠ c) :
    F ((den c b).comp (localVariable q c))^251 * F (response t x z c (some b)) =
      F (C (characterAt c b)) *
        (F ((den c b).comp (localVariable q c)) * F (numerator x c b) +
         F (C (z (some b))) * F (extension q c b * (axis c)^N)) := by
  have hn := length_eq ht (q_pos a)
  have he : F ((den c b).comp (localVariable q c))^251 =
      F (extension q c b) * F (den c b)^(t+N) := by
    rw [show t+N = 250*q+1 by omega, pow_succ _ 250, pow_succ _ (250*q), ← map_pow,
      ← den_power a c b, map_pow, ← den_extend, map_mul]
    ring
  rw [he, mul_assoc, response_identity hF h (by omega), ← den_extend, map_mul, map_mul, map_pow]
  ring

theorem combine_response (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    (hF : F X ^ (N+5) = 0) (x : Low N → S) (z : Point → S) (c b : Point) :
    F (response t x z c b) =
      F (combine t c (fun r =>
        response (componentType t r) (piece (separate source ht (q_pos a) x) r)
          (distributed t z r) c b)) := by
  by_cases h : b=c
  · subst b
    simp [response_diagonal, combine]
  cases b with
  | none =>
    cases c with
    | none => exact (h rfl).elim
    | some c => rw [combine_top ht (q_pos a)]
  | some b =>
    let w := localVariable q c
    let G := F.comp (compRingHom w)
    let Xr := fun r => piece (separate source ht (q_pos a) x) r
    let Zr := distributed (Q := q) t z
    have hg (r : Fin q) : G X ^ (len t r+5) = 0 :=
      variable_substitution ht ha hF c r
    have hu : IsUnit (F ((den c b).comp w)) :=
      den_unit (hg ⟨0,q_pos a⟩) h
    have hr (r : Fin q) :
        F ((den c b).comp w)^251 *
            F ((response (componentType t r) (Xr r) (Zr r) c (some b)).comp w) =
          F (C (characterAt c b)) *
            (F ((den c b).comp w) * F ((numerator (Xr r) c b).comp w) +
              F (C (Zr r (some b))) * F ((axis c).comp w)^(len t r)) := by
      have ht' : 1 ≤ componentType t r := by unfold componentType; split <;> decide
      have he := response_identity (hg r) h ht' (Xr r) (Zr r)
      rw [Nat.add_comm, len_eq] at he
      simpa only [G, RingHom.comp_apply, coe_compRingHom, C_comp] using he
    apply (hu.pow 251).isRegular.left
    dsimp only [w]
    rw [common_denominator ht hF x z h, numerator_combine ht (q_pos a), extend_axis ht]
    simp only [combine, map_sum, map_mul, map_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    conv_rhs => rw [mul_left_comm, hr r]
    simp only [Xr, Zr, distributed, map_mul, w]
    ring

end Substitution

/-- Reconstructed outputs agree in every retained and omitted row. -/
theorem output_coeff (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    (x : Low N → S) (z : Point → S) (c : Point) {i : ℕ} (hi : i < N+5) :
    (output t x z c).coeff i =
      (combine t c (fun r =>
        output (componentType t r) (piece (separate source ht (q_pos a) x) r)
          (distributed t z r) c)).coeff i := by
  let I := Ideal.span ({(X : S[X])^(N+5)} : Set S[X])
  let F := Ideal.Quotient.mk I
  have hF : F X ^ (N+5) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he := congrArg (fun f : Point → S[X] ⧸ I => ∑ b, f b)
    (funext (combine_response ht ha hF x z c))
  have h : F (output t x z c) =
      F (combine t c (fun r =>
        output (componentType t r) (piece (separate source ht (q_pos a) x) r)
          (distributed t z r) c)) := by
    simp only [output, combine, Polynomial.sum_comp, Finset.mul_sum, map_sum] at he ⊢
    exact he.trans sum_comm
  have hd := Ideal.Quotient.eq.mp h
  rw [Ideal.mem_span_singleton] at hd
  exact sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp hd i hi)

end PaperLean.Five.System
