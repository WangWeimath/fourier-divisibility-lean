module

public import PaperLean.FiveVariables
public import PaperLean.FiveColumns
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Common denominators and the extra input column

For a finite input b, the numerator has the H coordinates in the
finite chart and their homogenization at infinity. Multiplying the
extra column by the geometric factor moves its denominator from the
large system to a denominator in the component variable.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {a Q n t : ℕ}

theorem numerator_finite (x : Low n → S) (c b : K) :
    numerator x (some c) b = (series (source _ x) (some b)).comp (C (rep c)-X) := by
  rw [series_source, Polynomial.sum_comp]
  simp only [numerator, den_finite, axis, one_pow, mul_one, mul_comp, C_comp,
    pow_comp, sub_comp, X_comp]

theorem numerator_top (x : Low n → S) (b : K) :
    numerator x none b = reflect (n-1) (series (source _ x) (some b)) := by
  rw [reflect_source]
  simp only [numerator, den_top, axis]

theorem numerator_combine (ht : t=1 ∨ t=2) (hQ : 0 < Q)
    (x : Low (length Q t) → S) (c : Point) (b : K) :
    numerator x c b = combine t c (fun r =>
      numerator (piece (separate source ht hQ x) r) c b) := by
  cases c with
  | some c =>
    rw [numerator_finite, join_series source ht hQ x (some b)]
    simp only [numerator_finite, combine, embed_comp, Polynomial.sum_comp, mul_comp,
      pow_comp, comp_assoc, sub_comp, C_comp, X_comp, localVariable, multiplier,
      sub_sub_cancel]
  | none =>
    rw [numerator_top, reflect_join source ht hQ x (some b)]
    simp only [combine, embed_comp, numerator_top, localVariable, multiplier]

/-- The geometric factor taking the denominator at X to the one at X^Q. -/
def extension (Q : ℕ) (c : Point) (b : K) : S[X] :=
  match c with
  | some c => ∑ r : Fin Q, C (rep b)^(Q-1-r.val) * (C (rep c)-X)^r.val
  | none => ∑ r : Fin Q, (C (rep b)*X)^(Q-1-r.val)

theorem den_extend (a : ℕ) (c : Point) (b : K) :
    den c b * extension (5^a) c b =
      (den c b).comp (localVariable (5^a) c) := by
  cases c with
  | some c =>
    rw [den_finite, extension, Fin.sum_univ_eq_sum_range
      (fun i => C (rep b)^(5^a-1-i) * (C (rep c)-X)^i), geometric (rep_power b)]
    rw [sub_comp, C_comp, sub_comp, C_comp, X_comp, localVariable, sub_sub_cancel]
  | none =>
    rw [den_top, extension, ← Equiv.sum_comp (Fin.revPerm (n := 5^a))
      (fun r : Fin (5^a) => (C (rep b)*X)^(5^a-1-r.val))]
    have h (i : Fin (5^a)) : 5^a-1-(Fin.revPerm i).val=i.val := by
      change 5^a-1-i.rev.val=i.val
      rw [Fin.val_rev]
      omega
    simp_rw [h]
    rw [Fin.sum_univ_eq_sum_range (fun i => (C (rep b)*X)^i), mul_geom_sum, mul_pow,
      teich_power (rep_power b), sub_comp, mul_comp, C_comp, X_comp, one_comp,
      localVariable]

theorem den_power (a : ℕ) (c : Point) (b : K) :
    den c b ^ (250*5^a) = (den c b).comp (localVariable (5^a) c) ^ 250 := by
  cases c with
  | some c =>
    rw [den_finite, sub_comp, C_comp, sub_comp, C_comp, X_comp, localVariable,
      sub_sub_cancel]
    exact (component_denominators (rep_teich b) (C (rep c)-X) a).1
  | none =>
    rw [den_top, sub_comp, mul_comp, C_comp, X_comp, one_comp, localVariable,
      ← neg_sub 1 (C (rep b)*X), ← neg_sub 1 (C (rep b)*X^(5^a)),
      (show Even (250*5^a) from Even.mul_right (by decide) _).neg_pow,
      (show Even 250 from by decide).neg_pow]
    exact (component_denominators (rep_teich b) X a).2

theorem extend_axis (ht : t=1 ∨ t=2) (Q : ℕ) (c : Point) (b : K) :
    extension Q c b * (axis c)^(length Q t) =
      ∑ r : Fin Q, multiplier t r c * (C (extra t r (some b)) *
        ((axis c).comp (localVariable Q c))^(len t r)) := by
  cases c with
  | some c =>
    simp only [extension, axis, one_pow, one_comp, mul_one, extra, multiplier, map_pow]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  | none =>
    rw [extension, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [axis, multiplier, extra, X_comp, localVariable, mul_pow, map_pow, mul_assoc,
      ← pow_add, mul_left_comm, ← pow_mul, ← pow_add, offset_extra ht, Nat.add_comm]

end PaperLean.Five.System
