module

public import PaperLean.FiveInterleave
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring

/-!
# The finite and infinity charts under interleaving

The affine coordinates use w = c - (c-X)^Q. At infinity reversal
of the full degree range introduces a shift that depends on the
length of the individual component.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Matrix Polynomial Finset
open PaperLean.Coordinates (poly poly_sum substitute substitute_poly)
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {Q n t : ℕ}

theorem reflect_sum {ι : Type*} (s : Finset ι) (f : ι → S[X]) (m : ℕ) :
    reflect m (∑ i ∈ s, f i) = ∑ i ∈ s, reflect m (f i) := by
  ext j
  simp only [coeff_reflect,finsetSum_coeff]

theorem reflect_embed (ht : t = 1 ∨ t = 2) (r : Fin Q)
    (x : Low (len t r) → S) (b : Point) :
    reflect (length Q t-1) (embed Q r.val (series x b)) =
      embed Q (offset t r) (reflect (len t r-1) (series x b)) := by
  rw [series_sum]
  change reflect _ (X^r.val * expand S Q _) = X^_ * expand S Q _
  rw [map_sum, Finset.mul_sum, reflect_sum, reflect_sum, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := (component_bound ht r j.val).mpr j.isLt
  have he := offset_eq ht r
  have hk := Nat.mul_le_mul_right Q (show j.val ≤ len t r-1 by omega)
  rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, mul_left_comm,
    ← pow_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
    revAt_le (show j.val ≤ len t r-1 by omega), map_mul, expand_C, map_pow, expand_X,
    ← pow_mul, mul_left_comm _ (C _), ← pow_add,
    Nat.mul_comm Q j.val, revAt_le (by omega : r.val+j.val*Q ≤ length Q t-1)]
  rw [Nat.mul_comm Q, Nat.sub_mul (len t r - 1) j.val]
  congr 2
  omega

theorem reflect_join (f : Adaptation) (ht : t = 1 ∨ t = 2) (hQ : 0 < Q)
    (x : Low (length Q t) → S) (b : Point) :
    reflect (length Q t-1) (series (f _ x) b) =
      ∑ r : Fin Q, embed Q (offset t r)
        (reflect (len t r-1) (series (f _ (piece (separate f ht hQ x) r)) b)) := by
  rw [join_series f ht hQ x b, reflect_sum]
  exact sum_congr rfl fun r _ => reflect_embed ht r _ _

theorem series_source (x : Low n → S) (b : K) :
    series (source n x) (some b) =
      ∑ j : Fin n, C (x (j,some b)) * (C (rep b)-X)^j.rev.val := by
  change poly (substitute (rep b) n
    (PaperLean.Coordinates.reverse S n (fun j => x (j,some b)))) = _
  rw [substitute_poly, poly_sum, Polynomial.sum_comp]
  rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j : Fin n =>
    C (x (j,some b)) * (C (rep b)-X)^j.rev.val)]
  refine sum_congr rfl fun j _ => ?_
  simp [PaperLean.Coordinates.reverse, mul_comp, pow_comp]

theorem series_source_top (x : Low n → S) :
    series (source n x) none = series x none := rfl

private theorem reflect_power (k : ℕ) (b : S) :
    reflect k ((C b-X)^k) = (C b * X-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : (C b-X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
    have hp : ((C b-X)^k).natDegree ≤ k :=
      natDegree_pow_le.trans (by simpa [mul_comm] using Nat.mul_le_mul_right k hd)
    rw [pow_succ, reflect_mul _ _ hp hd, ih, reflect_sub, reflect_C, pow_one, reflect_one_X,
      pow_succ]

theorem reflect_source (x : Low n → S) (b : K) :
    reflect (n-1) (series (source n x) (some b)) =
      ∑ j : Fin n, C (x (j,some b)) * X^j.val * (C (rep b)*X-1)^j.rev.val := by
  rw [series_source, reflect_sum]
  refine sum_congr rfl fun j _ => ?_
  have hd : (C (rep b)-X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have hp : ((C (rep b)-X)^j.rev.val).natDegree ≤ j.rev.val :=
    natDegree_pow_le.trans (by simpa [mul_comm] using Nat.mul_le_mul_right j.rev.val hd)
  have h : n-1=j.val+j.rev.val := by simp only [Fin.val_rev]; omega
  rw [h, reflect_mul _ _ (show (C (x (j,some b))).natDegree ≤ j.val by simp) hp,
    reflect_C, reflect_power]

theorem series_target (x : Low n → S) (c : K) :
    series (target n x) (some c) = (series x (some c)).comp (C (rep c)-X) := by
  exact substitute_poly (rep c) (fun j => x (j,some c))

theorem reflect_target (x : Low n → S) :
    reflect (n-1) (series (target n x) none) = series x none := by
  rw [series_sum, reflect_sum, series_sum]
  rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j : Fin n => C (x (j,none)) * X^j.val)]
  refine sum_congr rfl fun j _ => ?_
  rw [reflect_C_mul_X_pow, revAt_le (by omega : j.val ≤ n-1)]
  change C (x (j.rev,none)) * X^(n-1-j.val) = C (x (j.rev,none)) * X^j.rev.val
  rw [Fin.val_rev]
  congr 2
  omega

def localVariable (Q : ℕ) (c : Point) : S[X] :=
  match c with
  | some b => C (rep b) - (C (rep b)-X)^Q
  | none => X^Q

def multiplier (t : ℕ) (r : Fin Q) (c : Point) : S[X] :=
  match c with
  | some b => (C (rep b)-X)^r.val
  | none => X^(offset t r)

def combine (t : ℕ) (c : Point) (f : Fin Q → S[X]) : S[X] :=
  ∑ r : Fin Q, multiplier t r c * (f r).comp (localVariable Q c)

theorem embed_comp (Q i : ℕ) (f : S[X]) :
    embed Q i f = X^i * f.comp (X^Q) := by
  change X^i * expand S Q f = _
  rfl

/-- The component outputs reassemble in the original expansion variable. -/
theorem target_combine (ht : t = 1 ∨ t = 2) (hQ : 0 < Q)
    (x : Low (length Q t) → S) (c : Point) :
    series x c = combine t c (fun r => series (piece (separate target ht hQ x) r) c) := by
  cases c with
  | none =>
    have he := reflect_join target ht hQ x none
    simp only [reflect_target, embed_comp] at he
    exact he
  | some c =>
    have he := congrArg (fun g : S[X] => g.comp (C (rep c)-X))
      (join_series target ht hQ x (some c))
    simp only [series_target, embed_comp, Polynomial.sum_comp, mul_comp, pow_comp, comp_assoc,
      X_comp, sub_comp, C_comp, sub_sub_cancel, comp_X] at he
    exact he

end PaperLean.Five.System
