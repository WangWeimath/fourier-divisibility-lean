module

public import PaperLean.FiveResponse
import Mathlib.Tactic.Ring

/-!
# The completion from the short component

In the second system the omitted coefficient of degree 249 at the
last component also contributes to the retained data of the other
components. The correction is supported on their last degrees.
Adding this correction to the reconstructed tail leaves a multiple
of X^n, which fixes both its sign and its normalization.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset Matrix
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {a Q n t : ℕ}
local notation "q" => (5^a)
local notation "N" => (length q t)

def last (hQ : 0 < Q) : Fin Q := ⟨Q-1, by omega⟩

abbrev Tail (Q : ℕ) := ComponentOmitted Q → ZMod 625

def tailPiece (v : Tail Q) (r : Fin Q) : Omitted → S := fun j => v ⟨r,j⟩

def tailPolys (t : ℕ) (c : Point) (v : Tail Q) (r : Fin Q) : S[X] :=
  X^(len t r) * series (tailPiece v r) c

/-- Only information from the first omitted row of the last
component is needed, and only at the finite points. -/
def correction (t : ℕ) (hQ : 0 < Q) : Tail Q →ₗ[S] (ComponentLow Q t → S) where
  toFun v x := match x.2.2 with
    | none => 0
    | some c =>
      if t=2 ∧ x.1.val+1 ≠ Q ∧ x.2.1.val=249 then
        (rep c)^(Q-1-x.1.val) * v ⟨last hQ,0,some c⟩ else 0
  map_add' v w := by
    funext ⟨r,i,c⟩
    cases c <;> simp only [Pi.add_apply] <;> first | rfl | split <;> simp [mul_add]
  map_smul' s v := by
    funext ⟨r,i,c⟩
    cases c <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
      simp [mul_left_comm]

theorem correction_support (t : ℕ) (hQ : 0 < Q) :
    CompletionSupport (LinearMap.toMatrix' (correction t hQ)) := by
  rintro ⟨r,j,c⟩ l
  rw [LinearMap.toMatrix'_apply]
  cases c with
  | none => exact fun h => (h rfl).elim
  | some c =>
    simp only [correction, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    split
    · rename_i h
      split
      · rename_i hl
        subst l
        exact fun _ => ⟨h.2.1,by simp [last,Nat.sub_add_cancel hQ]⟩
      · simp
    · simp

theorem correction_top (hQ : 0 < Q) (v : Tail Q) (r : Fin Q) :
    series (piece (correction t hQ v) r) none = 0 := by
  simp [series_sum, piece, correction]

theorem correction_finite (hQ : 0 < Q) (v : Tail Q) (r : Fin Q) (c : K) :
    series (piece (correction t hQ v) r) (some c) =
      if t=2 ∧ r.val+1 ≠ Q then
        C ((rep c)^(Q-1-r.val) * v ⟨last hQ,0,some c⟩) * X^249 else 0 := by
  rw [series_sum]
  split
  · rename_i h
    have hl : len t r = 250 := by rw [len_cases,ite_eq_right (by omega)]
    let j : Fin (len t r) := ⟨249,by omega⟩
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [piece, correction, h.1, h.2, j]
    · intro i _ hi
      have hne : i.val ≠ 249 := fun he => hi (Fin.ext he)
      simp [piece, correction, hne]
  · rename_i h
    exact sum_eq_zero fun i _ => by
      simp [piece, correction, show ¬ (t=2 ∧ r.val+1 ≠ Q ∧ i.val=249) by tauto]

private theorem first_coefficient (v : Tail Q) (r : Fin Q) (c : Point) (w : S[X]) :
    w ∣ (series (tailPiece v r) c).comp w - C (v ⟨r,0,c⟩) := by
  have he : X ∣ series (tailPiece v r) c - C (v ⟨r,0,c⟩) := by
    rw [X_dvd_iff, coeff_sub,coeff_C_zero,sub_eq_zero]
    exact series_coeff _ _ (0 : Fin 5)
  simpa only [coe_compRingHom, X_comp, sub_comp, C_comp] using map_dvd (compRingHom w) he

/-- At one finite point, each corrected component agrees modulo
X^D with its share of the single completion monomial. -/
theorem corrected_piece (t : ℕ) (v : Tail q) (r : Fin q) (c : K) :
    X^(250*q) ∣
      (tailPolys t (some c) v r +
        series (piece (correction t (q_pos a) v) r) (some c)).comp (localVariable q (some c)) -
        (if t=2 then C ((rep c)^(q-1-r.val) * v ⟨last (q_pos a),0,some c⟩) *
          (localVariable q (some c))^249 else 0) := by
  rw [← variable_power a (some c), tailPolys, correction_finite, add_comp, mul_comp, pow_comp,
    X_comp, len_cases]
  by_cases ht : t=2
  · by_cases hr : r.val+1=q
    · have her : r = last (q_pos a) := Fin.ext (by dsimp [last]; omega)
      rw [ite_eq_left ⟨ht,hr⟩, ite_eq_right (by tauto : ¬(t=2 ∧ r.val+1 ≠ q)),
        zero_comp,add_zero,ite_eq_left ht, show q-1-r.val=0 by omega, pow_zero, one_mul,
        mul_comm (C _), ← mul_sub, ← her, show 250 = 249+1 by rfl, pow_succ]
      exact mul_dvd_mul_left _ (first_coefficient v r _ _)
    · rw [ite_eq_right (by tauto : ¬(t=2 ∧ r.val+1=q)), ite_eq_left ⟨ht,hr⟩,
        mul_comp, C_comp, pow_comp, X_comp, ite_eq_left ht, add_sub_cancel_right]
      exact dvd_mul_right _ _
  · simp only [ht, false_and, ite_false, zero_comp, add_zero, sub_zero, dvd_mul_right]

theorem corrected_finite (ht : t=1 ∨ t=2) (v : Tail q) (c : K) :
    X^N ∣ combine t (some c) (tailPolys t (some c) v) +
      combine t (some c) (fun r => series (piece (correction t (q_pos a) v) r) (some c)) := by
  let u := v ⟨last (q_pos a),0,some c⟩
  let completionTerm := fun r : Fin q =>
    if t=2 then C ((rep c)^(q-1-r.val) * u) * (localVariable q (some c))^249 else 0
  let total := ∑ r : Fin q, multiplier t r (some c) * completionTerm r
  have htotal : X^N ∣ total := by
    rcases ht with ht | ht
    · simp [total,completionTerm, ht]
    · have hn : N = 250*q-1 := by rw [ht]; unfold length; have := q_pos a; omega
      have he : total = C u * (X : S[X])^N := by
        rw [hn, completion_sum a t c, Finset.mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [show completionTerm r = _ from ite_eq_left ht, map_mul]
        ring
      rw [he]
      exact dvd_mul_left _ _
  apply (dvd_sub_left htotal).mp
  rw [← combine_add, combine, show total = _ from rfl, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro r _
  rw [← mul_sub]
  apply dvd_mul_of_dvd_right
  have hn := length_eq ht (q_pos a)
  exact (pow_dvd_pow X (by omega : N ≤ 250*q)).trans (corrected_piece t v r c)

theorem corrected (ht : t=1 ∨ t=2) (v : Tail q) (c : Point) :
    X^N ∣ combine t c (tailPolys t c v) +
      combine t c (fun r => series (piece (correction t (q_pos a) v) r) c) := by
  cases c with
  | some c => exact corrected_finite ht v c
  | none =>
    rw [← combine_add,combine]
    apply Finset.dvd_sum
    intro r _
    rw [correction_top, add_zero, tailPolys, multiplier, localVariable, mul_comp,
      pow_comp, X_comp, ← mul_assoc, ← pow_mul, ← pow_add, offset_extra ht]
    exact dvd_mul_of_dvd_left (pow_dvd_pow X (Nat.le_add_right _ _)) _

end PaperLean.Five.System
