module

public import PaperLean.FiveCharts

/-!
# Substitution at the four-digit precision

The component variable has order at least five. Its 250th power
is exactly X^D. These identities account for all five omitted rows
and isolate the sole correction in the short component.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {a Q t : ℕ}
local notation "q" => (5^a)

theorem rep_power (b : K) : (C (rep b) : S[X])^5 = C (rep b) := by
  rw [← map_pow,rep_teich]

theorem q_pos (a : ℕ) : 0 < 5^a := pow_pos (by decide) _

theorem q_large (ha : 4 ≤ a) : 625 ≤ 5^a :=
  Nat.pow_le_pow_right (by decide : 0 < 5) ha

theorem variable_power (a : ℕ) (c : Point) :
    (localVariable (5^a) c)^250 = X^(250*5^a) := by
  cases c with
  | none => rw [localVariable, ← pow_mul, Nat.mul_comm]
  | some c =>
    have h := (component_denominators (rep_teich c) (C (rep c)-X) a).1
    rw [sub_sub_cancel] at h
    exact h.symm

theorem variable_order (ha : 4 ≤ a) (c : Point) :
    X^5 ∣ localVariable (5^a) c := by
  cases c with
  | none =>
    rw [localVariable]
    exact pow_dvd_pow X (le_trans (by decide) (q_large ha))
  | some c =>
    have hz : (625 : S[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : S →+* S[X])
        (by decide : (625 : S) = 0)
    have hd := fifth_dvd hz (C (rep c)) (C (rep c)-X)
      (pow_dvd_pow (5 : ℕ) ha)
    rw [sub_sub_cancel, teich_power (rep_power c)] at hd
    exact hd

theorem variable_cut (ht : t = 1 ∨ t = 2) (ha : 4 ≤ a) (c : Point) (r : Fin q) :
    X^(length q t+5) ∣ (localVariable q c)^(len t r+5) := by
  have hl := len_bounds t r
  have hn := length_eq ht (q_pos a)
  apply dvd_trans (pow_dvd_pow X (by omega : length q t+5 ≤ 250*q+5))
  rw [pow_add, ← variable_power a c, show len t r+5 = 250+(len t r+5-250) by omega, pow_add]
  exact mul_dvd_mul_left _ ((variable_order ha c).trans (dvd_pow_self _ (by omega)))

theorem variable_substitution {R : Type*} [CommRing R] {F : S[X] →+* R}
    (ht : t = 1 ∨ t = 2) (ha : 4 ≤ a)
    (hF : F X ^ (length q t+5) = 0) (c : Point) (r : Fin q) :
    (F.comp (compRingHom (localVariable q c))) X ^ (len t r+5) = 0 := by
  have he := map_dvd F (variable_cut ht ha c r)
  rw [map_pow, hF, zero_dvd_iff, map_pow] at he
  simpa only [RingHom.comp_apply, coe_compRingHom, X_comp] using he

theorem completion_sum (a : ℕ) (t : ℕ) (c : K) :
    (X : S[X])^(250*5^a-1) =
      ∑ r : Fin (5^a), multiplier t r (some c) *
        (C ((rep c)^(5^a-1-r.val)) * (localVariable (5^a) (some c))^249) := by
  have he := congrArg (fun f : S[X] => f.comp (C (rep c)-X)) (completion (rep_teich c) a)
  simp only [extraNumerator, embed_comp, expand_eq_comp_X_pow, pow_comp, mul_comp, Polynomial.sum_comp, C_comp,
    sub_comp, X_comp, sub_sub_cancel, sum_mul] at he
  rw [he]
  exact sum_congr rfl fun r _ => mul_assoc _ _ _

/-- Distribute the first extra input. The finite points use the
geometric numerator. At infinity exactly one component is used. -/
def extra (t : ℕ) (r : Fin Q) (b : Point) : S :=
  match b with
  | some b => (rep b)^(Q-1-r.val)
  | none => if (t=1 ∧ r.val=0) ∨ (t=2 ∧ r.val+1=Q) then 1 else 0

theorem extra_top (ht : t = 1 ∨ t = 2) (hQ : 0 < Q) :
    (X : S[X])^(length Q t) =
      ∑ r : Fin Q, X^r.val * C (extra t r none) * (X^Q)^(len t r) := by
  rcases ht with rfl|rfl
  · let r : Fin Q := ⟨0,hQ⟩
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · have h : length Q 1 = 250*Q := by unfold length; omega
      simp [extra, r, len_cases, h, ← pow_mul, Nat.mul_comm Q 250]
    · intro i _ hi
      have h : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [extra,h]
  · let r : Fin Q := ⟨Q-1,by omega⟩
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · have h : length Q 2 = 250*Q-1 := by unfold length; omega
      have he : r.val+1=Q := by dsimp [r]; omega
      rw [extra, ite_eq_left (Or.inr ⟨rfl,he⟩), map_one, mul_one, len_cases,
        ite_eq_left ⟨rfl,he⟩, ← pow_mul, ← pow_add, Nat.mul_comm Q, h]
      congr 1
      omega
    · intro i _ hi
      have h : i.val+1 ≠ Q := fun h => hi (Fin.ext (by dsimp [r]; omega))
      simp [extra,h]

end PaperLean.Five.System
