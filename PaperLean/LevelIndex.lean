module

public import PaperLean.FourFrame
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic.Ring

/-!
# The index of the level-four subgroup

The six left cosets are distinguished by their first columns
modulo four up to a unit. We use the congruence subgroup of
SL(2,ℤ) from Mathlib.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix CongruenceSubgroup

open scoped MatrixGroups

namespace LevelIndex


local notation "G" => SL(2, ℤ)
local notation "R" => ZMod 4

/-- A left coset test that works at every level. -/
theorem same {L : ℕ} (a b : G) :
    (a : G ⧸ Gamma0 L) = b ↔
      (a 0 0 : ZMod L)*b 1 0 - (a 1 0 : ZMod L)*b 0 0 = 0 := by
  rw [QuotientGroup.eq,Gamma0_mem]
  change (((a.val.adjugate*b.val) 1 0 : ℤ) : ZMod L) = 0 ↔ _
  rw [adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [Int.cast_add,Int.cast_mul]
  change (↑(-a 1 0 : ℤ) : ZMod L)*b 0 0 + (a 0 0 : ZMod L)*b 1 0 = 0 ↔ _
  rw [Int.cast_neg,neg_mul,add_comm,← sub_eq_add_neg]

def reps : Fin 6 → G :=
  ![⟨!![1,0;0,1],by norm_num [det_fin_two]⟩, ⟨!![1,0;1,1],by norm_num [det_fin_two]⟩,
    ⟨!![1,0;2,1],by norm_num [det_fin_two]⟩, ⟨!![1,0;3,1],by norm_num [det_fin_two]⟩,
    ⟨!![0,-1;1,0],by norm_num [det_fin_two]⟩, ⟨!![2,-1;1,0],by norm_num [det_fin_two]⟩]

def columns : Fin 6 → R × R := ![(1,0),(1,1),(1,2),(1,3),(0,1),(2,1)]

theorem first (i : Fin 6) :
    ((reps i 0 0 : R),(reps i 1 0 : R)) = columns i := by fin_cases i <;> decide

def coset (i : Fin 6) : G ⧸ Gamma0 4 := reps i

theorem inj : Function.Injective coset := by
  intro i j h
  rw [coset,coset,same] at h
  have ha : ∀ m n : Fin 6, (columns m).1*(columns n).2 - (columns m).2*(columns n).1 = 0 →
      m=n := by decide
  apply ha
  rw [← first,← first]
  exact h

theorem surj : Function.Surjective coset := by
  intro x
  induction x using QuotientGroup.induction_on with
  | _ a =>
    have ha : ∀ x y : R, ¬ (2*x=0 ∧ 2*y=0) →
        ∃ i : Fin 6, (columns i).1*y - (columns i).2*x = 0 := by decide
    have ht : ¬ (2*(a 0 0 : R)=0 ∧ 2*(a 1 0 : R)=0) := by
      rintro ⟨h₁,h₂⟩
      have hd := a.property
      rw [det_fin_two] at hd
      have he := congrArg (Int.castRingHom R) hd
      change (↑(a 0 0*a 1 1-a 0 1*a 1 0) : R) = (↑(1 : ℤ) : R) at he
      rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_one] at he
      apply (by decide : (2 : R) ≠ 0)
      calc
        (2 : R) = 2*((a 0 0 : R)*a 1 1 - (a 0 1 : R)*a 1 0) := by rw [he,mul_one]
        _ = 2*(a 0 0 : R)*a 1 1 - 2*(a 1 0 : R)*a 0 1 := by ring
        _ = 0 := by rw [h₁,h₂]; ring
    obtain ⟨i,hi⟩ := ha _ _ ht
    refine ⟨i,?_⟩
    rw [coset,same]
    rw [← first] at hi
    exact hi

theorem index_four : (Gamma0 4).index = 6 := by
  let e := Equiv.ofBijective coset ⟨inj,surj⟩
  rw [Subgroup.index_eq_card,← Nat.card_congr e,Nat.card_fin]

end LevelIndex

end PaperLean.Symbols
