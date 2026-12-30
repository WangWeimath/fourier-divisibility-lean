module

public import PaperLean.CuspEdges
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orienting the cusp tree away from infinity

The larger endpoint of each edge determines that edge uniquely.
Conversely every cusp other than infinity occurs as a larger endpoint.
We use this fact to prove independence and spanning over the integers.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

namespace CuspTree


theorem Point.Neighbour.change {u v w : Point} (h : u.Neighbour w) (he : u.cusp = v.cusp) :
    v.Neighbour w := by
  unfold Point.Neighbour Point.area at *
  rcases Point.signs he with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy] at h
  · exact h
  · simp only [neg_mul] at h
    omega

variable (g : Level 4)

def tip : Point := if (start g).size < (finish g).size then finish g else start g

def foot : Point := if (start g).size < (finish g).size then start g else finish g

theorem ends : (tip g = finish g ∧ foot g = start g) ∨ (tip g = start g ∧ foot g = finish g) := by
  unfold tip foot
  split <;> simp

theorem falling : (foot g).size < (tip g).size := by
  unfold tip foot
  have hn := (adjacent g).distinct
  split <;> omega

theorem neighbours : (tip g).Neighbour (foot g) := by
  rcases ends g with ⟨ht,hf⟩|⟨ht,hf⟩ <;> rw [ht,hf]
  · exact (adjacent g).symm
  · exact adjacent g

theorem tip_ne : (tip g).cusp ≠ (foot g).cusp := by
  intro he
  have hs := congrArg size he
  rw [size_cusp,size_cusp] at hs
  exact (falling g).ne hs.symm

theorem tip_injective : Function.Injective (fun g => (tip g).cusp) := by
  intro g k he
  change (tip g).cusp = (tip k).cusp at he
  have hs := congrArg size he
  rw [size_cusp,size_cusp] at hs
  have hf := Point.lower_unique (neighbours g) ((neighbours k).change he.symm) (falling g)
    (show (foot k).size < (tip g).size by rw [hs]; exact falling k)
  rcases ends g with ⟨hg,hh⟩|⟨hg,hh⟩ <;> rcases ends k with ⟨hk,hi⟩|⟨hk,hi⟩ <;>
    rw [hg,hk] at he <;> rw [hh,hi] at hf
  · exact endpoints_injective hf he
  · exact False.elim (colour_diff k g he.symm)
  · exact False.elim (colour_diff g k he)
  · exact endpoints_injective he hf

theorem incoming (c : Cusp) (hc : c ≠ infinity) : ∃ g : Level 4, (tip g).cusp = c := by
  obtain ⟨u,rfl⟩ := Point.surj c
  obtain ⟨v,ha,hv⟩ := u.lower hc
  obtain ⟨g,he⟩ := edge_exists u v ha
  refine ⟨g,?_⟩
  rcases he with ⟨hs,hf⟩|⟨hs,hf⟩
  · have hh : (finish g).size < (start g).size := by
      rw [← size_cusp, ← size_cusp (start g),hf,hs,size_cusp,size_cusp]
      exact hv
    rw [tip, ite_eq_right (not_lt_of_ge hh.le)]
    exact hs
  · have hh : (start g).size < (finish g).size := by
      rw [← size_cusp, ← size_cusp (finish g),hf,hs,size_cusp,size_cusp]
      exact hv
    rw [tip, ite_eq_left hh]
    exact hf

end CuspTree

end PaperLean.Symbols
