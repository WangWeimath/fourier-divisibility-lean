module

public import PaperLean.CuspTree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A basis of degree-zero divisors from the cusp tree

In a finite linear relation, take the farthest tip in the support.
Only its own edge contributes there. For spanning, repeatedly move
a cusp to the foot of its edge and use descent of the squared norm.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

namespace CuspTree


def diff (c e : Cusp) : Divisor :=
  ⟨Finsupp.single c 1 - Finsupp.single e 1,by
    simp [LinearMap.mem_ker,augmentation]⟩

def atCusp (c : Cusp) : Divisor →ₗ[ℤ] ℤ := (Finsupp.lapply c).comp Divisor.subtype

def edge (g : Level 4) := diff (start g).cusp (finish g).cusp

theorem edge_sign (g : Level 4) :
    edge g = diff (tip g).cusp (foot g).cusp ∨ edge g = -diff (tip g).cusp (foot g).cusp := by
  rcases ends g with ⟨ht,hf⟩|⟨ht,hf⟩ <;> rw [ht,hf]
  · right
    apply Subtype.ext
    exact (neg_sub _ _).symm
  · exact Or.inl rfl

theorem tip_value (g : Level 4) : atCusp (tip g).cusp (edge g) ≠ 0 := by
  classical
  have he : atCusp (tip g).cusp (diff (tip g).cusp (foot g).cusp) = 1 := by
    simp [atCusp,diff,(tip_ne g).symm]
  rcases edge_sign g with h|h <;> simp [h,he]

theorem away {g k : Level 4} (hk : k ≠ g) (hs : (tip k).size ≤ (tip g).size) :
    atCusp (tip g).cusp (edge k) = 0 := by
  classical
  have ht : (tip k).cusp ≠ (tip g).cusp := fun he => hk (tip_injective he)
  have hf : (foot k).cusp ≠ (tip g).cusp := by
    intro he
    have hh := congrArg size he
    rw [size_cusp,size_cusp] at hh
    exact (lt_of_lt_of_le (falling k) hs).ne hh
  have he : atCusp (tip g).cusp (diff (tip k).cusp (foot k).cusp) = 0 := by
    simp [atCusp,diff,ht,hf]
  rcases edge_sign k with h|h <;> simp [h,he]

theorem independent : LinearIndependent ℤ edge := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hn
  obtain ⟨g,hg,hmax⟩ := exists_max_image l.support (fun k => (tip k).size)
    (Finsupp.support_nonempty_iff.mpr hn)
  have he := congrArg (atCusp (tip g).cusp) hl
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zero,
    sum_eq_single_of_mem g hg] at he
  · rw [map_smul,smul_eq_mul] at he
    exact (Finsupp.mem_support_iff.mp hg) ((mul_eq_zero.mp he).resolve_right (tip_value g))
  · intro k hmem hk
    rw [map_smul,away hk (hmax k hmem),smul_zero]

def span := Submodule.span ℤ (Set.range edge)

theorem step_mem (g : Level 4) : diff (tip g).cusp (foot g).cusp ∈ span := by
  have he : edge g ∈ span := Submodule.subset_span (Set.mem_range_self _)
  rcases edge_sign g with h|h
  · exact h ▸ he
  · rw [h] at he
    exact (Submodule.neg_mem_iff _).mp he

theorem root_mem (c : Cusp) : diff c infinity ∈ span := by
  by_cases hc : c = infinity
  · have he : diff c infinity = 0 := by subst c; apply Subtype.ext; exact sub_self _
    rw [he]
    exact span.zero_mem
  obtain ⟨g,hg⟩ := incoming c hc
  have he : diff c infinity = diff (tip g).cusp (foot g).cusp + diff (foot g).cusp infinity := by
    rw [← hg]
    apply Subtype.ext
    exact (sub_add_sub_cancel _ _ _).symm
  rw [he]
  exact span.add_mem (step_mem g) (root_mem (foot g).cusp)
termination_by (size c).toNat
decreasing_by
  rw [← hg,size_cusp,size_cusp]
  have h := (foot g).pos
  have := falling g
  omega

theorem sum_diff (D : Divisor) :
    ∑ c ∈ D.val.support, D.val c • diff c infinity = D := by
  have hd : ∑ c ∈ D.val.support, D.val c = 0 := by
    have h := D.property
    change augmentation D.val = 0 at h
    simp only [augmentation,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,mul_one] at h
    exact h
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,diff,smul_sub,sum_sub_distrib]
  rw [← sum_smul,hd,zero_smul,sub_zero]
  simpa only [Finsupp.sum,Finsupp.smul_single,smul_eq_mul,mul_one] using D.val.sum_single

theorem spanning : ⊤ ≤ Submodule.span ℤ (Set.range edge) := by
  intro D _
  rw [← sum_diff D]
  exact span.sum_mem fun c _ => span.smul_mem _ (root_mem c)

def basis : Module.Basis (Level 4) ℤ Divisor := Module.Basis.mk independent spanning

@[simp] theorem basis_apply (g : Level 4) : basis g = edge g :=
  Module.Basis.mk_apply independent spanning g

end CuspTree

end PaperLean.Symbols
