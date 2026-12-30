module

public import PaperLean.AppendixB

/-!
# The quadratic map on each graded quotient

The short Taylor sum defines an endomorphism of the space of
polynomials of degree at most p−2 in each coordinate. The
omitted-row calculation proves injectivity, hence gives a linear
equivalence on this space.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Quadratic

open Graded Polynomial Finset
variable {p d : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p

theorem shortColumn_mem (hd : d < p-1) (j k : Fin (d+1))
    (M : ℕ → K) (f : degreeLT K (p-1)) :
    shortColumn d j.val k.val M f.val ∈ degreeLT K (p-1) := by
  unfold shortColumn
  refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
  · rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ f.property
  · refine Submodule.sum_mem _ fun c _ => ?_
    rw [← smul_eq_C_mul]
    apply Submodule.smul_mem
    have h := degree_modByMonic_lt (R d j.val c * f.val) ((monic_X_sub_C c).pow (p-1))
    rw [degree_pow,degree_X_sub_C] at h
    simpa [cut,mem_degreeLT] using h
  · split
    · have hf : f.val.natDegree < p-1 := by
        by_cases hz : f.val = 0
        · simp [hz]; omega
        exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp f.property)
      apply mem_degreeLT.mpr
      apply lt_of_le_of_lt degree_le_natDegree
      apply WithBot.coe_lt_coe.mpr
      simp only [infinity,high,divByMonicHom_apply,natDegree_divByMonic _ (monic_X_pow p),
        natDegree_X_pow]
      have hj := j.isLt
      have hu := natDegree_C_mul_le ((-1 : K)^d / ((j.val+1 : ℕ) : K))
        ((X : K[X])^(j.val+1))
      rw [natDegree_X_pow] at hu
      have hv := hu.trans (show j.val+1 ≤ p by omega)
      have hw : (C ((-1 : K)^d / ((j.val+1 : ℕ) : K)) * X^(j.val+1) * f.val).natDegree ≤
          p + f.val.natDegree := natDegree_mul_le.trans (Nat.add_le_add_right hv _)
      exact lt_of_le_of_lt (Nat.sub_le_iff_le_add.mpr (hw.trans_eq (add_comm _ _))) hf
    · exact Submodule.zero_mem _

theorem shortColumn_add (d j k : ℕ) (M : ℕ → K) (f g : K[X]) :
    shortColumn d j k M (f+g) = shortColumn d j k M f + shortColumn d j k M g := by
  simp only [shortColumn,cut,← modByMonicHom_apply,infinity,mul_add,map_add,sum_add_distrib]
  by_cases he : k = d <;> simp only [he,ite_true,ite_false,add_zero] <;> ac_rfl

theorem shortColumn_smul (d j k : ℕ) (M : ℕ → K) (z : K) (f : K[X]) :
    shortColumn d j k M (z • f) = z • shortColumn d j k M f := by
  simp only [shortColumn,cut,← modByMonicHom_apply,infinity,mul_smul_comm,map_smul,
    smul_add,Finset.smul_sum]
  by_cases he : k = d <;> simp [he]

abbrev ShortSpace (p d : ℕ) [Fact p.Prime] := Fin (d+1) → degreeLT (ZMod p) (p-1)

def shortMap (hd : d < p-1) (M : ℕ → K) : ShortSpace p d →ₗ[K] ShortSpace p d where
  toFun f k := ⟨∑ j : Fin (d+1), shortColumn d j.val k.val M (f j).val,
    Submodule.sum_mem (degreeLT K (p-1)) fun j _ => shortColumn_mem hd j k M (f j)⟩
  map_add' f g := by
    funext k
    apply Subtype.ext
    simp only [Pi.add_apply,Submodule.coe_add,shortColumn_add,sum_add_distrib]
  map_smul' c f := by
    funext k
    apply Subtype.ext
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,shortColumn_smul,
      RingHom.id_apply,Finset.smul_sum]

variable (hd₀ : 0 < d) (hd : d < p-1) (M : ℕ → ZMod p) (h₀ : M 0 = 1)
variable (hr : ∀ i < d, ((i+1 : ℕ) : ZMod p) * M i + ((d-i : ℕ) : ZMod p) * M (i+1) = 0)

include hd₀ h₀ hr in
theorem short_bijective : Function.Bijective (shortMap hd M) := by
  let _ : Module.Finite K (degreeLT K (p-1)) := Module.Finite.equiv (degreeLTEquiv K (p-1)).symm
  have hi : Function.Injective (shortMap hd M) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply AppendixB.layer_kernel hd₀ hd (Or.inr rfl) M h₀ hr
    funext k
    rw [AppendixB.system,ite_eq_right (by omega)]
    exact congrArg Subtype.val (congrFun hf k)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

/-- Invertibility in the second assertion of Lemma anti. -/
def shortEquiv (hd₀ : 0 < d) (hd : d < p-1) (M : ℕ → K) (h₀ : M 0 = 1)
    (hr : ∀ i < d, ((i+1 : ℕ) : K) * M i + ((d-i : ℕ) : K) * M (i+1) = 0) :
    ShortSpace p d ≃ₗ[K] ShortSpace p d :=
  LinearEquiv.ofBijective (shortMap hd M) (short_bijective hd₀ hd M h₀ hr)

include hd₀ h₀ hr in
theorem shortEquiv_apply (f : ShortSpace p d) (k : Fin (d+1)) :
    (shortEquiv hd₀ hd M h₀ hr f k).val =
      ∑ j : Fin (d+1), shortColumn d j.val k.val M (f j).val := rfl

end PaperLean.Quadratic
