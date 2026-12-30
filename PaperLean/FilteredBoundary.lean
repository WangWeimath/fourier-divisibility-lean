module

public import PaperLean.UntwistedMatrix
public import PaperLean.Transport

/-!
# The filtration on the kernel and cokernel

For the connecting homomorphism in Appendix A, we identify the
entire image of each filtered subspace. Its restriction is a linear
equivalence. Taking the highest surviving residue then gives the
two graded formulas in the coordinates of the manuscript.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Graded

open Polynomial Finset
variable {p a n : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p

/-- A sum of layers supported below s still has that property after
the finite Taylor sums and the correction at infinity. -/
theorem forward_below (hp5 : 5 ≤ p) (hn : p^a ≤ n)
    (v : Layers p (p^a) n) (s : ℕ) (hv : ∀ i, s ≤ i.val → v i = 0) :
    Below (p^a) s (assemble v).1 ∧ Below (p^a) s (assemble v).2 := by
  have hz (m : ℕ) (hm : s ≤ m % p^a) :
      (assemble v).1.coeff m = 0 ∧ (assemble v).2.coeff m = 0 := by
    let t : Fin (p^a) := ⟨m % p^a, Nat.mod_lt _ (pow_pos hp.out.pos _)⟩
    have ht (i : Fin (p^a)) (hi : t < i) : v i = 0 := hv i (le_trans hm hi.le)
    have he := highest hp5 hn v t ht (m / p^a)
    rw [show m / p^a * p^a + t.val = m by
      simpa only [t,mul_comm,add_comm] using Nat.mod_add_div m (p^a)] at he
    simp only [hv t hm,Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero] at he
    simpa [total,W,high,cut] using he
  exact ⟨fun i hi => (hz i hi).1,fun i hi => (hz i hi).2⟩

/-- The two formulas for twice the degree-j quotient map. -/
def gradedPair (p q t j : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) :=
  if j ≤ q-t then (g,-f)
  else (g + correction f g,-f + X * correction f g)

theorem total_pair (hp5 : 5 ≤ p) {q t : ℕ} (ht : 1 ≤ t) (htq : t ≤ q)
    (j : Fin q) {k : ℕ} (hk : k = (p*q-t-j.val)/q+1)
    (f g : degreeLT K k) :
    total k f.val g.val = gradedPair p q t j.val f.val g.val := by
  rw [layer_size hp5 ht htq j.isLt] at hk
  unfold gradedPair
  split
  · rename_i hj
    rw [ite_eq_left hj] at hk
    subst k
    have hd (v : degreeLT K p) : v.val.natDegree < p := by
      by_cases hz : v.val = 0
      · simp [hz,hp.out.pos]
      exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp v.property)
    exact full_formula hp5 (hd f) (hd g)
  · rename_i hj
    rw [ite_eq_right hj] at hk
    have he : k=p-2+1 := by omega
    clear hk
    subst k
    exact (congrArg (fun a => total a f.val g.val) (show p-2+1=p-1 by omega)).trans
      (short_formula hp5 f g)

end PaperLean.Graded

namespace PaperLean.AppendixA

open Polynomial Matrix Graded Connecting

variable {p a r t : ℕ} [hp : Fact p.Prime]
variable {I : Type*} [Fintype I]
  {A : Matrix I I ℤ_[p]} {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
  {hA : Presents A F}
local notation "K" => ZMod p
local notation "N" => (p*p^a-t+1)

namespace Expansion

variable (data : Expansion hA r a t)

/-- Residue classes strictly below s in the kernel coordinates. -/
def source (s : ℕ) : Submodule K F.ker where
  carrier := {v | ∀ i (j : Fin (p^a)), s ≤ j.val → data.input v i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw i j hj
    simp [hv i j hj,hw i j hj]
  smul_mem' := by
    intro c v hv i j hj
    simp [hv i j hj]

/-- Residue classes strictly below s in the two moment coordinates. -/
def target (s : ℕ) : Submodule K ((I → K) ⧸ F.range) where
  carrier := {v | ∀ i, Below (p^a) s (data.output v i).1 ∧ Below (p^a) s (data.output v i).2}
  zero_mem' := by simp [Below]
  add_mem' := by
    intro v w hv hw i
    constructor
    · intro j hj
      simp [(hv i).1 j hj,(hw i).1 j hj]
    · intro j hj
      simp [(hv i).2 j hj,(hw i).2 j hj]
  smul_mem' := by
    intro c v hv i
    constructor
    · intro j hj
      simp [(hv i).1 j hj]
    · intro j hj
      simp [(hv i).2 j hj]

variable (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
include hp5 ht htq

theorem filtered_iff (s : ℕ) (v : F.ker) :
    boundary hA v ∈ data.target s ↔ v ∈ data.source s := by
  have hn : p^a ≤ N := by
    have ha : 2*p^a ≤ p*p^a := Nat.mul_le_mul_right _ (by omega)
    omega
  have hk (j : Fin (p^a)) : (N-1-j.val)/(p^a)+1 = p ∨ (N-1-j.val)/(p^a)+1 = p-1 := by
    rw [Nat.add_sub_cancel, layer_size hp5 ht htq j.isLt]
    split <;> simp
  constructor
  · intro hv i
    have hi := hv i
    rw [data.formula] at hi
    exact inverse_below hp5 hn hk (data.input v i) s hi.1 hi.2
  · intro hv i
    rw [data.formula]
    exact forward_below hp5 hn (data.input v i) s (hv i)

include data in
theorem bijective : Function.Bijective (boundary hA) := by
  exact (bijective_iff_simple hA).mpr
    ((injective_iff_simple hA).mp (expansion_injective hp5 ht htq data))

/-- The last assertion of Lemma local-divisors, for every filtration index. -/
def filteredEquiv (s : ℕ) : data.source s ≃ₗ[K] data.target s :=
  let f : data.source s →ₗ[K] data.target s :=
    ((boundary hA).comp (data.source s).subtype).codRestrict (data.target s)
      (fun v => (data.filtered_iff hp5 ht htq s v).mpr v.property)
  LinearEquiv.ofBijective f (by
    constructor
    · intro v w he
      exact Subtype.ext ((data.bijective hp5 ht htq).1 (congrArg Subtype.val he))
    · intro w
      obtain ⟨v,hv⟩ := (data.bijective hp5 ht htq).2 w.val
      exact ⟨⟨v,(data.filtered_iff hp5 ht htq s v).mp (hv.symm ▸ w.property)⟩,Subtype.ext hv⟩)

theorem filteredEquiv_apply (s : ℕ) (v : data.source s) :
    (data.filteredEquiv hp5 ht htq s v).val = boundary hA v.val := rfl

/-- Lemma local-graded, read on a single copy and residue. The
output records twice the moments. Lower residues may be arbitrary. -/
theorem local_graded (v : F.ker) (i : Fin r) (j : Fin (p^a))
    (hv : ∀ l, j < l → data.input v i l = 0) (b : ℕ) :
    let input := data.input v i j
    let w := gradedPair p (p^a) t j.val input.1.val input.2.val
    let out := data.output (boundary hA v) i
    out.1.coeff (b*p^a+j.val) = w.1.coeff b ∧
    out.2.coeff (b*p^a+j.val) = w.2.coeff b := by
  have hn : p^a ≤ N := by
    have ha : 2*p^a ≤ p*p^a := Nat.mul_le_mul_right _ (by omega)
    omega
  have he := highest hp5 hn (data.input v i) j hv b
  dsimp only at he ⊢
  rw [total_pair hp5 ht htq j (by rw [Nat.add_sub_cancel])] at he
  rw [data.formula]
  exact he

end Expansion

end PaperLean.AppendixA

namespace PaperLean.LocalMatrix

open Untwisted Connecting
variable {p a t : ℕ} [Fact p.Prime]
local notation "N" => (p*p^a-t+1)

/-- The filtered boundary statements apply to the original matrix T
without any coordinate hypothesis. -/
def T_expansion (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (r : ℕ) :
    AppendixA.Expansion ((presents_map (canonical p r N a)).congr (T_congr hp5 ht htq r)) r a t :=
  ((canonical_law p r N a).expansion hp5 htq).transport (T_congr hp5 ht htq r)

end PaperLean.LocalMatrix
