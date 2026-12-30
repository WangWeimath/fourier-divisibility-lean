module

public import PaperLean.LevelIndex
import Mathlib.Tactic.Ring

/-!
# A free orbit basis at every level divisible by four

Apply restriction of scalars to the edge orbit. Sign normalization
identifies the labels with the classical cosets. The resulting basis
has [SL(2,ℤ):Γ₀(L)]/6 generators, with no hypothesis on the prime
factorization of L.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix CongruenceSubgroup

open scoped MatrixGroups

namespace LevelIndex


variable {L : ℕ}

/-- The number r_L appearing in the main text. -/
def rank (L : ℕ) := (Gamma0 L).index / 6

abbrev Slots (L : ℕ) := (Gamma0 4) ⧸ (Gamma0 L).subgroupOf (Gamma0 4)

theorem inclusion (hL : 4 ∣ L) : Gamma0 L ≤ Gamma0 4 := by
  intro g hg
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at *
  exact (Int.natCast_dvd_natCast.mpr hL).trans hg

theorem card_mul (hL : 4 ∣ L) : Nat.card (Slots L) * 6 = (Gamma0 L).index := by
  have h := Subgroup.relIndex_mul_index (inclusion hL)
  rw [index_four] at h
  exact h

theorem slots_card (hL : 4 ∣ L) : Nat.card (Slots L) = rank L := by
  unfold rank
  rw [← card_mul hL]
  omega

theorem rank_mul (hL : 4 ∣ L) : rank L * 6 = (Gamma0 L).index := by
  rw [← slots_card hL, card_mul hL]

def asFour (g : Level 4) : Gamma0 4 :=
  ⟨⟨g.mat,g.det⟩,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr g.lower⟩

def label (L : ℕ) (g : Level 4) : Slots L := QuotientGroup.mk (asFour g)

theorem label_eq (g k : Level 4) : label L g = label L k ↔ (L : ℤ) ∣ (g⁻¹*k).mat 1 0 := by
  rw [label,label,QuotientGroup.eq,Subgroup.mem_subgroupOf,Gamma0_mem,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

theorem label_surj (L : ℕ) : Function.Surjective (label L) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | _ a =>
    obtain ⟨g,hg⟩ := Level.exists_sign (dvd_refl 4) a.val.property
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp a.property)
    refine ⟨g,?_⟩
    rw [label,QuotientGroup.eq,Subgroup.mem_subgroupOf,Gamma0_mem,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (L : ℤ) ∣ (g⁻¹.mat*a.val.val) 1 0
    rcases hg with hg|hg
    · rw [hg,Level.inv_mul_mat]; simp
    · rw [hg,Matrix.mul_neg,Level.inv_mul_mat]; simp

def rep (x : Slots L) := (label_surj L x).choose

@[simp] theorem label_rep (x : Slots L) : label L (rep x) = x := (label_surj L x).choose_spec

variable (hL : 4 ∣ L)

def assemble (z : Slots L × Level L) := rep z.1 * Level.down hL z.2

theorem label_assemble (z : Slots L × Level L) : label L (assemble hL z) = z.1 := by
  refine Eq.trans ?_ (label_rep z.1)
  symm
  rw [label_eq,assemble,inv_mul_cancel_left]
  exact z.2.lower

theorem bijective : Function.Bijective (assemble hL) := by
  constructor
  · rintro ⟨i,g⟩ ⟨j,k⟩ he
    have hi := congrArg (label L) he
    rw [label_assemble,label_assemble] at hi
    change i=j at hi
    subst j
    have hk : Level.down hL g = Level.down hL k := mul_left_cancel he
    exact congrArg (Prod.mk i) (Level.ext (congrArg (@Level.mat 4) hk))
  · intro g
    let k := rep (label L g)
    have he : (L : ℤ) ∣ (k⁻¹*g).mat 1 0 := (label_eq k g).mp (label_rep _)
    refine ⟨(label L g, ⟨(k⁻¹*g).mat,(k⁻¹*g).four,he⟩),?_⟩
    change k*(k⁻¹*g)=g
    exact mul_inv_cancel_left _ _

variable [NeZero L]

def slots : Fin (rank L) ≃ Slots L := by
  letI := Fintype.ofFinite (Slots L)
  exact (Fintype.equivFinOfCardEq (show Fintype.card (Slots L) = rank L by
    rw [← Nat.card_eq_fintype_card,slots_card hL])).symm

def decompose : (Fin (rank L) × Level L) ≃ Level 4 :=
  (Equiv.prodCongr (slots hL) (Equiv.refl _)).trans (Equiv.ofBijective _ (bijective hL))

/-- The special case of Proposition partial-free needed in both appendices. -/
def frame : Frame L (Fin (rank L)) where
  base i := translate CuspTree.generator (rep (slots hL i))
  orbit := CuspTree.orbit.reindex (decompose hL).symm
  orbit_eq i g := by
    rw [Module.Basis.reindex_apply,CuspTree.orbit_apply]
    change translate CuspTree.generator (rep (slots hL i)*Level.down hL g) = _
    rw [translate_mul]
    rfl

end LevelIndex

end PaperLean.Symbols
