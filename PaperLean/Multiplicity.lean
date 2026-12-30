module

public import PaperLean.UntwistedBoundary
public import PaperLean.ChangeBasis

/-!
# Multiplicities of the low degrees

The low block is indexed by copies, degrees and points of the projective
line. The remaining blocks consist of the rows at the cutoff and the rows
strictly above it. Their internal order is immaterial for the count.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Truncation

open Finset Matrix

variable {H : Type*}

/-- The function h records the excess of a high row over degree n+1. -/
def degrees (p r n : ℕ) (J : Type*) (h : H → ℕ) : ((Untwisted.Ix p r n ⊕ J) ⊕ H) → ℕ
  | .inl (.inl i) => i.2.1.val
  | .inl (.inr _) => n
  | .inr a => n+1+h a

variable {p r n κ : ℕ} {J : Type*} {h : H → ℕ}

theorem degree_ranges : DegreeRanges (degrees p r n J h) n := by
  refine ⟨fun i => i.2.1.isLt, fun _ => rfl, fun a => ?_⟩
  exact Nat.lt_of_succ_le (Nat.le_add_right (n+1) (h a))

variable [Fact p.Prime] [Fintype J] [Fintype H]

/-- At every j < n, the fiber is indexed by a copy and a projective point. -/
theorem degree_multiplicity (j : ℕ) (hj : j < n) :
    (univ.filter fun i => degrees p r n J h i = j).card = (p+1)*r := by
  have hc : (univ : Finset (Fin r × Option (ZMod p))).card = (p+1)*r := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      ZMod.card, Nat.mul_comm]
  rw [← hc, eq_comm]
  refine card_bij (fun x _ => Sum.inl (Sum.inl (x.1, ⟨j,hj⟩, x.2))) ?_ ?_ ?_
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _,rfl⟩
  · rintro ⟨b,t⟩ _ ⟨c,u⟩ _ he
    simpa using he
  · intro i hi
    have he := (mem_filter.mp hi).2
    rcases i with (⟨b,k,t⟩ | j') | a
    · have hk : (⟨j,hj⟩ : Fin n) = k := Fin.ext he.symm
      exact ⟨(b,t),mem_univ _,by rw [hk]⟩
    · exact (hj.ne' he).elim
    · change n+1+h a = j at he
      omega

variable [DecidableEq J] [DecidableEq H]
local notation "Ω" => ((Untwisted.Ix p r n ⊕ J) ⊕ H)

/-- The polynomial basis action determines both the lower-block
divisibilities and the row counts in the concrete indexing. -/
theorem basis_of_action {B U V : Matrix Ω Ω ℤ_[p]}
    (hp : PolynomialAction B (degrees p r n J h) κ)
    (hk : p ∣ κ-(n-1)) (hb : IsUnit B.det)
    (hu : B * U = diagonal (fun i => (p : ℤ_[p])^(degrees p r n J h i)) * V) :
    BasisData U B V (degrees p r n J h) r n :=
  hp.basisData degree_ranges hk hb hu degree_multiplicity

end PaperLean.Truncation
