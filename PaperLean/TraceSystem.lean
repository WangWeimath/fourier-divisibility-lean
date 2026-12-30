module

public import PaperLean.Subquotient
public import PaperLean.DegreeTransfer
import Mathlib.Tactic.Ring

/-!
# The two trace identities and the old quotient

Write W for the scaled Atkin–Lehner operator p^((k-2)/2) Wₚ.
The trace takes values in the old subspace. In coordinates the two
trace identities give W(Tr−1) and (Tr−1)W. Cyclicity of the
reversed characteristic polynomial switches their order.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Transfer

open Matrix Finset Polynomial

variable {p κ s n : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]


variable {R : Type} [CommRing R]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem upper_form {A : Matrix (I ⊕ J) (I ⊕ J) R} (ha : A.toBlocks₂₁ = 0) :
    A = fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
  rw [← ha,fromBlocks_toBlocks]

omit [DecidableEq I] [DecidableEq J] in
theorem upper_product {A B : Matrix (I ⊕ J) (I ⊕ J) R}
    (ha : A.toBlocks₂₁ = 0) (hb : B.toBlocks₂₁ = 0) :
    (A*B).toBlocks₁₁=A.toBlocks₁₁*B.toBlocks₁₁ ∧ (A*B).toBlocks₂₁=0 ∧
    (A*B).toBlocks₂₂=A.toBlocks₂₂*B.toBlocks₂₂ := by
  have he : A*B = fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ 0 A.toBlocks₂₂ *
      fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ 0 B.toBlocks₂₂ := congrArg₂ (· * ·)
        (upper_form ha) (upper_form hb)
  rw [he,fromBlocks_multiply]
  simp

theorem upper_det {A : Matrix (I ⊕ J) (I ⊕ J) R} (ha : A.toBlocks₂₁ = 0) :
    A.charpolyRev = A.toBlocks₁₁.charpolyRev * A.toBlocks₂₂.charpolyRev :=
  (congrArg charpolyRev (upper_form ha)).trans (rev_blocks _ _ _)

abbrev LevelSpace (I : Type) (m : ℕ) := (I ⊕ I) ⊕ Fin m

/-- Algebraic inputs in coordinates adapted to the two degeneracy
maps f ↦ f and f ↦ Vₚf. The two old columns of U are the formulas
for Uₚ f and Uₚ Vₚ f. The trace need only land in the old part. -/
structure TraceSystem (κ : ℕ) (a : Q) (T : Matrix I I Q) (m : ℕ) where
  W : Matrix (LevelSpace I m) (LevelSpace I m) Q
  tr : Matrix (LevelSpace I m) (LevelSpace I m) Q
  U : Matrix (LevelSpace I m) (LevelSpace I m) Q
  square : W*W = (a⁻¹*(p : Q)^κ) • (1 : Matrix (LevelSpace I m) (LevelSpace I m) Q)
  stable : W.toBlocks₂₁ = 0
  traceLeft : tr.toBlocks₂₁ = 0
  traceRight : tr.toBlocks₂₂ = 0
  second : (tr-1)*W = a⁻¹ • U
  ordinary : U.toBlocks₁₁ = old T (a*(p : Q)^(κ+1))

namespace TraceSystem

variable {m : ℕ} {a : ℚ_[p]} {T : Matrix I I ℚ_[p]}
variable (D : TraceSystem κ a T m)

/-- The first trace identity defines Uₚ′ in these coordinates. -/
def action : Matrix (LevelSpace I m) (LevelSpace I m) Q := D.W*(D.tr-1)

def quotient : Matrix (Fin m) (Fin m) Q := -D.W.toBlocks₂₂

theorem quotient_square :
    D.quotient * D.quotient = (a⁻¹*(p : Q)^κ) • (1 : Matrix (Fin m) (Fin m) Q) := by
  rw [quotient,neg_mul_neg,← (upper_product D.stable D.stable).2.2,D.square]
  ext i j
  simp [Matrix.toBlocks₂₂,Matrix.of_apply,Matrix.one_apply,Matrix.smul_apply]

theorem series : D.action.charpolyRev = levelSeries κ a T D.quotient := by
  have hl : (D.tr - 1).toBlocks₂₁ = 0 := by
    ext i j
    have h := congrArg (fun A => A i j) D.traceLeft
    simpa [Matrix.toBlocks₂₁,Matrix.one_apply] using h
  have hr : (D.tr - 1).toBlocks₂₂ = -1 := by
    ext i j
    have h := congrArg (fun A => A i j) D.traceRight
    simp [Matrix.toBlocks₂₂] at h
    simp [Matrix.toBlocks₂₂,Matrix.one_apply,h]
  obtain ⟨_,hlo,hq⟩ := upper_product hl D.stable
  rw [hr,neg_one_mul] at hq
  have ho : ((D.tr-1)*D.W).toBlocks₁₁ = oldPart κ a T := by
    rw [D.second,oldPart,← D.ordinary]
    rfl
  rw [action,rev_product,upper_det hlo,ho,hq]
  rfl

/-- The matrix on the two copies of the higher-level cusp space. -/
def twoCopies := fromBlocks D.action 0 0 D.action

theorem twoCopies_series :
    D.twoCopies.charpolyRev = (levelSeries κ a T D.quotient)^2 := by
  rw [twoCopies,rev_blocks,D.series,pow_two]

end TraceSystem

end PaperLean.Transfer
