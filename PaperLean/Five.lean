module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Appendix B.3, certificates for equation small

This module proves the implication from four matrix identities over Z/625Z
to the three conclusions of equation small. The separate executable checks
the input identities on the two large numerical matrices.
-/

@[expose] public section
namespace PaperLean.Five

open Matrix
local notation "S" => ZMod 625

private theorem unscale {a b : ℕ} (hab : a * b = 625) (ha : 0 < a)
    {x : S} (hx : (a : S) * x = 0) : ∃ y : S, x = (b : S) * y := by
  have hd : 625 ∣ a * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hx
  have hd' : b ∣ x.val := Nat.dvd_of_mul_dvd_mul_left ha (by rw [hab]; exact hd)
  obtain ⟨y, hy⟩ := hd'
  refine ⟨y, ?_⟩
  rw [← Nat.cast_mul, ← hy, ZMod.natCast_zmod_val]

theorem unscale_matrix {a b : ℕ} (hab : a*b = 625) (ha : 0 < a)
    {m n : Type*} (M : Matrix m n S) (h : (a : S) • M = 0) :
    ∃ N : Matrix m n S, M = (b : S) • N := by
  have hentry (i : m) (j : n) : ∃ y : S, M i j = (b : S) * y :=
    unscale hab ha (congrArg (fun T : Matrix m n S => T i j) h)
  choose f hf using hentry
  exact ⟨Matrix.of f, Matrix.ext hf⟩

variable {I J L T : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The hypotheses encode the column certificate A·B=25I and the three
parts of Y·[A,125C,25H]=[R,125E,0]. Conclusion (1) holds for every input
vector. In (2) and (3), W and Z are fixed matrices, independent of x and z. -/
theorem small (A B : Matrix I I S) (C : Matrix I J S) (H : Matrix I T S)
    (R Y : Matrix L I S) (E : Matrix L J S)
    (hB : A * B = (25 : S) • (1 : Matrix I I S))
    (hR : Y * A = R) (hE : Y * ((125 : S) • C) = (125 : S) • E)
    (hH : Y * ((25 : S) • H) = 0) :
    (∀ g : I → S, ∃ x, A *ᵥ x = (25 : S) • g) ∧
    (∃ W : Matrix L J S, ∀ (x : I → S) (z : J → S),
      R *ᵥ x + E *ᵥ z = Y *ᵥ (A *ᵥ x + C *ᵥ z) + (5 : S) • (W *ᵥ z)) ∧
    ∃ Z : Matrix L T S, Y * H = (25 : S) • Z := by
  refine ⟨fun g => ⟨B *ᵥ g, ?_⟩, ?_, ?_⟩
  · rw [mulVec_mulVec, hB, smul_mulVec, one_mulVec]
  · rw [Matrix.mul_smul] at hE
    have he : (125 : S) • (E - Y * C) = 0 := by rw [smul_sub, hE, sub_self]
    obtain ⟨W, hw⟩ := unscale_matrix (a := 125) (b := 5) (by decide) (by decide) (E - Y*C)
      (by simpa using he)
    have he' : E = (5 : S) • W + Y * C := by
      simpa only [Nat.cast_ofNat] using (sub_eq_iff_eq_add.mp hw)
    refine ⟨W, fun x z => ?_⟩
    rw [he', add_mulVec, smul_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, hR,
      add_comm ((5 : S) • (W *ᵥ z)), add_assoc]
  · rw [Matrix.mul_smul] at hH
    simpa only [Nat.cast_ofNat] using
      unscale_matrix (a := 25) (b := 25) (by decide) (by decide) (Y * H) (by simpa using hH)

end PaperLean.Five
