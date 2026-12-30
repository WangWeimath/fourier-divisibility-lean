module
public import PaperLean.FiveDeterminant
public import Mathlib.Data.Matrix.Block

/-! # Direct sums, completion and recombination of the five-adic certificates -/
@[expose] public section
noncomputable section
namespace PaperLean.Five
open Matrix
local notation "S" => ZMod 625

variable {I J L T : Type*} [Fintype I] [DecidableEq I]

/-- The two witness matrices checked by the executable. -/
structure Certificate (A : Matrix I I S) (C : Matrix I J S) (H : Matrix I T S)
    (R : Matrix L I S) (E : Matrix L J S) where
  B : Matrix I I S
  Y : Matrix L I S
  inverse : A * B = (25 : S) • (1 : Matrix I I S)
  rows : Y * A = R
  extra : Y * ((125 : S) • C) = (125 : S) • E
  terminal : Y * ((25 : S) • H) = 0

/-- Arbitrarily many copies, with dimensions allowed to depend on the
component. In particular the last component can have dimension 1494
while all other components have dimension 1500. -/
def directSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V W Z : ι → Type*} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {A : ∀ i, Matrix (U i) (U i) S} {C : ∀ i, Matrix (U i) (V i) S}
    {H : ∀ i, Matrix (U i) (Z i) S} {R : ∀ i, Matrix (W i) (U i) S}
    {E : ∀ i, Matrix (W i) (V i) S}
    (c : ∀ i, Certificate (A i) (C i) (H i) (R i) (E i)) :
    Certificate (blockDiagonal' A) (blockDiagonal' C) (blockDiagonal' H)
      (blockDiagonal' R) (blockDiagonal' E) where
  B := blockDiagonal' fun i => (c i).B
  Y := blockDiagonal' fun i => (c i).Y
  inverse := by
    rw [← blockDiagonal'_mul]
    simp_rw [fun i => (c i).inverse]
    exact (blockDiagonal'_smul (25 : S) (1 : ∀ i, Matrix (U i) (U i) S)).trans
      (by rw [blockDiagonal'_one])
  rows := by
    rw [← blockDiagonal'_mul]
    simp_rw [fun i => (c i).rows]
  extra := by
    rw [← blockDiagonal'_smul, ← blockDiagonal'_mul, ← blockDiagonal'_smul]
    simp only [Pi.smul_apply, fun i => (c i).extra]
    rfl
  terminal := by
    rw [← blockDiagonal'_smul, ← blockDiagonal'_mul]
    simp only [Pi.smul_apply, fun i => (c i).terminal]
    exact blockDiagonal'_zero

variable {A : Matrix I I S} {C : Matrix I J S} {H : Matrix I T S}
  {R : Matrix L I S} {E : Matrix L J S}

/-- Write retained data as g = g₀ - U y₀. Completion uses only
the omitted row of the shorter component and changes only the full
components, so U Y U = 0. This gives a polynomial inverse I + U Y. -/
def complete [Fintype L] (c : Certificate A C H R E)
    (U : Matrix I L S) (hu : U * c.Y * U = 0) :
    Certificate (A-U*R) (C-U*E) H R E := by
  let F := (1 : Matrix I I S) - U*c.Y
  let G := (1 : Matrix I I S) + U*c.Y
  have hfg : F*G = 1 := by
    unfold F G
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      ← Matrix.mul_assoc, hu, Matrix.zero_mul, add_zero, add_sub_cancel_right]
  have hgf : G*F = 1 := by
    unfold F G
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hu, Matrix.zero_mul, sub_zero, sub_add_cancel]
  have ha : A-U*R = F*A := by
    unfold F
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, c.rows]
  have hc : (125 : S) • (C-U*E) = F*((125 : S) • C) := by
    unfold F
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, c.extra, smul_sub, Matrix.mul_smul]
  refine ⟨c.B*G, c.Y*G, ?_, ?_, ?_, ?_⟩
  · rw [ha, Matrix.mul_assoc, ← Matrix.mul_assoc A, c.inverse, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hfg]
  · rw [ha, ← Matrix.mul_assoc, Matrix.mul_assoc c.Y, hgf, Matrix.mul_one, c.rows]
  · rw [hc, ← Matrix.mul_assoc, Matrix.mul_assoc c.Y, hgf, Matrix.mul_one, c.extra]
  · unfold G
    rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc U,
      c.terminal, Matrix.mul_zero, add_zero, c.terminal]

/-- Distribute the extra input via P, read omitted rows via D, and
restrict the terminal test columns through N. -/
def recombine [Fintype L] [Fintype J] [Fintype T] {J' L' T' : Type*}
    (c : Certificate A C H R E) (P : Matrix J J' S) (D : Matrix L' L S) (N : Matrix T T' S) :
    Certificate A (C*P) (H*N) (D*R) (D*E*P) where
  B := c.B
  Y := D*c.Y
  inverse := c.inverse
  rows := by rw [Matrix.mul_assoc, c.rows]
  extra := by
    rw [← Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D, c.extra,
      Matrix.mul_smul, Matrix.smul_mul]
  terminal := by
    rw [← Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D, c.terminal,
      Matrix.mul_zero, Matrix.zero_mul]

end PaperLean.Five
