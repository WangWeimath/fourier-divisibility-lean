module

public import PaperLean.FiveDeterminant
public import PaperLean.Conclusions

/-!
# An integral factorization at radius n + 1

Dividing the row of degree n by 5^(n+1) can introduce a denominator.
We first remove only 5^n in every high row. The result M satisfies

    M diag(1,H) = L N diag(A,1).

Here L has rows (1, 0) and (Y, 5H). All matrices in this identity are integral. The factor of 5 for each
high row is recovered on taking determinants. The two parts of each
pencil are handled separately.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.Integral

open Matrix Polynomial Truncation Connecting Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "R" => ℤ_[5]
local notation "k" => ZMod 5
local notation "ρ" => (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)
local notation "σ" => (Polynomial.mapRingHom (PadicInt.toZMod : ℤ_[5] →+* ZMod 5))
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Divisibilities and identities needed for the exceptional elimination.
E is the low row weight after removing the common factor 25. -/
structure Factors (B V : Matrix (I ⊕ J) (I ⊕ J) R) (E : Matrix I I R) (F H : Matrix J J R) where
  D : Matrix I I R
  Y : Matrix J I R
  K : Matrix J I R
  W : Matrix J J R
  T : Matrix J I R
  P : Matrix J J R
  inverse : D * V.toBlocks₁₁ = (25 : R) • (1 : Matrix I I R)
  rows : Y * V.toBlocks₁₁ = F * V.toBlocks₂₁
  terminal : Y * E = (25 : R) • (H * K)
  corner : (F * V.toBlocks₂₂ - Y * V.toBlocks₁₂) * H = (5 : R) • (H * W)
  lower : B.toBlocks₂₁ = (125 : R) • (H * T)
  conjugate : B.toBlocks₂₂ * H = H * P
  unit : IsUnit P.det
  scaling : H.det ≠ 0

def intercept (V : Matrix (I ⊕ J) (I ⊕ J) R) (F : Matrix J J R) : Matrix (I ⊕ J) (I ⊕ J) R :=
  fromBlocks V.toBlocks₁₁ V.toBlocks₁₂ (F * V.toBlocks₂₁) (F * V.toBlocks₂₂)

def slope (B : Matrix (I ⊕ J) (I ⊕ J) R) (E : Matrix I I R) : Matrix (I ⊕ J) (I ⊕ J) R :=
  fromBlocks ((25 : R) • (E * B.toBlocks₁₁)) ((25 : R) • (E * B.toBlocks₁₂))
    ((5 : R) • B.toBlocks₂₁) ((5 : R) • B.toBlocks₂₂)

def pencil {ι : Type*} (M L : Matrix ι ι R) : Matrix ι ι R[X] :=
  M.map C - (X : R[X]) • L.map C

def original (B V : Matrix (I ⊕ J) (I ⊕ J) R) (E : Matrix I I R) (F : Matrix J J R) :=
  pencil (intercept V F) (slope B E)

variable {B V : Matrix (I ⊕ J) (I ⊕ J) R} {E : Matrix I I R} {F H : Matrix J J R}
variable (d : Factors B V E F H)
namespace Factors

def left : Matrix (I ⊕ J) (I ⊕ J) R := fromBlocks 1 0 d.Y ((5 : R) • H)

def right (A : Matrix I I R) (J : Type*) [DecidableEq J] : Matrix (I ⊕ J) (I ⊕ J) R :=
  fromBlocks A 0 0 1

def weight (I : Type*) [DecidableEq I] (H : Matrix J J R) : Matrix (I ⊕ J) (I ⊕ J) R :=
  fromBlocks 1 0 0 H

def constant : Matrix (I ⊕ J) (I ⊕ J) R := fromBlocks 1 (V.toBlocks₁₂ * H) 0 d.W

def linear : Matrix (I ⊕ J) (I ⊕ J) R :=
  fromBlocks (E * B.toBlocks₁₁ * d.D) ((25 : R) • (E * B.toBlocks₁₂ * H))
    ((5 : R) • ((d.T - d.K * B.toBlocks₁₁) * d.D))
    (d.P - (125 : R) • (d.K * B.toBlocks₁₂ * H))

def normalized : Matrix (I ⊕ J) (I ⊕ J) R[X] := pencil d.constant d.linear

theorem intercept_eq :
    intercept V F * weight I H = d.left * d.constant * right V.toBlocks₁₁ J := by
  have he := d.corner
  rw [Matrix.sub_mul, sub_eq_iff_eq_add', Matrix.mul_assoc, Matrix.mul_assoc] at he
  simp only [intercept, weight, left, constant, right, fromBlocks_multiply,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    d.rows, Matrix.smul_mul, Matrix.mul_assoc, he]

private theorem left_coeff :
    (5 : R) • B.toBlocks₂₁ =
      d.Y * (E * B.toBlocks₁₁ * d.D) * V.toBlocks₁₁ +
        ((5 : R) • H) * ((5 : R) • ((d.T - d.K * B.toBlocks₁₁) * d.D)) * V.toBlocks₁₁ := by
  simp only [Matrix.mul_assoc, d.inverse, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    smul_smul, d.lower]
  rw [← Matrix.mul_assoc d.Y, d.terminal, Matrix.smul_mul, smul_smul,
    Matrix.mul_sub, ← Matrix.mul_assoc H, smul_sub]
  norm_num

private theorem right_coeff :
    (5 : R) • B.toBlocks₂₂ * H =
      d.Y * ((25 : R) • (E * B.toBlocks₁₂ * H)) +
        ((5 : R) • H) * (d.P - (125 : R) • (d.K * B.toBlocks₁₂ * H)) := by
  rw [Matrix.smul_mul, d.conjugate, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    d.terminal, Matrix.smul_mul, Matrix.smul_mul, smul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_smul, smul_sub, smul_smul]
  simp only [Matrix.mul_assoc]
  norm_num

theorem slope_eq : slope B E * weight I H = d.left * d.linear * right V.toBlocks₁₁ J := by
  simp only [slope, weight, left, linear, right, fromBlocks_multiply, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.add_mul,
    d.left_coeff, d.right_coeff]
  rw [Matrix.mul_assoc _ d.D, d.inverse]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The exceptional block operations without any division in the fraction field. -/
theorem factorization :
    original B V E F * (weight I H).map C =
      d.left.map C * d.normalized * (right V.toBlocks₁₁ J).map C := by
  simp only [original, normalized, pencil, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, ← Matrix.map_mul, d.intercept_eq, d.slope_eq]

theorem det_original :
    (original B V E F).det =
      C ((5 : R)^Fintype.card J) * (d.normalized.det * C V.toBlocks₁₁.det) := by
  have hw : (weight I H).det = H.det := by
    rw [weight, det_fromBlocks_zero₂₁, det_one, one_mul]
  have hr : (right V.toBlocks₁₁ J).det = V.toBlocks₁₁.det := by
    rw [right, det_fromBlocks_zero₂₁, det_one, mul_one]
  have hl : d.left.det = (5 : R)^Fintype.card J * H.det := by
    rw [left, det_fromBlocks_zero₁₂, det_one, one_mul, det_smul]
  have he := congrArg Matrix.det d.factorization
  rw [det_mul, det_mul, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, hw, hl, hr, map_mul] at he
  apply mul_right_cancel₀ (show C H.det ≠ (0 : R[X]) from C_ne_zero.mpr d.scaling)
  rw [he]
  ac_rfl

end Factors

end PaperLean.Five.Integral
