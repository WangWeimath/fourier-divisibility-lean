module

public import PaperLean.RadiusCut

/-!
# Intertwining at finite precision

A diagonal derivative matrix over the integers need not be invertible
over the residue ring. Its determinant is cancelled after allowing
for the loss of precision. The adjugate in the low rows clears the
upper right block without any additional divisibility assumption.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Radius

open Matrix Finset Truncation Polynomial

variable {p : ℕ} [hp : Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {s m h : ℕ} {x y : ℤ}

local notation "π" => (PadicInt.toZModPow (p := p) m)
local notation "πX" => (Polynomial.mapRingHom π)

theorem cancel_scalar {d a b : O} (hd : d ≠ 0)
    (he : PadicInt.toZModPow (m+d.valuation) (d*a) =
      PadicInt.toZModPow (m+d.valuation) (d*b)) : π a = π b := by
  have hh : (p : O)^(m+d.valuation) ∣ d*(a-b) := by
    rw [mul_sub, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, he, sub_self]
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  by_cases hz : a-b=0
  · rw [hz]; exact dvd_zero _
  rw [dvd_iff (mul_ne_zero hd hz), PadicInt.valuation_mul hd hz] at hh
  exact (dvd_iff hz _).mpr (by omega)

theorem det_commute {R : Type*} [CommRing R] {A B D : Matrix I I R}
    (he : D * A = B * D) :
    C D.det * A.charpolyRev = C D.det * B.charpolyRev := by
  have hh : D.map C * (1 - (X : R[X]) • A.map C) =
      (1 - (X : R[X]) • B.map C) * D.map C := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, he]
  rw [charpolyRev,charpolyRev,RingHom.map_det,RingHom.mapMatrix_apply,
    ← det_mul, hh, det_mul,mul_comm]

/-- Intertwining modulo a sufficiently high power gives equality
of reversed characteristic polynomials at the requested precision. -/
theorem intertwiners {A B D : Matrix I I O} (hd : D.det ≠ 0)
    (he : (D*A).map (PadicInt.toZModPow (m+D.det.valuation)) =
      (B*D).map (PadicInt.toZModPow (m+D.det.valuation))) :
    πX A.charpolyRev = πX B.charpolyRev := by
  rw [Matrix.map_mul, Matrix.map_mul] at he
  have hh := det_commute he
  rw [← map_rev, ← map_rev, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hh
  ext i
  simp only [coe_mapRingHom, coeff_map]
  apply cancel_scalar hd
  rw [map_mul, map_mul]
  have hu := congrArg (fun P : (ZMod (p^(m+D.det.valuation)))[X] => P.coeff i) hh
  simp only [coeff_C_mul,coe_mapRingHom,coeff_map] at hu
  exact hu

/-- The factor det(D) on each low row keeps the upper right block integral. -/
def extend (I : Type*) [DecidableEq I] (D : Matrix J J O) : Matrix (I ⊕ J) (I ⊕ J) O :=
  fromBlocks (D.det • (1 : Matrix I I O)) 0 0 D

theorem extend_ne (I : Type*) [Fintype I] [DecidableEq I]
    {D : Matrix J J O} (hd : D.det ≠ 0) : (extend I D).det ≠ 0 := by
  rw [extend,det_fromBlocks_zero₂₁,det_smul,det_one,mul_one]
  exact mul_ne_zero (pow_ne_zero _ hd) hd

theorem block_commute {A : Matrix (I ⊕ J) (I ⊕ J) O} {D B : Matrix J J O}
    (hl : (D*A.toBlocks₂₁).map π = 0) (hr : (D*A.toBlocks₂₂).map π = (B*D).map π) :
    (extend I D * A).map π =
      (fromBlocks A.toBlocks₁₁ (A.toBlocks₁₂ * D.adjugate) 0 B * extend I D).map π := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  simp only [extend, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
    Matrix.mul_assoc, adjugate_mul, fromBlocks_map, hl, hr, smul_zero, Matrix.map_zero _ (map_zero π)]

/-- Precision needed before taking a block determinant. -/
def threshold (I : Type*) [Fintype I] [DecidableEq I] (D : Matrix J J O) (s : ℕ) :=
  Fintype.card (I ⊕ J) * (s+1) * s + (extend I D).det.valuation

theorem block_height {A : Matrix (I ⊕ J) (I ⊕ J) O} {D B : Matrix J J O}
    (hd : D.det ≠ 0) (ha : Height A.toBlocks₁₁ s x) (hb : Height B s y)
    (hl : (D*A.toBlocks₂₁).map (PadicInt.toZModPow (threshold I D s)) = 0)
    (hr : (D*A.toBlocks₂₂).map (PadicInt.toZModPow (threshold I D s)) =
      (B*D).map (PadicInt.toZModPow (threshold I D s))) :
    Height A s (x+y) := by
  have he := intertwiners (m := Fintype.card (I ⊕ J)*(s+1)*s)
    (extend_ne I hd) (block_commute hl hr)
  exact close le_rfl he.symm (blocks _ ha hb)

end PaperLean.Radius
