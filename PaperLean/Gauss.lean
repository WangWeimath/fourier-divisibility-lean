module

public import PaperLean.Elementary
public import PaperLean.Determinant
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Integral normalization and the Gauss valuation in Appendix A.4

Start after division by the specified row powers. The first block of columns
is still unnormalized. Witnesses for integral row quotients are recorded as
factorizations, so no division by a nonunit is built into the definition.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Truncation

open Polynomial Matrix Connecting Module
variable {p : ℕ} [hp : Fact p.Prime]
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "π₀" => (C (p : ℤ_[p]))
local notation "σ" => (Polynomial.mapRingHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))

/-- Minimum valuation of the nonzero coefficients. The second conjunct
excludes the identically zero polynomial. -/
def GaussExact (f : R[X]) (s : ℕ) : Prop :=
  (∀ i, f.coeff i ≠ 0 → s ≤ (f.coeff i).valuation) ∧
  ∃ i, f.coeff i ≠ 0 ∧ (f.coeff i).valuation = s

theorem gauss_mul_constant {a : R} (ha : a ≠ 0) {f : R[X]}
    (hf : Polynomial.map ρ f ≠ 0) : GaussExact (f * C a) a.valuation := by
  constructor
  · intro i hi
    rw [coeff_mul_C] at hi ⊢
    have h : f.coeff i ≠ 0 := fun h => hi (by rw [h, zero_mul])
    rw [PadicInt.valuation_mul h ha]
    exact Nat.le_add_left _ _
  have hex : ∃ i, ρ (f.coeff i) ≠ 0 := by
    by_contra! h
    apply hf
    ext i
    rw [coeff_map, h, coeff_zero]
  obtain ⟨i,hi⟩ := hex
  have hu := (unit_iff _).mpr hi
  refine ⟨i, ?_, ?_⟩
  · rw [coeff_mul_C]
    exact mul_ne_zero hu.ne_zero ha
  · rw [coeff_mul_C, PadicInt.valuation_mul hu.ne_zero ha, unit_valuation hu, zero_add]

variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

/-- Rows below n, degree n, then higher rows.
L is B_{i,-} weighted by p^(n-i-1). The first-column blocks in degree n
and above are YA+p²T and p(ZA+pU) in polynomial coordinates.
The off-diagonal entries to the far right are unrestricted. -/
structure Rows (p : ℕ) [Fact p.Prime] (I J H : Type*) where
  L : Matrix I I ℤ_[p]
  V : Matrix I J ℤ_[p]
  Y : Matrix J I ℤ_[p]
  D : Matrix J J ℤ_[p]
  B : Matrix J J ℤ_[p]
  E : Matrix H H ℤ_[p]
  T : Matrix J I ℤ_[p][X]
  Z : Matrix H I ℤ_[p][X]
  U : Matrix H I ℤ_[p][X]
  V' : Matrix I J ℤ_[p][X]
  W : Matrix H J ℤ_[p][X]
  E' : Matrix H H ℤ_[p][X]
  tail : Matrix (I ⊕ J) H ℤ_[p][X]

variable (r : Rows p I J H)

/-- The normalized rows of the manuscript before the column operation. -/
def original (A : Matrix I I R) :=
  fromBlocks (fromBlocks
    (A.map C - (X : R[X]) • (π₀ • r.L.map C))
    (r.V.map C + π₀ • r.V')
    (r.Y.map C * A.map C + π₀ • (π₀ • r.T))
    (r.D.map C - (X : R[X]) • r.B.map C))
    r.tail (fromCols (π₀ • (r.Z * A.map C + π₀ • r.U)) (π₀ • r.W))
    (-((X : R[X]) • r.E.map C) + π₀ • r.E')

/-- An integral formula for the result of multiplying the low columns by
A⁻¹. Only S=p A⁻¹ occurs in the formula. -/
def normalized (S : Matrix I I R) :=
  fromBlocks (fromBlocks
    (1 - (X : R[X]) • (r.L * S).map C)
    (r.V.map C + π₀ • r.V')
    (r.Y.map C + π₀ • (r.T * S.map C))
    (r.D.map C - (X : R[X]) • r.B.map C))
    r.tail (fromCols (π₀ • (r.Z + r.U * S.map C)) (π₀ • r.W))
    (-((X : R[X]) • r.E.map C) + π₀ • r.E')

def extendLow (J H : Type*) [DecidableEq J] [DecidableEq H] (A : Matrix I I R) :=
  fromBlocks (fromBlocks (A.map C) 0 0 (1 : Matrix J J R[X])) 0 0 (1 : Matrix H H R[X])

theorem det_extendLow (A : Matrix I I R) :
    (extendLow J H A).det = C A.det := by
  rw [extendLow, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, det_one, mul_one,
    mul_one, RingHom.map_det, RingHom.mapMatrix_apply]

private theorem mapped_product {S A : Matrix I I R} (h : S*A = (p : R) • (1 : Matrix I I R)) :
    S.map C * A.map C = π₀ • (1 : Matrix I I R[X]) := by
  rw [← Matrix.map_mul, h, smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_map C_0]

theorem normalize_eq {S A : Matrix I I R} (h : S*A = (p : R) • (1 : Matrix I I R)) :
    original r A = normalized r S * extendLow J H A := by
  simp only [original, normalized, extendLow, fromBlocks_multiply,
    fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.map_mul, Matrix.mul_assoc, mapped_product h, Matrix.mul_smul, smul_add]

private theorem reduce_constants {m n : Type*} (A : Matrix m n R) :
    (A.map C).map σ = (A.map ρ).map C := by
  apply Matrix.ext
  intro i j
  exact Polynomial.map_C ρ

private theorem reduce_p {m n : Type*} (M : Matrix m n R[X]) :
    (π₀ • M).map σ = 0 := by
  apply Matrix.ext
  intro i j
  simp [Matrix.smul_apply, Polynomial.coe_mapRingHom]

private theorem reduce_X {m n : Type*} (M : Matrix m n R[X]) :
    ((X : R[X]) • M).map σ = (X : K[X]) • M.map σ := by
  apply Matrix.ext
  intro i j
  simp [Matrix.smul_apply, Polynomial.coe_mapRingHom]

omit [Fintype J] [Fintype H] [DecidableEq J] [DecidableEq H] in
/-- The polynomial matrix produced by reduction has exactly the three
blocks required by the residue-field determinant lemma. -/
theorem normalized_mod (S : Matrix I I R) :
    (normalized r S).map σ =
      reduced ((r.L * S).map ρ) (r.V.map ρ) (r.Y.map ρ) (r.D.map ρ)
        (r.B.map ρ) (r.E.map ρ) (r.tail.map σ) := by
  simp only [normalized, reduced, fromBlocks_map, fromCols_map,
    Matrix.map_add _ (map_add σ), Matrix.map_sub _ (map_sub σ),
    Matrix.map_neg _ (map_neg σ), Matrix.map_one _ (map_zero σ) (map_one σ),
    reduce_X, reduce_p, reduce_constants, add_zero, fromCols_zero]

/-- Left alternative: V = A V₀, the integral version of A⁻¹ V integral.
Right alternative: the residue of Y kills L, e.g. by its row support. -/
theorem normalized_primitive {S A : Matrix I I R}
    (hS : S * A = (p : R) • (1 : Matrix I I R))
    (hB : IsUnit r.B.det) (hE : IsUnit r.E.det)
    (hz : (∃ V₀, r.V = A * V₀) ∨ r.Y.map ρ * r.L.map ρ = 0) :
    Polynomial.map ρ (normalized r S).det ≠ 0 := by
  change σ (normalized r S).det ≠ 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, normalized_mod]
  apply reduced_det_ne_zero
  · rcases hz with ⟨V₀,hV⟩ | hy
    · left
      rw [hV, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
      apply Matrix.ext
      intro i j
      simp
    · right
      rw [Matrix.map_mul, ← Matrix.mul_assoc, hy, Matrix.zero_mul]
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (unit_iff _).mp hB
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (unit_iff _).mp hE

/-- Combining the actual connecting homomorphism with integral block
normalization gives both Gauss valuation equalities in one statement. -/
theorem local_loss {A : Matrix I I R} {F : (I → K) →ₗ[K] (I → K)}
    (hA : Presents A F) (hi : Function.Injective (boundary hA))
    (hB : IsUnit r.B.det) (hE : IsUnit r.E.det)
    (hz : (∃ V₀, r.V = A * V₀) ∨ r.Y.map ρ * r.L.map ρ = 0) :
    A.det ≠ 0 ∧ A.det.valuation = finrank K F.ker ∧
      GaussExact (original r A).det (finrank K F.ker) := by
  obtain ⟨h0,hv⟩ := det_valuation hA hi
  obtain ⟨S,_,hS⟩ := scaled_inverse hA hi
  refine ⟨h0,hv,?_⟩
  rw [normalize_eq r hS, det_mul, det_extendLow, ← hv]
  exact gauss_mul_constant h0 (normalized_primitive r hS hB hE hz)

end PaperLean.Truncation

