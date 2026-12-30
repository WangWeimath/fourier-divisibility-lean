module

public import PaperLean.Conclusions
import Mathlib.Tactic.Ring

/-!
# Building the truncated model from the original rows

This module supplies the block comparison in Appendix A.4. The three index
types record degrees below, at and above the cutoff. Only the first two
rows at and above the cutoff need a kernel test. The higher rows acquire
an extra factor of p from their degree.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Truncation

open Matrix Polynomial Connecting Finset
variable {p : ℕ} [Fact p.Prime] {I J H : Type*} {n r : ℕ}
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "Ω" => ((I ⊕ J) ⊕ H)
local notation "lo" => (fun i : I => (Sum.inl (Sum.inl i) : Ω))
local notation "mid" => (fun i : J => (Sum.inl (Sum.inr i) : Ω))
local notation "hi" => (fun i : H => (Sum.inr i : Ω))

/-- The three degree ranges in the partition at n. -/
structure DegreeRanges (e : Ω → ℕ) (n : ℕ) : Prop where
  below : ∀ i, e (lo i) < n
  atCut : ∀ j, e (mid j) = n
  above : ∀ h, n < e (hi h)

/-- The three divisibilities needed from equation changeB. -/
structure LowerBlocks (B : Matrix Ω Ω R) : Prop where
  middle : ∀ j i, (p : R)^2 ∣ B (mid j) (lo i)
  high : ∀ h i, (p : R)^2 ∣ B (hi h) (lo i)
  next : ∀ h j, (p : R) ∣ B (hi h) (mid j)

variable {B V : Matrix ((I ⊕ J) ⊕ H) ((I ⊕ J) ⊕ H) ℤ_[p]}
  {e : ((I ⊕ J) ⊕ H) → ℕ}

private theorem zero_of_sq {a : R} (h : (p : R)^2 ∣ a) : ρ a = 0 :=
  (zero_iff_dvd _).mpr (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h)

private theorem det_pair {S : Type*} [Field S] {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (M : Matrix (U ⊕ W) (U ⊕ W) S) (hM : M.det ≠ 0) (h : M.toBlocks₂₁ = 0) :
    M.toBlocks₁₁.det ≠ 0 ∧ M.toBlocks₂₂.det ≠ 0 := by
  have he := congrArg Matrix.det (fromBlocks_toBlocks M)
  rw [h, det_fromBlocks_zero₂₁] at he
  exact mul_ne_zero_iff.mp (he.symm ▸ hM)

section Units
variable [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

/-- Both leading coefficients are units as a consequence of the
invertibility of the original change of basis. -/
theorem LowerBlocks.units (h : LowerBlocks B) (hb : IsUnit B.det) :
    IsUnit (B.submatrix mid mid).det ∧ IsUnit (B.submatrix hi hi).det := by
  have hn := (unit_iff _).mp hb
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hn
  have h₂ : (B.map ρ).toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    rcases j with j|j
    · exact zero_of_sq (h.high i j)
    · exact (zero_iff_dvd _).mpr (h.next i j)
  have h₁ : (B.map ρ).toBlocks₁₁.toBlocks₂₁ = 0 := by
    exact Matrix.ext fun i j => zero_of_sq (h.middle i j)
  obtain ⟨hl,hh⟩ := det_pair _ hn h₂
  have hm := (det_pair _ hl h₁).2
  rw [unit_iff, unit_iff, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply]
  exact ⟨hm,hh⟩

end Units

variable [Fintype I]

/-- The coefficient of X in the low rows, divided by p and with sign reversed. -/
def weightedLow (B : Matrix Ω Ω R) (e : Ω → ℕ) (n : ℕ) : Matrix I I R :=
  Matrix.of fun i j => (p : R)^(n-e (lo i)-1) * B (lo i) (lo j)

/-- The high block after removing a common p. -/
def weightedHigh (V : Matrix Ω Ω R) (e : Ω → ℕ) (n : ℕ) : Matrix H I R :=
  Matrix.of fun h i => (p : R)^(e (hi h)-n-1) * V (hi h) (lo i)

private theorem split_power {a b : ℕ} (h : a < b) (x : R) :
    C ((p : R)^(b-a) * x) = C (p : R) * C ((p : R)^(b-a-1) * x) := by
  rw [← map_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b-a)]

/-- The divided matrix has the integral block form of lemma
local-determinant. The middle and high row identities express divisibility
on the right by A. The other four recorded blocks are determined by B and V. -/
theorem divided_blocks (he : DegreeRanges e n) (hb : LowerBlocks B)
    {Y : Matrix J I R} {Z : Matrix H I R}
    (hy : V.submatrix mid lo = Y * V.submatrix lo lo)
    (hz : weightedHigh V e n = Z * V.submatrix lo lo) :
    ∃ rows : Rows p I J H,
      divided B V e (fun i => min (e i) n) n = original rows (V.submatrix lo lo) ∧
      rows.Y = Y ∧ rows.L = weightedLow B e n ∧ rows.V = V.submatrix lo mid ∧
      rows.B = B.submatrix mid mid ∧ rows.E = B.submatrix hi hi := by
  choose T hT using hb.middle
  choose U hU using hb.high
  choose W hW using hb.next
  let M := divided B V e (fun i => min (e i) n) n
  let rows : Rows p I J H :=
    { L := weightedLow B e n
      V := V.submatrix lo mid
      Y := Y
      D := V.submatrix mid mid
      B := B.submatrix mid mid
      E := B.submatrix hi hi
      T := Matrix.of fun j i => -(X * C (T j i))
      Z := Z.map C
      U := Matrix.of fun h i => -(X * C (U h i))
      V' := Matrix.of fun i j => -(X * C ((p : R)^(n-e (lo i)-1) * B (lo i) (mid j)))
      W := Matrix.of fun h j =>
        C ((p : R)^(e (hi h)-n-1) * V (hi h) (mid j)) - X * C (W h j)
      E' := Matrix.of fun h g => C ((p : R)^(e (hi h)-n-1) * V (hi h) (hi g))
      tail := M.toBlocks₁₂ }
  refine ⟨rows, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have hmid (j : J) (i : I) :
      (Y.map C * (V.submatrix lo lo).map C) j i = C (V (mid j) (lo i)) := by
    rw [← Matrix.map_mul, ← hy]; rfl
  have hhigh (h : H) (i : I) :
      (Z.map C * (V.submatrix lo lo).map C) h i =
        C ((p : R)^(e (hi h)-n-1) * V (hi h) (lo i)) := by
    rw [← Matrix.map_mul, ← hz]; rfl
  apply Matrix.ext
  intro i j
  simp only [original, rows]
  rcases i with (i|j')|h <;> rcases j with (j|i')|g
  · simp only [divided, of_apply, min_eq_left (he.below i).le, Nat.sub_self, pow_zero,
      one_mul, fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.map_apply, submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, weightedLow]
    rw [split_power (he.below i)]
  · simp only [divided, of_apply, min_eq_left (he.below i).le, Nat.sub_self, pow_zero,
      one_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.add_apply, Matrix.map_apply,
      submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [split_power (he.below i)]
    ring
  · rfl
  · simp only [divided, of_apply, he.atCut, min_self, Nat.sub_self, pow_zero, one_mul,
      fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.add_apply, hmid, Matrix.smul_apply,
      smul_eq_mul, hT, map_mul, map_pow]
    ring
  · simp only [divided, of_apply, he.atCut, min_self, Nat.sub_self, pow_zero, one_mul,
      fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.map_apply,
      submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  · rfl
  · simp only [divided, of_apply, min_eq_right (he.above h).le, Nat.sub_self, pow_zero,
      one_mul, fromBlocks_apply₂₁, fromCols_apply_inl, Matrix.add_apply, hhigh,
      Matrix.smul_apply, smul_eq_mul, hU]
    rw [split_power (he.above h), map_mul C ((p : R)^2), map_pow]
    ring
  · simp only [divided, of_apply, min_eq_right (he.above h).le, Nat.sub_self, pow_zero,
      one_mul, fromBlocks_apply₂₁, fromCols_apply_inr, Matrix.smul_apply, smul_eq_mul, hW]
    rw [split_power (he.above h), map_mul C (p : R)]
    ring
  · simp only [divided, of_apply, min_eq_right (he.above h).le, Nat.sub_self, pow_zero,
      one_mul, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply,
      submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [split_power (he.above h)]
    ring

omit [Fintype I] in
/-- The support of the low rows modulo p is contained in degree n-1. -/
theorem weightedLow_zero (he : DegreeRanges e n) (i j : I) (h : e (lo i) + 1 ≠ n) :
    (weightedLow B e n).map ρ i j = 0 := by
  have ht := he.below i
  simp [weightedLow, zero_pow (by omega : n-e (lo i)-1 ≠ 0)]

/-- Only the first high row can survive modulo p. -/
theorem weightedHigh_kernel (he : DegreeRanges e n) (x : I → K)
    (hx : ∀ h, e (hi h) = n+1 → ((V.submatrix hi lo).map ρ *ᵥ x) h = 0) :
    (weightedHigh V e n).map ρ *ᵥ x = 0 := by
  funext h
  by_cases hh : e (hi h) = n+1
  · simpa [mulVec, dotProduct, weightedHigh, hh] using hx h hh
  · have ht := he.above h
    simp [mulVec, dotProduct, weightedHigh, zero_pow (by omega : e (hi h)-n-1 ≠ 0)]

/-- Two ways of testing the cutoff. In the first case both signs are
allowed. In the second case it is enough to test columns of degree n-1. -/
def CutoffTest (V : Matrix Ω Ω R) (e : Ω → ℕ) (n : ℕ) : Prop :=
  (∃ ε δ : K, ((V.submatrix lo lo).map ρ)ᵀ = ε • (V.submatrix lo lo).map ρ ∧
    (V.submatrix lo mid).map ρ = δ • ((V.submatrix mid lo).map ρ)ᵀ) ∨
  ∀ Y : Matrix J I R, V.submatrix mid lo = Y * V.submatrix lo lo →
    ∀ j i, e (lo i) + 1 = n → (p : R) ∣ Y j i

variable [DecidableEq I] {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}

/-- The row tests are imposed on V before any division by A. -/
structure RowTests (V : Matrix Ω Ω R) (e : Ω → ℕ) (n : ℕ)
    (F : (I → K) →ₗ[K] (I → K)) : Prop where
  middle : ∀ x ∈ F.ker, (V.submatrix mid lo).map ρ *ᵥ x = 0
  next : ∀ x ∈ F.ker, ∀ h, e (hi h) = n+1 → ((V.submatrix hi lo).map ρ *ᵥ x) h = 0
  cutoff : CutoffTest V e n

theorem RowTests.alternative (test : RowTests V e n F) (he : DegreeRanges e n)
    (hA : Presents (V.submatrix lo lo) F) (hinj : Function.Injective (boundary hA))
    (Y : Matrix J I R) (hy : V.submatrix mid lo = Y * V.submatrix lo lo) :
    (∃ V₀, V.submatrix lo mid = V.submatrix lo lo * V₀) ∨
      Y.map ρ * (weightedLow B e n).map ρ = 0 := by
  rcases test.cutoff with ⟨ε,δ,ha,hv⟩ | h
  · exact Or.inl (transpose_cutoff hA hinj _ _ ε δ ha hv test.middle)
  right
  apply Matrix.ext
  intro j k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases ht : e (lo i) + 1 = n
  · rw [Matrix.map_apply, (zero_iff_dvd _).mpr (h Y hy j i ht), zero_mul]
  · rw [weightedLow_zero he i k ht, mul_zero]

variable [Fintype J] [Fintype H] [DecidableEq J] [DecidableEq H]

/-- The original basis change and row multiplicity data. -/
structure BasisData (U B V : Matrix Ω Ω R) (e : Ω → ℕ) (r n : ℕ) : Prop where
  ranges : DegreeRanges e n
  unit : IsUnit B.det
  action : B * U = diagonal (fun i => (p : R)^e i) * V
  lower : LowerBlocks B
  multiplicity : ∀ j < n, (univ.filter fun i => e i = j).card = (p+1)*r

variable {U : Matrix ((I ⊕ J) ⊕ H) ((I ⊕ J) ⊕ H) ℤ_[p]}

omit [Fact p.Prime] [DecidableEq I] [DecidableEq J] [DecidableEq H] in
private theorem counts_min (h : ∀ j < n, (univ.filter fun i => e i = j).card = (p+1)*r) :
    Counts (fun i => min (e i) n) ((p+1)*r) n n := by
  refine ⟨fun i => by omega, ?_⟩
  intro j hj
  rw [← h j hj]
  congr 1
  exact filter_congr fun i _ => by omega

/-- Construct the model from the original degrees, change of basis, and
tests on the two boundary rows. In particular neither the comparison of
polynomial blocks nor the invertibility of the two diagonal subblocks
needs to be supplied. -/
theorem BasisData.model (basis : BasisData U B V e r n)
    (hA : Presents (V.submatrix lo lo) F) (hinj : Function.Injective (boundary hA))
    (test : RowTests V e n F) :
    ∃ m : Model U (V.submatrix lo lo) r n, m.B = B ∧ m.V = V ∧ m.e = e := by
  obtain ⟨Y,hy⟩ := (row_integral_iff hA hinj (V.submatrix mid lo)).mpr test.middle
  obtain ⟨Z,hz⟩ := (row_integral_iff hA hinj (weightedHigh V e n)).mpr
    (fun x hx => weightedHigh_kernel basis.ranges x (test.next x hx))
  obtain ⟨rows,he,hY,hL,hV,hB,hE⟩ := divided_blocks basis.ranges basis.lower hy hz
  obtain ⟨hm,ht⟩ := basis.lower.units basis.unit
  refine ⟨⟨B,V,e,basis.unit,basis.action,counts_min basis.multiplicity,rows,he,
    by rw [hB]; exact hm,by rw [hE]; exact ht,?_⟩,rfl,rfl,rfl⟩
  rw [hY,hL,hV]
  exact test.alternative basis.ranges hA hinj Y hy

/-- Untwisted height without a separate Model hypothesis. -/
theorem BasisData.untwisted_area {a t : ℕ} (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (basis : BasisData U B V e r (p*p^a-t+1))
    {hA : Presents (V.submatrix lo lo) F} (data : AppendixA.Expansion hA r a t)
    (test : RowTests V e (p*p^a-t+1) F) :
    let n := p*p^a-t+1
    Height U n ((↑((p+1)*r * (n*(n+1)/2)) : ℤ) - ↑(2*r*n)) := by
  obtain ⟨m,_⟩ := basis.model hA (AppendixA.expansion_injective hp5 ht htq data) test
  exact Truncation.untwisted_area hp5 ht htq data m

/-- Quadratic height for D = P, with the same boundary row tests. -/
theorem BasisData.quadratic_area {q t : ℕ} (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ q)
    (basis : BasisData U B V e r (p*q-t+1))
    {hA : Presents (V.submatrix lo lo) F} (data : AppendixB.Expansion hA r ((p+1)/2) q t)
    (test : RowTests V e (p*q-t+1) F) :
    let n := p*q-t+1
    Height U n ((↑((p+1)*r * (n*(n+1)/2)) : ℤ) - ↑(r*((p+1)/2+1)*n)) := by
  have hinj := AppendixB.expansion_injective hp5 (by omega) (by omega) ht htq data
  obtain ⟨m,_⟩ := basis.model hA hinj test
  exact Truncation.quadratic_area hp5 ht htq data m

end PaperLean.Truncation
