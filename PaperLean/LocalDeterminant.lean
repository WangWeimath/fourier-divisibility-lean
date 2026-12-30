module

public import PaperLean.Model

/-!
# The determinant lemma with arbitrary integral input blocks

The equality M=N·diag(A,I) expresses the normalized product
without passing to the fraction field. The three integral right
factorizations in the hypotheses say that p A⁻¹, Yₙ and Yₙ₊₁ are
integral. No connecting map or choice of coordinates is required.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Truncation

open Matrix Polynomial Connecting Finset
variable {p : ℕ} [Fact p.Prime] {I J H : Type*} {n : ℕ}
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "Ω" => ((I ⊕ J) ⊕ H)
local notation "lo" => (fun i : I => (Sum.inl (Sum.inl i) : Ω))
local notation "mid" => (fun i : J => (Sum.inl (Sum.inr i) : Ω))
local notation "hi" => (fun i : H => (Sum.inr i : Ω))

variable [Fintype I] [DecidableEq I]
variable {B V : Matrix ((I ⊕ J) ⊕ H) ((I ⊕ J) ⊕ H) ℤ_[p]}
variable {e : ((I ⊕ J) ⊕ H) → ℕ}
local notation "A" => (V.submatrix lo lo)

theorem weightedHigh_factor (he : DegreeRanges e n)
    {S : Matrix I I R} (hS : S*A = (p : R) • (1 : Matrix I I R))
    (hn : ∀ h, e (hi h) = n+1 → ∃ z : I → R, ∀ i, V (hi h) (lo i) = (z ᵥ* A) i) :
    ∃ Z : Matrix H I R, weightedHigh V e n = Z * A := by
  have hh (h : H) : ∃ z : I → R, ∀ i, weightedHigh V e n h i = (z ᵥ* A) i := by
    by_cases ht : e (hi h) = n+1
    · obtain ⟨z,hz⟩ := hn h ht
      exact ⟨z,fun i => by simpa [weightedHigh,ht] using hz i⟩
    · have hr := he.above h
      let v : I → R := fun i => V (hi h) (lo i)
      let k := e (hi h)-n-2
      refine ⟨(p : R)^k • (v ᵥ* S),?_⟩
      intro i
      rw [smul_vecMul,vecMul_vecMul,hS,vecMul_smul,vecMul_one,smul_smul,
        ← pow_succ,show k+1 = e (hi h)-n-1 by unfold k; omega]
      rfl
  choose z hz using hh
  exact ⟨Matrix.of z,Matrix.ext hz⟩

variable [Fintype J] [Fintype H] [DecidableEq J] [DecidableEq H]

/-- Lemma local-determinant, with both alternatives in the manuscript. -/
theorem local_determinant (he : DegreeRanges e n) (hb : LowerBlocks B) (hu : IsUnit B.det)
    (ha : (V.submatrix lo lo).det ≠ 0) {S : Matrix I I R} (hS : S*A = (p : R) • (1 : Matrix I I R))
    {Y : Matrix J I R} (hy : V.submatrix mid lo = Y*A)
    (hn : ∀ h, e (hi h) = n+1 → ∃ z : I → R, ∀ i, V (hi h) (lo i) = (z ᵥ* A) i)
    (halt : (∃ T, V.submatrix lo mid = A*T) ∨
      (∀ j i, e (lo i)+1 = n → (p : R) ∣ Y j i)) :
    let M := divided B V e (fun i => min (e i) n) n
    (∃ N : Matrix Ω Ω R[X], M=N*extendLow J H A ∧ Polynomial.map ρ N.det ≠ 0) ∧
      GaussExact M.det (V.submatrix lo lo).det.valuation := by
  obtain ⟨Z,hz⟩ := weightedHigh_factor he hS hn
  obtain ⟨rows,hM,hY,hL,hV,hB,hE⟩ := divided_blocks he hb hy hz
  obtain ⟨h₁,h₂⟩ := hb.units hu
  have hp : Polynomial.map ρ (normalized rows S).det ≠ 0 := by
    apply normalized_primitive rows hS (hB.symm ▸ h₁) (hE.symm ▸ h₂)
    rw [hY,hL,hV]
    rcases halt with h|h
    · exact Or.inl h
    right
    apply Matrix.ext
    intro j k
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases ht : e (lo i)+1 = n
    · rw [Matrix.map_apply,(zero_iff_dvd _).mpr (h j i ht),zero_mul]
    · rw [weightedLow_zero he i k ht,mul_zero]
  dsimp only
  rw [hM,normalize_eq rows hS]
  refine ⟨⟨_,rfl,hp⟩,?_⟩
  rw [det_mul,det_extendLow]
  exact gauss_mul_constant ha hp

end PaperLean.Truncation
