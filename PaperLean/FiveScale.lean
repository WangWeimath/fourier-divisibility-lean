module

public import PaperLean.FiveRows
public import PaperLean.FiveReduction

/-!
# The high block of the basis change

The basis change crosses the cutoff by a multiple of 625.
Its degree-n columns also have a factor of five in higher rows.
These conditions make the conjugated high block integral, with
the same unit determinant as the original high block.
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
local notation "Ω" => (I ⊕ J)

variable {B V : Matrix (I ⊕ J) (I ⊕ J) R}
variable {n : ℕ} {a : I → ℕ} {b : J → ℕ}

/-- The two conditions needed from the change of basis. -/
structure Crosses (b : J → ℕ) (B : Matrix (I ⊕ J) (I ⊕ J) R) : Prop where
  low : ∀ j i, (625 : R) ∣ B.toBlocks₂₁ j i
  cut : ∀ j l, b j ≠ 0 → b l = 0 → (5 : R) ∣ B.toBlocks₂₂ j l

theorem highScale_det (b : J → ℕ) : (highScale b).det ≠ 0 := by
  rw [highScale, det_diagonal]
  apply prod_ne_zero_iff.mpr
  intro j _
  unfold scale
  split <;> norm_num

theorem Crosses.unit (h : Crosses b B) (hb : IsUnit B.det) :
    IsUnit B.toBlocks₂₂.det := by
  have he := (unit_iff _).mp hb
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← fromBlocks_toBlocks (B.map ρ)] at he
  have hz : (B.map ρ).toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro j i
    change ρ (B.toBlocks₂₁ j i) = 0
    apply (zero_iff_dvd _).mpr
    exact dvd_trans (show (↑(5 : ℕ) : R) ∣ 625 from ⟨125,by norm_num⟩) (h.low j i)
  rw [hz, det_fromBlocks_zero₂₁] at he
  rw [unit_iff, RingHom.map_det, RingHom.mapMatrix_apply]
  exact (mul_ne_zero_iff.mp he).2

omit [Fintype I] [DecidableEq I] in
theorem Crosses.conjugate (h : Crosses b B) :
    ∃ P : Matrix J J R, B.toBlocks₂₂ * highScale b = highScale b * P ∧
      P.det = B.toBlocks₂₂.det := by
  have hd (j l : J) : scale (b j) ∣ B.toBlocks₂₂ j l * scale (b l) := by
    by_cases hj : b j = 0
    · simp [scale, hj]
    rw [scale, ite_eq_right hj]
    by_cases hl : b l = 0
    · exact dvd_mul_of_dvd_left (h.cut j l hj hl) _
    · rw [scale, ite_eq_right hl]
      exact dvd_mul_left _ _
  choose p hp using hd
  have he : B.toBlocks₂₂ * highScale b = highScale b * Matrix.of p := by
    apply Matrix.ext
    intro j l
    rw [highScale, mul_diagonal, diagonal_mul, of_apply, hp]
  refine ⟨Matrix.of p,he,?_⟩
  have hh := congrArg Matrix.det he
  rw [det_mul, det_mul, mul_comm] at hh
  exact (mul_left_cancel₀ (highScale_det b) hh).symm

omit [Fintype I] [DecidableEq I] in
theorem Crosses.lower (h : Crosses b B) :
    ∃ T : Matrix J I R, B.toBlocks₂₁ = (125 : R) • (highScale b * T) := by
  have hd (j : J) (i : I) : (125 : R)*scale (b j) ∣ B.toBlocks₂₁ j i := by
    refine dvd_trans ?_ (h.low j i)
    unfold scale
    split
    · exact ⟨5,by norm_num⟩
    · exact ⟨1,by norm_num⟩
  choose u hu using hd
  refine ⟨Matrix.of u,?_⟩
  apply Matrix.ext
  intro j i
  rw [Matrix.smul_apply, highScale, diagonal_mul, of_apply, smul_eq_mul, hu, mul_assoc]

theorem factors_exist (h : Early n a b V) (hc : Crosses b B) (hb : IsUnit B.det)
    {D : Matrix I I R} (hd : D * V.toBlocks₁₁ = (25 : R) • (1 : Matrix I I R)) :
    Nonempty (Factors B V (lowWeight n a) (highWeight b) (highScale b)) := by
  obtain ⟨Y,K,W,hy,hk,hw⟩ := elimination h hd
  obtain ⟨P,hp,hdet⟩ := hc.conjugate
  obtain ⟨T,ht⟩ := hc.lower
  exact ⟨⟨D,Y,K,W,T,P,hd,hy,hk,hw,ht,hp,hdet.symm ▸ hc.unit hb,highScale_det b⟩⟩

end PaperLean.Five.Integral
