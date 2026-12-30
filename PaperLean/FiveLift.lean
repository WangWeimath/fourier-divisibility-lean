module

public import PaperLean.Elementary
public import PaperLean.Five
import Mathlib.Tactic.Ring

/-!
# The integral lifting argument of lemma five-large

The certificate matrices live only modulo 625. All conclusions use
actual equalities over the 5-adic integers or their fraction field.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Five

open Matrix

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "R" => ℤ_[5]
local notation "S" => ZMod 625
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
local notation "ρ" => (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)

variable {I J L T : Type*}

private def liftMat (M : Matrix L I S) : Matrix L I R := Matrix.of fun i j => (M i j).val

private theorem liftMat_map (M : Matrix L I S) : (liftMat M).map φ = M := by
  apply Matrix.ext
  intro i j
  simp [liftMat]

private theorem congruent {M N : Matrix L I R} (he : M.map φ = N.map φ) :
    ∃ U : Matrix L I R, M = N + (625 : R) • U := by
  have hd (i : L) (j : I) : (625 : R) ∣ M i j - N i j := by
    have hx : φ (M i j - N i j) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun B : Matrix L I S => B i j) he
    change PadicInt.toZModPow (p := 5) 4 (M i j - N i j) = 0 at hx
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hx
    norm_num at hx
    exact hx
  choose f hf using hd
  exact ⟨Matrix.of f, Matrix.ext fun i j => sub_eq_iff_eq_add'.mp (hf i j)⟩

private theorem map_scale (a : ℕ) (M : Matrix L I R) :
    ((a : R) • M).map φ = (a : S) • M.map φ := by
  apply Matrix.ext
  intro i j
  simp

variable [Fintype I] [DecidableEq I] {A : Matrix I I R}

/-- Correct a lifted right inverse by a matrix congruent to I modulo 25. -/
theorem lift_inverse {B : Matrix I I S} (hB : A.map φ * B = (25 : S) • (1 : Matrix I I S)) :
    ∃ D : Matrix I I R, A * D = (25 : R) • (1 : Matrix I I R) := by
  have hh : (A * liftMat B).map φ = ((25 : R) • (1 : Matrix I I R)).map φ := by
    rw [Matrix.map_mul, liftMat_map, hB]
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [h, map_ofNat]
  obtain ⟨U,hU⟩ := congruent hh
  let Q := (1 : Matrix I I R) + (25 : R) • U
  have hQ : IsUnit Q.det := by
    rw [Connecting.unit_det_iff]
    have eq : Q.map ρ = 1 := by
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [Q, Matrix.one_apply, h, map_ofNat, show (25 : ZMod 5) = 0 by decide]
    rw [eq]
    intro x y h
    simpa using h
  have ha : A * liftMat B = (25 : R) • Q := by
    rw [hU]
    dsimp [Q]
    rw [smul_add, smul_smul, show (25 : R)*25 = 625 by norm_num]
  exact ⟨liftMat B * Q⁻¹, by rw [← Matrix.mul_assoc, ha, Matrix.smul_mul, Q.mul_nonsing_inv hQ]⟩

theorem inverse_bound {D : Matrix I I R} (hD : A * D = (25 : R) • (1 : Matrix I I R)) :
    A.det ≠ 0 ∧ A.det.valuation ≤ 2 * Fintype.card I ∧
    D * A = (25 : R) • (1 : Matrix I I R) := by
  have hdet := congrArg Matrix.det hD
  rw [det_mul, det_smul, det_one, mul_one] at hdet
  have hn : A.det * D.det ≠ 0 := by rw [hdet]; exact pow_ne_zero _ (by norm_num)
  obtain ⟨hA,hD'⟩ := mul_ne_zero_iff.mp hn
  refine ⟨hA, ?_, ?_⟩
  · have hv := congrArg PadicInt.valuation hdet
    rw [PadicInt.valuation_mul hA hD', PadicInt.valuation_pow,
      show (25 : R) = (5 : R)^2 by norm_num, PadicInt.valuation_pow] at hv
    have h5 : (5 : R).valuation = 1 := by simpa using PadicInt.valuation_p (p := 5)
    rw [h5, mul_one, mul_comm] at hv
    omega
  · apply smul_right_injective (Matrix I I R) hA
    change A.det • (D * A) = A.det • ((25 : R) • (1 : Matrix I I R))
    rw [← Matrix.one_mul (D * A), ← Matrix.smul_mul, ← adjugate_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc A, hD, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      adjugate_mul, smul_comm]

/-- The inverse in the fraction field is the one used by the paper. -/
theorem to_fraction {D : Matrix I I R} (hD : A * D = (25 : R) • (1 : Matrix I I R)) :
    D.map (algebraMap R ℚ_[5]) =
      (25 : ℚ_[5]) • (A.map (algebraMap R ℚ_[5]))⁻¹ := by
  let f := algebraMap R ℚ_[5]
  have hu : IsUnit (A.map f).det := by
    rw [isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact PadicInt.coe_ne_zero.mpr (inverse_bound hD).1
  change D.map f = (25 : ℚ_[5]) • (A.map f)⁻¹
  rw [← (A.map f).nonsing_inv_mul_cancel_left (D.map f) hu, ← Matrix.map_mul, hD,
    smul_one_eq_diagonal, diagonal_map (map_zero f)]
  have hd : (fun i : I => f ((fun _ : I => (25 : R)) i)) = fun _ => 25 := by
    funext i
    simp [map_ofNat]
  rw [hd, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]

/-- Lift the four finite identities. H selects the two terminal block
columns. The equality Y*A=R₀ states integrality of the indicated rows
of R₀*A⁻¹, since A has nonzero determinant. -/
theorem five_large {B : Matrix I I S} {Y₀ : Matrix L I S}
    (C : Matrix I J R) (H : Matrix I T R) (R₀ : Matrix L I R) (E : Matrix L J R)
    (hB : A.map φ * B = (25 : S) • (1 : Matrix I I S))
    (hR : Y₀ * A.map φ = R₀.map φ)
    (hE : Y₀ * ((125 : S) • C.map φ) = (125 : S) • E.map φ)
    (hH : Y₀ * ((25 : S) • H.map φ) = 0) :
    A.det ≠ 0 ∧ A.det.valuation ≤ 2 * Fintype.card I ∧
    (∃ D : Matrix I I R, D.map (algebraMap R ℚ_[5]) =
      (25 : ℚ_[5]) • (A.map (algebraMap R ℚ_[5]))⁻¹) ∧
    ∃ (Y : Matrix L I R) (Z : Matrix L T R) (W : Matrix L J R),
      Y * A = R₀ ∧ Y * H = (25 : R) • Z ∧ E - Y * C = (5 : R) • W := by
  obtain ⟨D,hD⟩ := lift_inverse hB
  obtain ⟨ha,hv,hd⟩ := inverse_bound hD
  obtain ⟨U,hU⟩ := congruent (M := R₀) (N := liftMat Y₀ * A)
    (by rw [Matrix.map_mul, liftMat_map, hR])
  rw [Matrix.mul_smul] at hH hE
  have he : (125 : S) • (E.map φ - Y₀ * C.map φ) = 0 := by rw [smul_sub, hE, sub_self]
  obtain ⟨Z₀,hz⟩ := unscale_matrix (a := 25) (b := 25) (by decide) (by decide)
    (Y₀ * H.map φ) (by simpa using hH)
  obtain ⟨W₀,hw⟩ := unscale_matrix (a := 125) (b := 5) (by decide) (by decide)
    (E.map φ - Y₀ * C.map φ) (by simpa using he)
  obtain ⟨U₁,h₁⟩ := congruent (M := liftMat Y₀ * H) (N := ((25 : ℕ) : R) • liftMat Z₀)
    (by rw [Matrix.map_mul, liftMat_map, map_scale, liftMat_map, hz])
  obtain ⟨U₂,h₂⟩ := congruent (M := E - liftMat Y₀ * C) (N := ((5 : ℕ) : R) • liftMat W₀)
    (by rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, liftMat_map, map_scale, liftMat_map, hw])
  simp only [Nat.cast_ofNat] at h₁ h₂
  refine ⟨ha,hv,⟨D,to_fraction hD⟩,liftMat Y₀ + (25 : R) • (U * D),
    liftMat Z₀ + (25 : R) • U₁ + U * D * H, liftMat W₀ + (125 : R) • U₂ - (5 : R) • (U * D * C),
    ?_, ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hd, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, show (25 : R)*25 = 625 by norm_num, hU]
  · rw [Matrix.add_mul, Matrix.smul_mul, h₁, smul_add, smul_add, smul_smul,
      show (25 : R)*25 = 625 by norm_num]
  · rw [Matrix.add_mul, Matrix.smul_mul, ← sub_sub, h₂, smul_sub, smul_add, smul_smul,
      smul_smul, show (5 : R)*125 = 625 by norm_num, show (5 : R)*5 = 25 by norm_num]

end PaperLean.Five
