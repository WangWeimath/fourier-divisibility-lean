module

public import PaperLean.Connecting

/-!
# Elementary divisors from the connecting homomorphism

Choose a residue basis adapted to ker F, lift it to P, and divide just the
kernel columns of A P by p. The boundary criterion shows the resulting Q
is invertible. Thus A P = Q D is an integral two-sided diagonalization.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Connecting

open Matrix Module Finset
variable {p : ℕ} [hp : Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℤ_[p]} {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

private def insertCoords (p : ℕ) [Fact p.Prime] (S : Finset I) :
    (↥S → ZMod p) →ₗ[ZMod p] (I → ZMod p) where
  toFun x i := if hi : i ∈ S then x ⟨i,hi⟩ else 0
  map_add' x y := by funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by funext i; by_cases h : i ∈ S <;> simp [h]

omit [Fintype I] in
private theorem coords_range (S : Finset I) (x : I → K) :
    x ∈ (insertCoords p S).range ↔ ∀ i ∉ S, x i = 0 := by
  constructor
  · rintro ⟨w,rfl⟩ i hi
    simp [insertCoords, hi]
  · intro h
    refine ⟨fun i => x i.val, ?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [insertCoords, hi]
    · simp [insertCoords, hi, h i hi]

theorem unit_det_iff (P : Matrix I I R) :
    IsUnit P.det ↔ Function.Injective (P.map ρ).mulVec := by
  rw [unit_iff, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, RingHom.map_det, RingHom.mapMatrix_apply]

private theorem adapted (F : (I → K) →ₗ[K] (I → K)) :
    ∃ (S : Finset I) (P : Matrix I I R),
      S.card = finrank K F.ker ∧ IsUnit P.det ∧
      ∀ x, F (P.map ρ *ᵥ x) = 0 ↔ ∀ i ∉ S, x i = 0 := by
  have hle : finrank K F.ker ≤ (univ : Finset I).card := by
    simpa using F.ker.finrank_le
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq hle
  have hi : Function.Injective (insertCoords p S) := by
    intro v w h
    funext i
    simpa [insertCoords, i.property] using congrFun h i.val
  have hd : finrank K (insertCoords p S).range = finrank K F.ker := by
    rw [LinearMap.finrank_range_of_inj hi]
    simp [hs]
  let e := LinearEquiv.ofFinrankEq _ _ hd
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  let U := LinearMap.toMatrix' g.toLinearMap
  let P : Matrix I I R := Matrix.of fun i j => ((U i j).val : R)
  have hP : P.map ρ = U := by ext i j; simp [P]
  have hx (x : I → K) : P.map ρ *ᵥ x = g x := by
    rw [hP]
    exact LinearMap.toMatrix'_mulVec _ _
  refine ⟨S,P,hs,(unit_det_iff P).mpr ?_,fun x => ?_⟩
  · intro x y h
    rw [hx, hx] at h
    exact g.injective h
  rw [hx, ← coords_range, ← LinearMap.mem_ker]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := e.surjective ⟨g x,h⟩
    have hw' : w.val = x := g.injective ((hg w).symm.trans (congrArg Subtype.val hw))
    exact hw' ▸ w.property
  · intro h
    rw [← hg ⟨x,h⟩]
    exact (e ⟨x,h⟩).property

/-- D has p on S and 1 elsewhere. D(Sᶜ) is its complementary factor. -/
def diagP (p : ℕ) [Fact p.Prime] (S : Finset I) : Matrix I I ℤ_[p] :=
  diagonal fun i => if i ∈ S then (p : ℤ_[p]) else 1

theorem diagP_mul (S : Finset I) :
    diagP p S * diagP p Sᶜ = (p : R) • (1 : Matrix I I R) := by
  rw [diagP, diagP, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem det_diagP (S : Finset I) : (diagP p S).det = (p : R)^S.card := by
  rw [diagP, det_diagonal, ← Finset.prod_filter]
  simp

private theorem divide_columns (hA : Presents A F) (S : Finset I) (P : Matrix I I R)
    (had : ∀ x, F (P.map ρ *ᵥ x) = 0 ↔ ∀ i ∉ S, x i = 0) :
    ∃ Q : Matrix I I R, A * P = Q * diagP p S := by
  have hd (i j : I) : ∃ q : R, (A * P) i j = q * (if j ∈ S then (p : R) else 1) := by
    by_cases hj : j ∈ S
    · have hv : F (P.map ρ *ᵥ Pi.single j 1) = 0 := by
        apply (had _).mpr
        intro k hk
        have hkj : k ≠ j := by rintro rfl; contradiction
        simp [hkj]
      have hl : red (A *ᵥ (P *ᵥ Pi.single j 1)) = 0 := by
        rw [hA, red_mulVec]
        have hsingle : red (Pi.single j (1 : R)) = Pi.single j 1 := by
          funext k
          by_cases h : k = j <;> simp [red, h]
        rw [hsingle, hv]
      rw [mulVec_mulVec, mulVec_single_one] at hl
      obtain ⟨q,hq⟩ := (zero_iff_dvd ((A * P) i j)).mp (congrFun hl i)
      exact ⟨q, by rw [ite_eq_left hj, hq, mul_comm]⟩
    · exact ⟨(A * P) i j, by rw [ite_eq_right hj, mul_one]⟩
  choose q hq using hd
  refine ⟨Matrix.of q, ?_⟩
  apply Matrix.ext
  intro i j
  rw [diagP, mul_diagonal]
  exact hq i j

private theorem divided_unit (hA : Presents A F) (hs : Simple A) (S : Finset I)
    (P Q : Matrix I I R) (hP : IsUnit P.det)
    (had : ∀ x, F (P.map ρ *ᵥ x) = 0 ↔ ∀ i ∉ S, x i = 0)
    (he : A * P = Q * diagP p S) : IsUnit Q.det := by
  rw [unit_det_iff]
  change Function.Injective (Q.map ρ).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨z, rfl⟩ := red_surjective v
  have hz : red (Q *ᵥ z) = 0 := (red_mulVec Q z).trans hv
  have ht : A *ᵥ (P *ᵥ (diagP p Sᶜ *ᵥ z)) = (p : R) • (Q *ᵥ z) := by
    rw [mulVec_mulVec _ A, he, mulVec_mulVec, Matrix.mul_assoc, diagP_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
  have hzero := hs _ _ ht hz
  rw [red_mulVec] at hzero
  have hcomp : red (diagP p Sᶜ *ᵥ z) = 0 :=
    (unit_det_iff P |>.mp hP) (hzero.trans (mulVec_zero _).symm)
  have hS (i : I) (hi : i ∈ S) : red z i = 0 := by
    have h := congrFun hcomp i
    simpa [red, diagP, mulVec_diagonal, hi] using h
  have hdz : red (diagP p S *ᵥ z) = red z := by
    funext i
    by_cases hi : i ∈ S
    · rw [hS i hi]
      simp [red, diagP, mulVec_diagonal, hi]
    · simp [red, diagP, mulVec_diagonal, hi]
  have hker : F (P.map ρ *ᵥ red z) = 0 := by
    rw [← red_mulVec, ← hA, mulVec_mulVec, he, ← mulVec_mulVec, red_mulVec, hdz]
    exact hv
  funext i
  by_cases hi : i ∈ S
  · exact hS i hi
  · exact (had _).mp hker i hi

/-- Integral Smith coordinates with exactly dim ker F entries equal to p.
This constructs both basis changes from injectivity of the boundary map. -/
theorem diagonalize (hA : Presents A F) (hi : Function.Injective (boundary hA)) :
    ∃ (S : Finset I) (P Q : Matrix I I R), S.card = finrank K F.ker ∧
      IsUnit P.det ∧ IsUnit Q.det ∧ A * P = Q * diagP p S := by
  obtain ⟨S,P,hcard,hP,had⟩ := adapted F
  obtain ⟨Q,he⟩ := divide_columns hA S P had
  exact ⟨S,P,Q,hcard,hP,divided_unit hA ((injective_iff_simple hA).mp hi) S P Q hP had he,he⟩

theorem unit_valuation {a : R} (ha : IsUnit a) : a.valuation = 0 := by
  obtain ⟨u,rfl⟩ := ha
  have h := PadicInt.valuation_mul u.ne_zero u⁻¹.ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at h
  omega

/-- The determinant has the predicted valuation and is genuinely nonzero. -/
theorem det_valuation (hA : Presents A F) (hi : Function.Injective (boundary hA)) :
    A.det ≠ 0 ∧ A.det.valuation = finrank K F.ker := by
  obtain ⟨S,P,Q,hcard,hP,hQ,he⟩ := diagonalize hA hi
  have h := congrArg Matrix.det he
  rw [det_mul, det_mul, det_diagP] at h
  have hp0 : (p : R)^S.card ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h0 : A.det ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at h
    exact mul_ne_zero hQ.ne_zero hp0 h.symm
  refine ⟨h0, ?_⟩
  have hv := congrArg PadicInt.valuation h
  rw [PadicInt.valuation_mul h0 hP.ne_zero, PadicInt.valuation_mul hQ.ne_zero hp0,
    unit_valuation hP, unit_valuation hQ, PadicInt.valuation_pow, PadicInt.valuation_p,
    mul_one, add_zero, zero_add, hcard] at hv
  exact hv

private theorem inverse_of_diagonal {S : Finset I} {P Q : Matrix I I R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (he : A * P = Q * diagP p S) :
    ∃ B : Matrix I I R, A * B = (p : R) • (1 : Matrix I I R) ∧
      B * A = (p : R) • (1 : Matrix I I R) := by
  refine ⟨P * diagP p Sᶜ * Q⁻¹, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc Q, diagP_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Q.mul_nonsing_inv hQ]
  · have he' : Q⁻¹ * (A * P) = diagP p S := by
      rw [he, Q.nonsing_inv_mul_cancel_left _ hQ]
    have hed : diagP p Sᶜ * diagP p S = (p : R) • (1 : Matrix I I R) := by
      simpa only [compl_compl] using diagP_mul (p := p) Sᶜ
    calc
      _ = P * (diagP p Sᶜ * (Q⁻¹ * (A * P))) * P⁻¹ := by
        simp only [Matrix.mul_assoc, P.mul_nonsing_inv hP, Matrix.mul_one]
      _ = _ := by rw [he', hed, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        P.mul_nonsing_inv hP]

/-- The integral matrix form of p·A⁻¹. Both identities hold over ℤ_p. -/
theorem scaled_inverse (hA : Presents A F) (hi : Function.Injective (boundary hA)) :
    ∃ B : Matrix I I R, A * B = (p : R) • (1 : Matrix I I R) ∧
      B * A = (p : R) • (1 : Matrix I I R) := by
  obtain ⟨S,P,Q,_,hP,hQ,he⟩ := diagonalize hA hi
  exact inverse_of_diagonal hP hQ he

/-- Converse: every integral left inverse up to p rules out a higher
elementary divisor. -/
theorem simple_of_scaled_inverse {B : Matrix I I R}
    (he : B * A = (p : R) • (1 : Matrix I I R)) : Simple A := by
  intro x y hy hz
  have h : x = B *ᵥ y := by
    apply smul_right_injective (I → R) (show (p : R) ≠ 0 from NeZero.ne _)
    dsimp only
    rw [← mulVec_smul, ← hy, mulVec_mulVec, he, smul_mulVec, one_mulVec]
  rw [h, red_mulVec, hz, mulVec_zero]

theorem smith_criterion (hA : Presents A F) :
    Function.Bijective (boundary hA) ↔
      ∃ (S : Finset I) (P Q : Matrix I I R), S.card = finrank K F.ker ∧
        IsUnit P.det ∧ IsUnit Q.det ∧ A * P = Q * diagP p S := by
  refine ⟨fun h => diagonalize hA h.1, ?_⟩
  rintro ⟨S,P,Q,_,hP,hQ,he⟩
  rw [bijective_iff_simple]
  obtain ⟨B,_,hB⟩ := inverse_of_diagonal hP hQ he
  exact simple_of_scaled_inverse hB

/-- Equation local-inverse, with the genuine quotient isomorphism. -/
theorem inverse_formula (hA : Presents A F) (hb : Function.Bijective (boundary hA))
    {B : Matrix I I R} (he : A * B = (p : R) • (1 : Matrix I I R)) (y : I → R) :
    ((LinearEquiv.ofBijective (boundary hA) hb).symm (F.range.mkQ (red y))).val =
      red (B *ᵥ y) := by
  have hx : A *ᵥ B *ᵥ y = (p : R) • y := by
    rw [mulVec_mulVec, he, smul_mulVec, one_mulVec]
  have hk : red (B *ᵥ y) ∈ F.ker := by rw [LinearMap.mem_ker, ← hA, hx, red_p]
  let v : F.ker := ⟨red (B *ᵥ y),hk⟩
  have hv := boundary_eq hA (v := v) (x := B *ᵥ y) rfl hx
  rw [← hv]
  exact congrArg Subtype.val ((LinearEquiv.ofBijective (boundary hA) hb).symm_apply_apply v)

/-- Explicit comparison with the inverse over the fraction field. -/
theorem integral_p_inv (hA : Presents A F) (hi : Function.Injective (boundary hA)) :
    ∃ B : Matrix I I R, B.map (algebraMap R ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap R ℚ_[p]))⁻¹ := by
  let f := algebraMap R ℚ_[p]
  obtain ⟨B,hB,_⟩ := scaled_inverse hA hi
  have hu : IsUnit (A.map f).det := by
    rw [isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact PadicInt.coe_ne_zero.mpr (det_valuation hA hi).1
  have hh : A.map f * B.map f = (p : ℚ_[p]) • (1 : Matrix I I ℚ_[p]) := by
    rw [← Matrix.map_mul, hB, smul_one_eq_diagonal, smul_one_eq_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h]
  refine ⟨B, ?_⟩
  change B.map f = (p : ℚ_[p]) • (A.map f)⁻¹
  rw [← (A.map f).nonsing_inv_mul_cancel_left (B.map f) hu, hh, Matrix.mul_smul, Matrix.mul_one]

/-- The image used at the cutoff in A.4. -/
theorem inverse_range (hA : Presents A F) (hb : Function.Bijective (boundary hA))
    {B : Matrix I I R} (he : A * B = (p : R) • (1 : Matrix I I R)) :
    (B.map ρ).mulVecLin.range = F.ker := by
  ext v
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := red_surjective x
    rw [mulVecLin_apply, ← red_mulVec, ← inverse_formula hA hb he]
    exact Subtype.property _
  · intro hv
    let w : F.ker := ⟨v,hv⟩
    obtain ⟨u,hu⟩ := F.range.mkQ_surjective (boundary hA w)
    obtain ⟨y,rfl⟩ := red_surjective u
    refine ⟨red y, ?_⟩
    rw [mulVecLin_apply, ← red_mulVec, ← inverse_formula hA hb he, hu]
    exact congrArg Subtype.val ((LinearEquiv.ofBijective (boundary hA) hb).symm_apply_apply w)

end PaperLean.Connecting

