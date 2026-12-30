module

public import PaperLean.Elementary

/-!
# Scaled inverses at arbitrary prime-power precision

A right inverse up to a factor p^e, checked modulo p^(e+m)
with m positive, gives an exact integral matrix for p^e A⁻¹.
The lifted solution reduces to the given witness modulo p^m.
The same correction works on all rectangular families of rows.
-/

@[expose] public section
noncomputable section
namespace PaperLean.PadicWitness

open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n e m : ℕ} {I J : Type*}
local notation "O" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "S" => ZMod (p^(e+m))
local notation "π" => (PadicInt.toZModPow (p := p) (e+m))
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

def liftMatrix (B : Matrix J I (ZMod (p^n))) : Matrix J I O :=
  Matrix.of fun i j => (B i j).val

theorem reduce_lift (B : Matrix J I (ZMod (p^n))) :
    (liftMatrix B).map (PadicInt.toZModPow n) = B := by
  ext i j
  simp [liftMatrix]

theorem residual {M : Matrix J I O} {Y : Matrix J I O}
    (h : M.map π = (p : S)^e • Y.map π) :
    ∃ V : Matrix J I O, M = (p : O)^e • (Y + (p : O)^m • V) := by
  have hd (i : J) (j : I) : (p : O)^(e+m) ∣ M i j - (p : O)^e * Y i j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
      map_mul,map_pow,map_natCast,sub_eq_zero]
    have he := congrArg (fun B : Matrix J I S => B i j) h
    exact he
  choose V hV using hd
  refine ⟨Matrix.of V,?_⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
    smul_eq_mul,mul_add,← mul_assoc,← pow_add]
  exact sub_eq_iff_eq_add'.mp (hV i j)

variable [Fintype I] [DecidableEq I] {A D : Matrix I I ℤ_[p]}

/-- Exact integral identities, the valuation bound and the interpretation
over the fraction field for one scaled inverse. -/
structure Scaled (A : Matrix I I O) (e : ℕ) (D : Matrix I I O) : Prop where
  right : A*D = (p : O)^e • (1 : Matrix I I O)
  left : D*A = (p : O)^e • (1 : Matrix I I O)
  det_ne : A.det ≠ 0
  valuation : A.det.valuation ≤ e * Fintype.card I
  fraction : D.map (algebraMap O K) =
    (p : K)^e • (A.map (algebraMap O K))⁻¹

theorem scaled_of_right (hD : A*D = (p : O)^e • (1 : Matrix I I O)) : Scaled A e D := by
  have hdet := congrArg Matrix.det hD
  rw [det_mul, det_smul, det_one, mul_one] at hdet
  have h0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn : A.det * D.det ≠ 0 := by rw [hdet]; exact pow_ne_zero _ (pow_ne_zero _ h0)
  obtain ⟨ha,hd⟩ := mul_ne_zero_iff.mp hn
  refine ⟨hD,?_,ha,?_,?_⟩
  · apply smul_right_injective (Matrix I I O) ha
    change A.det • (D*A) = A.det • ((p : O)^e • (1 : Matrix I I O))
    rw [← Matrix.one_mul (D*A), ← Matrix.smul_mul, ← adjugate_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc A,hD,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,adjugate_mul,smul_comm]
  · have hv := congrArg PadicInt.valuation hdet
    rw [PadicInt.valuation_mul ha hd,PadicInt.valuation_pow,PadicInt.valuation_pow,
      PadicInt.valuation_p,mul_one,mul_comm] at hv
    omega
  · let f := algebraMap O K
    have hu : IsUnit (A.map f).det := by
      rw [isUnit_iff_ne_zero,← RingHom.mapMatrix_apply,← RingHom.map_det]
      exact PadicInt.coe_ne_zero.mpr ha
    change D.map f = (p : K)^e • (A.map f)⁻¹
    rw [← (A.map f).nonsing_inv_mul_cancel_left (D.map f) hu,← Matrix.map_mul,hD,
      smul_one_eq_diagonal,diagonal_map (map_zero f)]
    simp only [map_pow,map_natCast]
    rw [← smul_one_eq_diagonal,Matrix.mul_smul,Matrix.mul_one]

variable {B : Matrix I I (ZMod (p^(e+m)))}

private theorem correction (hm : 0 < m)
    (hb : A.map π * B = (p : S)^e • (1 : Matrix I I S)) :
    ∃ W : Matrix I I O, Scaled A e (liftMatrix B * (1 + (p : O)^m • W)) := by
  have he : (A*liftMatrix B).map π = (p : S)^e • ((1 : Matrix I I O).map π) := by
    rw [Matrix.map_mul,reduce_lift,hb]
    simp
  obtain ⟨U,hU⟩ := residual he
  let Q := (1 : Matrix I I O) + (p : O)^m • U
  have hu : IsUnit Q.det := by
    rw [Connecting.unit_det_iff]
    have eq : Q.map ρ = 1 := by
      ext i j
      by_cases hi : i=j <;> simp [Q,Matrix.one_apply,hi,zero_pow hm.ne']
    rw [eq]
    intro x y h
    simpa using h
  have hq := Q.mul_nonsing_inv hu
  refine ⟨-(U*Q⁻¹),scaled_of_right ?_⟩
  have hq' : 1+(p : O)^m • (-(U*Q⁻¹)) = Q⁻¹ := by
    have h := hq
    change (1 + (p : O)^m • U) * Q⁻¹ = 1 at h
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul] at h
    rw [smul_neg,← sub_eq_add_neg,← h]
    exact add_sub_cancel_right _ _
  rw [hq',← Matrix.mul_assoc,hU,Matrix.smul_mul,hq]

theorem lift_inverse (hm : 0 < m)
    (hb : A.map π * B = (p : S)^e • (1 : Matrix I I S)) :
    ∃ V : Matrix I I O, Scaled A e (liftMatrix B + (p : O)^m • V) := by
  obtain ⟨W,hW⟩ := correction hm hb
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at hW
  exact ⟨_,hW⟩

/-- Recover integral rows of R A⁻¹ and their residues modulo p^m.
The test R B = p^e Y₀ can use the same inverse certificate B. -/
theorem lift_rows (hm : 0 < m)
    (hb : A.map π * B = (p : S)^e • (1 : Matrix I I S))
    {R : Matrix J I O} {Y₀ : Matrix J I S}
    (hr : R.map π * B = (p : S)^e • Y₀) :
    ∃ V : Matrix J I O, (liftMatrix Y₀ + (p : O)^m • V) * A = R := by
  obtain ⟨W,hW⟩ := correction hm hb
  obtain ⟨V,hV⟩ := residual (e := e) (m := m) (M := R * liftMatrix B) (Y := liftMatrix Y₀)
    (by rw [Matrix.map_mul,reduce_lift,reduce_lift,hr])
  let Y := liftMatrix Y₀ + (p : O)^m • V
  let C := (1 : Matrix I I O) + (p : O)^m • W
  have he : R * (liftMatrix B * C) = (p : O)^e • (Y*C) := by
    rw [← Matrix.mul_assoc,hV,Matrix.smul_mul]
  have hy : Y * C * A = R := by
    have h0 : (p : O)^e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hu : (p : O)^e • (Y*C*A) = (p : O)^e • R := by
      rw [← Matrix.smul_mul,← he,Matrix.mul_assoc,hW.left,Matrix.mul_smul,Matrix.mul_one]
    apply Matrix.ext
    intro i j
    exact mul_left_cancel₀ h0 (congrArg (fun M : Matrix J I O => M i j) hu)
  refine ⟨V+Y*W,?_⟩
  rw [smul_add,← add_assoc]
  dsimp only [C] at hy
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at hy
  exact hy

/-- Equivalent row input when a reduced solution Y₀ A = R is given. -/
theorem lift_solution (hm : 0 < m)
    (hb : A.map π * B = (p : S)^e • (1 : Matrix I I S))
    {R : Matrix J I O} {Y₀ : Matrix J I S}
    (hr : Y₀ * A.map π = R.map π) :
    ∃ V : Matrix J I O, (liftMatrix Y₀ + (p : O)^m • V) * A = R := by
  apply lift_rows hm hb
  rw [← hr, Matrix.mul_assoc,hb,Matrix.mul_smul,Matrix.mul_one]

/-- The reduction homomorphism from e+m digits to m digits. -/
def reduce (p e m : ℕ) : ZMod (p^(e+m)) →+* ZMod (p^m) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_add_left m e)) _

omit [Fintype I] [DecidableEq I] in
theorem retained (Y : Matrix J I S) (V : Matrix J I O) :
    (liftMatrix Y + (p : O)^m • V).map (PadicInt.toZModPow m) = Y.map (reduce p e m) := by
  have hz : PadicInt.toZModPow (p := p) m ((p : O)^m) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have hn : NeZero (p^(e+m)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,
    hz,zero_mul,add_zero,Matrix.map_apply,reduce,ZMod.castHom_apply,ZMod.cast_eq_val]
  simp only [liftMatrix,Matrix.of_apply,map_natCast]

/-- The two exact solutions reduce to both original inputs.
Their residues are certified even when the determinant is a nonunit. -/
theorem simultaneous (hm : 0 < m)
    (hb : A.map π * B = (p : S)^e • (1 : Matrix I I S))
    {R : Matrix J I O} {Y₀ : Matrix J I S}
    (hr : R.map π * B = (p : S)^e • Y₀) :
    ∃ (D : Matrix I I O) (Y : Matrix J I O), Scaled A e D ∧ Y*A = R ∧
      D.map (PadicInt.toZModPow m) = B.map (reduce p e m) ∧
      Y.map (PadicInt.toZModPow m) = Y₀.map (reduce p e m) := by
  obtain ⟨V,hV⟩ := lift_inverse hm hb
  obtain ⟨W,hW⟩ := lift_rows hm hb hr
  exact ⟨_,_,hV,hW,retained B V,retained Y₀ W⟩

end PaperLean.PadicWitness
