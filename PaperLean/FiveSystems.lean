module

public import PaperLean.FiveAssembly
public import PaperLean.QuadraticWeights

/-!
# The degree-major certificate problem at five

The local entry formula over the five-adic integers determines every
block of the certificate problem. The reduction formula below uses the
same representative table and quadratic signs as the finite checker.
This module takes witnesses as input and does not evaluate a large
matrix product in the proof kernel.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Matrix Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "K" => ZMod 5
local notation "S" => ZMod 625
local notation "O" => ℤ_[5]
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
local notation "ρ" => (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)

abbrev Point := Option (ZMod 5)
abbrev Low (n : ℕ) := Fin n × Point
abbrev Omitted := Fin 5 × Point
abbrev Last := Fin 2 × Point

/-- The point representatives modulo 625. -/
def rep (b : K) : S := (b.val : S)^125

def lift (b : K) : O := ((rep b).val : O)

theorem rep_values :
    rep 0 = 0 ∧ rep 1 = 1 ∧ rep 2 = 182 ∧ rep 3 = 443 ∧ rep 4 = 624 := by
  decide

theorem rep_teich (b : K) : (rep b)^5 = rep b := by
  revert b
  decide

theorem lift_mod (b : K) : φ (lift b) = rep b := by
  rw [lift, map_natCast, ZMod.natCast_zmod_val]

theorem lift_red (b : K) : ρ (lift b) = b := by
  rw [lift, map_natCast]
  revert b
  decide

/-- The sign in an off-diagonal finite entry. -/
def sign (b : K) : S := if b.val=2 ∨ b.val=3 then -1 else 1

theorem chi_mod {b : K} (hb : b ≠ 0) : φ (LocalMatrix.chi b) = sign b := by
  have hred : ρ (LocalMatrix.chi b) = b^2 := LocalMatrix.chi_red (by decide) b
  have hnon : ((b.val : ℤ) : K) ≠ 0 := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hb
  rcases legendreSym.eq_one_or_neg_one 5 hnon with h|h
  · have he : LocalMatrix.chi b = 1 := by rw [LocalMatrix.chi, h, Int.cast_one]
    rw [he, map_one] at hred ⊢
    exact (by decide : ∀ x : K, 1 = x^2 → (1 : S) = sign x) b hred
  · have he : LocalMatrix.chi b = -1 := by rw [LocalMatrix.chi, h, Int.cast_neg, Int.cast_one]
    rw [he, map_neg, map_one] at hred ⊢
    exact (by decide : ∀ x : K, -1 = x^2 → (-1 : S) = sign x) b hred

theorem reciprocal_mod {b c : K} (h : b ≠ c) :
    φ (Ring.inverse (lift b-lift c)) = (rep b-rep c)⁻¹ := by
  have hu := (Connecting.unit_iff (lift b-lift c)).mpr
    (by rw [map_sub, lift_red, lift_red]; exact sub_ne_zero.mpr h)
  have he := congrArg φ (Ring.mul_inverse_cancel _ hu)
  rw [map_mul, map_sub, lift_mod, lift_mod, map_one] at he
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ he).symm

/-- Entry in row (i,c) and column (j,b) at the precision of the
certificate. Pascal coefficients and all powers are taken modulo 625. -/
def residueEntry (t i : ℕ) (c : Point) (j : ℕ) (b : Point) : S :=
  match c,b with
  | some c, some b =>
    if b=c then 0 else sign (b-c) *
      (((t+j+i-1).choose i : S) * (-1)^i * ((rep b-rep c)⁻¹)^(t+j+i))
  | some c, none => (-1 : S)^i * j.choose i * rep c^(j-i)
  | none, some b =>
    if j ≤ i then (-1 : S)^(t+j) * (t+i-1).choose (i-j) * rep b^(i-j) else 0
  | none, none => 0

def entry (t i : ℕ) (c : Point) (j : ℕ) (b : Point) : O :=
  LocalMatrix.entry lift LocalMatrix.chi t (i,c) (j,b)

theorem entry_mod (t i : ℕ) (c : Point) (j : ℕ) (b : Point) :
    φ (entry t i c j b) = residueEntry t i c j b := by
  cases c with
  | none =>
    cases b with
    | none => exact map_zero φ
    | some b =>
      have hs : φ (LocalMatrix.chi (-1 : K)) = 1 := (chi_mod (by decide : (-1 : K) ≠ 0)).trans
        (by decide)
      by_cases h : j ≤ i
      · rw [entry, LocalMatrix.entry, residueEntry, ite_eq_left h, ite_eq_left h, Denominator.binom,
          show t+j+(i-j)-1 = t+i-1 by omega]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hs, lift_mod, one_mul]
      simp [entry, LocalMatrix.entry, residueEntry, h]
  | some c =>
    cases b with
    | none =>
      have he : (C (lift c)-X)^j = ((X+C (lift c))^j).comp (C (-1 : O)*X) := by
        rw [pow_comp, add_comp, X_comp, C_comp, map_neg, map_one, neg_one_mul,
          add_comm, sub_eq_add_neg]
      rw [entry, LocalMatrix.entry, residueEntry, he, comp_C_mul_X_coeff, coeff_X_add_C_pow]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, lift_mod]
      ac_rfl
    | some b =>
      by_cases h : b = c
      · simp [entry, LocalMatrix.entry, residueEntry, h]
      rw [entry, LocalMatrix.entry, residueEntry, ite_eq_right h, ite_eq_right h, Denominator.binom]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, chi_mod (sub_ne_zero.mpr h),
        reciprocal_mod h]

/-- Length of the low block at D = 250Q. In the large system Q is
a power of five. The two base systems use Q = 1. -/
def length (Q t : ℕ) := 250*Q-t+1

/-- The four blocks from the first n+5 degree rows and n+1 degree columns. -/
structure Blocks (n : ℕ) where
  A : Matrix (Low n) (Low n) O
  C : Matrix (Low n) Point O
  R : Matrix Omitted (Low n) O
  E : Matrix Omitted Point O

/-- Cut the actual entry function at degree n. -/
def blocks (Q t : ℕ) : Blocks (length Q t) where
  A := Matrix.of fun i j => entry t i.1.val i.2 j.1.val j.2
  C := Matrix.of fun i b => entry t i.1.val i.2 (length Q t) b
  R := Matrix.of fun i j => entry t (length Q t+i.1.val) i.2 j.1.val j.2
  E := Matrix.of fun i b => entry t (length Q t+i.1.val) i.2 (length Q t) b

/-- The last twelve columns of the identity, in degree-major order. -/
def H (n : ℕ) : Matrix (Low n) Last O :=
  Matrix.of fun i k => if i.1.val+2=n+k.1.val ∧ i.2=k.2 then 1 else 0

variable {n Q t : ℕ}

theorem H_mul {I : Type*} (Y : Matrix I (Low n) O) (j : I) (i : Low n) (h : n ≤ i.1.val+2) :
    (Y * H n) j (⟨i.1.val+2-n,by omega⟩, i.2) = Y j i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [H, of_apply, Nat.add_sub_of_le h, and_self, ite_true, mul_one]
  intro l _ hne
  have he : ¬(l.1.val+2=n+(i.1.val+2-n) ∧ l.2=i.2) := by
    rintro ⟨h₁,h₂⟩
    exact hne (Prod.ext (Fin.ext (by omega)) h₂)
  simp only [H, of_apply, ite_eq_right he, mul_zero]

/-- Explicit certificate problem over the finite ring. The two base
instances to be solved are Cert 1 1 and Cert 1 2. -/
abbrev Cert (Q t : ℕ) :=
  let U := blocks Q t
  Certificate (U.A.map φ) (U.C.map φ) ((H (length Q t)).map φ) (U.R.map φ) (U.E.map φ)

/-- Integral blocks that agree with the twisted local model to the
precision of the exceptional argument. -/
structure Agreement (Q t : ℕ) (V : Blocks (length Q t)) : Prop where
  low : V.A.map φ = (blocks Q t).A.map φ
  extra : V.C.map φ = (blocks Q t).C.map φ
  omitted : V.R.map φ = (blocks Q t).R.map φ
  corner : V.E.map φ = (blocks Q t).E.map φ

/-- The determinant bound, the scaled inverse, and the two terminal
column and corner congruences of lemma five-large. -/
def Large (V : Blocks n) : Prop :=
  V.A.det ≠ 0 ∧ V.A.det.valuation ≤ 2 * (6*n) ∧
  (∃ D : Matrix (Low n) (Low n) O, D.map (algebraMap O ℚ_[5]) =
    (25 : ℚ_[5]) • (V.A.map (algebraMap O ℚ_[5]))⁻¹) ∧
  ∃ (Y : Matrix Omitted (Low n) O) (Z : Matrix Omitted Last O) (W : Matrix Omitted Point O),
    Y * V.A = V.R ∧ Y * H n = (25 : O) • Z ∧ V.E - Y * V.C = (5 : O) • W ∧
    (∀ j i, n ≤ i.1.val+2 → (25 : O) ∣ Y j i) ∧
    (∀ j b, (5 : O) ∣ (V.E - Y * V.C) j b)

theorem low_card (n : ℕ) : Fintype.card (Low n) = 6*n := by
  change Fintype.card (Fin n × Option (ZMod 5)) = _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, ZMod.card]
  exact Nat.mul_comm _ _

theorem base_sizes :
    Fintype.card (Low (length 1 1)) = 1500 ∧ Fintype.card (Low (length 1 2)) = 1494 ∧
    Fintype.card Omitted = 30 ∧ Fintype.card Last = 12 := by
  rw [low_card, low_card]
  exact ⟨rfl, rfl, low_card 5, low_card 2⟩

theorem large_of_certificate (V : Blocks n)
    (h : Certificate (V.A.map φ) (V.C.map φ) ((H n).map φ) (V.R.map φ) (V.E.map φ)) :
    Large V := by
  obtain ⟨hn,hv,hd,Y,Z,W,hY,hZ,hW⟩ :=
    five_large V.C (H n) V.R V.E h.inverse h.rows h.extra h.terminal
  rw [low_card] at hv
  refine ⟨hn,hv,hd,Y,Z,W,hY,hZ,hW,?_,?_⟩
  · intro j i hi
    rw [← H_mul Y j i hi, hZ, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro j b
    rw [hW, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

theorem large (h : Cert Q t) : Large (blocks Q t) :=
  large_of_certificate _ h

theorem Agreement.large {V : Blocks (length Q t)} (hv : Agreement Q t V) (h : Cert Q t) :
    Large V := by
  apply large_of_certificate
  rw [hv.low, hv.extra, hv.omitted, hv.corner]
  exact h

/-- Combine identical local certificates, allowing arbitrary off-block
entries divisible by 625 in the four blocks of the actual operator. -/
def copies (r : ℕ) (h : Cert Q t)
    (A : Matrix (Σ _ : Fin r, Low (length Q t)) (Σ _ : Fin r, Low (length Q t)) O)
    (C : Matrix (Σ _ : Fin r, Low (length Q t)) (Σ _ : Fin r, Point) O)
    (R : Matrix (Σ _ : Fin r, Omitted) (Σ _ : Fin r, Low (length Q t)) O)
    (E : Matrix (Σ _ : Fin r, Omitted) (Σ _ : Fin r, Point) O)
    (ha : A.map φ = blockDiagonal' fun _ : Fin r => (blocks Q t).A.map φ)
    (hc : C.map φ = blockDiagonal' fun _ : Fin r => (blocks Q t).C.map φ)
    (hr : R.map φ = blockDiagonal' fun _ : Fin r => (blocks Q t).R.map φ)
    (he : E.map φ = blockDiagonal' fun _ : Fin r => (blocks Q t).E.map φ) :
    Certificate (A.map φ) (C.map φ) ((blockDiagonal' fun _ : Fin r => H (length Q t)).map φ)
      (R.map φ) (E.map φ) := by
  rw [ha,hc,hr,he,blockDiagonal'_map _ φ (map_zero φ)]
  exact directSum (fun _ : Fin r => h)

end PaperLean.Five.System
