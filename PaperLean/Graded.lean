module

public import PaperLean.PointMatrix
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Rev

/-!
# Graded formulas and the cutoff in the two appendices

These results analyze the displayed formulas on the graded pieces. They do
not assume, or assert, that a particular p-adic lift induces those formulas.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Graded

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p

private theorem nat_unit {i : ℕ} (hi : 0 < i) (hlt : i < p) : (i : K) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hlt.not_ge (Nat.le_of_dvd hi h)

private theorem two_unit (hp5 : 5 ≤ p) : (2 : K) ≠ 0 := by
  simpa using nat_unit (p := p) (i := 2) (by decide) (by omega)

/-- The correction term h' + g on the shorter quotient. -/
def correction (f g : K[X]) : K[X] := derivative (f + X * g) + g

/-- The top coefficient vanishes because its scalar is p in characteristic p.
The parameter a is p-2, so input degree is at most a. -/
theorem correction_bound {a : ℕ} (ha : a + 2 = p)
    (f g : degreeLT K (a+1)) : correction f.val g.val ∈ degreeLT K a := by
  have hf := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp f.property)
  have hg := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp g.property)
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro i hi
  rw [correction, coeff_add, coeff_derivative, coeff_add, coeff_X_mul, hf _ (by omega), zero_add]
  rcases hi.eq_or_lt with rfl | h
  · have hz : (a : K) + 1 + 1 = 0 := by
      rw [← Nat.cast_succ, ← Nat.cast_succ]
      change ((a+2 : ℕ) : K) = 0
      rw [ha, ZMod.natCast_self]
    simpa only [mul_add, mul_one, mul_zero] using congrArg (fun z => g.val.coeff a * z) hz
  · rw [hg i (by omega), zero_mul, add_zero]

/-- Twice the short graded map in equation graded-map. -/
def twiceShort {a : ℕ} (ha : a + 2 = p) (v : degreeLT K (a+1) × degreeLT K (a+1)) :
    degreeLT K (a+1) × degreeLT K (a+1) :=
  let w := correction v.1.val v.2.val
  have hw := (degree_lt_iff_coeff_zero _ _).mp
    (mem_degreeLT.mp (correction_bound ha v.1 v.2))
  have hw' : w ∈ degreeLT K (a+1) := by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    exact fun i hi => hw i (by omega)
  have hx : X*w ∈ degreeLT K (a+1) := by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    rintro (_|i) hi
    · omega
    · rw [coeff_X_mul]
      exact hw i (by omega)
  (v.2 + ⟨w, hw'⟩, -v.1 + ⟨X*w, hx⟩)

private theorem short_injective (hp5 : 5 ≤ p) {a : ℕ} (ha : a + 2 = p) :
    Function.Injective (twiceShort ha) := by
  intro v w he
  have h₁ : v.2.val + correction v.1.val v.2.val =
      w.2.val + correction w.1.val w.2.val := congrArg (fun z => z.1.val) he
  have h₂ : -v.1.val + X * correction v.1.val v.2.val =
      -w.1.val + X * correction w.1.val w.2.val := congrArg (fun z => z.2.val) he
  have hid : v.1.val + X * v.2.val = w.1.val + X * w.2.val := by
    calc
      _ = X * (v.2.val + correction v.1.val v.2.val) -
          (-v.1.val + X * correction v.1.val v.2.val) := by ring
      _ = _ := by rw [h₁, h₂]; ring
  unfold correction at h₁
  rw [hid, add_left_comm, add_left_comm w.2.val] at h₁
  have htwo : (2 : K[X]) ≠ 0 := by simpa only [map_ofNat] using (C_ne_zero.mpr (two_unit hp5))
  have hg : v.2.val = w.2.val := by
    apply mul_left_cancel₀ htwo
    simpa only [two_mul] using add_left_cancel h₁
  rw [hg] at hid
  exact Prod.ext (Subtype.ext (add_right_cancel hid)) (Subtype.ext hg)

/-- Equation graded-map is bijective for d=p-2, including the factor 1/2. -/
theorem short_bijective (hp5 : 5 ≤ p) :
    Function.Bijective (fun v => (2 : K)⁻¹ • twiceShort (p := p) (a := p-2) (by omega) v) := by
  let : Finite (degreeLT K (p-2+1)) := Finite.of_injective _
    (degreeLTEquiv K (p-2+1)).injective
  apply Function.Injective.bijective_of_finite
  intro v w h
  exact short_injective hp5 (a := p-2) (by omega)
    (smul_right_injective _ (inv_ne_zero (two_unit hp5)) h)

/-- The long graded map (g,-f)/2, on any coefficient space. -/
theorem long_bijective (hp5 : 5 ≤ p) (E : Type*) [AddCommGroup E] [Module K E] :
    Function.Bijective (fun v : E × E => (2 : K)⁻¹ • (v.2, -v.1)) := by
  constructor
  · intro v w h
    have he : (v.2, -v.1) = (w.2, -w.1) :=
      smul_right_injective _ (inv_ne_zero (two_unit hp5)) h
    exact Prod.ext (neg_injective (congrArg Prod.snd he)) (congrArg Prod.fst he)
  · intro w
    refine ⟨(-(2 : K) • w.2, (2 : K) • w.1), ?_⟩
    simp [inv_smul_smul₀ (two_unit hp5)]

/-- Scalar on the anti-diagonal of equation anti-formula. -/
def antiCoeff {d : ℕ} (k : Fin (d+1)) : K :=
  (d : K) / ((d+1 : ℕ) : K) * ((-1 : K) ^ k.val / (d.choose k.val : K))

theorem antiCoeff_ne_zero {d : ℕ} (hd : 0 < d) (hd' : d < p - 1) (k : Fin (d+1)) :
    antiCoeff (p := p) k ≠ 0 :=
  mul_ne_zero (div_ne_zero (nat_unit hd (by omega)) (nat_unit (Nat.succ_pos _) (by omega)))
    (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Local.choose_unit (by omega) (Nat.le_of_lt_succ k.isLt)))

/-- The full twisted formula is invertible over every coefficient module.
In particular take E to be the polynomials of degree at most p-1. -/
theorem anti_bijective {d : ℕ} (hd : 0 < d) (hd' : d < p - 1)
    (E : Type*) [AddCommGroup E] [Module K E] :
    Function.Bijective (fun v : Fin (d+1) → E => fun k : Fin (d+1) =>
      antiCoeff (p := p) k • v k.rev) := by
  constructor
  · intro v w h
    funext i
    have he := smul_right_injective E (antiCoeff_ne_zero hd hd' i.rev) (congrFun h i.rev)
    simpa using he
  · intro w
    refine ⟨fun j => (antiCoeff (p := p) j.rev)⁻¹ • w j.rev, ?_⟩
    funext i
    simp [smul_inv_smul₀ (antiCoeff_ne_zero hd hd' i)]

/-- Last step of the omitted-coefficient argument for the shorter twisted map. -/
theorem omitted_zero {d : ℕ} (hd' : d < p - 1) (η : K → K)
    (hs : ∑ c, η c = 0)
    (hη : ∀ x, (d : K) * η x = ∑ c ∈ univ.erase x, η c) : η = 0 := by
  funext x
  have h := sum_erase_add _ η (mem_univ x)
  rw [hs, ← hη, ← one_mul (η x)] at h
  apply (mul_eq_zero.mp (show ((d+1 : ℕ) : K) * η x = 0 from by
    simpa only [Nat.cast_succ, add_mul, one_mul] using h)).resolve_left
  exact nat_unit (Nat.succ_pos _) (by omega)

/-- The two degree-P cancellations used in both appendices. The strict
bound d+1 < p-1 is satisfied for d=1 at p≥5, and for d=(p+1)/2 at p≥7. -/
theorem cutoff {d : ℕ} (hd : d+1 < p-1) (f : K[X]) (hf : f.natDegree ≤ d) (c : K) :
    (∑ b : K, f.eval b / (b-c)^(d+1)) = 0 ∧ (∑ b : K, b * f.eval b) = 0 := by
  constructor
  · rw [Local.finite_row (Nat.succ_pos _) hd f (by omega) c,
      hasseDeriv_eq_zero_of_lt_natDegree f _ (by omega), eval_zero, neg_zero]
  · simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    have hz : ∑ b : K, b^(i+1) = 0 :=
      FiniteField.sum_pow_lt_card_sub_one K _ (by rw [ZMod.card]; omega)
    calc
      _ = f.coeff i * ∑ b : K, b^(i+1) := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by rw [pow_succ]; ring
      _ = 0 := by rw [hz, mul_zero]

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The boundary case really fails: χ at five gives d=3. -/
theorem exception_at_five :
    (∑ x : ZMod 5, (x ^ 4)⁻¹) = -1 ∧ (∑ x : ZMod 5, x * x^3) = -1 := by
  have he : ∀ x : ZMod 5, (x ^ 4)⁻¹ = x * x^3 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have h : x ^ 4 = 1 := by
      simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx
    rw [← pow_succ', h, inv_one]
  have hs : (∑ x : ZMod 5, x * x^3) = -1 := by
    calc
      _ = ∑ x : ZMod 5, ((1 : ZMod 5) - if x = 0 then 1 else 0) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx]
        rw [← pow_succ', ite_eq_right hx, sub_zero]
        simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx
      _ = -1 := by simp; decide
  simp [he, hs]

end PaperLean.Graded

