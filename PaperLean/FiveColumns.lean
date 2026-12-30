module

public import PaperLean.FiveInterleave
public import PaperLean.ReciprocalPolynomial
import Mathlib.Tactic.Ring

/-!
# Column polynomials at the exceptional cutoff

At each output point the coefficients are computed in the local
variable X. The reciprocal polynomial for a finite input point is
valid after any substitution that kills X raised to the number of
retained and omitted rows. This permits a single calculation at both
the small and the large cutoffs.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset LocalMatrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {M n t i j : ℕ}

def constantAt (c : Point) (b : K) : S :=
  match c with
  | some c => rep b - rep c
  | none => -1

def linearAt (c : Point) (b : K) : S :=
  match c with
  | some _ => 1
  | none => rep b

def characterAt (c : Point) (b : K) : S :=
  match c with
  | some c => sign (b-c)
  | none => 1

def axis : Point → S[X]
  | some _ => 1
  | none => X

def den (c : Point) (b : K) : S[X] :=
  C (constantAt c b) + C (linearAt c b)*X

theorem den_finite (c b : K) : den (some c) b = C (rep b) - (C (rep c)-X) := by
  simp only [den,constantAt,linearAt,map_sub,map_one]
  ring

theorem den_top (b : K) : den none b = C (rep b)*X-1 := by
  simp only [den,constantAt,linearAt,map_neg,map_one]
  ring

theorem constant_unit {c : Point} {b : K} (h : some b ≠ c) :
    constantAt c b * (constantAt c b)⁻¹ = 1 := by
  cases c with
  | none => simp [constantAt]
  | some c =>
    have he : b ≠ c := fun e => h (congrArg some e)
    have hu := (Connecting.unit_iff (lift b-lift c)).mpr
      (by rw [map_sub, lift_red, lift_red]; exact sub_ne_zero.mpr he)
    have hh := congrArg (PadicInt.toZModPow (p := 5) 4) (Ring.mul_inverse_cancel _ hu)
    rw [map_mul, map_sub, lift_mod, lift_mod, reciprocal_mod he, map_one] at hh
    exact hh

/-- A finite Taylor polynomial for one column, in either chart. -/
def column (M t : ℕ) (c b : Point) (j : ℕ) : S[X] :=
  if b=c then 0 else match b with
  | some b => C (characterAt c b) *
      reciprocal (t+j) M (constantAt c b)⁻¹ (linearAt c b) * (axis c)^j
  | none => match c with
    | some c => (C (rep c) - X)^j
    | none => 0

theorem column_coeff (c b : Point) (t j : ℕ) (hi : i < M) :
    (column M t c b j).coeff i = residueEntry t i c j b := by
  cases c with
  | some c =>
    cases b with
    | some b =>
      by_cases he : b = c
      · simp [column, residueEntry, he]
      · simp only [column, residueEntry, Option.some.injEq, ite_eq_right he, axis,
          one_pow, mul_one, coeff_C_mul, constantAt, linearAt, characterAt]
        rw [reciprocal_coeff _ _ _ hi, one_pow, mul_one]
        rfl
    | none =>
      have he : (C (rep c)-X)^j = ((X+C (rep c))^j).comp (C (-1 : S)*X) := by
        rw [pow_comp, add_comp, X_comp, C_comp, map_neg, map_one, neg_one_mul, add_comm,
          sub_eq_add_neg]
      simp only [column, reduceCtorEq, ite_false, residueEntry, he, comp_C_mul_X_coeff,
        coeff_X_add_C_pow]
      ac_rfl
  | none =>
    cases b with
    | none => simp [column, residueEntry]
    | some b =>
      simp only [column, reduceCtorEq, ite_false, residueEntry, axis, constantAt,
        linearAt, characterAt, map_one, one_mul, coeff_mul_X_pow']
      split
      · rename_i hj
        rw [reciprocal_coeff _ _ _ (by omega : i-j < M),
          show (-1 : S)⁻¹ = -1 by simp, pow_add (-1 : S) (t+j),
          Denominator.binom, show t+j+(i-j)-1=t+i-1 by omega]
        have hs : (-1 : S)^(i-j)*(-1)^(i-j) = 1 := by
          rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
        calc
          _ = (-1 : S)^(i-j)*(-1)^(i-j) *
              ((-1)^(t+j) * (↑((t+i-1).choose (i-j)) : S) * rep b^(i-j)) := by ac_rfl
          _ = _ := by rw [hs, one_mul]
      · rfl

variable {R : Type*} [CommRing R] {F : S[X] →+* R}

/-- Apply any substitution which truncates at the specified degree. -/
theorem nil_map (hF : F X ^ M = 0) {f g : S[X]} (he : X^M ∣ f-g) : F f = F g := by
  have h := map_dvd F he
  rwa [map_pow, hF, zero_dvd_iff, map_sub, sub_eq_zero] at h

theorem den_inv (hF : F X ^ M = 0) {c : Point} {b : K} (h : some b ≠ c)
    {m : ℕ} (hm : 0 < m) :
    F (den c b)^m * F (reciprocal m M (constantAt c b)⁻¹ (linearAt c b)) = 1 := by
  rw [← map_pow, ← map_mul, den, nil_map hF (reciprocal_inverse M hm (constant_unit h) _),
    map_one]

theorem den_unit (hF : F X ^ M = 0) {c : Point} {b : K} (h : some b ≠ c) :
    IsUnit (F (den c b)) := by
  have he := den_inv hF h (by decide : 0 < 1)
  rw [pow_one] at he
  exact IsUnit.of_mul_eq_one _ he

theorem column_identity (hF : F X ^ M = 0) {c : Point} {b : K} (h : some b ≠ c)
    (ht : 1 ≤ t) (j : ℕ) :
    F (den c b)^(t+j) * F (column M t c (some b) j) =
      F (C (characterAt c b)) * F (axis c)^j := by
  simp only [column, ite_eq_right h, map_mul, map_pow]
  rw [← mul_assoc, mul_left_comm, den_inv hF h (by omega), mul_one]

/-- One input point, with the extra column kept separate. -/
def response (t : ℕ) (x : Low n → S) (z : Point → S) (c b : Point) : S[X] :=
  (∑ j : Fin n, C (x (j,b)) * column (n+5) t c b j.val) +
    C (z b) * column (n+5) t c b n

def output (t : ℕ) (x : Low n → S) (z : Point → S) (c : Point) : S[X] :=
  ∑ b : Point, response t x z c b

def numerator (x : Low n → S) (c : Point) (b : K) : S[X] :=
  ∑ j : Fin n, C (x (j,some b)) * (axis c)^j.val * (den c b)^j.rev.val

theorem response_identity (hF : F X ^ (n+5) = 0) {c : Point} {b : K} (h : some b ≠ c)
    (ht : 1 ≤ t) (x : Low n → S) (z : Point → S) :
    F (den c b)^(t+n) * F (response t x z c (some b)) =
      F (C (characterAt c b)) * (F (den c b)*F (numerator x c b) +
        F (C (z (some b))) * F (axis c)^n) := by
  simp only [response, numerator, map_add, map_sum, map_mul, map_pow, mul_add, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have hn : t+n=(t+j.val)+(j.rev.val+1) := by simp only [Fin.val_rev]; omega
    rw [hn, pow_add, mul_comm (F (C (x _))), mul_mul_mul_comm,
      column_identity hF h ht j.val, pow_succ]
    ring
  · rw [mul_left_comm, column_identity hF h ht n]
    ring

end PaperLean.Five.System
