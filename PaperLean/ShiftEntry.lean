module

public import PaperLean.TerminalRows
public import PaperLean.FiniteEntry
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

/-!
# The first shift in the original monomial entries

For P ≤ i < 2P we compute the coefficient using the two surviving terms
of the truncated reciprocal power in characteristic p. This handles
all three boundary cases i = P, t = 1 or 2, and i = P+1, t = 1.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Denominator Graded Finset
variable {p : ℕ} [hp : Fact p.Prime] {a i j t d e : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "P" => (p*p^a)
local notation "N" => (P-t+1)

/-- The first coefficient after the constant term survives with weight 1. -/
theorem binom_at_power : (binom P P : K) = 1 := by
  have hP : 0 < p^(a+1) := pow_pos hp.out.pos _
  rw [← pow_succ', binom, show p^(a+1)+p^(a+1)-1 = p^(a+1)+(p^(a+1)-1) by omega,
    Nat.choose_symm_add]
  simpa only [Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr (choose_shift (show p^(a+1)-1 < p^(a+1) by omega))

/-- Between P and 2P all remaining reciprocal coefficients vanish.
Separate P from the upper argument in Vandermonde's identity. -/
theorem binom_above_power (h : P < i) (h' : i < 2*P) : p ∣ binom P i := by
  rw [binom, show P+i-1 = P+(i-1) by omega, Nat.add_choose_eq]
  apply Finset.dvd_sum
  rintro ⟨x,y⟩ hxy
  have he : x+y = i := mem_antidiagonal.mp hxy
  change p ∣ (P).choose x * (i-1).choose y
  rcases lt_trichotomy x P with hl|heq|hg
  · by_cases hx : 0 < x
    · refine dvd_mul_of_dvd_left ?_ _
      rw [← pow_succ'] at hl ⊢
      exact choose_residue (a := a+1) (by rw [Nat.mod_self, Nat.mod_eq_of_lt hl]; exact hx)
    rw [Nat.choose_eq_zero_of_lt (by omega : i-1 < y), mul_zero]
    exact dvd_zero _
  · refine dvd_mul_of_dvd_right ?_ _
    rw [show i-1 = P+y-1 by omega, ← pow_succ']
    apply dvd_binom (by omega)
    rw [pow_succ']
    omega
  rw [Nat.choose_eq_zero_of_lt hg, zero_mul]
  exact dvd_zero _

theorem first_series (b : K) :
    negSeries P (2*P) b = 1 + C b * X^P := by
  have hP : 0 < P := Nat.mul_pos hp.out.pos (pow_pos hp.out.pos _)
  ext i
  rw [coeff_add, coeff_one, coeff_C_mul_X_pow]
  by_cases hi : i < 2*P
  · rw [negSeries_coeff hi]
    rcases lt_trichotomy i P with hl|he|hg
    · by_cases hz : i = 0
      · subst i
        simp [binom, Ne.symm hP.ne']
      have hd : (binom P i : K) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, ← pow_succ']
        rw [← pow_succ'] at hl
        exact dvd_binom (Nat.pos_of_ne_zero hz) hl
      simp [hd, hz, hl.ne]
    · subst i
      rw [binom_at_power, ← pow_succ', ZMod.pow_card_pow]
      simp [pow_succ', hP.ne']
    have hd := (ZMod.natCast_eq_zero_iff _ p).mpr (binom_above_power hg hi)
    simp [hd, hg.ne', show i ≠ 0 by omega]
  rw [(degree_lt_iff_coeff_zero _ _).mp (degree_negSeries P (2*P) b) _ (le_of_not_gt hi)]
  simp [show i ≠ 0 by omega, show i ≠ P by omega]

/-- Extract a coefficient from the shifted range. -/
theorem shifted_product (w : K[X]) (hw : w.natDegree < P)
    (h : P ≤ i) (b : K) :
    (negSeries P (2*P) b * w).coeff i = b * w.coeff (i-P) := by
  rw [first_series, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hw.trans_le h), zero_add, coeff_X_pow_mul', ite_eq_left h]

variable {u χ : ZMod p → ℤ_[p]}

private theorem degree_linear (h : ℕ) (b : K) : ((C b-X)^h).natDegree ≤ h :=
  (natDegree_pow_le_of_le h
    (show (C b-X).natDegree ≤ 1 from (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le))).trans (by simp)

private theorem twist_factor {x : K} (hx : x ≠ 0) (he : e+d = 1 ∨ e+d = p) :
    x^e*x⁻¹ = x⁻¹^d := by
  apply mul_left_cancel₀ (pow_ne_zero d hx)
  rw [← mul_assoc, ← pow_add, Nat.add_comm d, ← mul_pow, mul_inv_cancel₀ hx, one_pow]
  rcases he with h|h
  · rw [h, pow_one, mul_inv_cancel₀ hx]
  · rw [h, ZMod.pow_card, mul_inv_cancel₀ hx]

/-- The finite coefficient equals the first shift in the translated
kernel polynomial. The omitted diagonal gives zero on both sides. -/
theorem finite_shift_entry (he : e+d = 1 ∨ e+d = p)
    (hu : ∀ z, ρ (u z) = z) (hχ : ∀ z, ρ (χ z) = z^e)
    (ht : 1 ≤ t) (htP : t ≤ P) (hj : j < N) (hi : P ≤ i) (hi' : i < 2*P) (b c : K) :
    ρ (entry u χ t (i,some c) (j,some b)) =
      -((b-c)⁻¹^(d+1) * (((C b-X)^(N-1-j)).comp (C c-X)).coeff (i-P)) := by
  by_cases hb : b = c
  · simp [hb, entry]
  have hdeg : N-1-j < P := by omega
  have hh : P-(N-1-j) = t+j := by omega
  have hx := sub_ne_zero.mpr hb
  have hw : ((C (b-c)+X)^(N-1-j)).natDegree < P := by
    rw [natDegree_pow]
    have hg : (C (b-c)+X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
    exact (Nat.mul_le_mul_left _ hg).trans_lt (by rw [Nat.mul_one]; exact hdeg)
  rw [entry, ite_eq_right hb, map_mul, map_mul, map_mul, map_natCast, map_pow, map_neg, map_one,
    map_pow, inverse_red hu hb, hχ, pow_comp, sub_comp, C_comp, X_comp,
    show C b-(C c-X) = C (b-c)+X by rw [map_sub]; ring,
    ← hh, ← finite_entry hdeg hi' (mul_inv_cancel₀ hx), mul_assoc (C _), coeff_C_mul,
    shifted_product _ hw hi, ← pow_succ', ZMod.pow_card_pow, pow_succ _ d]
  rw [← mul_assoc, twist_factor hx he]
  ring

private theorem reflect_linear (h : ℕ) (b : K) :
    reflect h ((C b-X)^h) = (C b*X-1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs : (C b-X).natDegree ≤ 1 := by simpa using degree_linear 1 b
    rw [pow_succ, reflect_mul _ _ (degree_linear h b) hs, ih, reflect_sub, reflect_C,
      reflect_one_X, pow_one, pow_succ]

private theorem reflect_column {m : ℕ} (hj : j ≤ m) (b : K) :
    reflect m ((C b-X)^(m-j)) = C ((-1 : K)^(m-j)) * ((1-C b*X)^(m-j) * X^j) := by
  let h := m-j
  have he : reflect (h+j) ((C b-X)^h * 1) =
      reflect h ((C b-X)^h) * reflect j 1 :=
    reflect_mul _ _ (degree_linear h b) (by simp)
  rw [mul_one, reflect_linear, ← C_1, reflect_C, C_1, one_mul, show h+j=m from Nat.sub_add_cancel hj,
    show C b*X-1 = C (-1 : K)*(1-C b*X) by rw [map_neg, map_one]; ring,
    mul_pow, ← map_pow, mul_assoc] at he
  exact he

/-- At infinity the same coefficient is read in the reverse order. -/
theorem infinity_shift_entry (hp5 : 5 ≤ p) (hu : ∀ z, ρ (u z) = z) (ht : 1 ≤ t)
    (htP : t ≤ P) (hj : j < N) (hi : P ≤ i) (hi' : i < 2*P)
    (hk : i-P ≤ N-1) (b : K) :
    ρ (entry u χ t (i,none) (j,some b)) =
      -ρ (χ (-1)) * (b * ((C b-X)^(N-1-j)).coeff (N-1-(i-P))) := by
  let h := N-1-j
  let w := (1-C b*X)^h * X^j
  have hj' : j ≤ i := by omega
  have hlt : h < P := by unfold h; omega
  have he : t+j = P-h := by unfold h; omega
  have hd : w.natDegree < P := by
    have h₁ : (1-C b*X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow, natDegree_X_pow]
    have h₂ := Nat.mul_le_mul_left h h₁
    unfold h at *
    omega
  have hc : (negSeries P (2*P) b * w).coeff i =
      (binom (t+j) (i-j) : K) * b^(i-j) := by
    rw [show w = (1-C b*X)^h * X^j from rfl, ← mul_assoc,
      coeff_mul_X_pow', ite_eq_left hj', cancel_power hlt (by omega), ← he]
  rw [shifted_product w hd hi b] at hc
  have hsign : (-1 : K)^(t+j) = -((-1 : K)^h) := by
    have hp' := hp.out.eq_two_or_odd
    have oddp : Odd p := Nat.odd_iff.mpr (hp'.resolve_left (by omega))
    have ho : Odd P := oddp.mul oddp.pow
    calc
      _ = (-1 : K)^(t+j) * ((-1 : K)^2)^h := by simp
      _ = _ := by
        rw [← pow_mul, ← pow_add, show t+j+2*h=P+h by omega, pow_add, ho.neg_one_pow, neg_one_mul]
  rw [entry, ite_eq_left hj', map_mul, map_mul, map_mul, map_pow, map_neg, map_one,
    map_natCast, map_pow, hu, ← revAt_le hk, ← coeff_reflect, reflect_column (by omega : j ≤ N-1),
    coeff_C_mul, hsign]
  change _ = -ρ (χ (-1)) * (b * ((-1 : K)^h * w.coeff (i-P)))
  rw [mul_left_comm b, hc]
  ring

end PaperLean.LocalMatrix
