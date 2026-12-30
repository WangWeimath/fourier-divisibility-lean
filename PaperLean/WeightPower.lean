module

public import PaperLean.QuadraticWeights

/-!
# Reduction of a large weight in the local denominator

For a linear denominator Q with unit constant term, the positive
coefficients of Q^w vanish modulo p² throughout the required degree range.
The constant term is the Teichmüller lift of a power of the residue.
This gives the trivial and quadratic twists of Appendices A.1 and B.1.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {a w i k : ℕ}
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

private theorem cancel_index {L s x : ℕ} (hi : 0 < i) (hlt : i < p^(L+1))
    (hx : p^(L+s) ∣ x*i) : p^s ∣ x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    have hd : p ∣ x := by
      by_contra h
      have hc := (hp.out.coprime_iff_not_dvd.mpr h).pow_left (L+1)
      have hdiv := (pow_dvd_pow p (by omega : L+1 ≤ L+s.succ)).trans hx
      exact hlt.not_ge (Nat.le_of_dvd hi (hc.dvd_of_dvd_mul_left hdiv))
    obtain ⟨y,rfl⟩ := hd
    rw [Nat.add_succ, pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.out.ne_zero] at hx
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih hx)

/-- If i is positive and smaller than p^(L+1), cancellation of i in
the binomial recurrence costs at most L powers of p. -/
theorem weight_choose_dvd {L s : ℕ} (hw : p^(L+s) ∣ w) (hi : 0 < i)
    (hlt : i < p^(L+1)) : p^s ∣ w.choose i := by
  apply cancel_index hi hlt
  cases w with
  | zero => simp [Nat.choose_eq_zero_of_lt hi]
  | succ w =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left hw _

private theorem linear_coeff (D c : R) (w i : ℕ) :
    ((C D + C c * X)^w).coeff i = D^(w-i) * (w.choose i : R) * c^i := by
  have he : (C D + C c * X)^w = ((X+C D)^w).comp (C c * X) := by
    rw [pow_comp, add_comp, X_comp, C_comp, add_comm]
  rw [he, comp_C_mul_X_coeff, coeff_X_add_C_pow]

/-- All positive terms below pP vanish modulo p², with P = p^(a+1). -/
theorem weight_power_zero (hw : p^(a+3) ∣ w) (D c : R) (hi : 0 < i)
    (hlt : i < p^(a+2)) : ρ₂ (((C D + C c * X)^w).coeff i) = 0 := by
  have hd := weight_choose_dvd (L := a+1) (s := 2) hw hi hlt
  rw [linear_coeff, map_mul, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd,
    mul_zero, zero_mul]

variable {D : ℤ_[p]}

/-- The unit constant term depends only on the weight modulo p-1 once
the weight is divisible by p. -/
theorem weight_power_constant (hw : p ∣ w) (hk : w % (p-1) = k) (hD : IsUnit D) (c : R) :
    ρ₂ (((C D + C c * X)^w).coeff 0) = Pairing.lift ((ρ D)^k) := by
  have he : (ρ D)^w = (ρ D)^k := by
    calc
      _ = (ρ D)^(w % (p-1) + (p-1)*(w/(p-1))) := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ((Connecting.unit_iff D).mp hD),
          one_pow, mul_one, hk]
  have hpow : (ρ₂ D)^p = Pairing.lift (ρ D) := by
    simpa only [Nat.zero_add, pow_one, Twisted.Weights.reduce_twice] using Pairing.prime_power (ρ₂ D) 0
  rw [linear_coeff, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one, mul_one, map_pow, ← he]
  obtain ⟨m,rfl⟩ := hw
  rw [pow_mul, pow_mul, hpow, ZMod.pow_card, Pairing.lift_pow]

/-- Multiplying by Q^w acts through its constant coefficient on every
polynomial, up to degree pP-1. -/
theorem weight_power_mul_of_lt (hw : p^(a+3) ∣ w) (hk : w % (p-1) = k) (hD : IsUnit D)
    (c : R) (F : R[X]) (hi : i < p^(a+2)) :
    ρ₂ (((C D + C c * X)^w * F).coeff i) = Pairing.lift ((ρ D)^k) * ρ₂ (F.coeff i) := by
  rw [coeff_mul, map_sum, sum_eq_single_of_mem (0,i) (by simp)]
  · rw [map_mul, weight_power_constant ((dvd_pow_self p (by omega)).trans hw) hk hD]
  · rintro ⟨j,l⟩ hj hne
    have he : j+l = i := mem_antidiagonal.mp hj
    have hj' : 0 < j := by
      by_contra! hz
      exact hne (Prod.ext (by omega) (by omega))
    rw [map_mul, weight_power_zero hw _ _ hj' (by omega), zero_mul]

omit hp in
/-- The full range through 2P+5 in Appendix B is below pP. -/
theorem weight_power_range (hp5 : 5 ≤ p) (hi : i ≤ 2*p^(a+1)+5) : i < p^(a+2) := by
  have hP : 5 ≤ p^(a+1) := by
    have h := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ a+1)
    rw [pow_one] at h
    exact hp5.trans h
  have h := Nat.mul_le_mul_right (p^(a+1)) hp5
  rw [pow_succ' p (a+1)]
  omega

/-- Weight reduction in every row through degree P+1. -/
theorem weight_power_mul (hp5 : 5 ≤ p) (hw : p^(a+3) ∣ w) (hk : w % (p-1) = k)
    (hD : IsUnit D) (c : R) (F : R[X]) (hi : i ≤ p^(a+1)+1) :
    ρ₂ (((C D + C c * X)^w * F).coeff i) = Pairing.lift ((ρ D)^k) * ρ₂ (F.coeff i) :=
  weight_power_mul_of_lt hw hk hD c F (weight_power_range hp5 (by omega))

/-- In the untwisted case the denominator power can be removed. -/
theorem weight_power_untwisted (hp5 : 5 ≤ p) (hw : p^(a+3) ∣ w) (hdiv : p-1 ∣ w)
    (hD : IsUnit D) (c : R) (F : R[X]) (hi : i ≤ p^(a+1)+1) :
    ρ₂ (((C D + C c * X)^w * F).coeff i) = ρ₂ (F.coeff i) := by
  rw [weight_power_mul hp5 hw (Nat.mod_eq_zero_of_dvd hdiv) hD c F hi, pow_zero,
    Pairing.lift_one, one_mul]

/-- For the quadratic twist, the surviving scalar is the Legendre symbol. -/
theorem weight_power_quadratic (hp5 : 5 ≤ p) (hw : p^(a+3) ∣ w)
    (hk : w % (p-1) = (p-1)/2) (hD : IsUnit D) (c : R) (F : R[X])
    (hi : i ≤ p^(a+1)+1) :
    ρ₂ (((C D + C c * X)^w * F).coeff i) = ρ₂ (chi (ρ D) * F.coeff i) := by
  rw [weight_power_mul hp5 hw hk hD c F hi, map_mul, chi_sq hp5]

end PaperLean.LocalMatrix
