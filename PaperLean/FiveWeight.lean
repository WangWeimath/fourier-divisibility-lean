module

public import PaperLean.PolynomialEntries
public import PaperLean.FiveSystems

/-!
# The exceptional polynomial weight at precision 625

For D = 250Q, Q = 5^a, all required rows are below 5^(a+4).
Divisibility of the weight by 5^(a+7) therefore leaves four digits
after cancellation of a positive coefficient index.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset LocalMatrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "K" => ZMod 5
local notation "O" => ℤ_[5]
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
local notation "ρ" => (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)
variable {a w i κ t j : ℕ}

private theorem linear_coeff (D c : O) (w i : ℕ) :
    ((C D + C c * X)^w).coeff i = D^(w-i) * (w.choose i : O) * c^i := by
  have he : (C D + C c * X)^w = ((X+C D)^w).comp (C c * X) := by
    rw [pow_comp, add_comp, X_comp, C_comp, add_comm]
  rw [he, comp_C_mul_X_coeff, coeff_X_add_C_pow]

theorem constant_weight {D : O} (hd : IsUnit D) (hw : 125 ∣ w) (hk : w % 4 = 2) :
    φ (D^w) = φ (chi (ρ D)) := by
  have hne := (Connecting.unit_iff D).mp hd
  obtain ⟨m,rfl⟩ := hw
  have hm : m%4 = 2 := by omega
  have hres : ρ (D^m) = ρ (chi (ρ D)) := by
    rw [map_pow, chi_red (by decide)]
    change (ρ D)^m = (ρ D)^2
    have he := ZMod.pow_card_sub_one_eq_one hne
    change (ρ D)^4 = 1 at he
    calc
      _ = (ρ D)^(2+4*(m/4)) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_mul, he, one_pow, mul_one]
  have hh : φ ((D^m)^125) = φ ((chi (ρ D))^125) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton]
    exact Reciprocal.pow_congr hres 3
  rw [Nat.mul_comm 125 m, pow_mul, hh]
  have hz : (((ρ D).val : ℤ) : K) ≠ 0 := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hne
  rcases legendreSym.eq_one_or_neg_one 5 hz with h|h
  · rw [chi, h, Int.cast_one, one_pow]
  · rw [chi, h, Int.cast_neg, Int.cast_one, (show Odd 125 from ⟨62,rfl⟩).neg_one_pow]

theorem weight_mul (hw : 5^(a+7) ∣ w) (hk : w%4 = 2)
    (hi : i ≤ 250*5^a+5) {D : O} (hd : IsUnit D) (c : O) (f : O[X]) :
    φ (((C D+C c*X)^w * f).coeff i) = φ (chi (ρ D)) * φ (f.coeff i) := by
  rw [coeff_mul, map_sum, sum_eq_single_of_mem (0,i) (by simp)]
  · have hm : 125 ∣ w := (pow_dvd_pow 5 (by omega : 3 ≤ a+7)).trans hw
    rw [linear_coeff, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, mul_one, map_mul, constant_weight hd hm hk]
  · rintro ⟨j,l⟩ hj hne
    have he : j+l = i := mem_antidiagonal.mp hj
    have hj' : 0 < j := by
      by_contra! hz
      exact hne (Prod.ext (by omega) (by omega))
    have hlt : j < 5^(a+3+1) := by
      rw [show a+3+1 = a+4 by omega, pow_add]
      have := pow_pos (by decide : 0 < 5) a
      omega
    have hdiv : 625 ∣ w.choose j := weight_choose_dvd (p := 5) (L := a+3) (s := 4) hw hj' hlt
    rw [linear_coeff, map_mul, map_mul, map_mul, map_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdiv, mul_zero, zero_mul, zero_mul]

/-- The original positive weight action gives the exact coefficients
used by the two finite systems, including all five omitted rows. -/
theorem positive_mod (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2)
    (ht : 1 ≤ t) (hj : j ≤ κ) (hi : i ≤ 250*5^a+5) (c b : Point) :
    φ ((positive lift κ c b j).coeff i) = residueEntry t i c j b := by
  rw [← entry_mod]
  exact positive_entry_of_reduction φ ht hj lift_red (fun h => weight_mul hw hk hi h) c b

end PaperLean.Five.System
