module

public import PaperLean.WeightPower
public import PaperLean.ReciprocalPolynomial
public import PaperLean.Agreement

/-!
# From the polynomial weight action to the local matrix

The three expressions here have nonnegative exponents in the original
weight. The comparison clears the denominator by a polynomial inverse
modulo X^(i+1), so it also handles inputs in the cutoff column.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Matrix Connecting Truncation
variable {p : ℕ} [hp : Fact p.Prime] {a t κ i j k : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

/-- Columns of the polynomial action after the row sign in A.1. -/
def positive (u : K → R) (κ : ℕ) : Option K → Option K → ℕ → R[X]
  | some c, some b, j => if b=c then 0 else (C (u b-u c)+X)^(κ-j)
  | some c, none, j => (C (u c)-X)^j
  | none, some b, j => (C (u b)*X-1)^(κ-j) * X^j
  | none, none, _ => 0

theorem positive_weight (hp5 : 5 ≤ p) (hw : p^(a+3) ∣ κ+t)
    (hk : (κ+t) % (p-1) = k) (ht : 1 ≤ t) (hj : j ≤ κ)
    (hi : i ≤ p^(a+1)+1) {D v : R} (hD : IsUnit D) (hv : D*v=1)
    (c : R) (F : R[X]) :
    ρ₂ (((C D+C c*X)^(κ-j)*F).coeff i) =
      Pairing.lift ((ρ D)^k) *
        ρ₂ ((reciprocal (t+j) (i+1) v c * F).coeff i) := by
  rw [← clear_weight (w := κ+t) (by omega : κ+t = κ-j+(t+j)) (by omega)
    (Nat.lt_succ_self i) hv, weight_power_mul hp5 hw hk hD c _ hi]

theorem positive_entry_of_reduction {S : Type*} [CommRing S] (φ : R →+* S)
    {u χ : K → R} (ht : 1 ≤ t) (hj : j ≤ κ) (hu : ∀ b, ρ (u b) = b)
    (red : ∀ {D : R}, IsUnit D → ∀ (c : R) (F : R[X]),
      φ (((C D+C c*X)^(κ+t)*F).coeff i) = φ (χ (ρ D))*φ (F.coeff i))
    (c b : Option K) :
    φ ((positive u κ c b j).coeff i) = φ (entry u χ t (i,c) (j,b)) := by
  have transfer {D v : R} (hD : IsUnit D) (hv : D*v=1) (c : R) (F : R[X]) :
      φ (((C D+C c*X)^(κ-j)*F).coeff i) =
        φ (χ (ρ D)) * φ ((reciprocal (t+j) (i+1) v c * F).coeff i) := by
    rw [← clear_weight (w := κ+t) (by omega : κ+t = κ-j+(t+j)) (by omega)
      (Nat.lt_succ_self i) hv, red hD]
  cases c with
  | some c =>
    cases b with
    | none => rfl
    | some b =>
      by_cases hbc : b = c
      · simp [positive, entry, hbc]
      have hD : IsUnit (u b-u c) := (unit_iff _).mpr
        (by rw [map_sub, hu, hu]; exact sub_ne_zero.mpr hbc)
      have he := transfer hD (Ring.mul_inverse_cancel _ hD) 1 1
      rw [map_one, one_mul, mul_one, mul_one, reciprocal_coeff _ _ _ (Nat.lt_succ_self i),
        one_pow, mul_one, map_sub ρ, hu, hu] at he
      rw [positive, ite_eq_right hbc, entry, ite_eq_right hbc, map_mul, he]
  | none =>
    cases b with
    | none => simp [positive, entry]
    | some b =>
      have hD : IsUnit (-1 : R) := isUnit_one.neg
      have he := transfer hD (show (-1 : R) * -1 = 1 by simp)
        (u b) (X^j)
      rw [map_neg, map_one, show -(1 : R[X]) + C (u b)*X = C (u b)*X-1 by ring,
        map_neg, map_one] at he
      rw [positive, entry, he, coeff_mul_X_pow']
      by_cases hji : j ≤ i
      · rw [ite_eq_left hji, ite_eq_left hji, reciprocal_coeff _ _ _ (by omega),
          pow_add, map_mul φ (χ _)]
        congr 2
        have hsign : (-1 : R)^(i-j)*(-1)^(i-j) = 1 := by
          rw [← mul_pow]; simp
        calc
          _ = ((-1 : R)^(t+j)*(Denominator.binom (t+j) (i-j) : R)*(u b)^(i-j)) *
                ((-1 : R)^(i-j)*(-1)^(i-j)) := by ring
          _ = _ := by rw [hsign, mul_one]
      · rw [ite_eq_right hji, ite_eq_right hji, map_zero, mul_zero]

theorem positive_entry {u χ : K → R}
    (hp5 : 5 ≤ p) (hw : p^(a+3) ∣ κ+t)
    (hk : (κ+t) % (p-1) = k) (ht : 1 ≤ t) (hj : j ≤ κ)
    (hi : i ≤ p^(a+1)+1) (hu : ∀ b, ρ (u b) = b)
    (hc : ∀ z, ρ₂ (χ z) = Pairing.lift (z^k)) (c b : Option K) :
    ρ₂ ((positive u κ c b j).coeff i) = ρ₂ (entry u χ t (i,c) (j,b)) := by
  apply positive_entry_of_reduction ρ₂ ht hj hu _ c b
  intro D hD v F
  rw [weight_power_mul hp5 hw hk hD v F hi, hc]

end PaperLean.LocalMatrix
