module

public import PaperLean.RowMoments
public import PaperLean.DenominatorSeries
public import PaperLean.Reciprocal

/-!
# Reduction of the untwisted integral rows

The reciprocal series have integral coefficients before truncation.
Reduction commutes with taking both the finite Taylor remainder and
the polynomial part at infinity because the two divisors are monic.
The doubled outputs use the convention of `row` and `lastRow`.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Untwisted

open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Finite row at c, truncated after degree n-1 in the local variable. -/
def integralFinite (a n : ℕ) (c : K) (H : K → R[X]) (G : R[X]) : R[X] :=
  2 * ((G + ∑ b : K, C (Reciprocal.weight a (b-c)) *
    Denominator.series a (Reciprocal.lift ((b-c)⁻¹)) (X-C (Reciprocal.lift c)) * H b)
      %ₘ (X-C (Reciprocal.lift c))^n)

/-- Row at infinity after clearing the negative powers by X^P. -/
def integralInfinity (a : ℕ) (H : K → R[X]) : R[X] :=
  -(2 * ((∑ b : K, Denominator.infinitySeries a (Reciprocal.lift b) * H b)
    /ₘ X^(p^(a+1))))

private theorem map_two : (2 : R[X]).map ρ = 2 := by
  change (Polynomial.mapRingHom ρ) 2 = 2
  rw [map_ofNat]

theorem reduce_series (a : ℕ) (u : R) (T : R[X]) :
    (Denominator.series a u T).map ρ = 1 := by
  obtain ⟨E,hE,_⟩ := Denominator.series_expansion a u T
  rw [hE]
  simp

theorem reduce_infinitySeries (a : ℕ) (u : R) :
    (Denominator.infinitySeries a u).map ρ = X^(p^(a+1)) := by
  obtain ⟨E,hE,_⟩ := Denominator.infinity_expansion a u
  rw [hE]
  simp

/-- Reduction gives the doubled finite row of the point matrix in
each coefficient. The input degree bound makes the remainder redundant. -/
theorem reduce_finite (a n : ℕ) (c : K) (H : K → R[X]) (G : R[X])
    (hH : ∀ b, (H b).degree < n) (hG : G.degree < n) :
    (integralFinite a n c H G).map ρ =
      2 * (G.map ρ + ∑ b, C ((b-c)⁻¹) * (H b).map ρ) := by
  rw [integralFinite, Polynomial.map_mul, map_two,
    map_modByMonic ρ ((monic_X_sub_C _).pow n)]
  simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Reciprocal.weight_red, reduce_series, mul_one,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Reciprocal.lift_red]
  congr 1
  apply (modByMonic_eq_self_iff ((monic_X_sub_C c).pow n)).mpr
  rw [degree_pow, degree_X_sub_C]
  simp only [nsmul_eq_mul, mul_one]
  apply mem_degreeLT.mp
  apply Submodule.add_mem
  · exact mem_degreeLT.mpr (degree_map_le.trans_lt hG)
  · apply Submodule.sum_mem
    intro b _
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr (degree_map_le.trans_lt (hH b)))

/-- The constant contribution at infinity has sign -1. The common
factor X^P cancels without requiring a bound on the input degrees. -/
theorem reduce_infinity (a : ℕ) (H : K → R[X]) :
    (integralInfinity a H).map ρ = -(2 * ∑ b, (H b).map ρ) := by
  rw [integralInfinity, Polynomial.map_neg, Polynomial.map_mul, map_two,
    map_divByMonic ρ (monic_X_pow _)]
  simp only [Polynomial.map_sum, Polynomial.map_mul, reduce_infinitySeries,
    Polynomial.map_pow, Polynomial.map_X]
  rw [← mul_sum, mul_divByMonic_cancel_left _ (monic_X_pow _)]

end PaperLean.Untwisted
