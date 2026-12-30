module

public import PaperLean.Denominator
public import PaperLean.Reciprocal
public import Mathlib.Algebra.Polynomial.Div

/-!
# Truncated reciprocal series over the p-adic integers

The finite and infinite charts use the same binomial coefficients. We
divide the nonconstant terms by p in the integers before passing to the
residue field. The support calculation leaves just the exponents
`p^a * i` for `1 ≤ i < p`.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Denominator

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The truncated reciprocal power in the finite chart. -/
def series (a : ℕ) (u : R) (T : R[X]) : R[X] :=
  ∑ i ∈ range (p^(a+1)), C ((binom (p^(a+1)) i : R) * u^i) * T^i

/-- The reciprocal power at infinity, with the negative powers shifted by P. -/
def infinitySeries (a : ℕ) (u : R) : R[X] :=
  ∑ i ∈ range (p^(a+1)), C ((binom (p^(a+1)) i : R) * u^i) * X^(p^(a+1)-i)

private theorem family_expansion (a : ℕ) (u : R) (F : ℕ → R[X]) :
    ∃ E : R[X], (∑ i ∈ range (p^(a+1)), C ((binom (p^(a+1)) i : R) * u^i) * F i) =
      F 0 + C (p : R) * E ∧
    E.map ρ = ∑ i ∈ Icc 1 (p-1), C ((ρ u)^i / (i : K)) * (F (p^a*i)).map ρ := by
  let P := p^(a+1)
  let S := (range P).erase 0
  let D (i : ℕ) := C (((binom P i / p : ℕ) : R) * u^i) * F i
  have hq : 0 < p^a := pow_pos hp.out.pos _
  have hS (i : ℕ) : i ∈ S ↔ 0 < i ∧ i < P := by
    simp only [S, mem_erase, mem_range, Nat.pos_iff_ne_zero]
  refine ⟨∑ i ∈ S, D i, ?_, ?_⟩
  · rw [← add_sum_erase _ _ (mem_range.mpr (pow_pos hp.out.pos (a+1))), mul_sum]
    congr 1
    · simp [binom]
    · apply sum_congr rfl
      intro i hi
      obtain ⟨hi₀,hiP⟩ := (hS i).mp hi
      have hd : p ∣ binom P i := dvd_binom hi₀ hiP
      unfold D
      rw [← mul_assoc, ← map_mul, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  · let f (i : ℕ) := p^a*i
    let J := (Icc 1 (p-1)).image f
    have hsub : J ⊆ S := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hj₀,hjp⟩ := mem_Icc.mp hj
      rw [hS]
      unfold f P
      rw [pow_succ]
      exact ⟨Nat.mul_pos hq hj₀, Nat.mul_lt_mul_of_pos_left (by omega) hq⟩
    have hmap (i : ℕ) : (D i).map ρ =
        C (((binom P i / p : ℕ) : K) * (ρ u)^i) * (F i).map ρ := by
      unfold D
      rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_natCast, map_pow]
    have hz (i : ℕ) (hi : i ∈ S) (hij : i ∉ J) : (D i).map ρ = 0 := by
      obtain ⟨hi₀,hiP⟩ := (hS i).mp hi
      have hd : p^2 ∣ binom P i := by
        by_contra h
        obtain ⟨j,rfl⟩ := (support_iff (k := a) hi₀ hiP).mp h
        apply hij
        refine mem_image.mpr ⟨j, mem_Icc.mpr ?_, rfl⟩
        unfold P at hiP
        rw [pow_succ] at hiP
        have h₀ := Nat.pos_of_mul_pos_left hi₀
        have h₁ := Nat.lt_of_mul_lt_mul_left hiP
        omega
      have hdiv : p ∣ binom P i / p := by
        obtain ⟨k,hk⟩ := hd
        rw [hk, pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp.out.pos]
        exact dvd_mul_right _ _
      rw [hmap, (ZMod.natCast_eq_zero_iff _ p).mpr hdiv, zero_mul, map_zero, zero_mul]
    have hf : Set.InjOn f (Icc 1 (p-1) : Finset ℕ) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq he
    rw [Polynomial.map_sum, ← sum_subset hsub hz, sum_image hf]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi₀,hip⟩ := mem_Icc.mp hi
    obtain ⟨m,hm,hu⟩ := surviving_term a hi₀ (by omega : i < p) (ρ u)
    rw [hmap]
    unfold f P
    rw [hm, Nat.mul_div_cancel_left _ hp.out.pos, hu]

/-- The first-order reciprocal correction in the finite chart. -/
theorem series_expansion (a : ℕ) (u : R) (T : R[X]) :
    ∃ E : R[X], series a u T = 1 + C (p : R) * E ∧
    E.map ρ = ∑ i ∈ Icc 1 (p-1), C ((ρ u)^i / (i : K)) * (T.map ρ)^(p^a*i) := by
  simpa only [series, pow_zero, Polynomial.map_pow] using
    family_expansion a u (fun i => T^i)

/-- The first-order correction at infinity after shifting by P. -/
theorem infinity_expansion (a : ℕ) (u : R) :
    ∃ E : R[X], infinitySeries a u = X^(p^(a+1)) + C (p : R) * E ∧
    E.map ρ = ∑ i ∈ Icc 1 (p-1), C ((ρ u)^i / (i : K)) * X^(p^a*(p-i)) := by
  have he (i : ℕ) : p^(a+1) - p^a*i = p^a*(p-i) := by
    rw [pow_succ, Nat.mul_sub]
  simpa only [infinitySeries, Nat.sub_zero, Polynomial.map_pow, Polynomial.map_X, he] using
    family_expansion a u (fun i => X^(p^(a+1)-i))

end PaperLean.Denominator
