module

public import PaperLean.ResidueSupport
public import PaperLean.LocalMatrix
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Divisibility of the entries across the low block

Vandermonde's identity gives the cutoff estimate directly in monomial
coordinates. At a row i below P = p q, the binomial coefficient with
upper index P+j has a factor p whenever j < i. There is a second factor
of p when the residue of j modulo q is smaller than that of i.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Graded Finset
variable {p : ℕ} [hp : Fact p.Prime] {a i j t : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "P" => (p*p^a)
local notation "q" => (p^a)
local notation "N" => (P-t+1)

theorem choose_residue (h : j%q < i%q) : p ∣ j.choose i := by
  have he := Below.linear_power (g := (X+C (1 : K)))
    ((natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp)))
    (a := a) (m := j) (s := i%q) h i le_rfl
  rwa [coeff_X_add_C_pow, one_pow, one_mul, ZMod.natCast_eq_zero_iff] at he

private theorem choose_prime_power (hi : 0 < i) (hiP : i < P) :
    p ∣ (P).choose i ∧ (¬ q ∣ i → p^2 ∣ (P).choose i) := by
  have h₁ : p ∣ (P).choose i := by
    rw [← pow_succ']
    rw [← pow_succ'] at hiP
    apply choose_residue (a := a+1)
    rw [Nat.mod_self, Nat.mod_eq_of_lt hiP]
    exact hi
  refine ⟨h₁, ?_⟩
  intro h
  obtain ⟨u,hu⟩ := h₁
  have hq : q ∣ u*i := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.out.pos
    rw [← Nat.mul_assoc, ← hu]
    have hP : 0 < P := lt_trans hi hiP
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [hm,hk, ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _
  have hpu : p ∣ u := by
    by_contra hn
    exact h (((hp.out.coprime_iff_not_dvd.mpr hn).pow_left a).dvd_of_dvd_mul_left hq)
  rw [hu, pow_two]
  exact Nat.mul_dvd_mul_left _ hpu

/-- The extra factor at the cutoff comes from either binomial in
each summand of the Vandermonde expansion. -/
theorem crossing_choose (hj : j < i) (hi : i < P) :
    p ∣ (P+j).choose i ∧ (j%q < i%q → p^2 ∣ (P+j).choose i) := by
  rw [Nat.add_choose_eq]
  constructor
  · apply Finset.dvd_sum
    rintro ⟨x,y⟩ hxy
    have h : x+y = i := mem_antidiagonal.mp hxy
    change p ∣ (P).choose x * j.choose y
    by_cases hx : 0 < x
    · exact dvd_mul_of_dvd_left (choose_prime_power hx (by omega : x < P)).1 _
    rw [Nat.choose_eq_zero_of_lt (by omega : j < y), mul_zero]
    exact dvd_zero _
  intro hres
  apply Finset.dvd_sum
  rintro ⟨x,y⟩ hxy
  have h : x+y = i := mem_antidiagonal.mp hxy
  change p^2 ∣ (P).choose x * j.choose y
  by_cases hx : 0 < x
  · obtain ⟨h₁,h₂⟩ := choose_prime_power hx (by omega : x < P)
    by_cases hq : q ∣ x
    · obtain ⟨k,rfl⟩ := hq
      rw [← h, Nat.mul_add_mod] at hres
      rw [pow_two]
      exact Nat.mul_dvd_mul h₁ (choose_residue hres)
    exact dvd_mul_of_dvd_left (h₂ hq) _
  rw [Nat.choose_eq_zero_of_lt (by omega : j < y), mul_zero]
  exact dvd_zero _

/-- All rows between n and P-1 are zero modulo p on the low block.
In the first such row, the lower residues acquire an extra factor p. -/
theorem entry_dvd (u χ : K → R) (c b : Option K) (ht : t ≤ P) (hj : j < N)
    (hi : N ≤ i) (hiP : i < P) {k : ℕ}
    (hk : k=1 ∨ k=2 ∧ i=N ∧ j%q < N%q) :
    (p : R)^k ∣ entry u χ t (i,c) (j,b) := by
  cases c with
  | some c =>
    cases b with
    | some b =>
      rw [entry]
      split
      · exact dvd_zero _
      refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _) _
      rw [← Nat.cast_pow]
      apply Nat.cast_dvd_cast
      rw [Denominator.binom, show t+j+i-1 = P+(j+(i-N)) by omega]
      have h := crossing_choose (by omega : j+(i-N) < i) hiP
      rcases hk with rfl | ⟨rfl,rfl,hr⟩
      · rw [pow_one]
        exact h.1
      exact h.2 (by simpa using hr)
    | none =>
      rw [entry, coeff_eq_zero_of_natDegree_lt]
      · exact dvd_zero _
      · rw [natDegree_pow]
        have h₀ : (C (u c)-X).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact (Nat.mul_le_mul_left j h₀).trans_lt (by rw [Nat.mul_one]; omega)
  | none =>
    cases b with
    | none => exact dvd_zero _
    | some b =>
      rw [entry, ite_eq_left (by omega : j ≤ i)]
      refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _) _
      rw [← Nat.cast_pow]
      apply Nat.cast_dvd_cast
      rw [Denominator.binom, show t+j+(i-j)-1 = P+(i-N) by omega]
      have h := crossing_choose (by omega : i-N < i-j) (by omega : i-j < P)
      rcases hk with rfl | ⟨rfl,rfl,hr⟩
      · rw [pow_one]
        exact h.1
      apply h.2
      rw [Nat.sub_self, Nat.zero_mod]
      by_contra! hz
      have hd : q ∣ N-j := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hz)
      obtain ⟨k,hk⟩ := hd
      have he : N = j+q*k := by omega
      rw [he, Nat.add_mul_mod_self_left] at hr
      exact lt_irrefl _ hr

end PaperLean.LocalMatrix
