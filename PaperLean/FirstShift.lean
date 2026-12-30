module

public import PaperLean.ShiftEntry
public import PaperLean.CutoffSums
import Mathlib.Tactic.Ring

/-!
# The two boundary rows of the actual local matrix

Rows below P vanish on all columns of the low block modulo p. At
degrees P and P+1 the entry formulas reduce to the two power sums
on the point kernel. We use the comparison through these degrees in
the original basis to prove both kernel tests.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Polynomial Graded Matrix Coordinates Connecting Untwisted Truncation Finset

variable {p : ℕ} [hp : Fact p.Prime] {a r t d k e₀ : ℕ} {J H : Type*}
  {u χ : ZMod p → ℤ_[p]}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
local notation "P" => (p*p^a)
local notation "q" => (p^a)
local notation "N" => (P-t+1)
local notation "L" => Ix p r N
local notation "Ω" => ((L ⊕ J) ⊕ H)
local notation "lo" => (fun i : L => (Sum.inl (Sum.inl i) : Ω))
local notation "mid" => (fun j : J => (Sum.inl (Sum.inr j) : Ω))
local notation "hi" => (fun h : H => (Sum.inr h : Ω))

private theorem reduce_entry {x y : R} (he : ρ₂ x = ρ₂ y) : ρ x = ρ y := by
  rw [← sub_eq_zero, ← map_sub, zero_iff_dvd]
  apply (dvd_pow_self (p : R) (by decide : 2 ≠ 0)).trans
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  exact he

/-- After removing the column at infinity only the finite point and
degree indices on the selected copy contribute. -/
private theorem reduce_row {n : ℕ} (hk : n ≤ k) (row : Ix p r n → R)
    (α : Fin r) (z : Option K)
    (hrow : ∀ i, ρ₂ (row i) = if α=i.1 then ρ₂ (entry u χ t (k,z) (i.2.1.val,i.2.2)) else 0)
    (x : Ix p r n → K) :
    (∑ i, ρ (row i) * x i) =
      ∑ b : K, ∑ j : Fin n, ρ (entry u χ t (k,z) (j.val,some b)) * x (α,j,some b) := by
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem α (mem_univ _)]
  · rw [Fintype.sum_prod_type_right, Fintype.sum_option]
    have hr (j : Fin n) (b : Option K) :
        ρ (row (α,j,b)) = ρ (entry u χ t (k,z) (j.val,b)) :=
      reduce_entry (by simpa using hrow (α,j,b))
    have hz (j : Fin n) : entry u χ t (k,z) (j.val,none) = 0 := by
      cases z with
      | none => rfl
      | some c =>
        rw [entry]
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_pow]
        have h₀ : (C (u c)-X).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact (Nat.mul_le_mul_left j.val h₀).trans_lt (by rw [Nat.mul_one]; omega)
    simp only [hr, hz, map_zero, zero_mul, sum_const_zero, zero_add]
  intro β _ hβ
  refine sum_eq_zero fun i _ => ?_
  have hz : ρ (row (β,i)) = ρ 0 :=
    reduce_entry (by simpa [hβ.symm] using hrow (β,i))
  rw [hz, map_zero, zero_mul]

private theorem finite_test (ht : 1 ≤ t) (htP : t ≤ P) (hk : P ≤ k) (hkp : k < 2*P)
    (he : e₀+d = 1 ∨ e₀+d = p)
    (hu : ∀ z, ρ (u z) = z) (hχ : ∀ z, ρ (χ z) = z^e₀)
    (x : L → K) (α : Fin r) (c : K)
    (h : ∑ b : K, C ((b-c)⁻¹^(d+1)) * poly (fun i => (source id r N x (α,i)).1 b) = 0) :
    (∑ b : K, ∑ j : Fin N, ρ (entry u χ t (k,some c) (j.val,some b)) * x (α,j,some b)) = 0 := by
  have hh := congrArg (fun f : K[X] => -(f.comp (C c-X)).coeff (k-P)) h
  simp only [source_finite, id_eq, Polynomial.sum_comp, mul_comp, C_comp,
    finsetSum_coeff, coeff_C_mul, zero_comp, coeff_zero, neg_zero,
    mul_sum] at hh
  rw [← hh, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [finite_shift_entry he hu hχ ht htP j.isLt hk hkp, Fin.val_rev,
    show N-(j.val+1)=N-1-j.val by omega]
  ring

private theorem infinity_test (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htP : t ≤ P)
    (hk : P ≤ k) (hkp : k < 2*P) (hsmall : k-P ≤ N-1)
    (hu : ∀ z, ρ (u z) = z)
    (x : L → K) (α : Fin r)
    (h : ∑ b : K, C b * poly (fun i => (source id r N x (α,i)).1 b) = 0) :
    (∑ b : K, ∑ j : Fin N, ρ (entry u χ t (k,none) (j.val,some b)) * x (α,j,some b)) = 0 := by
  have hh := congrArg (fun f : K[X] => -ρ (χ (-1)) * f.coeff (N-1-(k-P))) h
  simp only [source_finite, id_eq, finsetSum_coeff, coeff_C_mul,
    coeff_zero, mul_zero, mul_sum] at hh
  rw [← hh]
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun j _ => ?_
  rw [infinity_shift_entry hp5 hu ht htP j.isLt hk hkp hsmall, Fin.val_rev,
    show N-(j.val+1)=N-1-j.val by omega]
  ring

theorem boundary_vanish {F : (L → K) →ₗ[K] (L → K)}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ q)
    (hd : 0 < d) (he : e₀+d = 1 ∨ e₀+d = p)
    (hlt : t ≤ 2 → d+1 < p-1)
    (hu : ∀ z, ρ (u z) = z) (hχ : ∀ z, ρ (χ z) = z^e₀)
    (c : Chart F d r N) (hs : c.source = source id r N)
    (row : L → R) (hk : N ≤ k) (hk' : k ≤ N+1)
    (hr : ∃ α : Fin r, ∃ z : Option K, ∀ i,
      ρ₂ (row i) = if α=i.1 then ρ₂ (entry u χ t (k,z) (i.2.1.val,i.2.2)) else 0)
    (x : L → K) (hx : x ∈ F.ker) : (∑ i, ρ (row i) * x i) = 0 := by
  by_cases h : k < P
  · let M : Matrix Unit L R := Matrix.of fun _ i => row i
    have hm : RowComparison M u χ t k := fun _ => hr
    refine sum_eq_zero fun i _ => ?_
    have hz : ρ (row i) = 0 := congrArg (fun m => m () i) (hm.zero htq hk h)
    rw [hz, zero_mul]
  have htP := htq.trans (Nat.le_mul_of_pos_left q hp.out.pos)
  have h5 : 5 ≤ P := hp5.trans (Nat.le_mul_of_pos_right p (pow_pos hp.out.pos _))
  have hkp : k < 2*P := by omega
  obtain ⟨α,z,hr⟩ := hr
  rw [reduce_row hk row α z hr]
  have hcut := cutoff_polynomials hd (hlt (by omega)) (fun i => c.source x (α,i))
    (fun i => (c.toPointKernel ⟨x,hx⟩ (α,i)).property)
  rw [hs] at hcut
  cases z with
  | some z => exact finite_test ht htP (le_of_not_gt h) hkp he hu hχ x α z (hcut z).1
  | none => exact infinity_test hp5 ht htP (le_of_not_gt h) hkp (by omega) hu x α (hcut 0).2

/-- Both kernel tests follow from the same comparison through degree n+1.
The character exponent is 0 in A.4 and (p-1)/2 in B.2. -/
theorem row_tests {F : (L → K) →ₗ[K] (L → K)} {V : Matrix Ω Ω R} {e : Ω → ℕ}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ q)
    (hd : 0 < d) (he : e₀+d = 1 ∨ e₀+d = p)
    (hlt : t ≤ 2 → d+1 < p-1)
    (hu : ∀ z, ρ (u z) = z) (hχ : ∀ z, ρ (χ z) = z^e₀)
    (c : Chart F d r N) (hs : c.source = source id r N)
    (hm : RowComparison (V.submatrix mid lo) u χ t N)
    (hh : ∀ h, e (hi h) = N+1 → ∃ α : Fin r, ∃ z : Option K, ∀ i,
      ρ₂ (V (hi h) (lo i)) =
        if α=i.1 then ρ₂ (entry u χ t (N+1,z) (i.2.1.val,i.2.2)) else 0)
    (hc : CutoffTest V e N) :
    RowTests V e N F where
  middle x hx := by
    funext j
    exact boundary_vanish hp5 ht htq hd he hlt hu hχ c hs (fun i => V (mid j) (lo i))
      le_rfl (Nat.le_succ _) (hm j) x hx
  next x hx h h₁ :=
    boundary_vanish hp5 ht htq hd he hlt hu hχ c hs (fun i => V (hi h) (lo i))
      (Nat.le_succ _) le_rfl (hh h h₁) x hx
  cutoff := hc

end PaperLean.LocalMatrix
