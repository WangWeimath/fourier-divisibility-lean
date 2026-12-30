module

public import PaperLean.Graded
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Appendix B.2. Constant pairings and partial fractions
-/
@[expose] public section
noncomputable section
namespace PaperLean.Quadratic

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {d j : ℕ}
local notation "K" => ZMod p

theorem nonzero {i : ℕ} (hi : 0 < i) (hlt : i < p) : (i : K) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hlt.not_ge (Nat.le_of_dvd hi h)

/-- The recurrence obtained by translating both points by 1. -/
theorem pairing (hd : d < p-1) (M : ℕ → K) (h0 : M 0 = 1)
    (hr : ∀ k < d, ((k+1 : ℕ) : K) * M k + ((d-k : ℕ) : K) * M (k+1) = 0)
    (hj : j ≤ d) : M j = (-1)^j / (d.choose j : K) := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    have h := hr j hj
    rw [ih (by omega), ← eq_neg_iff_add_eq_zero] at h
    have h₁ : ((d-j : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
    have h₂ : (d.choose j : K) ≠ 0 := Local.choose_unit (by omega) (by omega)
    have h₃ : (d.choose (j+1) : K) ≠ 0 := Local.choose_unit (by omega) hj
    have he : (d.choose (j+1) : K) * ((j+1 : ℕ) : K) = (d.choose j : K) * ((d-j : ℕ) : K) :=
      by rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul]
    apply mul_left_cancel₀ h₁
    rw [← neg_eq_iff_eq_neg.mpr h, pow_succ]
    field_simp
    linear_combination -he

def partialSum (p d j : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ i ∈ range (j+1), ((-1 : ZMod p)^i * (j.choose i : ZMod p)) / ((d+1-i : ℕ) : ZMod p)

private theorem alternating (j : ℕ) : (∑ i ∈ range (j+1+1),
    (-1 : K)^i * ((j+1).choose i : K)) = 0 := by
  simpa using (add_pow (-1 : K) 1 (j+1)).symm

private theorem recurrence (hd : d+1 < p-1) (hj : j ≤ d) :
    ((d+1+1 : ℕ) : K) * partialSum p (d+1) (j+1) =
      -((j+1 : ℕ) : K) * partialSum p d j := by
  let f (i : ℕ) := (-1 : K)^i * ((j+1).choose i : K)
  have hh : ((d+1+1 : ℕ) : K) * partialSum p (d+1) (j+1) =
      (∑ i ∈ range (j+1+1), f i) +
      ∑ i ∈ range (j+1+1), (i : K) * f i / ((d+1+1-i : ℕ) : K) := by
    unfold partialSum
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hii := mem_range.mp hi
    have hne : ((d+1+1-i : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
    have ht : ((d+1+1 : ℕ) : K) = ((d+1+1-i : ℕ) : K) + i := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    rw [ht, add_mul, mul_div_cancel₀ _ hne, ← mul_div_assoc]
  rw [hh, show (∑ i ∈ range (j+1+1), f i) = 0 from alternating j, zero_add,
    sum_range_succ', partialSum, mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.succ_sub_succ_eq_sub]
  refine sum_congr rfl fun i hi => ?_
  have hc : ((j+1 : ℕ) : K) * (j.choose i : K) =
      ((j+1).choose (i+1) : K) * ((i+1 : ℕ) : K) := by
    rw [← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul]
  dsimp [f]
  rw [pow_succ, ← mul_div_assoc]
  congr 1
  linear_combination (-1 : K)^i * hc

theorem partial_fractions (hd : d < p-1) (hj : j ≤ d) :
    partialSum p d j = (-1)^j / (((d+1 : ℕ) : K) * (d.choose j : K)) := by
  induction j generalizing d with
  | zero => simp [partialSum]
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      have h₁ : ((d+1+1 : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
      have h₂ : ((d+1 : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
      have h₃ : (d.choose j : K) ≠ 0 := Local.choose_unit (by omega) (by omega)
      have h₄ : ((d+1).choose (j+1) : K) ≠ 0 := Local.choose_unit (by omega) hj
      have hc : ((d+1 : ℕ) : K) * (d.choose j : K) =
          ((d+1).choose (j+1) : K) * ((j+1 : ℕ) : K) := by
        rw [← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul]
      apply mul_left_cancel₀ h₁
      rw [recurrence hd (by omega), ih (by omega) (by omega), pow_succ]
      field_simp
      linear_combination hc

/-- Binomial sum on a single omitted-column input. -/
theorem omitted_sum (hd : d < p-1) :
    (∑ i ∈ range (d+1), (-1 : K)^i * (d.choose i : K) / ((i+1 : ℕ) : K)) =
      ((d+1 : ℕ) : K)⁻¹ := by
  have h := alternating (p := p) d
  rw [sum_range_succ'] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  have hn : ((d+1 : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn, mul_sum]
  calc
    _ = -(∑ i ∈ range (d+1), (-1 : K)^(i+1) * ((d+1).choose (i+1) : K)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hii := mem_range.mp hi
      have hne : ((i+1 : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
      have hc : ((d+1 : ℕ) : K) * (d.choose i : K) =
          ((d+1).choose (i+1) : K) * ((i+1 : ℕ) : K) := by
        rw [← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul]
      rw [pow_succ, ← mul_div_assoc, div_eq_iff hne]
      linear_combination (-1 : K)^i * hc
    _ = 1 := by rw [eq_neg_iff_add_eq_zero.mpr h, neg_neg]

/-- Combining the translation recurrence and the nonconstant correction.
The moment on the antidiagonal has k+j=d. -/
theorem anti_formula (hd : d < p-1) (M : ℕ → K) (h0 : M 0 = 1)
    (hr : ∀ k < d, ((k+1 : ℕ) : K) * M k + ((d-k : ℕ) : K) * M (k+1) = 0)
    (k : Fin (d+1)) :
    M k.val - partialSum p d k.val = Graded.antiCoeff (p := p) k := by
  have hn : ((d+1 : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
  have hc : (d.choose k.val : K) ≠ 0 := Local.choose_unit (by omega) (by omega)
  rw [pairing hd M h0 hr (by omega : k.val ≤ d), partial_fractions hd (by omega : k.val ≤ d),
    Graded.antiCoeff]
  field_simp
  push_cast
  ring

/-- Coefficients in b of (b-c)^d (X-c)^(p-1), in reverse order. -/
def atom (d : ℕ) (c : K) (j : Fin (d+1)) : K[X] :=
  ((d.choose j.rev.val : K) * (-c)^j.rev.val) • (X-C c)^(p-1)

private theorem atom_image (hd₀ : 0 < d) (hd : d < p-1) (c : K) (k : Fin (d+1)) :
    Graded.antiCoeff (p := p) k • ((((d+1 : ℕ) : K) / d) • atom d c k.rev) =
      c^k.val • (X-C c)^(p-1) := by
  have h₀ : (d : K) ≠ 0 := nonzero hd₀ (by omega)
  have hn : ((d+1 : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
  have hc : (d.choose k.val : K) ≠ 0 := Local.choose_unit (by omega) (by omega)
  rw [atom, Fin.rev_rev, smul_smul, smul_smul, Graded.antiCoeff]
  congr 1
  rw [neg_pow]
  field_simp
  ring_nf
  rw [mul_comm k.val, pow_mul]
  simp

/-- Apply the inverse of the full formula to the missing terms. -/
theorem reconstruct (hd₀ : 0 < d) (hd : d < p-1) (f : Fin (d+1) → K[X]) (η : K → K)
    (he : ∀ k : Fin (d+1), Graded.antiCoeff (p := p) k • f k.rev =
      ∑ c, η c • (c^k.val • (X-C c)^(p-1))) :
    f = ∑ c, η c • ((((d+1 : ℕ) : K) / d) • atom d c) := by
  apply (Graded.anti_bijective (p := p) hd₀ hd K[X]).1
  funext k
  dsimp only
  rw [he, Finset.sum_apply, Finset.smul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_comm (Graded.antiCoeff k) (η c),
    atom_image hd₀ hd]

private theorem sum_eta (f : Fin (d+1) → K[X]) (η : K → K)
    (he : ∀ k : Fin (d+1), Graded.antiCoeff (p := p) k • f k.rev =
      ∑ c, η c • (c^k.val • (X-C c)^(p-1)))
    (hdeg : (f (0 : Fin (d+1)).rev).coeff (p-1) = 0) :
    ∑ c, η c = 0 := by
  have h := congrArg (fun w : K[X] => w.coeff (p-1)) (he 0)
  have htop (c : K) : ((X-C c)^(p-1)).coeff (p-1) = 1 := by
    have heq := ((monic_X_sub_C c).pow (p-1)).coeff_natDegree
    simpa [natDegree_pow] using heq
  simpa only [smul_eq_C_mul, coeff_C_mul, hdeg, mul_zero, finsetSum_coeff, Fin.val_zero,
    pow_zero, map_one, one_mul, htop, mul_one] using h.symm

/-- Short truncation. The two comparisons to be supplied by the local
calculation are the full moment identity and the omitted row evaluated
on each atom, before its binomial sum is simplified. -/
theorem short_kernel (hd₀ : 0 < d) (hd : d < p-1)
    (omitRow : (Fin (d+1) → K[X]) →ₗ[K] (K → K))
    (hrow : ∀ c x, omitRow (atom d c) x = (x-c)^(p-1) *
      ∑ i ∈ range (d+1), (-1 : K)^i * (d.choose i : K) / ((i+1 : ℕ) : K))
    (f : Fin (d+1) → K[X]) (hdeg : (f (0 : Fin (d+1)).rev).coeff (p-1) = 0)
    (he : ∀ k : Fin (d+1), Graded.antiCoeff (p := p) k • f k.rev =
      ∑ c, omitRow f c • (c^k.val • (X-C c)^(p-1))) : f = 0 := by
  let η := omitRow f
  have hrec := reconstruct hd₀ hd f η he
  have hs := sum_eta f η he hdeg
  have h₀ : (d : K) ≠ 0 := nonzero hd₀ (by omega)
  have hn : ((d+1 : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
  have hη : ∀ x, (d : K) * η x = ∑ c ∈ univ.erase x, η c := by
    intro x
    have h := congrArg (fun v => omitRow v x) hrec
    change η x = _ at h
    rw [h, map_sum, Finset.sum_apply, mul_sum, ← add_sum_erase _ _ (mem_univ x)]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hrow, omitted_sum hd, sub_self,
      zero_pow (show p-1 ≠ 0 by omega), zero_mul, mul_zero, zero_add]
    refine sum_congr rfl fun c hc => ?_
    have hxc : (x-c)^(p-1) = 1 := by
      simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one
        (x-c) (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hc).1))
    rw [hxc]
    field_simp
  have hz := Graded.omitted_zero hd η hs hη
  rw [hz] at hrec
  simpa using hrec

end PaperLean.Quadratic
