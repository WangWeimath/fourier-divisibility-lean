module
public import PaperLean.Quadratic
public import PaperLean.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The R and S polynomials in lemma anti -/
@[expose] public section
noncomputable section
namespace PaperLean.Quadratic
open Polynomial Finset Graded
variable {p : ℕ} [hp : Fact p.Prime] {d j k : ℕ}
local notation "K" => ZMod p

def R (d j : ℕ) (c : K) : K[X] :=
  -∑ i ∈ range (j+1), C ((j.choose i : K) * c^(j-i) / ((p-1-d+i : ℕ) : K)) *
    (X-C c)^(p-1-d+i)

def S (p d j k : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ c : ZMod p, C (c^k) * R d j c

theorem degree_R (hd : d < p-1) (hj : j ≤ d) (c : K) :
    (R d j c).natDegree ≤ p-1 := by
  rw [R, natDegree_neg]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hii := mem_range.mp hi
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  omega

theorem derivative_R (hd : d < p-1) (hj : j ≤ d) (c : K) :
    derivative (R d j c) = -(X^j * (X-C c)^(p-2-d)) := by
  rw [R, map_neg, map_sum]
  congr 1
  conv_rhs => lhs; lhs; rw [← sub_add_cancel X (C c)]
  rw [add_pow, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hii := mem_range.mp hi
  have hn : ((p-1-d+i : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
  rw [derivative_C_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
    sub_zero, mul_one, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hn, map_mul, map_pow,
    map_natCast, show p-1-d+i-1 = i+(p-2-d) by omega, pow_add]
  ring

private theorem sign (hd : d ≤ p-1) : (-1 : K)^(p-1-d) = (-1 : K)^d := by
  have hn : (-1 : K)^(p-1) = 1 := by
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (-1 : K)
      (neg_ne_zero.mpr one_ne_zero)
  apply mul_right_cancel₀ (pow_ne_zero d (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)))
  rw [← pow_add, Nat.sub_add_cancel hd, hn, ← mul_pow]
  simp

theorem R_zero (hd : d < p-1) (hj : j ≤ d) (c : K) :
    (R d j c).eval 0 = (-1)^d * c^(p-1-d+j) * partialSum p d j := by
  rw [R, eval_neg, eval_finsetSum, partialSum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hii := mem_range.mp hi
  have he : ((p-1-d+i : ℕ) : K) = -((d+1-i : ℕ) : K) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show p-1-d+i+(d+1-i) = p by omega,
      ZMod.natCast_self]
  rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, zero_sub, neg_pow,
    pow_add (-1 : K), sign hd.le, he, div_neg, neg_mul, neg_neg,
    show p-1-d+j = (j-i)+(p-1-d+i) by omega, pow_add c]
  ring

private theorem power {i : ℕ} (hi : i < 2*(p-1)) :
    (∑ c : K, c^i) = if i = p-1 then -1 else 0 := by
  have h2 := hp.out.two_le
  rcases lt_trichotomy i (p-1) with h|h|h
  · rw [ite_eq_right h.ne, FiniteField.sum_pow_lt_card_sub_one K i (by rwa [ZMod.card])]
  · rw [ite_eq_left h,h]
    calc
      _ = ∑ c : K, ((1 : K) - if c = 0 then 1 else 0) := by
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : c = 0
        · simp [hc, zero_pow (show p-1 ≠ 0 by omega)]
        rw [ite_eq_right hc, sub_zero]
        simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one c hc
      _ = -1 := by simp
  · rw [ite_eq_right h.ne']
    refine Eq.trans ?_ (FiniteField.sum_pow_lt_card_sub_one K (i-(p-1))
      (by rw [ZMod.card]; omega))
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : c = 0
    · simp [hc, zero_pow (by omega : i ≠ 0), zero_pow (by omega : i-(p-1) ≠ 0)]
    have hpow : c^(p-1) = 1 := by
      simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one c hc
    rw [pow_sub₀ _ hc h.le, hpow, inv_one, mul_one]

theorem S_zero (hd : d < p-1) (hj : j ≤ d) (hk : k ≤ d) :
    (S p d j k).eval 0 = if k+j=d then -partialSum p d k else 0 := by
  rw [S, eval_finsetSum]
  have he (c : K) : (C (c^k) * R d j c).eval 0 =
      c^(k+(p-1-d+j)) * ((-1)^d * partialSum p d j) := by
    rw [eval_mul, eval_C, R_zero hd hj, pow_add c]
    ring
  simp_rw [he]
  rw [← sum_mul, power (by omega)]
  by_cases h : k+j=d
  · rw [ite_eq_left (by omega), ite_eq_left h, partial_fractions hd hj, partial_fractions hd hk,
      Nat.choose_symm_of_eq_add h.symm, show d=k+j from h.symm, pow_add (-1 : K),
      ← mul_div_assoc, mul_assoc ((-1 : K)^k), ← mul_pow]
    simp
  · rw [ite_eq_right (by omega), ite_eq_right h, zero_mul]

private theorem weighted_pow {m : ℕ} (hm : k+m ≤ p-1) :
    (∑ c : K, C (c^k) * (X-C c)^m) =
      if k+m = p-1 then -C ((-1 : K)^m) else 0 := by
  have h2 := hp.out.two_le
  have he (c : K) : C (c^k) * (X-C c)^m =
      ∑ i ∈ range (m+1), C (c^(k+i)) * (C ((-1 : K)^i) * X^(m-i) * (m.choose i : K[X])) := by
    rw [sub_eq_add_neg, add_comm X, add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, neg_pow]
    ring
  simp_rw [he]
  rw [sum_comm, sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [← sum_mul, ← map_sum, power (by omega)]
    split <;> simp
  · intro i hi hne
    have hii := mem_range.mp hi
    rw [← sum_mul, ← map_sum, power (by omega), ite_eq_right (by omega), map_zero, zero_mul]

theorem derivative_S (hd : d < p-1) (hj : j ≤ d) (hk : k ≤ d+1) :
    derivative (S p d j k) = if k=d+1 then C ((-1 : K)^(d+1))*X^j else 0 := by
  have he (c : K) : derivative (C (c^k) * R d j c) =
      -(X^j * (C (c^k) * (X-C c)^(p-2-d))) := by
    rw [derivative_C_mul, derivative_R hd hj, mul_neg, mul_left_comm]
  rw [S, map_sum]
  simp_rw [he]
  rw [sum_neg_distrib, ← mul_sum, weighted_pow (by omega),
    show p-2-d = p-1-(d+1) by omega, sign (by omega)]
  by_cases h : k=d+1
  · rw [ite_eq_left (by omega), ite_eq_left h, mul_neg, neg_neg, mul_comm]
  · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero, neg_zero]

theorem constant {w : K[X]} (hw : w.natDegree < p) (hz : derivative w = 0) :
    w = C (w.eval 0) := by
  ext n
  by_cases h : n=0
  · simp [h, coeff_zero_eq_eval_zero]
  rw [coeff_C, ite_eq_right h]
  by_cases hn : n < p
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have he := congrArg (fun f : K[X] => f.coeff i) hz
    rw [coeff_derivative, coeff_zero, ← Nat.cast_succ] at he
    exact (mul_eq_zero.mp he).resolve_right (nonzero (by omega) hn)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem degree_S (hd : d < p-1) (hj : j ≤ d) (k : ℕ) : (S p d j k).natDegree < p := by
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p-1) ?_) (by omega)
  exact fun c _ => (natDegree_C_mul_le _ _).trans (degree_R hd hj c)

theorem moments (hd : d < p-1) (hj : j ≤ d) (hk : k ≤ d) :
    S p d j k = C (if k+j=d then -partialSum p d k else 0) := by
  have he := derivative_S (p := p) hd hj (show k ≤ d+1 by omega)
  rw [ite_eq_right (by omega)] at he
  rw [constant (degree_S hd hj k) he, S_zero hd hj hk]

def correction (p d j : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  C ((-1 : ZMod p)^(d+1) / ((j+1 : ℕ) : ZMod p)) * X^(j+1)

theorem last_moment (hd : d < p-1) (hj : j ≤ d) :
    ∃ u : K, S p d j (d+1) = C u + correction p d j := by
  have hn : ((j+1 : ℕ) : K) ≠ 0 := nonzero (by omega) (by omega)
  have he : derivative (S p d j (d+1) - correction p d j) = 0 := by
    rw [derivative_sub, derivative_S hd hj le_rfl, ite_eq_left rfl, correction,
      derivative_C_mul, derivative_pow, Nat.add_sub_cancel, derivative_X, mul_one,
      ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hn, sub_self]
  have hh : (S p d j (d+1) - correction p d j).natDegree < p := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    refine max_lt (degree_S hd hj _) ?_
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [natDegree_X_pow]; omega
  exact ⟨_, sub_eq_iff_eq_add.mp (constant hh he)⟩

theorem weighted_cut (hd : d < p-1) (hj : j ≤ d) (k : ℕ) (f : K[X])
    (hf : f.natDegree < p) :
    (∑ c, C (c^k) * cut p c (R d j c * f)) =
      S p d j k * f - X^p * high p (S p d j k * f) + high p (S p d j (k+1) * f) := by
  have hc (t : K) (w : K[X]) : C t * high p w = high p (C t * w) := by
    rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
  have he (c : K) : C (c^k) * cut p c (R d j c * f) =
      (C (c^k) * R d j c) * f - X^p * high p ((C (c^k) * R d j c) * f) +
        high p ((C (c^(k+1)) * R d j c) * f) := by
    have hw : (R d j c * f).natDegree < 2*p :=
      lt_of_le_of_lt natDegree_mul_le (by have := degree_R hd hj c; omega)
    rw [cut_full _ c hw, mul_add, mul_sub, mul_left_comm (C (c^k)) (X^p), hc, hc,
      pow_succ, map_mul C]
    simp only [mul_assoc]
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← map_sum, ← map_sum,
    ← sum_mul, ← sum_mul]
  rfl

/-- Signed row at infinity, written using polynomial part at X⁻ᵖ. -/
def infinity (d j : ℕ) (f : K[X]) : K[X] :=
  high p (C ((-1 : K)^d / ((j+1 : ℕ) : K)) * X^(j+1) * f)

theorem shifted (hd : d < p-1) (hj : j ≤ d) (hk : k ≤ d)
    (f : K[X]) (hf : f.natDegree < p) :
    (∑ c, C (c^k) * cut p c (R d j c * f)) + (if k=d then infinity d j f else 0) =
      C (if k+j=d then -partialSum p d k else 0) * f := by
  have hc (a : K) : high p (C a * f) = 0 :=
    high_zero (lt_of_le_of_lt (natDegree_C_mul_le _ _) hf)
  rw [weighted_cut hd hj k f hf, moments hd hj hk, hc, mul_zero, sub_zero]
  by_cases h : k=d
  · subst k
    obtain ⟨u,hu⟩ := last_moment (p := p) hd hj
    rw [ite_eq_left rfl, hu, add_mul, map_add, hc, zero_add, correction, pow_succ (-1 : K),
      mul_neg_one, neg_div, map_neg, neg_mul, neg_mul, map_neg, infinity, neg_add_cancel_right]
  · rw [ite_eq_right h, moments hd hj (by omega : k+1 ≤ d), hc, add_zero, add_zero]

/-- Full contribution of one column j, including the constant pairing,
finite Taylor remainders and the infinity term. -/
def column (d j k : ℕ) (M : ℕ → K) (f : K[X]) : K[X] :=
  C (if k+j=d then M k else 0) * f + ((∑ c, C (c^k) * cut p c (R d j c * f)) +
    (if k=d then infinity d j f else 0))

theorem full_column (hd : d < p-1) (hj : j ≤ d) (k : Fin (d+1)) (M : ℕ → K)
    (h0 : M 0 = 1)
    (hr : ∀ i < d, ((i+1 : ℕ) : K) * M i + ((d-i : ℕ) : K) * M (i+1) = 0)
    (f : K[X]) (hf : f.natDegree < p) :
    column d j k.val M f = if k.val+j=d then Graded.antiCoeff (p := p) k • f else 0 := by
  rw [column, shifted hd hj (by omega : k.val ≤ d) f hf, ← add_mul, ← map_add]
  split
  · rw [← sub_eq_add_neg, anti_formula hd M h0 hr k, smul_eq_C_mul]
  · simp

theorem full_formula (hd : d < p-1) (k : Fin (d+1)) (M : ℕ → K) (h0 : M 0 = 1)
    (hr : ∀ i < d, ((i+1 : ℕ) : K) * M i + ((d-i : ℕ) : K) * M (i+1) = 0)
    (f : Fin (d+1) → K[X]) (hf : ∀ j, (f j).natDegree < p) :
    (∑ j, column d j.val k.val M (f j)) = Graded.antiCoeff (p := p) k • f k.rev := by
  rw [sum_eq_single_of_mem k.rev (mem_univ _)]
  · rw [full_column hd (by omega) k M h0 hr _ (hf _), ite_eq_left (by simp [Fin.rev]; omega)]
  · intro j _ hj
    rw [full_column hd (by omega) k M h0 hr _ (hf _), ite_eq_right]
    intro he
    apply hj
    apply Fin.ext
    simp [Fin.rev]
    omega

end PaperLean.Quadratic
