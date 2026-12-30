module

public import PaperLean.Graded
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
# Summing the local corrections of Appendix A.3

The input is the finite contribution W_c after extraction of the two
surviving shifts, with Z written X. Taylor truncation is defined as
the remainder by the indicated power of X-c.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Graded

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p

theorem frobenius_center (c : K) :
    (X - C c)^p = X^p - C c := by
  rw [sub_pow_char (p := p), ← map_pow, ZMod.pow_card]

/-- The interpolation identity at the end of lemma_local-graded. -/
theorem interpolation (w : K[X]) (hw : w.natDegree < p - 1) :
    ∑ c : K, C (w.eval c) * (X - C c)^(p-1) = -w := by
  have hp2 := hp.out.two_le
  apply Local.eval_ext
  · apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p-1) ?_) (by omega)
    intro c _
    exact (natDegree_C_mul_le _ _).trans (by simp [natDegree_pow])
  · rw [natDegree_neg]; omega
  intro x
  rw [eval_finsetSum, eval_neg]
  calc
    _ = ∑ c : K, (w.eval c - if c = x then w.eval c else 0) := by
      refine sum_congr rfl fun c _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C]
      by_cases h : c = x
      · simp [h, zero_pow (show p-1 ≠ 0 by omega)]
      have hz : (x-c)^(p-1) = 1 := by
        simpa only [ZMod.card] using
          FiniteField.pow_card_sub_one_eq_one (x-c) (sub_ne_zero.mpr (Ne.symm h))
      rw [hz, ite_eq_right h, sub_zero, mul_one]
    _ = _ := by rw [sum_sub_distrib, Local.small_eval_sum w hw]; simp

private theorem pow_sum_low {j : ℕ} (hj : j < p-1) :
    (∑ c : K, (X - C c)^j) = 0 := by
  have hp2 := hp.out.two_le
  apply Local.eval_ext
  · apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := j) ?_) (by omega)
    intro c _
    simp [natDegree_pow]
  · simp [hp.out.pos]
  intro x
  simp only [eval_finsetSum, eval_pow, eval_sub, eval_X, eval_C, eval_zero]
  exact (Equiv.sum_comp (Equiv.subLeft x) (fun y : K => y^j)).trans
    (FiniteField.sum_pow_lt_card_sub_one K j (by rwa [ZMod.card]))

private theorem sum_const_power {j : ℕ} (hj : j < p-1) :
    (∑ c : K, C c ^ j) = 0 := by
  simp_rw [← map_pow]
  rw [← map_sum, FiniteField.sum_pow_lt_card_sub_one K j (by rwa [ZMod.card]), map_zero]

private theorem power_sums (hp5 : 5 ≤ p) :
    (∑ c : K, (X - C c)^(p-2)) = 0 ∧
    (∑ c : K, (X - C c)^(p-1)) = -1 ∧
    (∑ c : K, (X - C c)^p) = 0 ∧
    (∑ c : K, (X - C c)^(p+1)) = 0 := by
  have h₀ : (∑ _c : K, (1 : K[X])) = 0 := by
    simpa only [pow_zero] using sum_const_power (p := p) (j := 0) (by omega)
  have h₁ : (∑ c : K, C c) = 0 := by
    simpa only [pow_one] using sum_const_power (p := p) (j := 1) (by omega)
  have h₂ := sum_const_power (p := p) (j := 2) (by omega)
  have hconst (z : K[X]) : (∑ _c : K, z) = 0 := by
    simpa only [sum_mul, one_mul, zero_mul] using congrArg (fun t => t*z) h₀
  refine ⟨pow_sum_low (by omega), ?_, ?_, ?_⟩
  · simpa using interpolation (1 : K[X]) (by simp; omega)
  · simp_rw [frobenius_center]
    rw [sum_sub_distrib, hconst, h₁, sub_zero]
  · have hterm (c : K) : (X - C c)^(p+1) =
        X^p * X - (X^p + X) * C c + C c^2 := by
      rw [pow_succ, frobenius_center]; ring
    simp_rw [hterm]
    rw [sum_add_distrib, sum_sub_distrib, hconst, ← mul_sum, h₁, h₂]; simp

/-- Twice the local polynomial contribution in the manuscript. -/
def W (f g : K[X]) (c : K) : K[X] :=
  (X - C c)^(p-2) * (f + X*g) + (X - C c)^(p-1) * g

private theorem moment_step (v : K → K[X]) :
    ∑ c : K, C c * v c = X * (∑ c : K, v c) - ∑ c : K, (X - C c) * v c := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- All three polynomial moments, before the Taylor remainders. -/
theorem W_moments (hp5 : 5 ≤ p) (f g : K[X]) :
    (∑ c, W f g c) = -g ∧ (∑ c, C c * W f g c) = f ∧
    (∑ c, C c * (C c * W f g c)) = 2*X*f + X^2*g := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := power_sums hp5
  have hfirst : (∑ c, W f g c) = -g := by
    unfold W
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, h₀, h₁]; ring
  have hmul (c : K) : (X - C c) * W f g c =
      (X - C c)^(p-1)*(f + X*g) + (X - C c)^p*g := by
    rw [W, mul_add, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ',
      show p-2+1=p-1 by omega, show p-1+1=p by omega]
  have hs : (∑ c, (X-C c)*W f g c) = -(f+X*g) := by
    simp_rw [hmul]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, h₁, h₂]; ring
  have ht : (∑ c, (X-C c)*((X-C c)*W f g c)) = 0 := by
    simp_rw [hmul, mul_add (X - C _), ← mul_assoc (X - C _), ← pow_succ',
      show p-1+1=p by omega]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, h₂, h₃]; ring
  have hsecond : (∑ c, C c * W f g c) = f := by
    rw [moment_step, hfirst, hs]; ring
  refine ⟨hfirst,hsecond,?_⟩
  rw [moment_step (fun c => C c * W f g c), hsecond]
  simp_rw [mul_left_comm (X - C _) (C _)]
  rw [moment_step (fun c => (X-C c)*W f g c), hs, ht]
  ring

/-- Keep exactly k coefficients in the Taylor expansion at c. -/
def cut (k : ℕ) (c : K) (w : K[X]) := w %ₘ (X - C c)^k

private theorem degree_center (c : K) (k : ℕ) :
    ((X - C c)^k).degree = (k : WithBot ℕ) := by
  rw [degree_pow, degree_X_sub_C]
  simp

theorem cut_coeff (w : K[X]) (c : K) (k i : ℕ) :
    (taylor c (cut k c w)).coeff i =
      if i < k then (taylor c w).coeff i else 0 := by
  by_cases h : i < k
  · rw [ite_eq_left h, cut, modByMonic_eq_sub_mul_div, map_sub, taylor_mul,
      taylor_pow, taylor_X_sub_C, coeff_sub, coeff_X_pow_mul', ite_eq_right h.not_ge, sub_zero]
  rw [ite_eq_right h]
  apply (degree_lt_iff_coeff_zero _ k).mp _ i (le_of_not_gt h)
  rw [degree_taylor, cut, ← degree_center c k]
  exact degree_modByMonic_lt _ ((monic_X_sub_C c).pow k)

theorem cut_last (w : K[X]) (c : K) (k : ℕ) :
    cut k c w = cut (k+1) c w - C ((taylor c w).coeff k)*(X-C c)^k := by
  apply taylor_injective c
  ext i
  rw [map_sub, coeff_sub, cut_coeff, cut_coeff, taylor_mul, taylor_C, taylor_pow,
    taylor_X_sub_C, coeff_C_mul, coeff_X_pow]
  rcases lt_trichotomy i k with h | h | h
  · simp [h, h.ne, show i < k+1 by omega]
  · simp [h]
  · simp [h.ne', h.not_gt, show ¬i < k+1 by omega]

/-- Division by X^p is the polynomial part of X⁻ᵖ times the input. -/
def high (p : ℕ) : (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X] :=
  divByMonicHom (X^p)

theorem high_zero {w : K[X]} (hw : w.natDegree < p) : high p w = 0 := by
  rw [high, divByMonicHom_apply, divByMonic_eq_zero_iff (monic_X_pow p), degree_X_pow]
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hw)

private theorem high_C (a : K) (w : K[X]) :
    high p (C a * w) = C a * high p w := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

/-- The full Taylor remainder through degree p-1, with the upper part
put back at its translated center. -/
theorem cut_full (w : K[X]) (c : K) (hw : w.natDegree < 2*p) :
    cut p c w = w - X^p * high p w + high p (C c * w) := by
  rw [high_C, high, divByMonicHom_apply, ← modByMonic_eq_sub_mul_div]
  apply (div_modByMonic_unique (w /ₘ X^p) _ ((monic_X_sub_C c).pow p) ?_).2
  constructor
  · rw [modByMonic_eq_sub_mul_div, frobenius_center]
    ring
  · rw [degree_center]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · simpa only [degree_X_pow] using degree_modByMonic_lt w (monic_X_pow p)
    · apply degree_le_natDegree.trans_lt
      apply WithBot.coe_lt_coe.mpr
      apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
      rw [natDegree_divByMonic _ (monic_X_pow p), natDegree_X_pow]
      have hpos := hp.out.pos
      exact (show w.natDegree - p < p by omega)

theorem W_degree (hp5 : 5 ≤ p) {f g : K[X]} (hf : f.natDegree < p)
    (hg : g.natDegree < p) (c : K) : (W f g c).natDegree < 2*p := by
  unfold W
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt natDegree_mul_le
    have h := natDegree_add_le f (X*g)
    have h' : (X*g).natDegree ≤ 1+g.natDegree := by
      simpa only [natDegree_X] using (natDegree_mul_le (p := X) (q := g))
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    omega

/-- Weighted full remainders; the extra quotient in the second moment
is exactly the term cancelled by the row at infinity. -/
theorem full_moments (hp5 : 5 ≤ p) {f g : K[X]} (hf : f.natDegree < p)
    (hg : g.natDegree < p) :
    (∑ c, cut p c (W f g c)) = -g ∧
    (∑ c, C c * cut p c (W f g c)) = f + high p (2*X*f + X^2*g) := by
  obtain ⟨h₀,h₁,h₂⟩ := W_moments hp5 f g
  have hcut (c : K) := cut_full _ c (W_degree hp5 hf hg c)
  constructor
  · simp_rw [hcut]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← map_sum, ← map_sum, h₀, h₁,
      map_neg, high_zero hg, high_zero hf, neg_zero, mul_zero, sub_zero, add_zero]
  · have hterm (c : K) : C c * cut p c (W f g c) =
        C c * W f g c - X^p * high p (C c * W f g c) +
          high p (C c * (C c * W f g c)) := by
      rw [hcut, mul_add, mul_sub, mul_left_comm (C c) (X^p), ← high_C, ← high_C]
    simp_rw [hterm]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← map_sum, ← map_sum, h₁, h₂,
      high_zero hf, mul_zero, sub_zero]

/-- The actual finite Taylor sums with their two constant contributions
and the infinity correction. This is twice the candidate graded map. -/
def total (k : ℕ) (f g : K[X]) : K[X] × K[X] :=
  (2*g + ∑ c, cut k c (W f g c),
   -(2*f) + (∑ c, C c * cut k c (W f g c)) - high p (2*X*f + X^2*g))

theorem full_formula (hp5 : 5 ≤ p) {f g : K[X]} (hf : f.natDegree < p)
    (hg : g.natDegree < p) : total p f g = (g,-f) := by
  obtain ⟨ha,hb⟩ := full_moments hp5 hf hg
  rw [total, ha, hb]
  apply Prod.ext <;> dsimp <;> ring

/-- The single coefficient removed when passing to the short quotient. -/
theorem W_last (hp5 : 5 ≤ p) (f g : K[X]) (c : K) :
    (taylor c (W f g c)).coeff (p-1) = (correction f g).eval c := by
  rw [W, map_add, coeff_add, taylor_mul, taylor_mul, taylor_pow, taylor_pow,
    taylor_X_sub_C, coeff_X_pow_mul', coeff_X_pow_mul',
    ite_eq_left (by omega : p-2 ≤ p-1), ite_eq_left le_rfl,
    show p-1-(p-2) = 1 by omega, Nat.sub_self, taylor_coeff_one, taylor_coeff_zero,
    correction, eval_add]

theorem short_formula (hp5 : 5 ≤ p) (f g : degreeLT K (p-2+1)) :
    total (p-1) f.val g.val =
      (g.val + correction f.val g.val, -f.val + X * correction f.val g.val) := by
  let w := correction f.val g.val
  have hw : w.natDegree < p-2 := by
    have h := mem_degreeLT.mp (correction_bound (a := p-2) (by omega) f g)
    by_cases hz : w = 0
    · rw [hz, natDegree_zero]; omega
    exact (natDegree_lt_iff_degree_lt hz).mpr h
  have hx : (X*w).natDegree < p-1 := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X]; omega
  have h₀ := interpolation w (by omega)
  have h₁ := interpolation (X*w) hx
  simp only [eval_mul, eval_X, map_mul, mul_assoc] at h₁
  have hf := Local.deg_bound f
  have hg := Local.deg_bound g
  obtain ⟨hA,hB⟩ := full_moments hp5 (f := f.val) (g := g.val) (by omega) (by omega)
  have hcut (c : K) : cut (p-1) c (W f.val g.val c) =
      cut p c (W f.val g.val c) - C (w.eval c) * (X-C c)^(p-1) := by
    rw [cut_last, W_last hp5, show p-1+1 = p by omega]
  unfold total
  simp_rw [hcut, mul_sub (C _), sum_sub_distrib]
  rw [hA, hB, h₀, h₁]
  change (_, _) = (g.val + w, -f.val + X*w)
  apply Prod.ext <;> dsimp <;> ring

/-- Connect both sum calculations to the inverse tests. An actual zero
of the finite and infinite correction sums has zero input in either size. -/
theorem total_kernel (hp5 : 5 ≤ p) (k : ℕ) (hk : k = p ∨ k = p-1)
    (f g : degreeLT K k) (h : total k f.val g.val = 0) : f = 0 ∧ g = 0 := by
  rcases hk with hk | hk
  · subst k
    have hf : f.val.natDegree < p := by
      by_cases hz : f.val = 0
      · simp [hz, hp.out.pos]
      exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp f.property)
    have hg : g.val.natDegree < p := by
      by_cases hz : g.val = 0
      · simp [hz, hp.out.pos]
      exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp g.property)
    rw [full_formula hp5 hf hg] at h
    exact ⟨Subtype.ext (neg_eq_zero.mp (congrArg Prod.snd h)),
      Subtype.ext (congrArg Prod.fst h)⟩
  · have hm : k = p-2+1 := by omega
    clear hk
    subst k
    have ht : total (p-1) f.val g.val = 0 :=
      (congrArg (fun a => total a f.val g.val) (show p-1 = p-2+1 by omega)).trans h
    rw [short_formula hp5] at ht
    let v := (f,g)
    have hv : twiceShort (p := p) (a := p-2) (by omega) v = 0 := by
      exact Prod.ext (Subtype.ext (congrArg Prod.fst ht)) (Subtype.ext (congrArg Prod.snd ht))
    have heq : v = 0 := by
      apply (short_bijective hp5).injective
      dsimp only
      rw [hv]
      have hz : twiceShort (p := p) (a := p-2) (by omega) 0 = 0 := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [twiceShort, correction]
      rw [hz]
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

end PaperLean.Graded

