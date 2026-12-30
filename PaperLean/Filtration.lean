module

public import PaperLean.Moments
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Ring

/-!
# The residue filtration in Appendix A.3

A polynomial in F_{j-1} has no nonzero coefficient whose residue is ≥ j.
We prove the two truncation statements for arbitrary polynomials, including
the case j=0 where the error must vanish identically.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Graded

open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {a n j k q : ℕ}
local notation "K" => ZMod p

/-- The part strictly below residue j. -/
def Below (q j : ℕ) (w : K[X]) : Prop := ∀ i, j ≤ i % q → w.coeff i = 0

theorem below_mul_expand (hj : j < q) {u : K[X]} (hu : u.degree < j) (W : K[X]) :
    Below q j (u * expand K q W) := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨b,c⟩ hbc
  have he : b+c=i := mem_antidiagonal.mp hbc
  change u.coeff b * (expand K q W).coeff c = 0
  by_cases h : j ≤ b
  · rw [(degree_lt_iff_coeff_zero _ _).mp hu b h, zero_mul]
  rw [coeff_expand (by omega : 0 < q)]
  split
  · rename_i hc
    obtain ⟨d,hd⟩ := hc
    rw [← he, hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b < q)] at hi
    contradiction
  · exact mul_zero _

/-- A shift in the local parameter simply shortens the cutoff. -/
theorem cut_shift (n a : ℕ) (c : K) (w : K[X]) :
    cut n c ((X-C c)^a * w) = (X-C c)^a * cut (n-a) c w := by
  apply taylor_injective c
  ext i
  rw [cut_coeff, taylor_mul, taylor_mul, taylor_pow, taylor_X_sub_C,
    coeff_X_pow_mul', coeff_X_pow_mul', cut_coeff]
  by_cases h : a ≤ i
  · simp only [ite_eq_left h, show (i-a < n-a) = (i < n) from propext (by omega)]
  · simp [h]

theorem expand_center (a : ℕ) (c : K) (k : ℕ) :
    expand K (p^a) ((X - C c)^k) = (X - C c)^(k*p^a) := by
  rw [map_pow, map_sub, expand_X, expand_C, Nat.mul_comm k, pow_mul, sub_pow_char_pow,
    ← map_pow, ZMod.pow_card_pow]

private theorem cut_deg (k : ℕ) (c : K) (w : K[X]) :
    (cut k c w).degree < k := by
  have h := degree_modByMonic_lt w ((monic_X_sub_C c).pow k)
  rw [degree_pow, degree_X_sub_C] at h
  simpa [cut] using h

private theorem lift_degree {f : K[X]} (hf : f.degree < k)
    (h : ∀ t, t < k → j+t*q < n) :
    (X^j * expand K q f).degree < (n : WithBot ℕ) := by
  by_cases hz : f = 0
  · simp [hz]
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_X_pow, natDegree_expand]
  exact h _ ((natDegree_lt_iff_degree_lt hz).mpr hf)

/-- Exact error formula for equation graded-truncation. -/
theorem cut_expand (hj : j < p^a) (hj' : j < n)
    (hk : k = (n-1-j) / p^a + 1) (c : K) (W : K[X]) :
    Below (p^a) j
      (cut n c (X^j * expand K (p^a) W) - X^j * expand K (p^a) (cut k c W)) := by
  let Q := W /ₘ (X - C c)^k
  have hq : 0 < p^a := pow_pos hp.out.pos _
  have hdegree : (X^j * expand K (p^a) (cut k c W)).degree < (n : WithBot ℕ) := by
    refine lift_degree (cut_deg k c W) ?_
    intro t ht
    have ht' := (Nat.le_div_iff_mul_le hq).mp (show t ≤ (n-1-j) / p^a by omega)
    omega
  have he : X^j * expand K (p^a) W = X^j * expand K (p^a) (cut k c W) +
      (X-C c)^(k*p^a) * (X^j * expand K (p^a) Q) := by
    have hh : W = cut k c W + (X - C c)^k * Q := (modByMonic_add_div _ _).symm
    calc
      _ = X^j * expand K (p^a) (cut k c W + (X - C c)^k * Q) :=
        congrArg (fun f => X^j * expand K (p^a) f) hh
      _ = _ := by rw [map_add, map_mul, expand_center, mul_add, mul_left_comm (X^j)]
  have hc : cut n c (X^j * expand K (p^a) (cut k c W)) = X^j * expand K (p^a) (cut k c W) := by
    apply (modByMonic_eq_self_iff ((monic_X_sub_C c).pow n)).mpr
    rw [degree_pow, degree_X_sub_C]
    simpa using hdegree
  have ha (u v : K[X]) : cut n c (u+v) = cut n c u + cut n c v := add_modByMonic _ _
  rw [he, ha, hc, add_comm, add_sub_cancel_right, cut_shift, mul_comm, ← expand_center]
  refine below_mul_expand hj ?_ ((X-C c)^k)
  have hh := (Nat.div_lt_iff_lt_mul hq).mp (show (n-1-j)/p^a < k by omega)
  exact (cut_deg _ _ _).trans_le (WithBot.coe_le_coe.mpr (show n-k*p^a ≤ j by omega))

/-- Equation graded-infinity, proved by uniqueness of Euclidean division. -/
theorem infinity_expand (hj : j < q) (r : ℕ) (W : K[X]) :
    (X^j * expand K q W) /ₘ X^(r*q) = X^j * expand K q (W /ₘ X^r) := by
  refine (div_modByMonic_unique _ (X^j * expand K q (W %ₘ X^r))
    (monic_X_pow (r*q)) ⟨?_, ?_⟩).1
  · have he := congrArg (fun f => X^j * expand K q f) (modByMonic_add_div W (X^r))
    rw [map_add, map_mul, map_pow, expand_X, mul_add, mul_left_comm (X^j), ← pow_mul,
      Nat.mul_comm q] at he
    exact he
  · rw [degree_X_pow]
    have hd := degree_modByMonic_lt W (monic_X_pow r)
    rw [degree_X_pow] at hd
    refine lift_degree hd ?_
    intro t ht
    have hle := Nat.mul_le_mul_right q (show t+1 ≤ r by omega)
    rw [Nat.add_mul, one_mul] at hle
    omega

omit hp in
/-- The number of surviving coefficients in each residue class. -/
theorem layer_size (hp5 : 5 ≤ p) {t : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) (hj : j < q) :
    (p*q-t-j)/q + 1 = if j ≤ q-t then p else p-1 := by
  have h₁ : (p-1)*q + q = p*q := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h₂ : (p-2)*q + q = (p-1)*q := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, show p-2+1 = p-1 by omega]
  split
  · have he : (p*q-t-j)/q = p-1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul, one_mul]; omega
    omega
  · have he : (p*q-t-j)/q = p-2 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul, one_mul]; omega
    omega

end PaperLean.Graded

