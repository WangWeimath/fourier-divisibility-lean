module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The point matrix in Appendices A.2 and B.2

Work after the Taylor coordinate changes, on a single coefficient.  The diagonal
is zero since Lean sets `0⁻¹ = 0` and we assume `0 < d`.  The untwisted exponent
is `d = 1`; the quadratic exponent is `d = (p + 1) / 2`.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Local

open Polynomial Finset Module
variable {p : ℕ} [hp : Fact p.Prime]

local notation "K" => ZMod p

private theorem small_sum {i : ℕ} (hi : i < p - 1) : ∑ x : K, x ^ i = 0 :=
  FiniteField.sum_pow_lt_card_sub_one K i (by rwa [ZMod.card])

/-- Coefficient extraction by a reciprocal power. The restriction on the
exponents excludes every other multiple of the order of the unit group. -/
theorem power_pairing {d i : ℕ} (hd : 0 < d) (hd' : d < p - 1) (hi : i < p) :
    (∑ x : K, x ^ i / x ^ d) = if i = d then -1 else 0 := by
  rcases lt_trichotomy i d with h | rfl | h
  · rw [ite_eq_right h.ne]
    calc
      _ = ∑ x : K, x⁻¹ ^ (d - i) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx, zero_pow hd.ne', zero_pow (Nat.sub_pos_of_lt h).ne']
        rw [inv_pow, pow_sub₀ _ hx h.le]
        field_simp
      _ = ∑ x : K, x ^ (d - i) := Equiv.sum_comp (Equiv.inv K) (fun x => x ^ (d - i))
      _ = 0 := small_sum (by omega)
  · rw [ite_eq_left rfl]
    calc
      _ = ∑ x : K, ((1 : K) - if x = 0 then 1 else 0) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx, zero_pow hd.ne']
        simp [hx]
      _ = -1 := by simp
  · rw [ite_eq_right h.ne']
    refine Eq.trans ?_ (small_sum (p := p) (i := i - d) (by omega))
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx, zero_pow hd.ne', zero_pow (Nat.sub_pos_of_lt h).ne']
    exact (pow_sub₀ _ hx h.le).symm

private theorem extract_coeff {d : ℕ} (hd : 0 < d) (hd' : d < p - 1)
    (f : K[X]) (hf : f.natDegree < p) :
    ∑ x : K, f.eval x / x ^ d = -f.coeff d := by
  simp_rw [eval_eq_sum_range' hf, div_eq_mul_inv, sum_mul, mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range p, f.coeff i * (if i = d then -1 else 0) := by
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, ← power_pairing hd hd' (mem_range.mp hi)]
      simp only [div_eq_mul_inv]
    _ = _ := by simp [mul_ite, show d < p by omega]

/-- The off-diagonal sum is the negative Hasse derivative. -/
theorem finite_row {d : ℕ} (hd : 0 < d) (hd' : d < p - 1)
    (f : K[X]) (hf : f.natDegree < p) (c : K) :
    ∑ b : K, f.eval b / (b - c) ^ d = -(hasseDeriv d f).eval c := by
  rw [← Equiv.sum_comp (Equiv.addRight c) (fun b => f.eval b / (b - c) ^ d)]
  rw [← taylor_coeff, ← extract_coeff hd hd' (taylor c f) (by rwa [natDegree_taylor])]
  refine sum_congr rfl fun x _ => ?_
  change f.eval (x + c) / (x + c - c) ^ d = _
  rw [add_sub_cancel_right, taylor_apply, eval_comp, eval_add, eval_X, eval_C]

theorem choose_unit {n k : ℕ} (hn : n < p) (hk : k ≤ n) :
    (n.choose k : K) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact hp.out.coprime_iff_not_dvd.mp (hp.out.coprime_choose_of_lt hn hk)

private theorem nat_lt {n : ℕ} (hn : 0 < n) {f : K[X]} (h : f.degree < n) :
    f.natDegree < n := by
  by_cases hf : f = 0
  · simpa [hf] using hn
  exact (natDegree_lt_iff_degree_lt hf).mpr h

theorem eval_ext {f g : K[X]} (hf : f.natDegree < p) (hg : g.natDegree < p)
    (h : ∀ x, f.eval x = g.eval x) : f = g := by
  apply eq_of_degrees_lt_of_eval_finset_eq univ
  · rw [card_univ, ZMod.card]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hf)
  · rw [card_univ, ZMod.card]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hg)
  exact fun x _ => h x

/-- In degree less than p the equality D^[d] f = a forces degree ≤ d. -/
theorem hasse_constant {d : ℕ} (f : K[X]) (hf : f.natDegree < p) (a : K) :
    hasseDeriv d f = C a ↔ f.natDegree ≤ d ∧ f.coeff d = a := by
  constructor
  · intro h
    constructor
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      by_cases hip : i < p
      · have he := congrArg (fun u : K[X] => u.coeff (i-d)) h
        rw [hasseDeriv_coeff, Nat.sub_add_cancel hi.le, coeff_C,
          ite_eq_right (Nat.sub_pos_of_lt hi).ne'] at he
        exact (mul_eq_zero.mp he).resolve_left (choose_unit hip hi.le)
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · simpa [hasseDeriv_coeff] using congrArg (fun u : K[X] => u.coeff 0) h
  · rintro ⟨h, ha⟩
    ext i
    by_cases hi : i = 0
    · simp [hi, hasseDeriv_coeff, ha]
    rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i + d),
      mul_zero, coeff_C, ite_eq_right hi]

/-- A finite value at each residue and one value at infinity. -/
abbrev Points (p : ℕ) := (ZMod p → ZMod p) × ZMod p

/-- The actual reduced point matrix, including the signed row at infinity. -/
def point (p d : ℕ) [Fact p.Prime] : Points p →ₗ[ZMod p] Points p where
  toFun v := (fun c => (∑ b, v.1 b / (b - c) ^ d) + v.2,
              (-1) ^ d * ∑ b, v.1 b)
  map_add' v w := by
    apply Prod.ext
    · funext c
      simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, add_div, sum_add_distrib]
      ring
    · simp [sum_add_distrib, mul_add]
  map_smul' a v := by
    apply Prod.ext
    · funext c
      simp [mul_div_assoc, ← mul_sum, mul_add]
    · simp [← mul_sum, mul_left_comm]

/-- The projective evaluation map, with top coefficient at infinity. -/
def param (p d : ℕ) [Fact p.Prime] : degreeLT (ZMod p) (d+1) →ₗ[ZMod p] Points p where
  toFun f := (fun b => (f.val).eval b, f.val.coeff d)
  map_add' f g := by ext <;> simp
  map_smul' a f := by ext <;> simp

theorem deg_bound {d : ℕ} (f : degreeLT K (d+1)) : f.val.natDegree ≤ d :=
  Nat.le_of_lt_succ (nat_lt (Nat.succ_pos _) (mem_degreeLT.mp f.property))

theorem param_injective {d : ℕ} (hd' : d < p - 1) : Function.Injective (param p d) := by
  intro f g h
  apply Subtype.ext
  exact eval_ext (lt_of_le_of_lt (deg_bound f) (by omega))
    (lt_of_le_of_lt (deg_bound g) (by omega)) fun x => congrFun (congrArg Prod.fst h) x

theorem small_eval_sum (f : K[X]) (hf : f.natDegree < p - 1) :
    ∑ b : K, f.eval b = 0 := by
  simp_rw [eval_eq_sum_range' hf]
  rw [sum_comm]
  exact sum_eq_zero fun i hi => by rw [← mul_sum, small_sum (mem_range.mp hi), mul_zero]

/-- Kernel in the H-coordinates of equations local-kernel and coordinates. -/
theorem ker_point {d : ℕ} (hd : 0 < d) (hd' : d < p - 1) :
    LinearMap.ker (point p d) = LinearMap.range (param p d) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    let f := Lagrange.interpolate univ id v.1
    have hinj : Set.InjOn (id : K → K) (↑(univ : Finset K)) := Set.injOn_id _
    have hf : f.natDegree < p := nat_lt hp.out.pos (by
      simpa [f] using Lagrange.degree_interpolate_lt v.1 hinj)
    have hev (b : K) : f.eval b = v.1 b :=
      Lagrange.eval_interpolate_at_node v.1 hinj (mem_univ b)
    have hc : hasseDeriv d f = C v.2 := by
      refine eval_ext ((natDegree_hasseDeriv_le f d).trans_lt (by omega))
        (by rw [natDegree_C]; exact hp.out.pos) fun c => ?_
      have hrow : (∑ b, v.1 b / (b - c) ^ d) + v.2 = 0 :=
        congrFun (congrArg Prod.fst h) c
      simp_rw [← hev] at hrow
      rw [finite_row hd hd' f hf, neg_add_eq_zero] at hrow
      rw [eval_C]
      exact hrow
    obtain ⟨hf', htop⟩ := (hasse_constant f hf _).mp hc
    have hdeg : f ∈ degreeLT K (d+1) := mem_degreeLT.mpr
      (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hf')))
    exact ⟨⟨f, hdeg⟩, Prod.ext (funext hev) htop⟩
  · rintro ⟨f, rfl⟩
    have hf := (deg_bound f).trans_lt hd'
    have hfp : f.val.natDegree < p := by omega
    have hc := (hasse_constant (d := d) f.val hfp (f.val.coeff d)).mpr ⟨deg_bound f, rfl⟩
    apply Prod.ext
    · funext c
      change (∑ b, f.val.eval b / (b - c) ^ d) + f.val.coeff d = 0
      rw [finite_row hd hd' f.val hfp, hc, eval_C, neg_add_cancel]
    · change (-1 : K) ^ d * ∑ b, f.val.eval b = 0
      rw [small_eval_sum _ hf, mul_zero]

theorem nullity {d : ℕ} (hd : 0 < d) (hd' : d < p - 1) :
    finrank K (LinearMap.ker (point p d)) = d + 1 := by
  rw [ker_point hd hd', LinearMap.finrank_range_of_inj (param_injective hd'),
    (degreeLTEquiv K (d+1)).finrank_eq]
  simp

/-- The first d+1 moments. Only the last one uses the infinity coordinate. -/
def moments (p d : ℕ) [Fact p.Prime] : Points p →ₗ[ZMod p] (Fin (d+1) → ZMod p) where
  toFun v i := (∑ c, c ^ i.val * v.1 c) + if i.val = d then v.2 else 0
  map_add' v w := by
    funext i
    by_cases h : i.val = d <;> simp [h, mul_add, sum_add_distrib]
    ring
  map_smul' a v := by
    funext i
    by_cases h : i.val = d <;> simp [h, mul_add, mul_sum, mul_left_comm]

private theorem column_sum {d i : ℕ} (hd : 0 < d) (hd' : d < p - 1) (hi : i ≤ d)
    (b : K) : ∑ c : K, c ^ i / (b - c) ^ d = if i = d then -((-1 : K)^d) else 0 := by
  have hf : (X ^ i : K[X]).natDegree < p := by rw [natDegree_X_pow]; omega
  have hc := (hasse_constant (d := d) (X ^ i : K[X]) hf (if i = d then 1 else 0)).mpr
    ⟨by rwa [natDegree_X_pow], by simp [coeff_X_pow, eq_comm]⟩
  have hrow := finite_row hd hd' (X ^ i : K[X]) hf b
  simp only [eval_pow, eval_X, hc, eval_C] at hrow
  calc
    _ = (-1 : K)^d * ∑ c : K, c ^ i / (c - b) ^ d := by
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [show b - c = -1 * (c - b) by ring, mul_pow, div_eq_mul_inv, mul_inv,
        ← inv_pow, inv_neg, inv_one, div_eq_mul_inv]
      ring
    _ = _ := by rw [hrow]; split <;> ring

theorem moments_point {d : ℕ} (hd : 0 < d) (hd' : d < p - 1) (v : Points p) :
    moments p d (point p d v) = 0 := by
  funext i
  have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  change (∑ c : K, c ^ i.val * ((∑ b, v.1 b / (b-c)^d) + v.2)) +
    (if i.val = d then (-1)^d * ∑ b, v.1 b else 0) = 0
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, small_sum (hi.trans_lt hd'), zero_mul, add_zero]
  simp_rw [mul_sum]
  rw [sum_comm]
  have hh (b : K) : (∑ c : K, c ^ i.val * (v.1 b / (b-c)^d)) =
      v.1 b * (if i.val = d then -((-1 : K)^d) else 0) := by
    rw [← column_sum hd hd' hi b, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  simp_rw [hh]
  rw [← sum_mul]
  split
  · rw [← mul_sum]
    ring
  · ring

/-- A dual family for the moments: the delta function at 0 and the
negative reciprocal powers. This constructs representatives of all classes. -/
private def dualValue (j : ℕ) (c : K) : K :=
  if j = 0 then (if c = 0 then 1 else 0) else -(c ^ j)⁻¹

private theorem dual_sum {d : ℕ} (hd' : d < p - 1) (i j : Fin (d+1)) :
    (∑ c : K, c ^ i.val * dualValue j.val c) = if j = i then 1 else 0 := by
  by_cases hj : j.val = 0
  · simp only [dualValue, hj, ite_true, mul_ite, mul_one, mul_zero, Fin.ext_iff,
      sum_ite_eq', mem_univ]
    by_cases h : i.val = 0
    · simp [h]
    · simp [Ne.symm h, zero_pow h]
  · simp only [dualValue, ite_eq_right hj, mul_neg, ← div_eq_mul_inv, sum_neg_distrib]
    rw [power_pairing (Nat.pos_of_ne_zero hj) (by omega) (by omega)]
    by_cases h : i.val = j.val <;> simp [Fin.ext_iff, h, eq_comm]

theorem moments_surjective {d : ℕ} (hd' : d < p - 1) :
    Function.Surjective (moments p d) := by
  intro w
  refine ⟨(fun c => ∑ j : Fin (d+1), dualValue j.val c * w j, 0), ?_⟩
  funext i
  change (∑ c : K, c ^ i.val * ∑ j : Fin (d+1), dualValue j.val c * w j) +
    (if i.val = d then 0 else 0) = w i
  simp only [ite_self, add_zero, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, dual_sum hd' i]
  simp [ite_mul]

/-- Exactness at the target. This distinguishes the cokernel formula
from merely finding d+1 linear relations between the rows. -/
theorem range_point {d : ℕ} (hd : 0 < d) (hd' : d < p - 1) :
    LinearMap.range (point p d) = LinearMap.ker (moments p d) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    exact moments_point hd hd' v
  have h₁ := (point p d).finrank_range_add_finrank_ker
  have h₂ := (moments p d).finrank_range_add_finrank_ker
  rw [nullity hd hd'] at h₁
  rw [LinearMap.range_eq_top.mpr (moments_surjective hd'), finrank_top] at h₂
  have he : finrank K (Fin (d+1) → K) = d + 1 := by simp
  rw [he] at h₂
  omega

/-- The induced isomorphism from the quotient, on a single coefficient. -/
def cokernelEquiv {d : ℕ} (hd : 0 < d) (hd' : d < p - 1) :
    (Points p ⧸ LinearMap.range (point p d)) ≃ₗ[K] (Fin (d+1) → K) :=
  (Submodule.quotEquivOfEq _ _ (range_point hd hd')).trans
    ((moments p d).quotKerEquivOfSurjective (moments_surjective hd'))

/-- One copy for each pair (symbol index, polynomial degree). -/
def coefficientBlocks (p d r n : ℕ) [Fact p.Prime] :
    (Fin r × Fin n → Points p) →ₗ[ZMod p] (Fin r × Fin n → Points p) where
  toFun v i := point p d (v i)
  map_add' v w := by funext i; simp
  map_smul' a v := by funext i; simp

def blockKernelEquiv {d : ℕ} (r n : ℕ) :
    LinearMap.ker (coefficientBlocks p d r n) ≃ₗ[K]
      (Fin r × Fin n → LinearMap.ker (point p d)) where
  toFun v i := ⟨v.val i, congrFun (LinearMap.mem_ker.mp v.property) i⟩
  invFun v := ⟨fun i => (v i).val, LinearMap.mem_ker.mpr
    (funext fun i => LinearMap.mem_ker.mp (v i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem block_nullity {d : ℕ} (hd : 0 < d) (hd' : d < p - 1) (r n : ℕ) :
    finrank K (LinearMap.ker (coefficientBlocks p d r n)) = r * (d+1) * n := by
  rw [(blockKernelEquiv (p := p) (d := d) r n).finrank_eq, finrank_pi_fintype]
  simp [nullity hd hd']
  ring

/-- Appendix A.2: the two parameters are the constant and linear terms. -/
theorem affine_kernel (hp5 : 5 ≤ p) (v : Points p) :
    point p 1 v = 0 ↔ ∃ f g : K, (∀ b, v.1 b = f + b * g) ∧ v.2 = g := by
  rw [← LinearMap.mem_ker, ker_point (by decide) (by omega), LinearMap.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.val.coeff 0, u.val.coeff 1, fun b => ?_, rfl⟩
    change u.val.eval b = _
    rw [eval_eq_sum_range' (n := 2) (Nat.lt_succ_of_le (deg_bound u))]
    simp [sum_range_succ, mul_comm]
  · rintro ⟨f, g, he, hi⟩
    have hm : C f + C g * X ∈ degreeLT K (1+1) := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro i h
      simp [coeff_C, coeff_X, show i ≠ 0 by omega, show 1 ≠ i by omega]
    refine ⟨⟨_, hm⟩, Prod.ext (funext fun b => ?_) ?_⟩
    · change eval b (C f + C g * X) = v.1 b
      rw [he b, eval_add, eval_C, eval_mul, eval_X, eval_C, mul_comm g]
    · change (C f + C g * X).coeff 1 = v.2
      simp [hi]

theorem untwisted_nullity (hp5 : 5 ≤ p) (r n : ℕ) :
    finrank K (LinearMap.ker (coefficientBlocks p 1 r n)) = 2 * r * n := by
  rw [block_nullity (by decide) (by omega)]
  ring

theorem quadratic_nullity (hp5 : 5 ≤ p) (r n : ℕ) :
    finrank K (LinearMap.ker (coefficientBlocks p ((p+1)/2) r n)) =
      r * ((p+1)/2 + 1) * n :=
  block_nullity (by omega) (by omega) r n

end PaperLean.Local

