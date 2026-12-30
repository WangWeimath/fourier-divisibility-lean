module
public import PaperLean.QuadraticMoments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The missing Taylor row for the shorter quadratic system -/
@[expose] public section
noncomputable section
namespace PaperLean.Quadratic

open Polynomial Finset Graded
variable {p : ℕ} [hp : Fact p.Prime] {d j : ℕ}
local notation "K" => ZMod p

private theorem eval_R (hd : d < p-1) (j : ℕ) (x : K) : (R d j x).eval x = 0 := by
  rw [R, eval_neg, eval_finsetSum, sum_eq_zero, neg_zero]
  intro i _
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_C, sub_self,
    zero_pow (by omega : p-1-d+i ≠ 0), mul_zero]

private theorem dt (x : K) (u : K[X]) : derivative (taylor x u) = taylor x (derivative u) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_add, derivative_X,
    derivative_C, add_zero, one_mul]

/-- Translate both variables by c. The primitive is fixed by its value
at the expansion point, so differentiating introduces no free constant. -/
theorem translate_R (hd : d < p-1) (x c : K) :
    (∑ i ∈ range (d+1), C ((d.choose i : K) * (-c)^(d-i)) * R d i x) =
    taylor (-c) (R d d (x-c)) := by
  let u := ∑ i ∈ range (d+1), C ((d.choose i : K) * (-c)^(d-i)) * R d i x
  let v := taylor (-c) (R d d (x-c))
  have hu : u.natDegree ≤ p-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (degree_R hd (Nat.le_of_lt_succ (mem_range.mp hi)) x)
  have hv : v.natDegree ≤ p-1 := by
    unfold v
    rw [natDegree_taylor]
    exact degree_R hd le_rfl (x-c)
  have he : derivative (u-v) = 0 := by
    rw [derivative_sub, sub_eq_zero]
    unfold u v
    rw [map_sum, dt, derivative_R hd le_rfl, map_neg, taylor_mul,
      taylor_pow, taylor_X, taylor_pow, map_sub, taylor_X, taylor_C,
      show X+C (-c)-C (x-c) = X-C x by rw [map_sub, map_neg]; ring,
      add_pow, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [derivative_C_mul, derivative_R hd (Nat.le_of_lt_succ (mem_range.mp hi)),
      map_mul, map_pow, map_natCast]
    ring
  have hh := constant (w := u-v) (lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)) he
  have hx : (u-v).eval x = 0 := by
    unfold u v
    rw [eval_sub, eval_finsetSum, taylor_apply, eval_comp, eval_add, eval_X, eval_C,
      ← sub_eq_add_neg, eval_R hd, sub_zero]
    refine sum_eq_zero fun i _ => ?_
    rw [eval_mul, eval_R hd, mul_zero]
  rw [hh, eval_C] at hx
  rw [hx, map_zero] at hh
  exact sub_eq_zero.mp hh

private theorem choose_top (hj : j < p) : ((p-1).choose j : K) = (-1 : K)^j := by
  induction j with
  | zero => simp
  | succ i ih =>
    have he : ((p-1).choose (i+1) : K) * ((i+1 : ℕ) : K) =
        ((p-1).choose i : K) * ((p-1-i : ℕ) : K) := by
      rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul]
    have ht : ((p-1-i : ℕ) : K) = -((i+1 : ℕ) : K) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show p-1-i+(i+1) = p by omega, ZMod.natCast_self]
    apply mul_right_cancel₀ (nonzero (Nat.succ_pos _) hj (p := p))
    rw [he, ht, ih (by omega), pow_succ]
    ring

theorem single_omission (hd : d < p-1) (v : K) :
    (taylor v (R d d v * X^(p-1))).coeff (p-1) =
      v^(p-1) * ∑ i ∈ range (d+1), (-1 : K)^i * (d.choose i : K) / ((i+1 : ℕ) : K) := by
  rw [R, taylor_mul, map_neg, map_sum, neg_mul, sum_mul, coeff_neg, finsetSum_coeff,
    ← sum_neg_distrib, ← sum_range_reflect (fun i => (-1 : K)^i *
      (d.choose i : K) / ((i+1 : ℕ) : K)) (d+1), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hii := mem_range.mp hi
  have ht : ((p-1-d+i : ℕ) : K) = -((d-i+1 : ℕ) : K) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show p-1-d+i+(d-i+1) = p by omega,
      ZMod.natCast_self]
  rw [taylor_mul, taylor_C, taylor_pow, taylor_X_sub_C, taylor_X_pow, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', ite_eq_left (by omega), show p-1-(p-1-d+i) = d-i by omega,
    coeff_X_add_C_pow, choose_top (by omega : d-i < p), ht, div_neg, neg_mul, neg_neg,
    Nat.add_sub_cancel, Nat.choose_symm (by omega : i ≤ d)]
  rw [show v^(p-1) = v^(d-i)*v^(p-1-(d-i)) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
  ring

/-- The missing finite Taylor row computed directly on all inputs. -/
def omitted (p d : ℕ) [Fact p.Prime] :
    (Fin (d+1) → (ZMod p)[X]) →ₗ[ZMod p] (ZMod p → ZMod p) where
  toFun f x := (taylor x (∑ j, R d j.val x * f j)).coeff (p-1)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, mul_add, sum_add_distrib, map_add, coeff_add]
  map_smul' a f := by
    funext x
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, map_smul, RingHom.id_apply]
    rw [smul_eq_C_mul, coeff_C_mul, smul_eq_mul]

theorem omitted_atom (hd : d < p-1) (c x : K) :
    omitted p d (atom d c) x = (x-c)^(p-1) *
      ∑ i ∈ range (d+1), (-1 : K)^i * (d.choose i : K) / ((i+1 : ℕ) : K) := by
  have he (j : Fin (d+1)) : R d j.val x * atom d c j =
      (C ((d.choose j.val : K) * (-c)^(d-j.val)) * R d j.val x) * (X-C c)^(p-1) := by
    have hj : j.rev.val = d-j.val := by simp [Fin.rev]
    rw [atom, hj, Nat.choose_symm (by omega : j.val ≤ d), smul_eq_C_mul]
    ring
  change (taylor x (∑ j, R d j.val x * atom d c j)).coeff (p-1) = _
  simp_rw [he]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range
    (fun i => C ((d.choose i : K) * (-c)^(d-i)) * R d i x), translate_R hd,
    taylor_mul, taylor_taylor, ← sub_eq_add_neg, ← single_omission hd,
    taylor_mul (x-c), taylor_X_pow, taylor_pow, map_sub, taylor_X, taylor_C,
    map_sub, ← add_sub_assoc]

def shortColumn (d j k : ℕ) (M : ℕ → K) (f : K[X]) : K[X] :=
  C (if k+j=d then M k else 0) * f + ((∑ c, C (c^k) * cut (p-1) c (R d j c * f)) +
    (if k=d then infinity d j f else 0))

theorem drop_last (M : ℕ → K) (k : Fin (d+1)) (f : Fin (d+1) → K[X]) :
    (∑ j, column d j.val k.val M (f j)) - (∑ j, shortColumn d j.val k.val M (f j)) =
      ∑ c, omitted p d f c • (c^k.val • (X-C c)^(p-1)) := by
  have h2 := hp.out.two_le
  rw [← sum_sub_distrib]
  have hcol (j : Fin (d+1)) : column d j.val k.val M (f j) - shortColumn d j.val k.val M (f j) =
      ∑ c, C ((taylor c (R d j.val c * f j)).coeff (p-1)) * (C (c^k.val) * (X-C c)^(p-1)) := by
    rw [column, shortColumn, add_sub_add_left_eq_sub, add_sub_add_right_eq_sub,
      ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [cut_last _ c (p-1), Nat.sub_add_cancel (by omega)]
    ring
  simp_rw [hcol]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  change _ = (taylor c (∑ j, R d j.val c * f j)).coeff (p-1) • _
  rw [map_sum, finsetSum_coeff, smul_eq_C_mul, smul_eq_C_mul, map_sum, sum_mul]

/-- Injectivity of the short system from the same constant-pairing
recurrence as the full system. No omitted-row assumptions remain. -/
theorem short_formula (hd₀ : 0 < d) (hd : d < p-1)
    (M : ℕ → K) (h0 : M 0 = 1)
    (hr : ∀ i < d, ((i+1 : ℕ) : K) * M i + ((d-i : ℕ) : K) * M (i+1) = 0)
    (f : Fin (d+1) → K[X]) (hf : ∀ j, (f j).natDegree < p-1)
    (hz : ∀ k : Fin (d+1), (∑ j, shortColumn d j.val k.val M (f j)) = 0) :
    f = 0 := by
  apply short_kernel hd₀ hd (omitted p d) (omitted_atom hd) f
    (coeff_eq_zero_of_natDegree_lt (hf _))
  intro k
  have he := drop_last M k f
  rw [hz, sub_zero, full_formula hd k M h0 hr f (fun i => by have := hf i; omega)] at he
  exact he

end PaperLean.Quadratic
