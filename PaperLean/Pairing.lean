module

public import PaperLean.QuadraticShort
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Constant pairing in Appendix B.2

The finite calculation takes place in ℤ/p²ℤ. Its square-zero ideal (p)
allows a direct computation of the pairing divided by p, without
assuming that the base field embeds additively into ℤ/p²ℤ.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Pairing
open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {d j k : ℕ}
local notation "K" => ZMod p
local notation "R" => ZMod (p^2)
local notation "π" => (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) :
    ZMod (p^2) →+* ZMod p)

theorem annihilator (z : R) : (p : R) * z = 0 ↔ π z = 0 := by
  have h : π z = (z.val : K) := by
    rw [← map_natCast π, ZMod.natCast_zmod_val]
  have he := ZMod.natCast_eq_zero_iff (p*z.val) (p^2)
  rw [Nat.cast_mul, ZMod.natCast_zmod_val] at he
  have aux (a : ℕ) : p^2 ∣ p*a ↔ p ∣ a := by rw [pow_two, mul_dvd_mul_iff_left hp.out.ne_zero]
  rw [he,h,ZMod.natCast_eq_zero_iff,aux]

theorem divides (z : R) : (p : R) ∣ z ↔ π z = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro h
    have hh : (z.val : K) = 0 := by rw [← map_natCast π, ZMod.natCast_zmod_val, h]
    obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hh
    exact ⟨a,by rw [← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]⟩

theorem pow_eq {x y : R} (h : π x = π y) : x^p = y^p := by
  rw [← sub_eq_zero, ← geom_sum₂_mul]
  obtain ⟨z,hz⟩ := (divides (x-y)).mpr (by rw [map_sub,h,sub_self])
  rw [hz, mul_comm, mul_assoc, annihilator, map_mul, map_sum]
  have hh : (∑ i ∈ range p, π (x ^ i * y ^ (p - 1 - i))) =
      ∑ _i ∈ range p, (π y)^(p-1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow, map_pow, h, ← pow_add, Nat.add_sub_of_le
      (by have := mem_range.mp hi; omega)]
  rw [hh, sum_const, card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul, mul_zero]

/-- The Teichmüller representative modulo p². -/
def lift (x : K) : R := (x.val : R)^p

@[simp] theorem red_lift (x : K) : π (lift x) = x := by
  rw [lift, map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card]

theorem lift_mul (x y : K) : lift (x*y) = lift x * lift y := by
  unfold lift
  rw [← mul_pow]
  apply pow_eq
  rw [map_natCast, ZMod.natCast_zmod_val, map_mul, map_natCast, map_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

@[simp] theorem lift_one : lift (1 : K) = 1 := by rw [lift, ZMod.val_one, Nat.cast_one, one_pow]

theorem lift_pow (x : K) (k : ℕ) : lift (x^k) = lift x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ x, lift_mul, ih, pow_succ (lift x)]

abbrev Points (p : ℕ) := (ZMod p → ZMod (p^2)) × ZMod (p^2)

/-- Bilinear pairing including the last row and column of the point matrix. -/
def form (p d : ℕ) [Fact p.Prime] : Points p →ₗ[ZMod (p^2)] Points p →ₗ[ZMod (p^2)] ZMod (p^2) :=
  LinearMap.mk₂ _ (fun u v =>
    (∑ c, u.1 c * ((∑ b, v.1 b * lift (((b-c)^d)⁻¹)) + v.2)) +
      u.2 * ((-1)^d * ∑ b, v.1 b))
    (by intros; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
      add_mul, sum_add_distrib]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, mul_assoc, mul_sum, mul_add])
    (by intros; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib,
        mul_add]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, mul_assoc, mul_sum, mul_add, mul_left_comm])

/-- A point vector in degree j, lifted coefficient by coefficient. -/
def basisPt (p d j : ℕ) [Fact p.Prime] : Points p :=
  (fun x => lift x ^ j, if j=d then 1 else 0)

/-- The numerator of the constant moment after choosing lifts. -/
def entry (p d k j : ℕ) [Fact p.Prime] : ZMod (p^2) :=
  form p d (basisPt p d k) (basisPt p d j)

private theorem left_zero (hd₀ : 0 < d) (hd : d < p-1) (hk : k ≤ d) (v : Points p) :
    π (form p d (basisPt p d k) v) = 0 := by
  have he := congrFun (Local.moments_point hd₀ hd (fun b => π (v.1 b), π v.2)) ⟨k,by omega⟩
  simp only [form, LinearMap.mk₂_apply, basisPt, map_add, map_mul, map_pow, map_sum,
    red_lift, map_neg, map_one, apply_ite (π), map_zero, ite_mul, one_mul, zero_mul]
  simpa only [Local.moments, Local.point, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    div_eq_mul_inv] using he

private theorem right_zero (hd₀ : 0 < d) (hd : d < p-1) (hj : j ≤ d) (u : Points p) :
    π (form p d u (basisPt p d j)) = 0 := by
  have he : (fun b : K => b^j, if j=d then (1 : K) else 0) ∈ (Local.point p d).ker := by
    rw [Local.ker_point hd₀ hd]
    have hh : (X^j : K[X]) ∈ degreeLT K (d+1) := by
      rw [mem_degreeLT, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hj)
    refine ⟨⟨X^j,hh⟩,?_⟩
    simp [Local.param, coeff_X_pow, eq_comm]
  rw [LinearMap.mem_ker] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Local.point, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero,
    Prod.snd_zero, div_eq_mul_inv] at h₁ h₂
  simp only [form, LinearMap.mk₂_apply, basisPt, map_add, map_mul, map_pow, map_sum,
    red_lift, map_neg, map_one, apply_ite (π), map_zero, h₂]
  have hh := fun x => congrFun h₁ x
  simp only [Pi.zero_apply] at hh
  simp only [hh, mul_zero, sum_const_zero, add_zero]

private theorem cancel {x y : R} (hx : π x ≠ 0) (he : x*y = 0) : y = 0 := by
  have hh : π y = 0 :=
    (mul_eq_zero.mp (by rw [← map_mul, he, map_zero] : π x * π y = 0)).resolve_left hx
  obtain ⟨z, rfl⟩ := (divides _).mpr hh
  rw [mul_left_comm, annihilator, map_mul] at he
  exact (annihilator _).mpr ((mul_eq_zero.mp he).resolve_left hx)

private theorem distinguish {a b : ℕ} (hab : a < b) (h : b-a < p-1) :
    ∃ t : K, t ≠ 0 ∧ t^a ≠ t^b := by
  have hn : ¬(∀ t : Kˣ, t^(b-a) = 1) := by
    rw [FiniteField.forall_pow_eq_one_iff, ZMod.card]
    exact fun he => h.not_ge (Nat.le_of_dvd (by omega) he)
  obtain ⟨t,ht⟩ := not_forall.mp hn
  refine ⟨t,t.ne_zero,fun he => ht ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, pow_sub₀ _ t.ne_zero hab.le, ← he,
    mul_inv_cancel₀ (pow_ne_zero _ t.ne_zero)]

private theorem perm_mul (t : K) (ht : t ≠ 0) (f : K → R) :
    ∑ x, f (t*x) = ∑ x, f x := Equiv.sum_comp (Equiv.mulLeft₀ t ht) f

private theorem sum_lift (hj : 0 < j) (hj' : j < p-1) :
    (∑ b : K, lift b^j) = 0 := by
  obtain ⟨t,ht,hu⟩ := distinguish (p := p) hj (by omega)
  apply cancel (x := 1-lift t^j)
  · rw [map_sub, map_one, map_pow, red_lift, sub_ne_zero]
    rwa [pow_zero] at hu
  rw [sub_mul, one_mul, mul_sum]
  simp_rw [← mul_pow, ← lift_mul]
  exact sub_eq_zero.mpr (perm_mul t ht (fun b => lift b^j)).symm

private def finitePart (p d k j : ℕ) [Fact p.Prime] : ZMod (p^2) :=
  ∑ c : ZMod p, lift c^k * ∑ b : ZMod p, lift b^j * lift (((b-c)^d)⁻¹)

private theorem scale (t : K) (ht : t ≠ 0) (d k j : ℕ) :
    lift t^d * finitePart p d k j = lift t^(k+j) * finitePart p d k j := by
  unfold finitePart
  conv_lhs =>
    rhs
    rw [← perm_mul t ht]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  conv_lhs =>
    rhs
    rhs
    rw [← perm_mul t ht]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hc : lift t^d * lift (((t*b-t*c)^d)⁻¹) = lift (((b-c)^d)⁻¹) := by
    rw [← lift_pow, ← lift_mul, ← mul_sub, mul_pow, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ht), one_mul]
  rw [lift_mul t c, lift_mul t b, mul_pow, mul_pow, pow_add, ← hc]
  ring

private theorem entry_eq (p d k j : ℕ) [Fact p.Prime] :
    entry p d k j = finitePart p d k j +
      (∑ c : ZMod p, lift c^k) * (if j=d then 1 else 0) +
      (if k=d then 1 else 0) * ((-1)^d * ∑ b : ZMod p, lift b^j) := by
  simp only [entry, form, LinearMap.mk₂_apply, basisPt, finitePart, mul_add,
    sum_add_distrib, sum_mul]

/-- Simultaneous dilation of both point variables forces the pairing
onto the antidiagonal, already before division by p. -/
theorem support (hd : d < p-1) (hk : k ≤ d) (hj : j ≤ d) (hne : k+j ≠ d) :
    entry p d k j = 0 := by
  have ht : ∃ t : K, t ≠ 0 ∧ t^d ≠ t^(k+j) := by
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨t, ht, hu⟩ := distinguish (p := p) h (by omega)
      exact ⟨t, ht, Ne.symm hu⟩
    · exact distinguish h (by omega)
  obtain ⟨t,ht,hu⟩ := ht
  have hf : finitePart p d k j = 0 := by
    apply cancel (x := lift t^d - lift t^(k+j))
    · rw [map_sub, map_pow, map_pow, red_lift, sub_ne_zero]; exact hu
    rw [sub_mul, scale t ht, sub_self]
  rw [entry_eq, hf]
  by_cases h : j = d
  · rw [sum_lift (show 0 < k by omega) (by omega : k < p-1), zero_mul]
    by_cases h' : k = d
    · rw [sum_lift (show 0 < j by omega) (by omega : j < p-1)]; simp
    · simp [h']
  · by_cases h' : k = d
    · rw [sum_lift (show 0 < j by omega) (by omega : j < p-1)]; simp [h]
    · simp [h,h']

theorem numerator_first (hd₀ : 0 < d) (hd : d < p-1) :
    entry p d 0 d = (p : R) := by
  have hs (b : K) : ∑ c, lift (((b-c)^d)⁻¹) = 0 := by
    rw [← Equiv.sum_comp (Equiv.subLeft b) (fun c => lift (((b-c)^d)⁻¹))]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    simp_rw [← inv_pow, lift_pow]
    exact (Equiv.sum_comp (Equiv.inv K) (fun z => lift z^d)).trans (sum_lift hd₀ hd)
  have hf : finitePart p d 0 d = 0 := by
    unfold finitePart
    simp only [pow_zero, one_mul]
    rw [sum_comm]
    exact sum_eq_zero fun b _ => by rw [← mul_sum, hs, mul_zero]
  rw [entry_eq, hf]
  simp [hd₀.ne, ZMod.card]

private def shift (u : Points p) : Points p :=
  (fun x => u.1 (x+1), u.2)

/-- The numerator is invariant under simultaneous translation of all
finite point coordinates. The two coordinates at infinity stay fixed. -/
private theorem shift_form (d : ℕ) (u v : Points p) :
    form p d (shift u) (shift v) = form p d u v := by
  simp only [form, LinearMap.mk₂_apply, shift]
  congr 1
  · conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : K))]
    refine sum_congr rfl fun c _ => ?_
    simp only [Equiv.coe_addRight]
    conv_rhs =>
      rhs
      lhs
      rw [← Equiv.sum_comp (Equiv.addRight (1 : K))]
    simp
  · rw [show ∑ b, v.1 (b+1) = ∑ b, v.1 b from Equiv.sum_comp (Equiv.addRight (1 : K)) v.1]

private def expansion (p d k : ℕ) [Fact p.Prime] : Points p :=
  ∑ i ∈ range (k+1), ((k.choose i : ℕ) : ZMod (p^2)) • basisPt p d i

private theorem shift_lift (hk : k ≤ d) :
    ∃ z : Points p, shift (basisPt p d k) = expansion p d k + (p : R) • z := by
  have hs (x : K) : π ((shift (basisPt p d k)).1 x - (expansion p d k).1 x) = 0 := by
    simp only [shift, expansion, basisPt, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst,
      Pi.smul_apply, smul_eq_mul, map_sub, map_pow, map_sum, map_mul, map_natCast,
      red_lift]
    rw [sub_eq_zero, add_pow]
    exact sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]
  have hh : (expansion p d k).2 = (shift (basisPt p d k)).2 := by
    simp only [expansion, Prod.snd_sum, Prod.smul_snd, basisPt, smul_eq_mul, shift]
    rw [sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self _)), Nat.choose_self,
      Nat.cast_one, one_mul]
    intro j hj hne
    have hj' := mem_range.mp hj
    rw [ite_eq_right (by omega), mul_zero]
  choose z hz using fun x => (divides _).mpr (hs x)
  refine ⟨(z,0), Prod.ext (funext fun x => sub_eq_iff_eq_add'.mp (hz x)) ?_⟩
  rw [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, hh]

private theorem pair_expansion (hd₀ : 0 < d) (hd : d < p-1) (hk : k ≤ d) (hj : j ≤ d) :
    entry p d k j = ∑ i ∈ range (k+1), (k.choose i : R) *
      ∑ l ∈ range (j+1), (j.choose l : R) * entry p d i l := by
  have hl (v : Points p) : (p : R) * form p d (expansion p d k) v = 0 := by
    rw [annihilator, expansion, map_sum, LinearMap.sum_apply, map_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
      left_zero hd₀ hd (Nat.le_of_lt_succ (mem_range.mp hi) |>.trans hk), mul_zero]
  have hr (u : Points p) : (p : R) * form p d u (expansion p d j) = 0 := by
    rw [annihilator, expansion, map_sum, map_sum]
    refine sum_eq_zero fun l hl => ?_
    rw [map_smul, smul_eq_mul, map_mul,
      right_zero hd₀ hd (Nat.le_of_lt_succ (mem_range.mp hl) |>.trans hj), mul_zero]
  obtain ⟨z,hz⟩ := shift_lift (p := p) hk
  obtain ⟨w,hw⟩ := shift_lift (p := p) hj
  have hp2 : (p : R) * p = 0 := by rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
  rw [entry, ← shift_form, hz, hw]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_add, hl, hr, ← mul_assoc, hp2, zero_mul, add_zero]
  rw [expansion, map_sum, LinearMap.sum_apply]
  simp only [expansion, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, entry, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

/-- Translation by one leaves only the two adjacent antidiagonal terms
in the binomial expansion when the input degrees sum to d+1. -/
theorem numerator_recurrence (hd₀ : 0 < d) (hd : d < p-1) (hk : k < d) :
    ((k+1 : ℕ) : R) * entry p d k (d-k) +
      ((d-k : ℕ) : R) * entry p d (k+1) (d-(k+1)) = 0 := by
  let j := d-(k+1)
  have hj : j+1 = d-k := by unfold j; omega
  have he := pair_expansion (p := p) hd₀ hd (show k+1 ≤ d by omega) (show j+1 ≤ d by omega)
  rw [support hd (by omega) (by omega) (by omega), sum_range_succ,
    sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self _))] at he
  · rw [Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one, one_mul,
      sum_eq_single_of_mem (j+1) (mem_range.mpr (Nat.lt_succ_self _)), Nat.choose_self,
      Nat.cast_one, one_mul, sum_eq_single_of_mem j (mem_range.mpr (by omega : j < j+1+1)),
      Nat.choose_succ_self_right, hj] at he
    · exact he.symm
    · intro i hi hne
      have hii := mem_range.mp hi
      rw [support hd (by omega) (by omega) (by omega), mul_zero]
    · intro i hi hne
      have hii := mem_range.mp hi
      rw [support hd (by omega) (by omega) (by omega), mul_zero]
  · intro i hi hne
    have hii := mem_range.mp hi
    rw [sum_eq_zero, mul_zero]
    intro l hl
    have hll := mem_range.mp hl
    rw [support hd (by omega) (by omega) (by omega), mul_zero]

/-- Changing either vector by a multiple of p leaves the numerator
unchanged modulo p². The two kernel conditions eliminate the mixed terms. -/
theorem lift_independent (hd₀ : 0 < d) (hd : d < p-1) (hk : k ≤ d) (hj : j ≤ d)
    (u v : Points p) :
    form p d (basisPt p d k + (p : R) • u) (basisPt p d j + (p : R) • v) =
      entry p d k j := by
  have hl : (p : R) * form p d (basisPt p d k) v = 0 :=
    (annihilator _).mpr (left_zero hd₀ hd hk v)
  have hr : (p : R) * form p d u (basisPt p d j) = 0 :=
    (annihilator _).mpr (right_zero hd₀ hd hj u)
  have hp2 : (p : R) * p = 0 := by rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, entry,
    smul_eq_mul, mul_add, hl, hr, ← mul_assoc, hp2, zero_mul, add_zero]

/-- Extract the base-p digit in position one. On the ideal (p) this
is the unique quotient by p reduced modulo p. -/
def digit (z : R) : K := ((z.val / p : ℕ) : K)

theorem digit_of_mul {z : R} (y : R) (he : z = (p : R) * y) :
    digit z = π y := by
  have hz : (z.val : K) = 0 := by
    rw [← map_natCast π, ZMod.natCast_zmod_val, he, map_mul, map_natCast,
      ZMod.natCast_self, zero_mul]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [digit, ← map_natCast π, ← sub_eq_zero, ← map_sub, ← annihilator,
    mul_sub, ← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val, he, sub_self]

theorem entry_divided (hd₀ : 0 < d) (hd : d < p-1) (hk : k ≤ d) (j : ℕ) :
    entry p d k j = (p : R) * lift (digit (entry p d k j)) := by
  obtain ⟨y,hy⟩ := (divides (entry p d k j)).mpr (left_zero hd₀ hd hk _)
  rw [digit_of_mul y hy, hy, ← sub_eq_zero, ← mul_sub, annihilator,
    map_sub, red_lift, sub_self]

/-- The antidiagonal coefficients are extracted from the actual pairing. -/
def coeff (p d : ℕ) [Fact p.Prime] (k : ℕ) : ZMod p :=
  digit (entry p d k (d-k))

theorem first (hd₀ : 0 < d) (hd : d < p-1) : coeff p d 0 = 1 := by
  rw [coeff, Nat.sub_zero, numerator_first hd₀ hd]
  exact (digit_of_mul 1 (mul_one _).symm).trans (map_one π)

theorem translation (hd₀ : 0 < d) (hd : d < p-1) (k : ℕ) (hk : k < d) :
    ((k+1 : ℕ) : K) * coeff p d k + ((d-k : ℕ) : K) * coeff p d (k+1) = 0 := by
  have he := numerator_recurrence (p := p) hd₀ hd hk
  rw [entry_divided hd₀ hd hk.le, entry_divided hd₀ hd (show k+1 ≤ d from hk),
    mul_left_comm _ (p : R), mul_left_comm _ (p : R) (lift (digit (entry p d (k+1) _))),
    ← mul_add, annihilator, map_add, map_mul, map_mul, red_lift, red_lift,
    map_natCast, map_natCast] at he
  exact he

/-- Express the full constant matrix in the coordinates of the long
and short Taylor systems. -/
theorem digit_entry (_hd₀ : 0 < d) (hd : d < p-1) (hk : k ≤ d) (hj : j ≤ d) :
    digit (entry p d k j) = if k+j=d then coeff p d k else 0 := by
  by_cases h : k+j=d
  · rw [ite_eq_left h, coeff, show d-k=j by omega]
  · rw [ite_eq_right h, support hd hk hj h]
    simp [digit]

/-- Uniform formula for all matrix entries, including both infinity terms. -/
theorem divided_entry (hd₀ : 0 < d) (hd : d < p-1) (hk : k ≤ d) (hj : j ≤ d) :
    digit (entry p d k j) = if k+j=d then (-1 : K)^k / (d.choose k : K) else 0 := by
  rw [digit_entry hd₀ hd hk hj, Quadratic.pairing hd (coeff p d) (first hd₀ hd)
      (translation hd₀ hd) hk]

/-- For any a, the powers a^(p^m) stabilize
modulo p² as soon as m is positive. -/
theorem prime_power (a : R) (m : ℕ) : a^(p^(m+1)) = lift (π a) := by
  induction m with
  | zero =>
    rw [pow_one, lift]
    apply pow_eq
    rw [map_natCast, ZMod.natCast_zmod_val]
  | succ m ih =>
    rw [pow_succ p (m+1), pow_mul a, ih]
    exact pow_eq (by rw [red_lift, map_natCast, ZMod.natCast_zmod_val])

/-- Clear the unit denominator in χ(x)/(b-c)^P for the quadratic
exponent e=(p-1)/2. Here x is the residue of b-c and e+d=p. -/
theorem quadratic_weight {e : ℕ} (he : e+d=p) (a : R) (ha : π a ≠ 0) (m : ℕ) :
    lift (((π a)^d)⁻¹) * a^(p^(m+1)) = lift ((π a)^e) := by
  rw [prime_power a m, ← lift_mul]
  congr 1
  have ht : (π a)^d * (π a)^e = π a := by rw [← pow_add, Nat.add_comm, he, ZMod.pow_card]
  apply mul_left_cancel₀ (pow_ne_zero d ha)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul, ht]

/-- The long Taylor system with the concrete divided pairing. -/
theorem full_formula (hd₀ : 0 < d) (hd : d < p-1) (k : Fin (d+1))
    (f : Fin (d+1) → K[X]) (hf : ∀ j, (f j).natDegree < p) :
    (∑ j, Quadratic.column d j.val k.val (coeff p d) (f j)) =
      Graded.antiCoeff (p := p) k • f k.rev :=
  Quadratic.full_formula hd k _ (first hd₀ hd) (translation hd₀ hd) f hf

/-- The shorter Taylor system with the same concrete pairing. -/
theorem short_formula (hd₀ : 0 < d) (hd : d < p-1)
    (f : Fin (d+1) → K[X]) (hf : ∀ j, (f j).natDegree < p-1)
    (hz : ∀ k : Fin (d+1), (∑ j, Quadratic.shortColumn d j.val k.val (coeff p d) (f j)) = 0) :
    f = 0 :=
  Quadratic.short_formula hd₀ hd _ (first hd₀ hd) (translation hd₀ hd) f hf hz

end PaperLean.Pairing
