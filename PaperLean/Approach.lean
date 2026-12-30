module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring

/-!
# Integer and half-integer approaches to a weight

Write J for the integer part of the parameter. Its double is
2*J+ε, with ε=0 or 1. Divisibility at all powers expresses convergence
to zero in the p-adic topology. The filter is arbitrary. In particular
the estimates apply to every sequence with the two limiting properties.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Filter

variable {p h t ε : ℕ} {w : ℤ} {ι : Type*} {l : Filter ι} {J : ι → ℕ}

/-- The order of the divided derivative. -/
def order (w : ℤ) := (w-1).toNat

/-- The parameter t in the local matrices after weight reduction. -/
def distance (w : ℤ) := 1 + (w-1).natAbs

theorem distance_pos (w : ℤ) : 1 ≤ distance w := Nat.le_add_right _ _

theorem reduced (w : ℤ) : w - 2 * (order w : ℤ) = 2 - distance w := by
  unfold order distance
  omega

theorem distance_order (hw : 0 < order w) : distance w = order w + 1 := by
  unfold order distance at *
  omega

/-- The polynomial degree κ=k−2. The eventual equalities below
remove the truncation at zero in this definition. -/
def weightIndex (p : ℕ) (w : ℤ) (ε J : ℕ) : ℕ :=
  (w + (↑((p-1)/2 * (2*J+ε)) : ℤ) - 2).toNat

structure Approach (p ε : ℕ) (l : Filter ι) (J : ι → ℕ) : Prop where
  large : Tendsto J l atTop
  small : ∀ e : ℕ, ∀ᶠ i in l, p^e ∣ 2*J i+ε

namespace Approach

theorem integral (hJ : Tendsto J l atTop)
    (h : ∀ e : ℕ, ∀ᶠ i in l, p^e ∣ J i) : Approach p 0 l J := by
  refine ⟨hJ,fun e => ?_⟩
  filter_upwards [h e] with i hi
  rw [Nat.add_zero]
  exact dvd_mul_of_dvd_right hi _

/-- An explicit sequence on the quadratic branch. -/
theorem half_powers [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Approach p 1 atTop (fun i : ℕ => p^i/2) := by
  constructor
  · apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually
      (eventually_ge_atTop (2*b))] with i hi
    omega
  · intro e
    filter_upwards [eventually_ge_atTop e] with i hi
    have ho := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left (by omega))
    have h := Nat.odd_iff.mp (show Odd (p^i) from ho.pow)
    rw [show 2*(p^i/2)+1 = p^i by omega]
    exact pow_dvd_pow _ hi

variable (hj : Approach p ε l J) (hp5 : 5 ≤ p) (w : ℤ)
include hj hp5

theorem index_large : Tendsto (fun i => weightIndex p w ε (J i)) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hj.large.eventually (eventually_ge_atTop (b+w.natAbs+2))] with i hi
  have he := Nat.mul_le_mul_right (2*J i+ε) (show 1 ≤ (p-1)/2 by omega)
  rw [one_mul] at he
  unfold weightIndex
  omega

theorem weight_eq :
    ∀ᶠ i in l, (↑(weightIndex p w ε (J i)) : ℤ)+2 = w + ↑((p-1)/2 * (2*J i+ε)) := by
  filter_upwards [(hj.index_large hp5 w).eventually (eventually_ge_atTop 1)] with i hi
  unfold weightIndex at *
  omega

theorem reduced_eq :
    ∀ᶠ i in l, weightIndex p w ε (J i) - 2*order w + distance w =
      (p-1)/2 * (2*J i+ε) := by
  filter_upwards [hj.weight_eq hp5 w, (hj.index_large hp5 w).eventually
    (eventually_ge_atTop (2*order w))] with i hi hi'
  have he := reduced w
  omega

theorem reduced_large :
    Tendsto (fun i => weightIndex p w ε (J i) - 2*order w) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(hj.index_large hp5 w).eventually (eventually_ge_atTop (b+2*order w))]
    with i hi
  omega

theorem power (e : ℕ) :
    ∀ᶠ i in l, p^e ∣ weightIndex p w ε (J i) - 2*order w + distance w := by
  filter_upwards [hj.reduced_eq hp5 w,hj.small e] with i he hi
  rw [he]
  exact dvd_mul_of_dvd_right hi _

variable [hp : Fact p.Prime]

omit hj in
theorem expand (j : ℕ) : (p-1)/2 * (2*j+ε) = (p-1)*j + (p-1)/2 * ε := by
  have ho := hp.out.eq_two_or_odd
  rw [mul_add, ← mul_assoc, show (p-1)/2*2 = p-1 by omega]

theorem branch :
    ∀ᶠ i in l, weightIndex p w ε (J i) - 2*order w + distance w =
      (p-1)*J i + (p-1)/2 * ε := by
  filter_upwards [hj.reduced_eq hp5 w] with i he
  rw [he,expand hp5]

omit hj in
theorem integer_branch (h : Approach p 0 l J) :
    ∀ᶠ i in l, p-1 ∣ weightIndex p w 0 (J i) - 2*order w + distance w := by
  filter_upwards [h.branch hp5 w] with i he
  simp [he]

omit hj in
theorem half_branch (h : Approach p 1 l J) :
    ∀ᶠ i in l, (weightIndex p w 1 (J i) - 2*order w + distance w) % (p-1) = (p-1)/2 := by
  filter_upwards [h.branch hp5 w] with i he
  rw [he,mul_one,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

end Approach


end PaperLean.Symbols
