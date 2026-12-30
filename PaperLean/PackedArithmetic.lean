module

public import PaperLean.Packed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Soundness of the packed row operations

A whole row is treated as a natural number in base 2^32. The key
lemma is digit_dot. Its premise bounds each scalar dot product before
any modular reduction, so no carries can change the next column.
The modulus in compare_sound is a parameter.
-/

@[expose] public section
namespace PaperLean.Packed

open Finset

def radix : ℕ := 2^32

theorem radix_pos : 0 < radix := by decide

def digit (x i : ℕ) := x / radix^i % radix

variable {i j k m n w x y : ℕ}

theorem total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

theorem dot_eq (n : ℕ) (f g : ℕ → ℕ) : dot n f g = ∑ k ∈ range n, f k * g k :=
  total_eq _ _

private theorem div_dot (n : ℕ) (f g : ℕ → ℕ) (i : ℕ)
    (h : ∀ j < i, (∑ k ∈ range n, f k * digit (g k) j) < radix) :
    dot n f g / radix^i = ∑ k ∈ range n, f k * (g k / radix^i) := by
  induction i with
  | zero => simp [dot_eq]
  | succ i ih =>
    have he : (∑ k ∈ range n, f k * (g k / radix^i)) =
        (∑ k ∈ range n, f k * digit (g k) i) +
          radix * ∑ k ∈ range n, f k * (g k / radix^(i+1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [mul_left_comm radix, ← Nat.mul_add, pow_succ, ← Nat.div_div_eq_div_mul,
        digit, Nat.mod_add_div]
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (fun j hj => h j (by omega)), he,
      Nat.add_mul_div_left _ _ radix_pos, Nat.div_eq_of_lt (h i (by omega)), zero_add, pow_succ]

theorem digit_dot (n : ℕ) (f g : ℕ → ℕ) (i : ℕ)
    (h : ∀ j ≤ i, (∑ k ∈ range n, f k * digit (g k) j) < radix) :
    digit (dot n f g) i = ∑ k ∈ range n, f k * digit (g k) i := by
  have he : (∑ k ∈ range n, f k * (g k / radix^i)) =
      (∑ k ∈ range n, f k * digit (g k) i) +
        radix * ∑ k ∈ range n, f k * (g k / radix^i / radix) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [mul_left_comm radix, ← Nat.mul_add, digit, Nat.mod_add_div]
  rw [digit, div_dot n f g i (fun j hj => h j hj.le), he, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h i le_rfl)]

theorem single_eq (i x : ℕ) : single i x = x * radix^i := by
  rw [single, Nat.shiftLeft_eq', Nat.shiftLeft_eq, radix, ← pow_mul]
  rfl

theorem digit_single (i k : ℕ) (hx : x < radix) :
    digit (single k x) i = if i=k then x else 0 := by
  rw [digit, single_eq]
  have hp := pow_pos radix_pos
  rcases lt_trichotomy i k with h|h|h
  · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le h.le
    rw [hl, pow_add, mul_comm (radix^i), ← mul_assoc, Nat.mul_div_cancel _ (hp i)]
    have : 0 < l := by omega
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self radix this.ne') _),
      ite_eq_right (by omega)]
  · subst k
    rw [Nat.mul_div_cancel _ (hp i), Nat.mod_eq_of_lt hx, ite_eq_left rfl]
  · have he : x * radix^k < radix^i := by
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (hp k))
      rw [← pow_succ']
      exact Nat.pow_le_pow_right radix_pos h
    rw [Nat.div_eq_of_lt he, Nat.zero_mod, ite_eq_right (by omega)]

theorem digit_pack (f : ℕ → ℕ) (hf : ∀ j < n, f j < radix) (hi : i < n) :
    digit (pack n f) i = f i := by
  have he : pack n f = dot n f (fun k => single k 1) := by
    simp [pack, total_eq, dot_eq, single_eq]
  have hd (j : ℕ) (hj : j ≤ i) :
      (∑ k ∈ range n, f k * digit (single k 1) j) = f j := by
    simp only [digit_single j _ (by decide : 1 < radix), mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq_of_mem _ j f (mem_range.mpr (by omega))]
  rw [he, digit_dot, hd i le_rfl]
  intro j hj
  rw [hd j hj]
  exact hf j (by omega)

theorem mask_eq (n w : ℕ) : mask n w = pack n (fun _ => 2^w-1) := by
  have he : (∑ i ∈ range n, radix^i) * (radix-1) = radix^n-1 :=
    geom_sum_mul_of_one_le radix_pos n
  change (((1 <<< (32*n))-1)/(radix-1))*((1 <<< w)-1) = _
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, Nat.shiftLeft_eq, one_mul]
  change ((radix^n-1)/(radix-1))*(2^w-1) = _
  rw [← he, Nat.mul_div_cancel _ (by decide : 0 < radix-1), pack, total_eq, sum_mul]
  exact sum_congr rfl fun i _ => by rw [single_eq, mul_comm]

theorem small_digit (h : small n w x = true) (hw : w ≤ 32) (hi : i < n) :
    digit x i < 2^w := by
  have he : x &&& mask n w = x := (Nat.beq_eq_true_eq _ _ ▸ h : _)
  have hb : 2^w-1 < radix := Nat.lt_of_lt_of_le
    (Nat.sub_lt (pow_pos (by decide : 0 < (2:ℕ)) w) (by decide)) (Nat.pow_le_pow_right (by decide) hw)
  have hm := digit_pack (fun _ => 2^w-1) (fun _ _ => hb) hi
  rw [← mask_eq] at hm
  have hd (z : ℕ) : digit z i = (z >>> (32*i)) % 2^32 := by
    rw [digit, radix, ← pow_mul, Nat.shiftRight_eq_div_pow]
  rw [hd] at hm
  rw [← he, hd, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, hm]
  exact Nat.and_lt_two_pow _ (Nat.sub_lt (pow_pos (by decide : 0 < (2:ℕ)) w) (by decide))

theorem compare_sound (h : compareRows m w n x y = true)
    (hw : w ≤ 32) (hm : 1024 + m * 2^w ≤ radix)
    (hy : ∀ j < n, digit y j < 1024) (hi : i < n) :
    (digit x i : ZMod m) = (digit y i : ZMod m) := by
  let q := (x-y)/m
  have he : x = y+m*q ∧ small n w q = true := by
    rw [compareRows, Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, h.2⟩
  let f := fun k : ℕ => if k=0 then 1 else m
  let g := fun k : ℕ => if k=0 then y else q
  have eq : x = dot 2 f g := by
    simp [dot_eq, sum_range_succ, f, g, he.1]
  have hx (j : ℕ) (hj : j ≤ i) : (∑ k ∈ range 2, f k * digit (g k) j) < radix := by
    simp only [f, g, sum_range_succ, range_zero, sum_empty,
      one_ne_zero, ↓reduceIte, one_mul, zero_add]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le (hy j (by omega))
      (Nat.mul_le_mul_left m (small_digit he.2 hw (by omega : j < n)).le)) hm
  rw [eq, digit_dot _ _ _ _ hx]
  simp [sum_range_succ, f, g]

/-- A row check over any modulus. The dimensions and bounds determine
whether 32 bits per column suffice. A column vector of packed rows
can be used unchanged at different moduli. -/
theorem row_product {length a b : ℕ} {f g : ℕ → ℕ}
    (hm : 1024 + m * 2^w ≤ radix) (hw : w ≤ 32)
    (size : length * (a*2^b) < radix)
    (hf : ∀ k < length, f k ≤ a)
    (hg : ∀ k < length, small n b (g k) = true)
    (hb : b ≤ 32) (hy : ∀ j < n, digit y j < 1024)
    (check : compareRows m w n (dot length f g) y = true) (hi : i < n) :
    (∑ k : Fin length, (f k.val : ZMod m) * (digit (g k.val) i : ZMod m)) =
      (digit y i : ZMod m) := by
  have hd (j : ℕ) (hj : j ≤ i) :
      (∑ k ∈ range length, f k * digit (g k) j) < radix := by
    apply lt_of_le_of_lt _ size
    calc
      _ ≤ ∑ _k ∈ range length, a*2^b := by
        apply sum_le_sum
        intro k hk
        have h₁ := small_digit (hg k (mem_range.mp hk)) hb (by omega : j < n)
        exact Nat.mul_le_mul (hf k (mem_range.mp hk)) h₁.le
      _ = _ := by simp
  have hr := compare_sound check hw hm hy hi
  rw [digit_dot _ _ _ _ hd] at hr
  rw [← Fin.sum_univ_eq_sum_range] at hr
  simpa only [Nat.cast_sum, Nat.cast_mul] using hr

end PaperLean.Packed
