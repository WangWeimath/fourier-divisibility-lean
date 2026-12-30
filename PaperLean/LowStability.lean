module

public import PaperLean.WeightShift
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Stability of the low block on the integral weight branch

If the weight increases by a multiple of (p-1)p^m, every column
already present at the initial weight is unchanged modulo p^m.
The same congruence therefore holds for its finite low block.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix Polynomial Radius Truncation

variable {p m κ b : ℕ} [hp : Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "π" => (PadicInt.toZModPow (p := p) m)

theorem power_lift {R : Type*} [CommRing R] {x y : R} (hx : (p : R) ∣ x - y) (m : ℕ) :
    (p : R)^(m+1) ∣ x^(p^m) - y^(p^m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    have h₁ : (p : R)^(m+1+1) ∣ (x^(p^m)-y^(p^m))^p := by
      refine dvd_trans ?_ (pow_dvd_pow_of_dvd ih p)
      rw [← pow_mul]
      refine pow_dvd_pow _ ?_
      have := Nat.mul_le_mul_left (m+1) hp.out.two_le
      omega
    have h₂ : (p : R)^(m+1+1) ∣ (p : R)*(x^(p^m)-y^(p^m)) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ ih
    rw [pow_succ p, pow_mul, pow_mul]
    simpa only [sub_add_cancel] using
      Nat.Prime.dvd_add_pow_sub_pow_of_dvd (x^(p^m)-y^(p^m)) (y^(p^m)) hp.out h₁ h₂

theorem power_lift_map {f g : O[X]} (he : f.map ρ = g.map ρ) (m : ℕ) :
    (f^(p^m)).map (PadicInt.toZModPow m) = (g^(p^m)).map (PadicInt.toZModPow m) := by
  have hd : (p : O[X]) ∣ f-g := by
    rw [← map_natCast C p, C_dvd_iff_dvd_coeff]
    intro i
    rw [← Connecting.zero_iff_dvd,← coeff_map,Polynomial.map_sub,he,sub_self,coeff_zero]
  have hb := (pow_dvd_pow _ (Nat.le_succ m)).trans (power_lift hd m)
  rw [← map_natCast C p,← map_pow, C_dvd_iff_dvd_coeff] at hb
  rw [← sub_eq_zero,← Polynomial.map_sub]
  ext i
  rw [coeff_map,coeff_zero,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  exact hb i

theorem Admissible.unit_power {M : Mat2 p} (a : Admissible M)
    (hw : (p-1)*p^m ∣ b) : (form M 1 ^ b).map π = 1 := by
  have ha : (form M 1 ^ (p-1)).map ρ = 1 := by
    have hd := (Connecting.unit_iff _).mp a.bottom
    simp [form,(Connecting.zero_iff_dvd _).mpr a.lower,← map_pow,
      ZMod.pow_card_sub_one_eq_one hd]
  have he := power_lift_map (g := 1) (ha.trans (Polynomial.map_one _).symm) m
  obtain ⟨q,rfl⟩ := hw
  rw [one_pow,Polynomial.map_one] at he
  rw [pow_mul _ ((p-1)*p^m),pow_mul,Polynomial.map_pow,he,one_pow]

theorem Fixed.stable {f : Entries p} (a : Fixed f) (hw : (p-1)*p^m ∣ b)
    (i j : ℕ) (hj : j ≤ κ) :
    π (f (κ+b) i j) = π (f κ i j) := by
  induction a with
  | zero => rfl
  | add _ _ hf hg => simp only [Pi.add_apply,map_add,hf,hg]
  | @atom M z a =>
    rw [map_mul, map_mul,← coeff_map, ← coeff_map]
    simp only [actionPolynomial, show κ+b-j=κ-j+b by omega,pow_add, Polynomial.map_mul,
      show C (M 1 0) * X + C (M 1 1) = form M 1 from rfl,a.unit_power hw, mul_one]

variable {s h : ℕ} {x y : ℤ}

namespace Family

variable {I : Type*} [Fintype I] [DecidableEq I]

def lowPrecision (I : Type*) [Fintype I] (h s : ℕ) :=
  Fintype.card (Rect I h) * (s+h+1) * (s+h)

theorem low_height (F : Family p I) (hh : 0 < h) (hk : h ≤ κ)
    (hm : (p-1)*p^lowPrecision I h s ∣ κ+1-h)
    (hx : Height (F.window (h-1) h) (s+h) x) :
    Height (F.window κ h) (s+h) x := by
  refine Radius.close (m := lowPrecision I h s) le_rfl (rev_eq ?_) hx
  apply Matrix.ext
  intro i j
  have hj := j.2.isLt
  have hc := (F.fixed i.1 j.1).stable (κ := h-1) hm i.2.val j.2.val (by omega)
  rw [show h-1+(κ+1-h)=κ by omega] at hc
  exact hc.symm

theorem window_shift (F : Family p I)
    (hw : p^exponent p I h (depth (Fintype.card I) h s) s ∣ κ+1-h)
    (hn : depth (Fintype.card I) h s + 2*h ≤ κ+1)
    (hk : 2*h ≤ κ) (hx : Height (F.window κ h) (s+h) x)
    (hy : Height (F.window (κ-2*h) (κ-2*h+1)) s y) :
    Height (F.window κ (κ+1)) (s+h) (x+y) := by
  let l := depth (Fintype.card I) h s
  have hj : l ≤ κ-2*h+1 := by dsimp [l]; omega
  have hi : l+h ≤ κ+1 := by dsimp [l]; omega
  have hs : precision (Fintype.card I) s ≤ l := Nat.le_add_left _ _
  have ht : precision (Fintype.card I) (s+h) ≤ l+h := le_trans
    (show precision (Fintype.card I) (s+h) ≤ l from Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hu : Height (F.window (κ-2*h) l) s y := (cut_height (F.window_rows _ _) hj hs).mp hy
  apply (cut_height (F.window_rows _ _) hi ht).mpr
  exact F.finite_shift hw hn hx hu

/-- The contribution of the first h columns is the height at the
initial weight. Only the displayed precision and size bounds are needed. -/
theorem exact_shift (F : Family p I) (hh : 0 < h)
    (hw : p^exponent p I h (depth (Fintype.card I) h s) s ∣ κ+1-h)
    (hm : (p-1)*p^lowPrecision I h s ∣ κ+1-h)
    (hn : depth (Fintype.card I) h s + 2*h ≤ κ+1)
    (hk : 2*h ≤ κ) (hx : Height (F.window (h-1) h) (s+h) x)
    (hy : Height (F.window (κ-2*h) (κ-2*h+1)) s y) :
    Height (F.window κ (κ+1)) (s+h) (x+y) := by
  exact F.window_shift hw hn hk (F.low_height hh (by omega) hm hx) hy

end Family

end PaperLean.Symbols
