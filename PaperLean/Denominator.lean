module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Reciprocal powers modulo p² (Appendix A.3, equation taydenominator)

The coefficients are those of (1-z)^(-P).  The proof uses natural-number
identities, so cancellation always occurs before reduction.  This avoids
division by nonunits in Z/p²Z.
-/

@[expose] public section
namespace PaperLean.Denominator

variable {p : ℕ} [hp : Fact p.Prime]

/-- Magnitude of the degree ℓ coefficient, before multiplying by a unit. -/
def binom (P ℓ : ℕ) := (P + ℓ - 1).choose ℓ

private theorem recurrence {P ℓ : ℕ} (hℓ : 0 < ℓ) :
    binom P ℓ * ℓ = (P + (ℓ-1)).choose (ℓ-1) * P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
  simp only [binom, Nat.add_succ, Nat.succ_sub_one]
  rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel]

/-- Below P every nonconstant coefficient vanishes in the residue field. -/
theorem dvd_binom {k ℓ : ℕ} (hℓ : 0 < ℓ) (hlt : ℓ < p^k) :
    p ∣ binom (p^k) ℓ := by
  by_contra h
  have hc := (hp.out.coprime_iff_not_dvd.mpr h).pow_left k
  have hl : p^k ∣ ℓ := hc.dvd_of_dvd_mul_left (by
    rw [recurrence hℓ]
    exact dvd_mul_left _ _)
  exact hlt.not_ge (Nat.le_of_dvd hℓ hl)

/-- Integral replacement for the product of the factors (1+P/i) in the text. -/
theorem choose_shift {k m : ℕ} (hm : m < p^k) :
    (p^k + m).choose m ≡ 1 [MOD p] := by
  induction m with
  | zero => simp [Nat.ModEq.refl]
  | succ m ih =>
    have hz : (p^k + m).choose (m+1) ≡ 0 [MOD p] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      simpa only [binom, Nat.add_succ, Nat.succ_sub_one] using
        dvd_binom (Nat.succ_pos m) hm
    rw [← Nat.add_assoc, Nat.choose_succ_succ']
    exact (ih (by omega)).add hz

/-- If ℓ = p^v r, p ∤ r and P = p^(v+s), the exact p-part of the
coefficient is p^s, and its unit factor is r⁻¹ modulo p. -/
theorem exact_factor {v s r : ℕ} (hr : 0 < r) (hu : ¬p ∣ r) (hlt : r < p^s) :
    ∃ u : ℕ, binom (p^(v+s)) (p^v*r) = p^s*u ∧
      ¬p ∣ u ∧ (u : ZMod p) * (r : ZMod p) = 1 := by
  let A := binom (p^(v+s)) (p^v*r)
  let B := (p^(v+s) + (p^v*r-1)).choose (p^v*r-1)
  have hv : 0 < p^v := pow_pos hp.out.pos _
  have hl := Nat.mul_pos hv hr
  have hB : B ≡ 1 [MOD p] := by
    apply choose_shift
    have h := Nat.mul_lt_mul_of_pos_left hlt hv
    rw [pow_add]
    omega
  have he : A*r = p^s*B := by
    apply Nat.eq_of_mul_eq_mul_left hv
    calc
      p^v*(A*r) = A*(p^v*r) := mul_left_comm _ _ _
      _ = B * p^(v+s) := recurrence hl
      _ = _ := by rw [pow_add]; ring
  have hdiv : p^s ∣ A :=
    ((hp.out.coprime_iff_not_dvd.mpr hu).pow_left s).dvd_of_dvd_mul_right
      (by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨u, hu'⟩ := hdiv
  have huB : u*r = B := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos s)
    rw [← mul_assoc, ← hu', he]
  have hunit : (u : ZMod p) * (r : ZMod p) = 1 := by
    rw [← Nat.cast_mul, huB]
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff B 1 p).mpr hB
  refine ⟨u, hu', ?_, hunit⟩
  intro h
  rw [(ZMod.natCast_eq_zero_iff u p).mpr h, zero_mul] at hunit
  exact zero_ne_one hunit

/-- Precisely the shifts r·q₀, q₀=p^k, survive modulo p² in 0<ℓ<P. -/
theorem support_iff {k ℓ : ℕ} (hℓ : 0 < ℓ) (hlt : ℓ < p^(k+1)) :
    ¬ p^2 ∣ binom (p^(k+1)) ℓ ↔ p^k ∣ ℓ := by
  constructor
  · intro hn
    obtain ⟨u, hu⟩ := dvd_binom hℓ hlt
    have hpu : ¬ p ∣ u := by
      intro h
      exact hn (by rw [hu, pow_two]; exact Nat.mul_dvd_mul_left _ h)
    apply ((hp.out.coprime_iff_not_dvd.mpr hpu).pow_left k).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hp.out.pos
    rw [← pow_succ', ← mul_assoc, ← hu, recurrence hℓ]
    exact dvd_mul_left _ _
  · rintro ⟨r, rfl⟩
    have hr : 0 < r := Nat.pos_of_mul_pos_left hℓ
    have hrp : r < p := by
      rw [pow_succ] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    obtain ⟨u, hu, hunit, _⟩ := exact_factor (p := p) (v := k) (s := 1) hr
      (fun h => hrp.not_ge (Nat.le_of_dvd hr h)) (by rwa [pow_one])
    rw [hu, pow_one, pow_two]
    exact fun h => hunit (Nat.dvd_of_mul_dvd_mul_left hp.out.pos h)

/-- The surviving term after division by p and reduction, including the
power of the unit. Use x=(b-c)⁻¹ at a finite point, or x=b at infinity. -/
theorem surviving_term (k : ℕ) {r : ℕ} (hr : 0 < r) (hrp : r < p) (x : ZMod p) :
    ∃ u : ℕ, binom (p^(k+1)) (p^k*r) = p*u ∧
      (u : ZMod p) * x^(p^k*r) = x^r / (r : ZMod p) := by
  have hnd : ¬ p ∣ r := fun h => hrp.not_ge (Nat.le_of_dvd hr h)
  obtain ⟨u, hu, _, hur⟩ := exact_factor (p := p) (v := k) (s := 1) hr hnd (by rwa [pow_one])
  refine ⟨u, by simpa only [pow_one] using hu, ?_⟩
  have hr0 : (r : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff r p).not.mpr hnd
  rw [pow_mul, ZMod.pow_card_pow, eq_div_iff hr0, mul_right_comm, hur, one_mul]

end PaperLean.Denominator

