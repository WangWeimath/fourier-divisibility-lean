module

public import PaperLean.Bol
public import PaperLean.RadiusCut
import Mathlib.Tactic.Ring

/-!
# Weight-independent linear combinations of slash actions

The hypotheses on each matrix are precisely the determinant and
column conditions in equation symbolmatrices. We prove the degree
bound and the congruence for the divided derivative at once for all
finite linear combinations.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix Polynomial Radius Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {h m : ℕ}
local notation "π" => (PadicInt.toZModPow (p := p) m)

/-- The binomial condition uses a fixed precision depending on h and p. -/
def margin (p h : ℕ) [Fact p.Prime] := (h.factorial : ℤ_[p]).valuation

theorem choose_vanish (hh : h ≤ κ)
    (hw : p^(m+margin p h) ∣ κ+1-h) (l : ℕ) (hl : l < h) :
    ((κ-l).choose (h-l) : ZMod (p^m)) = 0 := by
  let k := h-l
  have h₀ : k ≠ 0 := by unfold k; omega
  have hd : κ+1-h ∣ (κ-l).descFactorial k := by
    rw [show k=k-1+1 by omega, Nat.descFactorial_succ,
      show κ-l-(k-1)=κ+1-h by unfold k; omega]
    exact dvd_mul_right _ _
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hc := hw.trans (hd.trans
    (Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial (by unfold k; omega : k ≤ h)) _))
  have he : (p : O)^(m+margin p h) ∣ (h.factorial : O) * (↑((κ-l).choose k) : O) := by
    obtain ⟨a,ha⟩ := hc
    exact ⟨(a : O),by rw [← Nat.cast_mul,ha,Nat.cast_mul,Nat.cast_pow]⟩
  have hn : (h.factorial : O) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
  have hf : (p : O)^m ∣ (↑((κ-l).choose k) : O) := by
    by_cases hz : (↑((κ-l).choose k) : O)=0
    · rw [hz]; exact dvd_zero _
    have hv := (Radius.dvd_iff (mul_ne_zero hn hz) _).mp he
    rw [PadicInt.valuation_mul hn hz, margin] at hv
    exact (Radius.dvd_iff hz _).mpr (by omega)
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_natCast] at hf
  exact hf

structure Admissible (M : Mat2 p) : Prop where
  det : M.det = (p : O)
  top : (p : O) ∣ M 0 0
  lower : (p : O) ∣ M 1 0
  bottom : IsUnit (M 1 1)

variable {M : Mat2 p}

theorem Admissible.degree_dvd (a : Admissible M) (κ i j : ℕ) :
    (p : O)^i ∣ (actionPolynomial M κ j).coeff i := by
  rw [actionPolynomial, coeff_mul]
  apply dvd_sum
  rintro ⟨k,l⟩ hk
  have he : k+l=i := mem_antidiagonal.mp hk
  rw [← he, pow_add,Bol.affine_coeff, Bol.affine_coeff]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd a.top _) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd a.lower _) _)

theorem Admissible.form_unit (a : Admissible M) :
    IsUnit (form (M.map π) 1) := by
  have hz : (π (M 1 0))^m = 0 := by
    rw [← map_pow, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd a.lower _
  have hn : IsNilpotent (C (π (M 1 0)) * X) :=
    ⟨m,by rw [mul_pow, ← map_pow, hz, map_zero, zero_mul]⟩
  exact hn.isUnit_add_right_of_commute ((a.bottom.map π).map C) (Commute.all _ _)

theorem Admissible.bol (a : Admissible M)
    (hw : p^(m+margin p h) ∣ κ+1-h) (i j : ℕ) (hj : j+h ≤ κ) :
    π (((i+h).choose h : O) * (actionPolynomial M κ j).coeff (i+h)) =
      π ((j.choose h : O) * (p : O)^h * (actionPolynomial M (κ-2*h) (j-h)).coeff i) := by
  have he := Bol.coefficients (M.map π) a.form_unit hj (choose_vanish (by omega) hw) i
  have hd : (M.map π).det = π (p : O) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,a.det]
  rw [hd,map_natCast] at he
  have hmap (l k : ℕ) : (actionPolynomial M l k).map π = actionPolynomial (M.map π) l k := by
    simp [actionPolynomial]
  simp only [map_mul,map_natCast,map_pow,← coeff_map,hmap]
  exact he

abbrev Entries (p : ℕ) [Fact p.Prime] := ℕ → ℕ → ℕ → ℤ_[p]

/-- A fixed finite linear combination, with weight, row and column as
the three arguments. -/
inductive Fixed : Entries p → Prop
  | zero : Fixed 0
  | add {f g : Entries p} : Fixed f → Fixed g → Fixed (f+g)
  | atom {M : Mat2 p} (z : O) (a : Admissible M) :
    Fixed (fun k i j => z * (actionPolynomial M k j).coeff i)

theorem Fixed.sum {ι : Type*} {f : ι → Entries p} (t : Finset ι)
    (h : ∀ i ∈ t, Fixed (f i)) : Fixed (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact Fixed.zero
  | @insert a t ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

variable {f : Entries p}

theorem Fixed.degree_dvd (a : Fixed f) (κ i j : ℕ) : (p : O)^i ∣ f κ i j := by
  induction a with
  | zero => exact dvd_zero _
  | add _ _ hf hg => exact dvd_add hf hg
  | atom _ a => exact dvd_mul_of_dvd_right (a.degree_dvd κ i j) _

theorem Fixed.bol (a : Fixed f) (hw : p^(m+margin p h) ∣ κ+1-h)
    (i j : ℕ) (hj : j+h ≤ κ) :
    π (((i+h).choose h : O) * f κ (i+h) j) =
      π ((j.choose h : O) * (p : O)^h * f (κ-2*h) i (j-h)) := by
  induction a with
  | zero => simp
  | add _ _ hf hg => simp only [Pi.add_apply, mul_add, map_add,hf,hg]
  | atom z a =>
    rw [mul_left_comm _ z, mul_left_comm (_ * _) z, map_mul π z, map_mul π z, a.bol hw i j hj]

end PaperLean.Symbols
