module

public import PaperLean.Gauss
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# The area identity in Appendices A and B

Use the coefficient definition of H, so neither eigenvalues nor a
splitting field are needed. The variable is the radius exponent s.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Truncation

open Matrix Polynomial Finset Connecting
variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
local notation "R" => ℤ_[p]

/-- The maximum of k*s - v(cₖ), for the coefficients of det(1-X U).
Zero coefficients are excluded and attainment is part of the statement. -/
def Height (U : Matrix I I R) (s : ℕ) (h : ℤ) : Prop :=
  (∀ k, U.charpolyRev.coeff k ≠ 0 →
    (↑(k*s) : ℤ) - (U.charpolyRev.coeff k).valuation ≤ h) ∧
  ∃ k, U.charpolyRev.coeff k ≠ 0 ∧ (↑(k*s) : ℤ) - (U.charpolyRev.coeff k).valuation = h

theorem height_of_scaled (U : Matrix I I R) (s m : ℕ)
    (h : GaussExact (U.charpoly.comp (C ((p : R)^s) * X)) m) :
    Height U s ((↑(Fintype.card I * s) : ℤ) - m) := by
  let N := Fintype.card I
  have ha (i : ℕ) : ((p : R)^s)^i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (NeZero.ne _))
  have hv (i : ℕ) : (((p : R)^s)^i).valuation = i*s := by
    rw [PadicInt.valuation_pow, PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]
  have hrev (k : ℕ) (hk : k ≤ N) : U.charpolyRev.coeff k = U.charpoly.coeff (N-k) := by
    rw [← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim, revAt_le hk]
  have hmul (i : ℕ) (hi : i ≤ N) : (N-i)*s + i*s = Fintype.card I*s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hi]
  constructor
  · intro k hk
    have hkn : k ≤ N := by
      by_contra! hlt
      apply hk
      rw [← reverse_charpoly]
      apply coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (reverse_natDegree_le _) (by rw [charpoly_natDegree_eq_dim]; exact hlt)
    rw [hrev k hkn] at hk ⊢
    have hl := h.1 (N-k) (by rw [comp_C_mul_X_coeff]; exact mul_ne_zero hk (ha _))
    rw [comp_C_mul_X_coeff, PadicInt.valuation_mul hk (ha _), hv] at hl
    have hh := hmul k hkn
    omega
  · obtain ⟨i,hi,he⟩ := h.2
    rw [comp_C_mul_X_coeff] at hi he
    have hn := (mul_ne_zero_iff.mp hi).1
    have hin : i ≤ N := by
      by_contra! hlt
      exact hn (coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; exact hlt))
    refine ⟨N-i, ?_⟩
    rw [hrev _ (Nat.sub_le _ _), Nat.sub_sub_self hin]
    rw [PadicInt.valuation_mul hn (ha _), hv] at he
    have hh := hmul i hin
    exact ⟨hn, by omega⟩

theorem gauss_scale_iff {a : R} (ha : a ≠ 0) (f : R[X]) (s : ℕ) :
    GaussExact (C a * f) (a.valuation + s) ↔ GaussExact f s := by
  have hh (i : ℕ) : (C a*f).coeff i ≠ 0 ↔ f.coeff i ≠ 0 := by
    rw [coeff_C_mul, mul_ne_zero_iff, and_iff_right ha]
  have hv (i : ℕ) (hi : f.coeff i ≠ 0) :
      ((C a*f).coeff i).valuation = a.valuation + (f.coeff i).valuation := by
    rw [coeff_C_mul, PadicInt.valuation_mul ha hi]
  constructor
  · rintro ⟨hl,i,hi,he⟩
    rw [hh] at hi
    rw [hv i hi] at he
    refine ⟨fun j hj => ?_, i, hi, Nat.add_left_cancel he⟩
    exact Nat.le_of_add_le_add_left ((hv j hj) ▸ hl j ((hh j).mpr hj))
  · rintro ⟨hl,i,hi,he⟩
    refine ⟨fun j hj => ?_, i, (hh i).mpr hi, by rw [hv i hi, he]⟩
    rw [hh] at hj
    rw [hv j hj]
    exact Nat.add_le_add_left (hl j hj) _

theorem scaled_charpoly (U : Matrix I I R) (a : R) :
    (U.map C - (C a * X : R[X]) • (1 : Matrix I I R[X])).det =
      C ((-1 : R)^Fintype.card I) * U.charpoly.comp (C a * X) := by
  have he : (compRingHom (C a * X)).mapMatrix U.charmatrix =
      (C a * X : R[X]) • (1 : Matrix I I R[X]) - U.map C := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j <;> simp [coe_compRingHom, hij]
  rw [← neg_sub, det_neg, ← he, ← RingHom.map_det, charpoly, coe_compRingHom_apply,
    map_pow, map_neg, map_one]

/-- U is written in two bases related by B. The exponents w record
exactly the row factors removed in forming M. -/
def RowDivision (U B : Matrix I I R) (s : ℕ) (w : I → ℕ) (M : Matrix I I R[X]) : Prop :=
  B.map C * (U.map C - (C ((p : R)^s) * X : R[X]) • (1 : Matrix I I R[X])) =
    diagonal (fun i => C ((p : R)^(w i))) * M

theorem height_of_rows {U B : Matrix I I R} {s l : ℕ} {w : I → ℕ} {M : Matrix I I R[X]}
    (hb : IsUnit B.det) (he : RowDivision U B s w M) (hg : GaussExact M.det l) :
    Height U s ((↑(Fintype.card I*s) : ℤ) - ((∑ i, w i : ℕ) + l : ℕ)) := by
  let b := B.det * (-1 : R)^Fintype.card I
  have hu : IsUnit b := hb.mul ((isUnit_one.neg).pow _)
  have hv := unit_valuation hu
  have hh := congrArg Matrix.det he
  rw [det_mul, det_mul, det_diagonal, scaled_charpoly, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← mul_assoc, ← map_mul, ← map_prod, Finset.prod_pow_eq_pow_sum] at hh
  apply height_of_scaled
  rw [← gauss_scale_iff hu.ne_zero, hv, zero_add]
  unfold b
  rw [hh]
  have hn : (p : R)^(∑ i, w i) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have hw : ((p : R)^(∑ i, w i)).valuation = ∑ i, w i := by
    rw [PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]
  simpa only [hw] using (gauss_scale_iff hn M.det l).mpr hg

/-- Each low degree occurs D times. Every other row is divided by p^s. -/
structure Counts (w : I → ℕ) (D n s : ℕ) : Prop where
  bound : ∀ i, w i < n ∨ w i = s
  count : ∀ j < n, (univ.filter fun i => w i = j).card = D

omit [DecidableEq I] in
theorem row_total {w : I → ℕ} {D n s : ℕ} (hs : n ≤ s) (hw : Counts w D n s) :
    Fintype.card I * s = (∑ i, w i) + D * ∑ j ∈ range n, (s-j) := by
  have he : D * ∑ j ∈ range n, (s-j) = ∑ i, (s-w i) := by
    calc
      _ = ∑ j ∈ range n, ∑ i, if w i = j then s-j else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [← sum_filter, sum_const, hw.count j (mem_range.mp hj), smul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rcases hw.bound i with h|h
        · rw [sum_eq_single_of_mem (w i) (mem_range.mpr h), ite_eq_left rfl]
          exact fun j _ hj => ite_eq_right (Ne.symm hj)
        · rw [h, Nat.sub_self]
          exact sum_eq_zero fun j hj => ite_eq_right (by have := mem_range.mp hj; omega)
  rw [he, ← sum_add_distrib]
  have hh (i : I) : w i + (s-w i) = s := Nat.add_sub_of_le (by have := hw.bound i; omega)
  simp only [hh, sum_const, card_univ, smul_eq_mul]

/-- Equation target, including s=n+1 at five. -/
theorem target {U B : Matrix I I R} {D n s l : ℕ} {w : I → ℕ} {M : Matrix I I R[X]}
    (hs : n ≤ s) (hw : Counts w D n s) (hb : IsUnit B.det)
    (he : RowDivision U B s w M) (hg : GaussExact M.det l) :
    Height U s ((↑(D * ∑ j ∈ range n, (s-j)) : ℤ) - l) := by
  have ht := height_of_rows hb he hg
  rw [row_total hs hw, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub] at ht
  exact ht

theorem triangle (n : ℕ) : (∑ j ∈ range n, (n-j)) = n*(n+1)/2 := by
  have he : (∑ j ∈ range n, (n-j)) + ∑ j ∈ range n, j = n*n := by
    rw [← sum_add_distrib]
    convert sum_const (s := range n) (b := n) using 1
    · exact sum_congr rfl fun j hj => Nat.sub_add_cancel (mem_range.mp hj).le
    · simp
  have ht := sum_range_id_mul_two n
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel] at ht
    have h : (n+1)*(n+1+1) + (n+1)*n = 2*((n+1)*(n+1)) := by ring
    omega

/-- Equation localarea, directly in terms of the characteristic series. -/
theorem localarea {U B : Matrix I I R} {D n r : ℕ} {w : I → ℕ} {M : Matrix I I R[X]}
    (hw : Counts w D n n) (hb : IsUnit B.det)
    (he : RowDivision U B n w M) (hg : GaussExact M.det (2*r*n)) :
    Height U n ((↑(D * (n*(n+1)/2)) : ℤ) - ↑(2*r*n)) := by
  rw [← triangle]
  exact target le_rfl hw hb he hg

end PaperLean.Truncation
