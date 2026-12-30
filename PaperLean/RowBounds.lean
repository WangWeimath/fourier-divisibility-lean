module

public import PaperLean.Area

/-!
# Row bounds and the coefficient height

For a principal minor, every selected row contributes its prescribed
power of p. Summing over minors gives both the upper bound for the
height and a uniform cutoff for coefficients that can attain it.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Radius

open Matrix Finset Truncation Polynomial

variable {p : ℕ} [hp : Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {s m h : ℕ} {x y : ℤ}

theorem dvd_iff {a : O} (ha : a ≠ 0) (m : ℕ) :
    (p : O)^m ∣ a ↔ m ≤ a.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ ha]

theorem gauss_exists (f : O[X]) (hf : f ≠ 0) : ∃ m, GaussExact f m := by
  classical
  let P := fun m => ∃ i, f.coeff i ≠ 0 ∧ (f.coeff i).valuation = m
  have hn : ∃ m, P m := ⟨_,f.natDegree,by
    rw [← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hf,rfl⟩
  exact ⟨Nat.find hn, fun i hi => Nat.find_min' hn ⟨i,hi,rfl⟩,Nat.find_spec hn⟩

theorem scaled_ne (A : Matrix I I O) (s : ℕ) :
    A.charpoly.comp (C ((p : O)^s) * X) ≠ 0 := by
  have h := A.charpoly_monic
  intro he
  have hc := congrArg (fun f : O[X] => f.coeff A.charpoly.natDegree) he
  rw [comp_C_mul_X_coeff, ← leadingCoeff,h.leadingCoeff, one_mul, coeff_zero] at hc
  exact pow_ne_zero _ (pow_ne_zero _ (NeZero.ne _)) hc

theorem height_exists (A : Matrix I I O) (s : ℕ) : ∃ z, Height A s z := by
  obtain ⟨m,hm⟩ := gauss_exists _ (scaled_ne A s)
  exact ⟨_,height_of_scaled A s m hm⟩

theorem unique {A : Matrix I I O} (hx : Height A s x) (hy : Height A s y) : x=y := by
  obtain ⟨lx,i,hi,ei⟩ := hx
  obtain ⟨ly,j,hj,ej⟩ := hy
  exact le_antisymm (ei ▸ ly i hi) (ej ▸ lx j hj)

theorem nonneg {A : Matrix I I O} (hx : Height A s x) : 0 ≤ x := by
  have h : A.charpolyRev.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,eval_charpolyRev]
  simpa [h,Connecting.unit_valuation (isUnit_one : IsUnit (1 : O))] using hx.1 0
    (by rw [h]; exact one_ne_zero)

def Cost (e : I → ℕ) (s : ℕ) : ℕ := ∑ i, (s-e i)

def RowsAt (A : Matrix I I O) (e : I → ℕ) : Prop := ∀ i j, (p : O)^e i ∣ A i j

theorem rows_det {A : Matrix I I O} {e : I → ℕ} (ha : RowsAt A e) :
    (p : O)^(∑ i, e i) ∣ A.det := by
  choose u hu using ha
  have he : A = diagonal (fun i => (p : O)^e i) * Matrix.of u := by
    ext i j
    rw [diagonal_mul, of_apply, hu]
  rw [he, det_mul, det_diagonal, prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

omit [DecidableEq I] in
theorem cost_sum (e : I → ℕ) (s : ℕ) (t : Finset I) :
    t.card*s ≤ (∑ i : t, e i.val) + Cost e s := by
  calc
    _ = ∑ _ : t, s := by simp
    _ ≤ ∑ i : t, (e i.val + (s-e i.val)) := sum_le_sum fun i _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply Nat.add_le_add_left
      refine le_trans (le_of_eq (sum_attach t (fun i => s-e i))) ?_
      exact sum_le_sum_of_subset (subset_univ t)

theorem coefficient_bound {A : Matrix I I O} {e : I → ℕ} (ha : RowsAt A e)
    (s j : ℕ) : (p : O)^(j*s - Cost e s) ∣ A.charpolyRev.coeff j := by
  have he : A.charpolyRev = det (1 + (X : O[X]) • (-A).map C) := by
    rw [charpolyRev, Matrix.map_neg C (map_neg C), smul_neg, sub_eq_add_neg]
  rw [he, coeff_det_one_add_X_smul_eq_sum_minors]
  apply dvd_sum
  intro t ht
  have hc := (mem_powersetCard.mp ht).2
  have hu := cost_sum e s t
  rw [hc] at hu
  exact (pow_dvd_pow _ (Nat.sub_le_iff_le_add.mpr hu)).trans
    (rows_det (e := fun i : t => e i.val) (fun i l => dvd_neg.mpr (ha _ _)))

theorem row_upper {A : Matrix I I O} {e : I → ℕ} (ha : RowsAt A e)
    (hx : Height A s x) : x ≤ Cost e s := by
  obtain ⟨j,hj,he⟩ := hx.2
  have hv := (dvd_iff hj _).mp (coefficient_bound ha s j)
  omega

theorem dim_upper {A : Matrix I I O} (hx : Height A s x) :
    x ≤ (Fintype.card I : ℤ)*s := by
  have ha : RowsAt A (fun _ => 0) := fun _ _ => by simp
  simpa [Cost] using row_upper ha hx

end PaperLean.Radius
