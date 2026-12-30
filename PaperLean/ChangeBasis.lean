module

public import PaperLean.Model
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Divisibility of the polynomial change of basis

Equation changeB in Appendix A uses precision 2. The same proof works up
to precision p, including precision 4 in Appendix B. The index i is the
output degree, j the input degree and κ the largest polynomial degree.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Truncation
open Polynomial Finset Matrix

variable {p : ℕ} [hp : Fact p.Prime] {κ i j n s : ℕ}
local notation "R" => ℤ_[p]

/-- One entry of the weight κ action on the monomial X^j. -/
def actionEntry (a b c d : R) (κ i j : ℕ) : R :=
  (((C a * X + C b)^j) * (C c * X + C d)^(κ-j)).coeff i

private theorem affine_coeff (a b : R) (k l : ℕ) :
    ((C a * X + C b)^k).coeff l = (b^(k-l) * (k.choose l : R)) * a^l := by
  have he : (C a * X + C b)^k = ((X + C b)^k).comp (C a * X) := by
    rw [pow_comp, add_comp, X_comp, C_comp]
  rw [he, comp_C_mul_X_coeff, coeff_X_add_C_pow]

private theorem entry_dvd {a b c d : R}
    (h : ∀ l, i ≤ j+l → (p : R)^s ∣ ((κ-j).choose l : R) * c^l) :
    (p : R)^s ∣ actionEntry a b c d κ i j := by
  rw [actionEntry, coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨u,l⟩ hu
  have hul : u+l = i := mem_antidiagonal.mp hu
  simp only [affine_coeff]
  by_cases ht : j < u
  · simp [Nat.choose_eq_zero_of_lt ht]
  rw [mul_assoc (d^_)]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h l (by omega)) _) _

/-- An entry below the diagonal gains at least the distance in degree. -/
theorem triangular_entry (a b c d : R) (hc : (p : R) ∣ c) (κ i j : ℕ) :
    (p : R)^(i-j) ∣ actionEntry a b c d κ i j := by
  apply entry_dvd
  intro l hl
  exact dvd_mul_of_dvd_right
    ((pow_dvd_pow (p : R) (show i-j ≤ l by omega)).trans (pow_dvd_pow_of_dvd hc _)) _

private theorem factor_desc {N k l : ℕ} (hk : k < l) : N-k ∣ N.descFactorial l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : l = k
    · rw [h]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

/-- The numerator of the binomial coefficient meets κ-(n-1).
The factorial is prime to p when l < p. -/
theorem crossing_choose (hj : j < n) (hk : p^s ∣ κ-(n-1)) {l : ℕ}
    (hl : n ≤ j+l) (hlp : l < p) : p^s ∣ (κ-j).choose l := by
  apply ((hp.out.coprime_factorial_of_lt hlp).pow_left s).dvd_of_dvd_mul_left
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have hd := factor_desc (N := κ-j) (k := n-1-j) (l := l) (by omega)
  rw [show κ-j-(n-1-j) = κ-(n-1) by omega] at hd
  exact hk.trans hd

/-- Extra divisibility at the cutoff, including the higher precision used
at the exceptional prime. -/
theorem crossing_entry (a b c d : R) (hc : (p : R) ∣ c)
    (hj : j < n) (hi : n ≤ i) (hk : p^s ∣ κ-(n-1)) (hs : s < p) :
    (p : R)^(s+1) ∣ actionEntry a b c d κ i j := by
  apply entry_dvd
  intro l hl
  by_cases h : s+1 ≤ l
  · exact dvd_mul_of_dvd_right
      ((pow_dvd_pow (p : R) h).trans (pow_dvd_pow_of_dvd hc _)) _
  have hb : (p : R)^s ∣ ((κ-j).choose l : R) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_dvd_cast (crossing_choose hj hk (by omega) (by omega))
  rw [pow_succ]
  exact mul_dvd_mul hb (hc.trans (dvd_pow_self _ (by omega)))

/-- A summand of a group-ring action. The coefficient includes any
character factor or row sign. Only c divisible by p is used here. -/
structure Summand (p : ℕ) [Fact p.Prime] where
  coefficient : ℤ_[p]
  a : ℤ_[p]
  b : ℤ_[p]
  c : ℤ_[p]
  d : ℤ_[p]
  lower : (p : ℤ_[p]) ∣ c

/-- The number of terms may vary with the entry and may be zero. -/
def PolynomialAction {α : Type*} (B : Matrix α α R) (e : α → ℕ) (κ : ℕ) : Prop :=
  ∀ i j, ∃ (m : ℕ) (g : Fin m → Summand p),
    B i j = ∑ t, (g t).coefficient *
      actionEntry (g t).a (g t).b (g t).c (g t).d κ (e i) (e j)

section
variable {α : Type*} {M : Matrix α α ℤ_[p]} {e : α → ℕ}

theorem PolynomialAction.triangular (h : PolynomialAction M e κ) (u v : α)
    (hvu : e v < e u) : (p : R) ∣ M u v := by
  obtain ⟨m,g,hg⟩ := h u v
  rw [hg]
  apply Finset.dvd_sum
  intro t _
  exact dvd_mul_of_dvd_right
    ((dvd_pow_self _ (Nat.sub_pos_of_lt hvu).ne').trans
      (triangular_entry _ _ _ _ (g t).lower _ _ _)) _

theorem PolynomialAction.crossing (h : PolynomialAction M e κ)
    (hk : p^s ∣ κ-(n-1)) (hs : s < p) (u v : α) (hu : n ≤ e u) (hv : e v < n) :
    (p : R)^(s+1) ∣ M u v := by
  obtain ⟨m,g,hg⟩ := h u v
  rw [hg]
  exact Finset.dvd_sum fun t _ =>
    dvd_mul_of_dvd_right (crossing_entry _ _ _ _ (g t).lower hv hu hk hs) _

end

variable {I J H : Type*}
local notation "Ω" => ((I ⊕ J) ⊕ H)
variable {B : Matrix ((I ⊕ J) ⊕ H) ((I ⊕ J) ⊕ H) ℤ_[p]}
  {e : ((I ⊕ J) ⊕ H) → ℕ}

/-- The lower blocks of equation changeB in the indexing of Appendix A.4. -/
theorem PolynomialAction.lowerBlocks (h : PolynomialAction B e κ)
    (he : DegreeRanges e n) (hk : p ∣ κ-(n-1)) : LowerBlocks B := by
  have hh := h.crossing (s := 1) (n := n) (by simpa using hk) hp.out.one_lt
  exact ⟨fun j i => hh _ _ (he.atCut j).ge (he.below i),
    fun a i => hh _ _ (he.above a).le (he.below i),
    fun a j => h.triangular _ _ ((he.atCut j).trans_lt (he.above a))⟩

/-- Assemble the data for both height theorems directly from a finite
group-ring expression for the basis change. -/
theorem PolynomialAction.basisData [Fintype I] [Fintype J] [Fintype H]
    [DecidableEq I] [DecidableEq J] [DecidableEq H] (h : PolynomialAction B e κ)
    (he : DegreeRanges e n) (hk : p ∣ κ-(n-1))
    {U V : Matrix Ω Ω R} (hb : IsUnit B.det)
    (hu : B * U = diagonal (fun i => (p : R)^e i) * V)
    {r : ℕ} (hm : ∀ j < n, (univ.filter fun i => e i = j).card = (p+1)*r) :
    BasisData U B V e r n :=
  ⟨he,hb,hu,h.lowerBlocks he hk,hm⟩

end PaperLean.Truncation
