module

public import PaperLean.Transport
public import PaperLean.MonomialTests
public import PaperLean.Symmetry
public import PaperLean.BoundaryRows
public import PaperLean.Canonical
public import PaperLean.Multiplicity

/-!
# Height formulas from local matrix data

The low indices are triples consisting of a copy, a degree and a point.
The other indices record the cutoff row and the strictly higher rows.
In both results the change of basis, the comparison of the low block
and the tests at the cutoff are the inputs to the calculation.
-/

@[expose] public section
noncomputable section

namespace PaperLean.LocalResults

open Matrix Truncation Connecting Coordinates
variable {p : ℕ} [hp : Fact p.Prime] {r a t κ : ℕ}
  {J H : Type*} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
  {h : H → ℕ}

local notation "N" => (p*p^a-t+1)
local notation "L" => Untwisted.Ix p r N
local notation "Ω" => ((L ⊕ J) ⊕ H)
local notation "lo" => (fun i : L => (Sum.inl (Sum.inl i) : Ω))
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

/-- Smith form of a low block congruent to the explicit integral model.
The diagonal has exactly 2rn entries equal to p and all others equal to 1. -/
theorem untwisted_smith {A : Untwisted.Square p r N}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (low : A.map ρ₂ = (Untwisted.canonical p r N a).map ρ₂) :
    ∃ (S : Finset L) (P Q : Untwisted.Square p r N), S.card = 2*r*N ∧
      IsUnit P.det ∧ IsUnit Q.det ∧ A * P = Q * diagP p S := by
  let data := (Untwisted.canonical_law p r N a).expansion hp5 htq
  exact (AppendixA.elementary_divisors hp5 ht htq (data.transport low)).1

/-- For the untwisted calculation it suffices to compare the low block
entry by entry modulo p² with the explicit Taylor matrix. -/
theorem untwisted_height {U B V : Matrix Ω Ω ℤ_[p]}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (act : PolynomialAction B (degrees p r N J h) κ)
    (weight : p ∣ κ-(N-1)) (unit : IsUnit B.det)
    (eqn : B * U = diagonal (fun i => (p : ℤ_[p])^(degrees p r N J h i)) * V)
    (low : (V.submatrix lo lo).map ρ₂ = (Untwisted.canonical p r N a).map ρ₂)
    (rows : RowTests V (degrees p r N J h) N
      ((Untwisted.canonical p r N a).map ρ).mulVecLin) :
    Height U N ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) := by
  let data := (Untwisted.canonical_law p r N a).expansion hp5 htq
  exact (basis_of_action act weight unit eqn).untwisted_area hp5 ht htq
    (data.transport low) rows

/-- Reduced quadratic coordinates constructed from the Taylor equations. -/
def quadraticChart {A : Untwisted.Square p r N}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (redRows : TaylorAction A (a+1) ((p-1)/2)) :
    Chart (A.map ρ).mulVecLin ((p+1)/2) r N := by
  have hodd := hp.out.eq_two_or_odd
  have hP : 0 < p*p^a := Nat.mul_pos hp.out.pos (pow_pos hp.out.pos a)
  exact redRows.chart (by rw [pow_succ']; omega) (by omega) (Or.inr (by omega))

/-- Smith form, determinant and scaled inverse of the quadratic low block.
The two input comparisons only concern rows of degree less than n. -/
theorem quadratic_smith {A : Untwisted.Square p r N}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (redRows : TaylorAction A (a+1) ((p-1)/2))
    (tests : Twisted.MonomialTests (A.map ρ₂) (quadraticChart hp5 ht redRows)
      (by omega) (by omega) a) :
    (∃ (S : Finset L) (P Q : Untwisted.Square p r N), S.card = r*((p+1)/2+1)*N ∧
      IsUnit P.det ∧ IsUnit Q.det ∧ A * P = Q * diagP p S) ∧
    A.det ≠ 0 ∧ A.det.valuation = r*((p+1)/2+1)*N ∧
    ∃ B : Untwisted.Square p r N, B.map (algebraMap ℤ_[p] ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹ := by
  have mom := (Twisted.monomial_iff (presents_map A)).mp tests
  let hn := Twisted.length_bound hp5 htq
  let data := Twisted.expansion hp5 (by omega) (by omega) ht htq
    (presents_map A) (quadraticChart hp5 ht redRows) hn (mom.comparison hn)
  have hi := AppendixB.expansion_injective hp5 (by omega) (by omega) ht htq data
  rw [← AppendixB.dimension hp5 ht htq, ← data.input.finrank_eq]
  exact ⟨diagonalize (presents_map A) hi, (det_valuation (presents_map A) hi).1,
    (det_valuation (presents_map A) hi).2, integral_p_inv (presents_map A) hi⟩

/-- Quadratic height in the range D = P. The low-block comparison uses
only the reduced action and monomial tests modulo p². -/
theorem quadratic_height {U B V : Matrix Ω Ω ℤ_[p]}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (act : PolynomialAction B (degrees p r N J h) κ)
    (weight : p ∣ κ-(N-1)) (unit : IsUnit B.det)
    (eqn : B * U = diagonal (fun i => (p : ℤ_[p])^(degrees p r N J h i)) * V)
    (redRows : TaylorAction (V.submatrix lo lo) (a+1) ((p-1)/2))
    (tests : Twisted.MonomialTests ((V.submatrix lo lo).map ρ₂)
      (quadraticChart hp5 ht redRows) (by omega) (by omega) a)
    (rows : RowTests V (degrees p r N J h) N ((V.submatrix lo lo).map ρ).mulVecLin) :
    Height U N ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(r*((p+1)/2+1)*N)) := by
  have mom := (Twisted.monomial_iff (presents_map (V.submatrix lo lo))).mp tests
  let data := Twisted.expansion hp5 (by omega) (by omega) ht htq
    (presents_map (V.submatrix lo lo)) (quadraticChart hp5 ht redRows)
    (Twisted.length_bound hp5 htq) (mom.comparison (Twisted.length_bound hp5 htq))
  exact (basis_of_action act weight unit eqn).quadratic_area hp5 ht htq data rows

end PaperLean.LocalResults
