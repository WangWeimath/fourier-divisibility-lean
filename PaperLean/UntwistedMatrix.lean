module

public import PaperLean.FiniteEntry
public import PaperLean.InfinityEntry
public import PaperLean.LocalResults

/-!
# The actual untwisted low block

The matrix T is given by the coefficients in equation local. Its entries
are compared to the integral Taylor matrix before invoking the general
theorems on elementary divisors. No row or moment comparison is assumed.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix Polynomial Untwisted Connecting
variable {p : ℕ} [hp : Fact p.Prime] {r a n t : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
local notation "N" => (p*p^a-t+1)

/-- Equation local at the output point infinity. -/
theorem canonical_last_row (hp5 : 5 ≤ p) (hn : n ≤ p^(a+1)) (ht : n-1+t = p^(a+1))
    (α β : Fin r) (i j : Fin n) (b : K) :
    canonical p r n a (α,i,none) (β,j,some b) = T p r n t (α,i,none) (β,j,some b) := by
  have hh := infinity_action a (Pi.single (β,j,some b) 1) α i
  rw [mulVec_single_one] at hh
  change canonical p r n a (α,i,none) (β,j,some b) = _ at hh
  rw [hh, T, block, of_apply]
  by_cases ha : α = β
  · simp only [infinityPolynomial, LinearMap.coe_mk, AddHom.coe_mk, H_single, ha,
      true_and, Option.some.injEq, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, divByMonicHom_apply, entry, one_mul]
    rw [infinity_entry hp5 hn j.isLt i.isLt, show p^(a+1)-(n-1-j.val) = t+j.val by omega]
  · simp [ha, H_single, infinityPolynomial]

/-- Compare all three types of entries, including the diagonal zeros. -/
theorem block_congr (hp5 : 5 ≤ p) (hn : n ≤ p^(a+1)) (ht : n-1+t = p^(a+1)) (r : ℕ) :
    (T p r n t).map ρ₂ = (canonical p r n a).map ρ₂ := by
  apply Matrix.ext
  rintro ⟨α,i,c⟩ ⟨β,j,b⟩
  rw [Matrix.map_apply, Matrix.map_apply]
  symm
  cases b with
  | none => exact congrArg ρ₂ (canonical_last_column (t := t) a α β i j c)
  | some b =>
    cases c with
    | none => rw [canonical_last_row hp5 hn ht]
    | some c => exact canonical_finite_entry a hn ht α β i j c b

omit hp in
theorem lengths (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) :
    N ≤ p^(a+1) ∧ N-1+t = p^(a+1) := by
  have hh := Nat.mul_le_mul_right (p^a) (show 1 ≤ p by omega)
  rw [one_mul] at hh
  rw [pow_succ']
  omega

/-- The comparison at the lengths in Appendix A. -/
theorem T_congr (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (r : ℕ) :
    (T p r N t).map ρ₂ = (canonical p r N a).map ρ₂ :=
  block_congr hp5 (lengths hp5 ht htq).1 (lengths hp5 ht htq).2 r

/-- Elementary divisors of the matrix of equation local in the original
basis. Both changes of basis are integral and unimodular. -/
theorem T_smith (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (r : ℕ) :
    ∃ (S : Finset (Ix p r N)) (P Q : Square p r N), S.card = 2*r*N ∧
      IsUnit P.det ∧ IsUnit Q.det ∧ T p r N t * P = Q * diagP p S :=
  LocalResults.untwisted_smith hp5 ht htq (T_congr hp5 ht htq r)

/-- Determinant valuation and integrality of the scaled inverse for T. -/
theorem T_valuation (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (r : ℕ) :
    let A := T p r N t
    A.det ≠ 0 ∧ A.det.valuation = 2*r*N ∧
    ∃ B : Square p r N, B.map (algebraMap R ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap R ℚ_[p]))⁻¹ :=
  valuation_of_congr hp5 ht htq (canonical_law p r N a) (T_congr hp5 ht htq r)

end PaperLean.LocalMatrix
