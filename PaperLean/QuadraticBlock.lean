module

public import PaperLean.TwistedTests
public import PaperLean.TwistedEntries
public import PaperLean.QuadraticWeights

/-!
# The quadratic low block at D = P

At this stage the character is the integer Legendre symbol and the
entries are the original binomial coefficients of the twisted matrix.
Only the prime, the truncation length and the number of copies remain
as parameters. The exceptional choice of radius at five arises later,
in the cutoff rows.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix Connecting Untwisted
variable {p : ℕ} [hp : Fact p.Prime] {r a t : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
local notation "N" => (p*p^a-t+1)
local notation "D" => ((p+1)/2)

theorem Tchi_congr (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (r : ℕ) :
    (Tchi p r N t).map ρ₂ =
      (Twisted.matrix a r N teich weight (-chi (-1 : K))).map ρ₂ :=
  Twisted.matrix_congr hp5 (lengths hp5 ht htq).1 (lengths hp5 ht htq).2 r
    (weights hp5).points_red (weight_sq hp5 a) (weight_zero hp5) rfl

/-- Elementary divisors, determinant and inverse for any lift of the
twisted block specified modulo p². -/
theorem quadratic_of_congr (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    {A : Square p r N} (low : A.map ρ₂ = (Tchi p r N t).map ρ₂) :
    (∃ (S : Finset (Ix p r N)) (P Q : Square p r N), S.card = r*(D+1)*N ∧
      IsUnit P.det ∧ IsUnit Q.det ∧ A * P = Q * diagP p S) ∧
    A.det ≠ 0 ∧ A.det.valuation = r*(D+1)*N ∧
    ∃ B : Square p r N, B.map (algebraMap R ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap R ℚ_[p]))⁻¹ := by
  let he := low.trans (Tchi_congr hp5 ht htq r)
  let data := ((weights hp5).expansion hp5 (by omega) (by omega) ht htq r).transport he
  have hi := AppendixB.expansion_injective hp5 (by omega) (by omega) ht htq data
  have hA := (presents_map _).congr he
  rw [← AppendixB.dimension hp5 ht htq, ← data.input.finrank_eq]
  exact ⟨diagonalize hA hi, (det_valuation hA hi).1,
    (det_valuation hA hi).2, integral_p_inv hA hi⟩

theorem Tchi_smith (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (r : ℕ) :
    ∃ (S : Finset (Ix p r N)) (P Q : Square p r N), S.card = r*(D+1)*N ∧
      IsUnit P.det ∧ IsUnit Q.det ∧ Tchi p r N t * P = Q * diagP p S :=
  (quadratic_of_congr (A := Tchi p r N t) hp5 ht htq rfl).1

theorem Tchi_valuation (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (r : ℕ) :
    let A := Tchi p r N t
    A.det ≠ 0 ∧ A.det.valuation = r*(D+1)*N ∧
    ∃ B : Square p r N, B.map (algebraMap R ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap R ℚ_[p]))⁻¹ :=
  (quadratic_of_congr (A := Tchi p r N t) hp5 ht htq rfl).2

end PaperLean.LocalMatrix
