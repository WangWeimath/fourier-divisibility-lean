module

public import PaperLean.UntwistedBoundary
public import PaperLean.TwistedBoundary

/-!
# Transport from a local calculation modulo p²

Use the same reduced linear map for two congruent integral matrices. This
keeps the kernel and quotient fixed when transporting a boundary formula
to a different lift of the local operator.
-/

@[expose] public section
noncomputable section
namespace PaperLean

open Matrix Connecting
variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
  {A T : Matrix I I ℤ_[p]} {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
  {d r a t q : ℕ}

local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

theorem Connecting.Presents.congr (hT : Presents T F) (he : A.map ρ₂ = T.map ρ₂) :
    Presents A F := by
  have h : A.map ρ = T.map ρ := by
    apply Matrix.ext
    intro i j
    have h₂ : (p : ℤ_[p])^2 ∣ A i j - T i j := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
        sub_eq_zero]
      exact congrArg (fun M : Matrix I I (ZMod (p^2)) => M i j) he
    rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub, zero_iff_dvd]
    exact (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans h₂
  intro x
  rw [← hT, red_mulVec, red_mulVec, h]

def AppendixA.Expansion.transport {hT : Presents T F} (data : AppendixA.Expansion hT r a t)
    (he : A.map ρ₂ = T.map ρ₂) : AppendixA.Expansion (hT.congr he) r a t where
  input := data.input
  output := data.output
  formula v i := by rw [boundary_congr (hT.congr he) hT he, data.formula]

def AppendixB.Expansion.transport {hT : Presents T F} (data : AppendixB.Expansion hT r d q t)
    (he : A.map ρ₂ = T.map ρ₂) : AppendixB.Expansion (hT.congr he) r d q t where
  input := data.input
  output := data.output
  M := data.M
  first := data.first
  translation := data.translation
  formula v b i ht := by rw [boundary_congr (hT.congr he) hT he, data.formula v b i ht]

/-- A comparison modulo p² suffices even if the input matrix itself has
not been expressed in Taylor coordinates. -/
theorem Untwisted.valuation_of_congr {A T : Untwisted.Square p r (p*p^a-t+1)}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (law : Untwisted.TaylorLaw T a)
    (he : A.map ρ₂ = T.map ρ₂) :
    A.det ≠ 0 ∧ A.det.valuation = 2*r*(p*p^a-t+1) ∧
    ∃ B : Untwisted.Square p r (p*p^a-t+1), B.map (algebraMap ℤ_[p] ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹ :=
  (AppendixA.elementary_divisors hp5 ht htq ((law.expansion hp5 htq).transport he)).2

end PaperLean
