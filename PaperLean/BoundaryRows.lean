module

public import PaperLean.CutoffSums
public import PaperLean.Model

/-!
# The boundary rows in the truncated determinant

At degrees n and n+1, a nonzero row may read a coefficient of the first
shift on one copy of the projective line. We state these formulas on
arbitrary inputs and deduce the two kernel tests in Appendices A.4 and B.2.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Truncation

open Coordinates Polynomial Finset Matrix

variable {p d r n : ℕ} [Fact p.Prime] {I J H : Type*}
  {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
local notation "K" => ZMod p

/-- The polynomial multiplying the first shift on copy a. A finite point
omits the diagonal term. At infinity the coefficient order is reversed. -/
def shiftPolynomial (c : Chart F d r n) (a : Fin r) (label : Option K) (x : I → K) : K[X] :=
  match label with
  | some z => ∑ b ∈ univ.erase z,
      C ((b-z)⁻¹^(d+1)) * poly (fun i => (c.source x (a,i)).1 b)
  | none => ∑ b : K, C b * poly (fun i : Fin n => (c.source x (a,i.rev)).1 b)

/-- All parameters of a row are fixed independently of its input. The
zero row requires no bound on the exponent d. -/
def ShiftRow (c : Chart F d r n) (row : (I → K) → K) : Prop :=
  row = 0 ∨ (0 < d ∧ d+1 < p-1 ∧
    ∃ (a : Fin r) (label : Option K) (m : ℕ) (u : K),
      ∀ x, row x = u * (shiftPolynomial c a label x).coeff m)

variable {c : Chart F d r n}

theorem shiftPolynomial_zero (hd : 0 < d) (hlt : d+1 < p-1)
    (a : Fin r) (label : Option K) {x : I → K} (hx : x ∈ F.ker) :
    shiftPolynomial c a label x = 0 := by
  have h := Graded.cutoff_first_shift hd hlt (fun i => c.source x (a,i))
    (fun i => (c.toPointKernel ⟨x,hx⟩ (a,i)).property)
  cases label with
  | none => exact (h 0).2
  | some z => exact (h z).1

theorem ShiftRow.zero_on_kernel {row : (I → K) → K} (hr : ShiftRow c row)
    {x : I → K} (hx : x ∈ F.ker) : row x = 0 := by
  rcases hr with rfl | ⟨hd,hlt,a,label,m,u,he⟩
  · rfl
  · rw [he, shiftPolynomial_zero hd hlt a label hx, coeff_zero, mul_zero]

local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "Ω" => ((I ⊕ J) ⊕ H)
local notation "lo" => (fun i : I => (Sum.inl (Sum.inl i) : Ω))
local notation "mid" => (fun j : J => (Sum.inl (Sum.inr j) : Ω))
local notation "hi" => (fun h : H => (Sum.inr h : Ω))

variable [Fintype I] {V : Matrix ((I ⊕ J) ⊕ H) ((I ⊕ J) ⊕ H) ℤ_[p]}
  {e : ((I ⊕ J) ⊕ H) → ℕ}

/-- The reduced rows with low columns at degrees n and n+1. -/
structure BoundaryRows (V : Matrix Ω Ω ℤ_[p]) (e : Ω → ℕ) (c : Chart F d r n) : Prop where
  middle : ∀ j, ShiftRow c (fun x => ((V.submatrix mid lo).map ρ *ᵥ x) j)
  next : ∀ h, e (hi h) = n+1 → ShiftRow c (fun x => ((V.submatrix hi lo).map ρ *ᵥ x) h)

/-- When both degrees precede the first shift P, entrywise vanishing
suffices even in the exceptional range d+1 ≥ p-1. -/
theorem BoundaryRows.of_before_shift {P : ℕ} (he : DegreeRanges e n) (hn : n+1 < P)
    (hv : ∀ z, n ≤ e z → e z < P → ∀ i, ρ (V z (lo i)) = 0) :
    BoundaryRows V e c := by
  constructor
  · intro j
    left
    funext x
    have h := hv (mid j) (he.atCut j).ge (by rw [he.atCut]; omega)
    simp [mulVec, dotProduct, h]
  · intro a ha
    left
    funext x
    have h := hv (hi a) (by omega) (by omega)
    simp [mulVec, dotProduct, h]

/-- The first-shift formulas give both kernel tests, leaving only the
separate transpose or divisibility condition at the cutoff. -/
theorem BoundaryRows.rowTests (rows : BoundaryRows V e c) (ht : CutoffTest V e n) :
    RowTests V e n F where
  middle _ hx := funext fun j => (rows.middle j).zero_on_kernel hx
  next _ hx h hh := (rows.next h hh).zero_on_kernel hx
  cutoff := ht

end PaperLean.Truncation
