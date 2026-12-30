module

public import PaperLean.QuadraticBlock
public import PaperLean.TerminalRows
public import PaperLean.LocalSymmetry

/-!
# A single entry comparison through the first two boundary rows

Order the indices by degrees below, at and above n. The remaining
labels record the copy and the point of the projective line. Only
rows through n+1 and columns through n occur in the comparison.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix Truncation
open Untwisted (Ix)
variable {p : ℕ} [Fact p.Prime] {r n t : ℕ} {J H : Type*}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
local notation "L" => Ix p r n
local notation "Ω" => ((L ⊕ J) ⊕ H)
local notation "lo" => (fun i : L => (Sum.inl (Sum.inl i) : Ω))
local notation "mid" => (fun j : J => (Sum.inl (Sum.inr j) : Ω))
local notation "hi" => (fun j : H => (Sum.inr j : Ω))

/-- Index in the original local matrix before the partition at n. -/
def address (n : ℕ) (h : H → ℕ) (m : J → Fin r × Option K)
    (l : H → Fin r × Option K) : ((Ix p r n ⊕ J) ⊕ H) → Fin r × Symmetry.Index p
  | .inl (.inl i) => (i.1,i.2.1.val,i.2.2)
  | .inl (.inr j) => ((m j).1,n,(m j).2)
  | .inr i => ((l i).1,n+1+h i,(l i).2)

/-- Entrywise claim needed from equation local or equation model.
No conditions on the unused high columns are imposed. -/
def Agreement (V : Matrix Ω Ω R) (h : H → ℕ) (m : J → Fin r × Option K)
    (l : H → Fin r × Option K) (u χ : K → R) (t : ℕ) : Prop :=
  ∀ i j, degrees p r n J h i ≤ n+1 → degrees p r n J h j ≤ n →
    let x := address n h m l i
    let y := address n h m l j
    ρ₂ (V i j) = if x.1 = y.1 then ρ₂ (entry u χ t x.2 y.2) else 0

variable {V : Matrix ((Ix p r n ⊕ J) ⊕ H) ((Ix p r n ⊕ J) ⊕ H) ℤ_[p]}
  {h : H → ℕ} {m : J → Fin r × Option (ZMod p)} {l : H → Fin r × Option (ZMod p)}
  {u χ : ZMod p → ℤ_[p]}

theorem Agreement.low (v : Agreement V h m l u χ t) :
    (V.submatrix lo lo).map ρ₂ = (block u χ t r n).map ρ₂ := by
  apply Matrix.ext
  intro i j
  have he := v (lo i) (lo j) (by simp [degrees]; omega) (by simp [degrees])
  simp only [Matrix.map_apply, submatrix_apply, block, of_apply, apply_ite ρ₂, map_zero]
  exact he

theorem Agreement.middle (v : Agreement V h m l u χ t) :
    RowComparison (V.submatrix mid lo) u χ t n := by
  intro j
  exact ⟨(m j).1,(m j).2,fun i =>
    v (mid j) (lo i) (by simp [degrees]) (by simp [degrees])⟩

theorem Agreement.next (v : Agreement V h m l u χ t) (j : H)
    (hj : degrees p r n J h (hi j) = n+1) :
    ∃ α : Fin r, ∃ z : Option K, ∀ i : L,
      ρ₂ (V (hi j) (lo i)) =
        if α=i.1 then ρ₂ (entry u χ t (n+1,z) (i.2.1.val,i.2.2)) else 0 := by
  refine ⟨(l j).1,(l j).2,fun i => ?_⟩
  have he := v (hi j) (lo i) hj.le (by simp [degrees])
  change n+1+h j = n+1 at hj
  simpa only [address, hj] using he

theorem Agreement.through_cutoff (v : Agreement V h m l u χ t) :
    EntryComparison (V.submatrix Sum.inl Sum.inl) u χ t
      (fun i => address n h m l (.inl i)) (fun i => address n h m l (.inl i)) := by
  intro i j
  apply v
  · cases i <;> simp [degrees]
    omega
  · cases j <;> simp [degrees]

theorem Agreement.symmetry (v : Agreement V h m l u χ 1) (k : ℕ)
    (hu : ∀ b, PadicInt.toZMod (u b) = b) (hc : ∀ b, PadicInt.toZMod (χ b) = b^k) :
    CutoffTest V (degrees p r n J h) n :=
  symmetry_cutoff V _ n k _ hu hc v.through_cutoff

/-- The finite matrix obtained by using the local entries in every
degree. This also provides a concrete instance of the comparison. -/
def full (n : ℕ) (h : H → ℕ) (m : J → Fin r × Option K) (l : H → Fin r × Option K)
    (u χ : K → R) (t : ℕ) :
    Matrix ((Ix p r n ⊕ J) ⊕ H) ((Ix p r n ⊕ J) ⊕ H) R :=
  Matrix.of fun i j =>
    let x := address n h m l i
    let y := address n h m l j
    if x.1 = y.1 then entry u χ t x.2 y.2 else 0

theorem full_agreement (n : ℕ) (h : H → ℕ) (m : J → Fin r × Option K)
    (l : H → Fin r × Option K) (u χ : K → R) (t : ℕ) :
    Agreement (full n h m l u χ t) h m l u χ t := by
  intro i j _ _
  simp only [full, of_apply, apply_ite ρ₂, map_zero]

end PaperLean.LocalMatrix
