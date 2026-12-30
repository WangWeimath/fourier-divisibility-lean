module

public import PaperLean.SymbolMatrix
public import PaperLean.FiveCoset

/-!
# Ordering the complete coefficient spaces

At a power cutoff the three blocks have degrees below, at and
above n. At the exceptional cutoff they are the two ranges below
and at or above n. Both orders enumerate every monomial once.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {L r n κ : ℕ}

set_option synthInstance.maxSize 1024

abbrev Place (p r : ℕ) := Fin r × Option (ZMod p)

def weightOrder (p r : ℕ) [Fact p.Prime] (hn : n ≤ κ) :
    Order (WeightIndex p r n κ) (Place p r) κ where
  toFun i :=
    let x := address n (fun z : Place p r × Fin (κ-n) => z.2.val)
      (id : Place p r → Place p r) Prod.fst i
    ((x.1,x.2.2),⟨weightDegree p r n κ i,by
      rcases i with (i|i)|i <;> simp only [weightDegree, Truncation.degrees] <;> omega⟩)
  invFun x := if h : x.2.val < n then .inl (.inl (x.1.1,⟨x.2.val,h⟩,x.1.2))
    else if he : x.2.val = n then .inl (.inr x.1)
    else .inr (x.1,⟨x.2.val-(n+1),by omega⟩)
  left_inv i := by
    rcases i with (⟨i,j,c⟩|x)|⟨x,j⟩
    · simp [address, weightDegree, Truncation.degrees]
    · simp [address, weightDegree, Truncation.degrees]
    · simp [address, weightDegree, Truncation.degrees, show ¬n+1+j.val < n by omega,
        show n+1+j.val ≠ n by omega]
  right_inv x := by
    rcases x with ⟨⟨i,c⟩,j⟩
    dsimp only
    split
    · rfl
    · split
      · simp [address, weightDegree, Truncation.degrees, Fin.ext_iff]; omega
      · simp [address, weightDegree, Truncation.degrees, Fin.ext_iff]; omega

variable {p : ℕ} [Fact p.Prime]
theorem weight_values (u : Setup L p) (b : Frame L (Fin r)) (hn : n ≤ κ)
    (χ : ZMod L →* ℤ_[p]) :
    u.basisChange b (weightOrder p r hn) χ * u.matrix b (weightOrder p r hn) χ =
      values (p := p) (r := r) n κ (fun z : Place p r × Fin (κ-n) => z.2.val)
        id Prod.fst u.padic u.inverse := by
  apply Matrix.ext
  intro i j
  rw [Setup.equation_values]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> rfl

section Five
open Five.System
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def exceptionalOrder (r : ℕ) (hn : n ≤ κ) :
    Order (Full r n κ) (Place 5 r) κ where
  toFun i := (copyPoint i,⟨degree r n (κ+1-n) i,by
    rcases i with i|i <;> simp only [degree, Five.Integral.degreeAt,
      Sum.elim_inl, Sum.elim_inr, indexDegree] <;> omega⟩)
  invFun x := if h : x.2.val < n then .inl ⟨x.1.1,⟨x.2.val,h⟩,x.1.2⟩
    else .inr ⟨x.1.1,⟨x.2.val-n,by omega⟩,x.1.2⟩
  left_inv i := by
    rcases i with ⟨u,j,c⟩|⟨u,j,c⟩ <;>
      simp [degree, Five.Integral.degreeAt, indexDegree, copyPoint]
  right_inv x := by
    rcases x with ⟨⟨i,c⟩,j⟩
    dsimp only
    split
    · rfl
    · simp [degree, Five.Integral.degreeAt, indexDegree, copyPoint, Fin.ext_iff]; omega

theorem exceptional_values (u : Setup L 5) (b : Frame L (Fin r)) (hn : n ≤ κ)
    (χ : ZMod L →* ℤ_[5]) :
    u.basisChange b (exceptionalOrder r hn) χ * u.matrix b (exceptionalOrder r hn) χ =
      onCopies r n (κ+1-n) (valueEntry κ u.padic u.inverse) := by
  apply Matrix.ext
  intro i j
  rw [Setup.equation_values]
  rfl

end Five

end PaperLean.Symbols
