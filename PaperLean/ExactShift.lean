module

public import PaperLean.LowStability
public import PaperLean.SymbolBounds

/-!
# The exact weight shift at finite precision

The base weight is h+1 and the polynomial index is h-1. On the
integral branch the low block gives the full operator in that
weight, up to a congruence that suffices at the chosen radius.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open LocalMatrix Radius Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]

variable {h : ℕ} {x y : ℤ}

open Family

namespace Setup

variable (u : Setup L p) (b : Frame L (Fin r)) (χ : ZMod L →* ℤ_[p])

include b in
theorem exact_shift (hh : 0 < h)
    (hw : p^shiftExponent p r h s ∣ κ+1-h)
    (hm : (p-1)*p^lowPrecision (Place p r) h s ∣ κ+1-h)
    (hn : depth ((p+1)*r) h s + 2*h ≤ κ+1)
    (hk : 2*h ≤ κ)
    (hx : OperatorHeight (u.hecke χ (h-1)) (s+h) x)
    (hy : OperatorHeight (u.hecke χ (κ-2*h)) s y) :
    OperatorHeight (u.hecke χ κ) (s+h) (x+y) := by
  rw [u.family_height (u.first b), Nat.sub_add_cancel hh] at hx
  rw [u.family_height (u.first b)] at hy ⊢
  unfold shiftExponent at hw
  rw [← card_place p r] at hw hn
  exact (u.family (u.first b) χ).exact_shift hh hw hm hn hk hx hy

end Setup

end PaperLean.Symbols
