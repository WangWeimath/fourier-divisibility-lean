module

public import PaperLean.TwistLimit
public import PaperLean.SymbolBounds

/-!
# The explicit quadratic block in low degree

Each summand in the fixed family acquires the Legendre symbol
of the bottom right entry of its own matrix. The block of degree
less than h is independent of the varying weight.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix LocalMatrix Radius Truncation Family

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]


variable {m h : ℕ} {x y : ℤ}
local notation "π" => (PadicInt.toZModPow (p := p) m)

namespace Setup

variable (u : Setup L p) {I : Type} [DecidableEq I]
variable (b : Frame (L*p) I) (χ : ZMod L →* ℤ_[p])

/-- The low block in the quadratic limiting weight h+1. -/
def twistBlock (h : ℕ) : Matrix (Rect I h) (Rect I h) O :=
  Matrix.of fun i j =>
    ∑ a : K, ∑ l ∈ (u.weights b i.1 a).support,
      chi (((l.2.mat * u.sigma a) 1 1 : ℤ) : K) *
        u.summand b χ i.1 j.1 a l (h-1) i.2.val j.2.val

theorem twist_congr (hp3 : 3 ≤ p) (hh : 0 < h) (hk : h ≤ κ)
    (hm : p^m ∣ κ+1-h) (hb : (κ+1-h) % (p-1) = (p-1)/2) :
    (u.twistBlock b χ h).map π = ((u.family b χ).window κ h).map π := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,twistBlock,Matrix.of_apply,window,family,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  have hj := j.2.isLt
  have he := (u.good a l.2).twisted_action hp3 hm hb (κ := h-1)
    (j := j.2.val) (by omega) i.2.val
  rw [show h-1+(κ+1-h)=κ by omega] at he
  simp only [Matrix.map_apply, Int.coe_castRingHom, map_intCast,map_mul] at he
  simp only [summand,map_mul,Int.coe_castRingHom,he]
  rw [mul_left_comm]

variable (g : Frame L (Fin r))

theorem twist_shift (hp3 : 3 ≤ p) (hh : 0 < h)
    (hw : p^shiftExponent p r h s ∣ κ+1-h)
    (hm : p^lowPrecision (Place p r) h s ∣ κ+1-h)
    (hb : (κ+1-h) % (p-1) = (p-1)/2)
    (hn : depth ((p+1)*r) h s + 2*h ≤ κ+1)
    (hk : 2*h ≤ κ)
    (hx : Height (u.twistBlock (u.first g) χ h) (s+h) x)
    (hy : OperatorHeight (u.hecke χ (κ-2*h)) s y) :
    OperatorHeight (u.hecke χ κ) (s+h) (x+y) := by
  rw [u.family_height (u.first g)] at hy ⊢
  unfold shiftExponent at hw
  rw [← card_place p r] at hw hn
  refine (u.family (u.first g) χ).window_shift hw hn hk ?_ hy
  exact Radius.close (m := lowPrecision (Place p r) h s) le_rfl
    (rev_eq (u.twist_congr (u.first g) χ hp3 hh (by omega) hm hb)) hx

end Setup

end PaperLean.Symbols
