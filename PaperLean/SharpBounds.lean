module

public import PaperLean.SymbolBounds

/-!
# From exact local losses to a uniform linear error

The exceptional radius is one larger than the block size. Its
missing term contributes d to the full triangular loss. The same
inequality then works for the two branches and for a final increase
of radius by a bounded amount.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset Radius Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {h t a : ℕ} {x y : ℤ}

variable {d c m : ℕ}

def TwiceMain (d s : ℕ) : ℤ := ↑d * ↑s * ↑s

def errorFactor (d c : ℕ) := d * (2*c+4)

theorem triangle_twice (d s : ℕ) :
    2 * (↑(d * (s*(s+1)/2)) : ℤ) = TwiceMain d s + ↑d * ↑s := by
  have he : 2 * (d * (s*(s+1)/2)) = d*s*s + d*s := by
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one _)]
    ring
  unfold TwiceMain
  exact_mod_cast he

variable {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] {U : Module.End ℤ_[p] M}

/-- A loss measured against all degrees strictly below the radius. -/
def LocalLoss (U : Module.End O M) (d s : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ 2*d*s ∧ OperatorHeight U s ((↑(d*(s*(s+1)/2)) : ℤ) - m)

theorem LocalLoss.extra (hm : m ≤ 2*d*n)
    (hh : OperatorHeight U (n+1) ((↑(d * ∑ j ∈ range n, (n+1-j)) : ℤ) - m)) :
    LocalLoss U d (n+1) := by
  refine ⟨m+d,by rw [mul_add]; omega,?_⟩
  rw [← triangle, sum_range_succ, Nat.add_sub_cancel_left, mul_add, mul_one,
    Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub]
  exact hh

theorem LocalLoss.lower (hl : LocalLoss U d s) :
    ∃ y : ℤ, OperatorHeight U s y ∧ TwiceMain d s - 4*d*s ≤ 2*y := by
  obtain ⟨m,hm,hh⟩ := hl
  refine ⟨_,hh,?_⟩
  have he : (m : ℤ) ≤ 2 * d * s := by exact_mod_cast hm
  have hz : (0 : ℤ) ≤ ↑d * ↑s := by positivity
  linarith only [he,hz,triangle_twice d s]

/-- At most a linear error, with an explicit coefficient. -/
def Sharp (U : Module.End O M) (d c s : ℕ) : Prop :=
  ∃ x : ℤ, OperatorHeight U s x ∧
    |2*x - TwiceMain d s| ≤ (↑(errorFactor d c) : ℤ)*s

theorem sharp_of_bounds (hx : OperatorHeight U s x)
    (hu : x ≤ (↑(d * (s*(s+1)/2)) : ℤ))
    (hl : TwiceMain d n - 4*d*n ≤ 2*x)
    (hn : n ≤ s) (hs : s ≤ n+c) : Sharp U d c s := by
  refine ⟨x,hx,abs_le.mpr ?_⟩
  have hn' : (n : ℤ) ≤ s := by exact_mod_cast hn
  have hs' : (s : ℤ) ≤ n+c := by exact_mod_cast hs
  have hd : (0 : ℤ) ≤ d := by positivity
  have ha := mul_le_mul_of_nonneg_left (show (s : ℤ)-n ≤ c by omega) hd
  have hb := mul_le_mul_of_nonneg_right ha (show (0 : ℤ) ≤ s+n by positivity)
  have hc := mul_le_mul_of_nonneg_left hn' (show (0 : ℤ) ≤ ↑d * ↑c by positivity)
  have he := mul_le_mul_of_nonneg_left hn' hd
  have hz : (0 : ℤ) ≤ ↑d * ↑s := by positivity
  have hi : (0 : ℤ) ≤ ↑d * ↑c * ↑s := by positivity
  have ht := triangle_twice d s
  unfold errorFactor
  push_cast
  unfold TwiceMain at *
  constructor <;> linarith only [hu,hl,hb,hc,he,hz,hi,ht]


end PaperLean.Symbols
