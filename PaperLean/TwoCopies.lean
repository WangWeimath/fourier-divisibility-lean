module

public import PaperLean.QuadraticSequence

/-!
# Cusp-form heights and the main-text comparison

The argument uses exactly the two-copies inequality from the main
text. A cusp-form height is indexed by the classical weight k and
the radius exponent s. The symbol operator uses κ=k−2.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Filter Finset Radius Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {h t a ε : ℕ} {w : ℤ}
variable {ι : Type*} {l : Filter ι} {J : ι → ℕ}


/-- Parity of the character on a fixed weight branch. -/
def Parity (p : ℕ) [Fact p.Prime] (χ : ZMod L →* ℤ_[p]) (w : ℤ) (ε : ℕ) : Prop :=
  χ (-1) = (-1 : ℤ_[p]) ^ ((w + (↑((p-1)/2*ε) : ℤ)) % 2).toNat

theorem even_weight (hp5 : 5 ≤ p) (χ : ZMod L →* ℤ_[p])
    (hj : Approach p ε l J) (hχ : Parity p χ w ε) :
    ∀ᶠ i in l, χ (-1) = (-1 : O) ^ weightIndex p w ε (J i) := by
  filter_upwards [hj.weight_eq hp5 w] with i he
  rw [Approach.expand hp5] at he
  have ho := hp.out.eq_two_or_odd
  have hm : (p-1)*J i = 2*((p-1)/2 * J i) := by
    rw [← mul_assoc,show 2*((p-1)/2) = p-1 by omega]
  rw [hm] at he
  push_cast at he
  rw [neg_one_pow_eq_pow_mod_two]
  unfold Parity at hχ
  rw [hχ]
  congr 1
  push_cast
  omega

/-- The external input called Lemma twocopies in the main text.
C is a uniform constant. Only weights of the correct parity occur. -/
def TwoCopies (u : Setup L p) (χ : ZMod L →* ℤ_[p]) (F : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ κ s : ℕ, χ (-1) = (-1 : O)^κ → 2*s < κ → ∀ x : ℤ,
    OperatorHeight (u.hecke χ κ) s x →
      0 ≤ (x : ℝ) - 2*F (κ+2) s ∧ (x : ℝ) - 2*F (κ+2) s ≤ C*s

/-- The coefficient c_L, with r=I(L)/6. -/
def leading (p r : ℕ) : ℝ := (↑((p+1)*r) : ℝ)/4

def linearConstant (p r : ℕ) (w : ℤ) (C : ℝ) :=
  (↑(errorFactor ((p+1)*r) (distance w)) : ℝ)/4 + C/2

variable {u : Setup L p} {χ : ZMod L →* ℤ_[p]} {F : ℕ → ℕ → ℝ} {C : ℝ}

theorem TwoCopies.bound (hc : TwoCopies u χ F C)
    (he : χ (-1) = (-1 : O)^κ) (hk : 2*s < κ)
    (hs : Sharp (u.hecke χ κ) ((p+1)*r) (distance w) s) :
    |F (κ+2) s - leading p r * s^2| ≤ linearConstant p r w C * s := by
  obtain ⟨x,hx,hx'⟩ := hs
  obtain ⟨h₁,h₂⟩ := hc.2 κ s he hk x hx
  have h₃ : |2*(x : ℝ) - (↑((p+1)*r) : ℝ) * s * s| ≤
      (↑(errorFactor ((p+1)*r) (distance w)) : ℝ)*s := by
    unfold TwiceMain at hx'
    exact_mod_cast hx'
  have h₄ := mul_nonneg hc.1 (Nat.cast_nonneg (α := ℝ) s)
  unfold leading linearConstant
  rw [abs_le] at h₃ ⊢
  constructor <;> linarith

theorem TwoCopies.eventually (hc : TwoCopies u χ F C)
    (hp5 : 5 ≤ p) (hj : Approach p ε l J) (hχ : Parity p χ w ε)
    (hs : ∀ᶠ i in l, Sharp (u.hecke χ (weightIndex p w ε (J i))) ((p+1)*r) (distance w) s) :
    ∀ᶠ i in l, |F (weightIndex p w ε (J i)+2) s - leading p r * s^2| ≤
      linearConstant p r w C * s := by
  filter_upwards [hs,even_weight hp5 χ hj hχ,(hj.index_large hp5 w).eventually
    (eventually_ge_atTop (2*s+1))] with i hi he hk
  exact hc.bound he hk hi

theorem TwoCopies.upper (hc : TwoCopies u χ F C) (b : Frame L (Fin r))
    (he : χ (-1) = (-1 : O)^κ) (hk : 2*s < κ) :
    F (κ+2) s ≤ leading p r * s^2 + leading p r * s := by
  obtain ⟨x,hx⟩ := u.exists_height b χ κ s
  have h₁ := (hc.2 κ s he hk x hx).1
  have h₂ := u.row_upper b χ hx
  have h₃ : 2*(x : ℝ) ≤ (↑((p+1)*r) : ℝ)*s*s + (↑((p+1)*r) : ℝ)*s := by
    have hh := mul_le_mul_of_nonneg_left h₂ (by decide : (0 : ℤ) ≤ 2)
    rw [triangle_twice, TwiceMain] at hh
    exact_mod_cast hh
  unfold leading
  linarith


end PaperLean.Symbols
