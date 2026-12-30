module

public import PaperLean.LocalSequence

/-!
# Appendix B along the half-integer branch

The radius is n in the power case and n+1 at the exceptional
cutoffs. The final shift restores the original weight. Starting the
power index at t+4 avoids a finite set of initial exceptions.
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


/-- Radius in the reduced weight. In the first case D=2·5^(a+3).
In the second case D=p^(a+1). -/
def reducedRadius (p t a : ℕ) :=
  if p=5 ∧ t ≤ 2 then Five.System.length (5^a) t + 1 else p*p^a - t + 1

def quadraticRadius (p : ℕ) (w : ℤ) (i : ℕ) :=
  reducedRadius p (distance w) (i + distance w + 4) + order w

theorem radius_large (p : ℕ) [hp : Fact p.Prime] (w : ℤ) :
    Tendsto (quadraticRadius p w) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro i
  let a := i + distance w + 4
  have h : a < p^a := Nat.lt_pow_self hp.out.one_lt
  have he := Nat.le_mul_of_pos_left (p^a) hp.out.pos
  unfold quadraticRadius reducedRadius
  split
  · next hpt =>
      have ht : a < 5^a := Nat.lt_pow_self (by decide)
      unfold Five.System.length
      dsimp [a] at *
      omega
  · dsimp [a] at *
    omega

theorem exceptional_iff (w : ℤ) : distance w ≤ 2 ↔ w=0 ∨ w=1 ∨ w=2 := by
  unfold distance
  omega

variable (u : Setup L p) (b : Frame L (Fin r)) (χ : ZMod L →* ℤ_[p])
variable (hp5 : 5 ≤ p) (w : ℤ)
local notation "d" => ((p+1)*r)
local notation "H" => (order w)
local notation "T" => (distance w)
local notation "W" => (weightIndex p w 1)

include b hp5

theorem quadratic_loss (hj : Approach p 1 l J) (ha : 4 ≤ a) (ht : T ≤ p^a) :
    ∀ᶠ i in l, LocalLoss (u.hecke χ (W (J i)-2*H)) d (reducedRadius p T a) := by
  have ht₀ := distance_pos w
  unfold reducedRadius
  split
  · next h =>
      obtain ⟨rfl,ht'⟩ := h
      filter_upwards [hj.power hp5 w (a+7),hj.half_branch hp5 w] with i hi hk
      obtain ⟨m,hm,hh⟩ := exceptional_area u b χ (t := T) (by omega) ha hi hk
      exact LocalLoss.extra hm hh
  · next h =>
      let n := p*p^a - T + 1
      filter_upwards [(hj.reduced_large hp5 w).eventually (eventually_ge_atTop n),
        hj.power hp5 w (a+3),hj.half_branch hp5 w] with i hn hi hk
      have he := quadratic_area u b χ hp5 ht₀ ht (by omega) hn hi hk
      refine ⟨_,?_,he⟩
      apply Nat.mul_le_mul_right
      rw [mul_comm r, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

/-- Uniform sharpness on the symbol space at every radius of the
explicit sequence, for all sufficiently late terms of the approach. -/
theorem quadratic_symbols (hj : Approach p 1 l J) (j : ℕ) :
    ∀ᶠ i in l, Sharp (u.hecke χ (W (J i))) d T (quadraticRadius p w j) := by
  have hh : H ≤ T := by unfold order distance; omega
  let a := j + T + 4
  have ht : T ≤ p^a := le_trans (by dsimp [a]; omega : T ≤ a) (Nat.lt_pow_self hp.out.one_lt).le
  exact sharp_of_local u b χ hp5 hj w le_rfl (Nat.add_le_add_left hh _)
    (quadratic_loss u b χ hp5 w hj (by dsimp [a]; omega : 4 ≤ a) ht)


end PaperLean.Symbols
