module

public import PaperLean.SymbolLimit

/-!
# Appendix A along the integral weight sequence

The first theorem computes the height at all admissible reduced
weights. The subsequent results state the two nested eventual
quantifiers with the paper's power P=p^j.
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


variable (u : Setup L p) (b : Frame L (Fin r)) (χ : ZMod L →* ℤ_[p])
variable (hp5 : 5 ≤ p) (w : ℤ)
local notation "d" => ((p+1)*r)
local notation "H" => (order w)
local notation "T" => (distance w)
local notation "W" => (weightIndex p w 0)
local notation "N" => (p*p^a - T + 1)

include b hp5 in
theorem reduced_localarea (hj : Approach p 0 l J) (ht : T ≤ p^a) :
    ∀ᶠ i in l, OperatorHeight (u.hecke χ (W (J i) - 2*H)) N
      ((↑(d * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) := by
  filter_upwards [(hj.reduced_large hp5 w).eventually (eventually_ge_atTop N),
    hj.power hp5 w (a+3),hj.integer_branch hp5 w] with i hn hw hk
  exact localarea u b χ hp5 (distance_pos w) ht hn hw hk

theorem large_powers (p : ℕ) [hp : Fact p.Prime] (t : ℕ) :
    ∀ᶠ j : ℕ in atTop, 1 ≤ j ∧ t ≤ p^(j-1) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually (eventually_ge_atTop t))
  filter_upwards [eventually_ge_atTop (a+1)] with j hj
  exact ⟨by omega, ha _ (by omega)⟩

/-- The paper's cutoff n=P+k₀−1, written in natural numbers. -/
def localCut (p : ℕ) (w : ℤ) (j : ℕ) := (↑(p^j) + w - 1).toNat

include b hp5

/-- Lemma local. The inner threshold may depend on the chosen power. -/
theorem lemma_local (hw : w ≤ 1) (hj : Approach p 0 l J) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l, let n := localCut p w j
      OperatorHeight (u.hecke χ (W (J i))) n
        ((↑(d * (n*(n+1)/2)) : ℤ) - ↑(2*r*n)) := by
  filter_upwards [large_powers p T] with j hj'
  rcases j with _ | a
  · exact False.elim ((by decide : ¬1 ≤ 0) hj'.1)
  have ht : T ≤ p^a := by simpa using hj'.2
  have ht' : T ≤ p*p^a := ht.trans (Nat.le_mul_of_pos_left _ hp.out.pos)
  have he : localCut p w (a+1) = p*p^a - T + 1 := by
    unfold localCut
    rw [pow_succ']
    unfold distance at *
    omega
  have hz : H = 0 := by unfold order; omega
  filter_upwards [reduced_localarea u b χ hp5 w hj ht] with i hi
  dsimp only
  rw [hz,mul_zero,Nat.sub_zero] at hi
  rw [he]
  exact hi

/-- The sharp estimate at P for arbitrary integral limiting weight. -/
theorem symbolsharp (hj : Approach p 0 l J) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l, Sharp (u.hecke χ (W (J i))) d T (p^j) := by
  filter_upwards [large_powers p T] with j hj'
  rcases j with _ | a
  · exact False.elim ((by decide : ¬1 ≤ 0) hj'.1)
  have ht : T ≤ p^a := by simpa using hj'.2
  have ht' : T ≤ p*p^a := ht.trans (Nat.le_mul_of_pos_left _ hp.out.pos)
  have hh : H < T := by unfold order distance; omega
  rw [pow_succ']
  apply sharp_of_local u b χ hp5 hj w (n := p*p^a-T+1) (by omega) (by omega)
  filter_upwards [reduced_localarea u b χ hp5 w hj ht] with i hi
  refine ⟨_,?_,hi⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))


end PaperLean.Symbols
