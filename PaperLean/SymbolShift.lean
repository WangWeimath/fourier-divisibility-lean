module

public import PaperLean.ExactShift
public import PaperLean.AppendixSymbols

/-!
# The symbol shift on the integral weight branch

For the limiting weight w ≥ 2, the contribution of the low
columns is exactly the symbol height in weight w. This identifies
the term bounded in the estimate used on the quadratic branch.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Appendix

open Symbols Symbols.LevelIndex Filter Topology

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]


variable {ι : Type*} {l : Filter ι} {J : ι → ℕ}
variable (u : Setup L p) (ψ : DirichletCharacter ℤ_[p] L)
variable (hp5 : 5 ≤ p) (w : ℤ)

local notation "H" => (order w)
local notation "r₀" => (LevelIndex.rank L)

include hp5

/-- Lemma symbolshift for each fixed integral radius at least w−1.
The index of a classical weight k is k−2. -/
theorem lemma_symbolshift (hw : 2 ≤ w)
    (hr : Tendsto (fun i => (J i : ℝ)) l atTop)
    (hq : Tendsto (fun i => (J i : Q)) l (𝓝 0))
    (hs : H ≤ s) :
    ∀ᶠ i in l, symbolHeight u ψ (weightIndex p w 0 (J i)) s =
      symbolHeight u ψ (w-2).toNat s +
      symbolHeight u ψ (weightIndex p w 0 (J i)-2*H) (s-H) := by
  have hj : Approach p 0 l J := Approach.of_limits (by simpa using hr) (by simpa using hq)
  have hh : 0 < H := by unfold order; omega
  let a := s-H
  have hs' : a+H=s := Nat.sub_add_cancel hs
  let m := Family.lowPrecision (Place p r₀) H a
  let e := Setup.shiftExponent p r₀ H a
  let n := Family.depth ((p+1)*r₀) H a
  have hc : Nat.Coprime (p-1) p := by
    exact (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  filter_upwards [hj.power hp5 w e,hj.power hp5 w m,Approach.integer_branch hp5 w hj,
    (hj.index_large hp5 w).eventually (eventually_ge_atTop (n+2*H))] with i he hm hb hn
  let k := weightIndex p w 0 (J i)
  have heq : k-2*H+distance w=k+1-H := by
    rw [distance_order hh]
    dsimp [k]
    omega
  rw [heq] at he hm hb
  have hmo : (p-1)*p^m ∣ k+1-H := (hc.pow_right m).mul_dvd_of_dvd_of_dvd hb hm
  obtain ⟨x,hx⟩ := u.exists_height (generators u) (inverseFactor ψ) (H-1) (a+H)
  obtain ⟨y,hy⟩ := u.exists_height (generators u) (inverseFactor ψ) (k-2*H) a
  have hz := u.exact_shift (generators u) (inverseFactor ψ) hh he hmo
    (le_trans hn (Nat.le_succ _)) (le_trans (Nat.le_add_left _ _) hn) hx hy
  rw [hs'] at hx hz
  rw [show (w-2).toNat = H-1 by unfold order; omega, height_eq u ψ hz,
    height_eq u ψ hx, height_eq u ψ hy, Int.cast_add]

end PaperLean.Appendix
