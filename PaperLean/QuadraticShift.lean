module

public import PaperLean.TwistBlock
public import PaperLean.AppendixSymbols

/-!
# Exact contribution of the quadratic low block

The varying part of the weight contributes a Legendre factor
to each fixed summand. We identify the bounded term of Appendix
B.1 with the logarithmic Gauss norm of this explicit block.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Appendix

open Symbols Symbols.LevelIndex Filter Topology Radius

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]


variable {ι : Type*} {l : Filter ι} {J : ι → ℕ}
variable (u : Setup L p) (ψ : DirichletCharacter ℤ_[p] L)

def twistHeight (h s : ℕ) : ℝ :=
  let B := u.twistBlock (u.first (generators u)) (inverseFactor ψ) h
  logGauss (B.charpolyRev.map PadicInt.Coe.ringHom) s

theorem twist_bound (h s : ℕ) :
    0 ≤ twistHeight u ψ h s ∧ twistHeight u ψ h s ≤ (d p L : ℝ)*h*s := by
  let B := u.twistBlock (u.first (generators u)) (inverseFactor ψ) h
  obtain ⟨x,hx⟩ := height_exists B s
  have hu := dim_upper hx
  rw [Fintype.card_prod,card_place,Fintype.card_fin] at hu
  rw [twistHeight, logGauss_eq hx]
  constructor
  · exact_mod_cast Radius.nonneg hx
  · unfold d
    exact_mod_cast hu

variable (hp5 : 5 ≤ p) (w : ℤ)
local notation "H" => (order w)
local notation "r₀" => (LevelIndex.rank L)

include hp5

/-- The exact height identity on the quadratic weight branch. The
correction is zero for w ≤ 1 and is fixed once w and s are fixed. -/
theorem quadratic_shift
    (hr : Tendsto (fun i => (J i : ℝ)+1/2) l atTop)
    (hq : Tendsto (fun i => (J i : Q)+1/2) l (𝓝 0)) (s : ℕ) :
    ∀ᶠ i in l, symbolHeight u ψ (weightIndex p w 1 (J i)) (s+H) =
      twistHeight u ψ H (s+H) +
      symbolHeight u ψ (weightIndex p w 1 (J i)-2*H) s := by
  by_cases hz : H = 0
  · have ht : twistHeight u ψ 0 s = 0 := by
      have ht' := twist_bound u ψ 0 s
      exact le_antisymm (show twistHeight u ψ 0 s ≤ 0 by simpa using ht'.2) ht'.1
    simp [hz,ht]
  have hj : Approach p 1 l J := Approach.of_limits (by simpa using hr) (by simpa using hq)
  have hh : 0 < H := Nat.pos_of_ne_zero hz
  let m := Family.lowPrecision (Place p r₀) H s
  let e := Setup.shiftExponent p r₀ H s
  let n := Family.depth ((p+1)*r₀) H s
  let B := u.twistBlock (u.first (generators u)) (inverseFactor ψ) H
  obtain ⟨x,hx⟩ := height_exists B (s+H)
  filter_upwards [hj.power hp5 w e,hj.power hp5 w m,Approach.half_branch hp5 w hj,
    (hj.index_large hp5 w).eventually (eventually_ge_atTop (n+2*H))] with i he hm hb hn
  let k := weightIndex p w 1 (J i)
  have heq : k-2*H+distance w=k+1-H := by
    rw [distance_order hh]
    dsimp [k]
    omega
  rw [heq] at he hm hb
  obtain ⟨y,hy⟩ := u.exists_height (generators u) (inverseFactor ψ) (k-2*H) s
  have h := u.twist_shift (inverseFactor ψ) (generators u) (by omega) hh he hm hb
    (le_trans hn (Nat.le_succ _)) (le_trans (Nat.le_add_left _ _) hn) hx hy
  rw [height_eq u ψ h, height_eq u ψ hy,twistHeight,logGauss_eq hx,Int.cast_add]

end PaperLean.Appendix
