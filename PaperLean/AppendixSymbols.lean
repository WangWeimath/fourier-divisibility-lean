module

public import PaperLean.SymbolSeries
public import PaperLean.ApproachLimits

/-!
# The two appendices on the partial-symbol space

All statements in this module include the construction of the free
orbit basis. They are about the logarithm of the field-valued Gauss
norm. No comparison with cusp forms is needed here.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Appendix

open Symbols Symbols.LevelIndex Filter Topology

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "Q" => ℚ_[p]
local notation "O" => ℤ_[p]

variable {ι : Type*} {l : Filter ι} {J : ι → ℕ}
variable {ε t a : ℕ}
variable (u : Setup L p) (ψ : DirichletCharacter ℤ_[p] L)
variable (hp5 : 5 ≤ p) (w : ℤ)

local notation "W" => (weightIndex p w ε)
local notation "H" => (order w)
local notation "T" => (distance w)
local notation "r₀" => (LevelIndex.rank L)

private theorem real_triangle (d s : ℕ) :
    (↑(d * (s*(s+1)/2)) : ℝ) = (↑d : ℝ) * s * (s+1) / 2 := by
  have he : 2 * (↑(d * (s*(s+1)/2)) : ℝ) = (↑d : ℝ) * s * s + ↑d*s := by
    have ht := triangle_twice d s
    unfold TwiceMain at ht
    exact_mod_cast ht
  linarith

include hp5 in
/-- Appendix A. The exact finite congruences imply the area formula. -/
theorem localarea (ht : 1 ≤ t) (htq : t ≤ p^a)
    (hn : p*p^a-t+1 ≤ κ) (hw : p^(a+3) ∣ κ+t) (hk : p-1 ∣ κ+t) :
    let n := p*p^a-t+1
    symbolHeight u ψ κ n = (↑(d p L) : ℝ)*n*(n+1)/2 - 2*r₀*n := by
  have he := Symbols.localarea u (generators u) (inverseFactor ψ) hp5 ht htq hn hw hk
  dsimp only
  rw [height_eq u ψ he, Int.cast_sub,Int.cast_natCast,Int.cast_natCast,real_triangle,d]
  push_cast
  rfl

include hp5 in
/-- The nonexceptional quadratic formula at a fixed power cutoff. -/
theorem quadratic_area (ht : 1 ≤ t) (htq : t ≤ p^a) (hex : p=5 → 3 ≤ t)
    (hn : p*p^a-t+1 ≤ κ) (hw : p^(a+3) ∣ κ+t) (hk : (κ+t)%(p-1) = (p-1)/2) :
    let n := p*p^a-t+1
    symbolHeight u ψ κ n = (↑(d p L) : ℝ)*n*(n+1)/2 - ↑(r₀*((p+1)/2+1)*n) := by
  have he := Symbols.quadratic_area u (generators u) (inverseFactor ψ) hp5 ht htq hex hn hw hk
  dsimp only
  rw [height_eq u ψ he, Int.cast_sub,Int.cast_natCast,Int.cast_natCast,real_triangle,d]

section Five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- At the exceptional cutoff the missing degree n contributes
one per copy to the full triangular sum. -/
theorem exceptional_area (v : Setup L 5) (ξ : DirichletCharacter ℤ_[5] L)
    (ht : t=1 ∨ t=2) (ha : 4 ≤ a) (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4=2) :
    let n := Five.System.length (5^a) t
    ∃ m : ℕ, m ≤ 2*(d 5 L)*n ∧
      symbolHeight v ξ κ (n+1) = (↑(d 5 L) : ℝ)*(↑n+1)*(↑n+2)/2 - (d 5 L) - m := by
  obtain ⟨m,hm,he⟩ := Symbols.exceptional_area v (generators v) (inverseFactor ξ) ht ha hw hk
  let n := Five.System.length (5^a) t
  refine ⟨m,hm,?_⟩
  have htri : (↑(d 5 L * ∑ j ∈ Finset.range n, (n+1-j)) : ℝ) + ↑(d 5 L) =
      (↑(d 5 L) : ℝ) * (↑n+1) * (↑n+2) / 2 := by
    have hh := real_triangle (d 5 L) (n+1)
    rw [← Truncation.triangle,Finset.sum_range_succ,Nat.add_sub_cancel_left,mul_add,mul_one,
      Nat.cast_add,Nat.cast_add,Nat.cast_one] at hh
    rw [hh]
    ring
  rw [height_eq v ξ he,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  change (↑(d 5 L * ∑ j ∈ Finset.range n, (n+1-j)) : ℝ) - m =
    (↑(d 5 L) : ℝ)*(↑n+1)*(↑n+2)/2 - (d 5 L) - m
  rw [← htri,add_sub_cancel_right]

end Five

include hp5 in
/-- Appendix A with the original order of quantifiers. The hypothesis
on the limiting weight is w≤1. The branch parameter J is integral. -/
theorem lemma_local (hw : w ≤ 1)
    (hr : Tendsto (fun i => (J i : ℝ)) l atTop)
    (hq : Tendsto (fun i => (J i : Q)) l (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l, let n := localCut p w j
      symbolHeight u ψ (weightIndex p w 0 (J i)) n =
        (↑(d p L) : ℝ)*n*(n+1)/2 - 2*r₀*n := by
  have hj : Approach p 0 l J := Approach.of_limits (by simpa using hr) (by simpa using hq)
  filter_upwards [Symbols.lemma_local u (generators u) (inverseFactor ψ) hp5 w hw hj] with j he
  filter_upwards [he] with i hi
  dsimp only at hi ⊢
  rw [height_eq u ψ hi, Int.cast_sub,Int.cast_natCast,Int.cast_natCast,real_triangle,d]
  push_cast
  rfl

include hp5 in
/-- Weight reduction with an explicit bound on the low block. -/
theorem weight_reduction (hj : Approach p ε l J) (s : ℕ) :
    ∀ᶠ i in l,
      0 ≤ symbolHeight u ψ (W (J i)) (s+H) - symbolHeight u ψ (W (J i)-2*H) s ∧
      symbolHeight u ψ (W (J i)) (s+H) - symbolHeight u ψ (W (J i)-2*H) s ≤
        (↑(d p L) : ℝ)*H*↑(s+H) := by
  filter_upwards [symbol_shift u (generators u) (inverseFactor ψ) hp5 hj w s] with i hi
  obtain ⟨y,hy⟩ := u.exists_height (generators u) (inverseFactor ψ) (W (J i)-2*H) s
  obtain ⟨x,hx,hb,he⟩ := hi y hy
  rw [height_eq u ψ he,height_eq u ψ hy,Int.cast_add,add_sub_cancel_right,d]
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hb⟩

theorem from_sharp {t : ℕ}
    (he : Sharp (u.hecke (inverseFactor ψ) κ) (d p L) t s) :
    |symbolHeight u ψ κ s - (↑(d p L) : ℝ) * s^2/2| ≤
      (↑(errorFactor (d p L) t) : ℝ)/2 * s := by
  obtain ⟨x,hx,hb⟩ := he
  rw [height_eq u ψ hx]
  have hh : |2*(x : ℝ) - (↑(d p L) : ℝ)*s*s| ≤ (↑(errorFactor (d p L) t) : ℝ)*s := by
    unfold TwiceMain at hb
    exact_mod_cast hb
  rw [abs_le] at hh ⊢
  constructor <;> linarith

include hp5 in
theorem integral_symbols (hj : Approach p 0 l J) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      |symbolHeight u ψ (weightIndex p w 0 (J i)) (p^j) -
        (↑(d p L) : ℝ)*(↑(p^j) : ℝ)^2/2| ≤ (↑(errorFactor (d p L) T) : ℝ)/2 * ↑(p^j) := by
  filter_upwards [symbolsharp u (generators u) (inverseFactor ψ) hp5 w hj] with j he
  filter_upwards [he] with i hi
  exact from_sharp u ψ hi

include hp5 in
/-- Appendix B on symbols, including all exceptional weights at five. -/
theorem quadratic_symbols
    (hr : Tendsto (fun i => (J i : ℝ)+1/2) l atTop)
    (hq : Tendsto (fun i => (J i : Q)+1/2) l (𝓝 0)) :
    ∃ (S : ℕ → ℕ) (A : ℝ), Tendsto S atTop atTop ∧ 0 ≤ A ∧
      ∀ j, ∀ᶠ i in l, |symbolHeight u ψ (weightIndex p w 1 (J i)) (S j) -
        (↑(d p L) : ℝ)*(↑(S j) : ℝ)^2/2| ≤ A * S j := by
  have hj : Approach p 1 l J := Approach.of_limits (by simpa using hr) (by simpa using hq)
  refine ⟨quadraticRadius p w, (↑(errorFactor (d p L) T) : ℝ)/2,radius_large p w,
    by positivity,fun j => ?_⟩
  filter_upwards [Symbols.quadratic_symbols u (generators u) (inverseFactor ψ) hp5 w hj j]
    with i hi
  exact from_sharp u ψ hi

end PaperLean.Appendix
