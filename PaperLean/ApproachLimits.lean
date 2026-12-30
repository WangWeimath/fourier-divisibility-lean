module

public import PaperLean.Approach
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.Ring

/-!
# The two limits in the manuscript

For an integer part J and branch ε the parameter is J+ε/2.
For ε=1 this is p-adically integral at odd primes. Both convergence
requirements are equivalent to the filter conditions in Approach.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Filter Topology


namespace Approach

variable {p ε : ℕ} [hp : Fact p.Prime] {ι : Type*} {l : Filter ι} {J : ι → ℕ}

theorem norm_iff (n e : ℕ) :
    ‖(n : ℚ_[p])‖ ≤ (p : ℝ)^(-(e : ℤ)) ↔ p^e ∣ n := by
  simpa only [Int.cast_natCast,← Nat.cast_pow,Int.natCast_dvd_natCast] using (Padic.norm_int_le_pow_iff_dvd (p := p) (n : ℤ) e)

theorem of_limits
    (hr : Tendsto (fun i => (J i : ℝ) + (ε : ℝ)/2) l atTop)
    (hq : Tendsto (fun i => (J i : ℚ_[p]) + (ε : ℚ_[p])/2) l (𝓝 0)) :
    Approach p ε l J := by
  constructor
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hr.eventually (eventually_ge_atTop ((b : ℝ) + (ε : ℝ)/2))] with i hi
    exact_mod_cast (le_of_add_le_add_right hi)
  · intro e
    have ht : Tendsto (fun i => (↑(2*J i+ε) : ℚ_[p])) l (𝓝 0) := by
      have hh := hq.const_mul (2 : ℚ_[p])
      rw [mul_zero] at hh
      convert hh using 1
      funext i
      push_cast
      ring
    have hpos : (0 : ℝ) < (p : ℝ)^(-(e : ℤ)) := by
      exact zpow_pos (by exact_mod_cast hp.out.pos) _
    filter_upwards [Metric.tendsto_nhds.mp ht _ hpos] with i hi
    rw [dist_zero_right] at hi
    exact (norm_iff _ _).mp hi.le

omit hp in
theorem real_limit (h : Approach p ε l J) :
    Tendsto (fun i => (J i : ℝ) + (ε : ℝ)/2) l atTop := by
  refine tendsto_atTop_mono (f := fun i => (J i : ℝ)) ?_
    (tendsto_natCast_atTop_atTop.comp h.large)
  intro i
  exact le_add_of_nonneg_right (by positivity)

theorem padic_limit (h : Approach p ε l J) :
    Tendsto (fun i => (J i : ℚ_[p]) + (ε : ℚ_[p])/2) l (𝓝 0) := by
  have ht : Tendsto (fun i => (↑(2*J i+ε) : ℚ_[p])) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have he : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨e,h₁⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ he)
    rw [inv_pow,← zpow_natCast,← zpow_neg] at h₁
    filter_upwards [h.small e] with i hi
    rw [dist_zero_right]
    exact lt_of_le_of_lt ((norm_iff _ _).mpr hi) h₁
  have hh := ht.div_const (2 : ℚ_[p])
  rw [zero_div] at hh
  convert hh using 1
  funext i
  push_cast
  ring

theorem iff_limits :
    Approach p ε l J ↔
      Tendsto (fun i => (J i : ℝ) + (ε : ℝ)/2) l atTop ∧
      Tendsto (fun i => (J i : ℚ_[p]) + (ε : ℚ_[p])/2) l (𝓝 0) :=
  ⟨fun h => ⟨h.real_limit,h.padic_limit⟩,fun h => of_limits h.1 h.2⟩

end Approach


end PaperLean.Symbols
