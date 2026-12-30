module

public import PaperLean.LowStability
public import PaperLean.QuadraticWeights
public import PaperLean.ApproachLimits

/-!
# The quadratic weight limit on units

The same finite-precision calculation gives coefficientwise
congruences for the bottom form and the limit on p-adic units.
Only oddness of the prime is needed here.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open LocalMatrix Polynomial Filter Topology

variable {p m b : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "π" => (PadicInt.toZModPow (p := p) m)

theorem chi_power (hp3 : 3 ≤ p) {x : K} (hx : x ≠ 0) (m : ℕ) :
    chi x ^ (p^m) = chi x := by
  have hz : ((x.val : ℤ) : K) ≠ 0 := by simpa using hx
  have ho := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left (by omega))
  rcases legendreSym.eq_one_or_neg_one p hz with h|h
  · rw [chi,h,Int.cast_one,one_pow]
  · rw [chi,h,Int.cast_neg,Int.cast_one,(show Odd (p^m) from ho.pow).neg_one_pow]

/-- The constant is the Legendre symbol of the bottom right entry.
The higher coefficients vanish at the same precision. -/
theorem twisted_power (hp3 : 3 ≤ p) {c d : O} (hc : (p : O) ∣ c) (hd : IsUnit d)
    (hw : p^m ∣ b) (hk : b % (p-1) = (p-1)/2) :
    ((C c*X+C d)^b).map π = C (π (chi (ρ d))) := by
  have hn := (Connecting.unit_iff _).mp hd
  have he : (ρ d)^b = ρ (chi (ρ d)) := by
    have ho := hp.out.eq_two_or_odd
    calc
      _ = (ρ d)^(b%(p-1)+(p-1)*(b/(p-1))) := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow,mul_one,hk,
          show (p-1)/2=p/2 by omega,chi,map_intCast,legendreSym.eq_pow,
          Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨k,rfl⟩ := hw
  have hf : ∀ l : ℕ, (ρ d)^(p^l) = ρ d := by
    intro l
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  rw [pow_mul,hf] at he
  have h : ((C c*X+C d)^k).map ρ = (C (chi (ρ d))).map ρ := by
    simp [((Connecting.zero_iff_dvd _).mpr hc),← map_pow,he]
  have hi := power_lift_map h m
  rw [← map_pow,chi_power hp3 hn m,Polynomial.map_C] at hi
  rw [mul_comm (p^m),pow_mul]
  exact hi

theorem Admissible.twisted_action {M : Mat2 p} (a : Admissible M) (hp3 : 3 ≤ p)
    (hw : p^m ∣ b) (hk : b % (p-1) = (p-1)/2) {κ j : ℕ} (hj : j ≤ κ) (i : ℕ) :
    π ((actionPolynomial M (κ+b) j).coeff i) =
      π (chi (ρ (M 1 1)) * (actionPolynomial M κ j).coeff i) := by
  rw [← coeff_map,map_mul,← coeff_map,← coeff_C_mul]
  simp only [actionPolynomial,show κ+b-j=κ-j+b by omega,pow_add,Polynomial.map_mul,
    twisted_power hp3 a.lower a.bottom hw hk,← mul_assoc]
  rw [mul_comm,← mul_assoc]

/-- The unit limit in Appendix B.1 for an arbitrary filter. -/
theorem unit_limit (hp3 : 3 ≤ p) {ι : Type*} {l : Filter ι} {J : ι → ℕ}
    (hJ : Approach p 1 l J) {d : O} (hd : IsUnit d) :
    Tendsto (fun i => d^((p-1)/2*(2*J i+1))) l (𝓝 (chi (ρ d))) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have he : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ he)
  rw [inv_pow,← zpow_natCast,← zpow_neg] at hm
  filter_upwards [hJ.small m] with i hi
  have hk : ((p-1)/2*(2*J i+1)) % (p-1) = (p-1)/2 := by
    have ho := hp.out.eq_two_or_odd
    rw [mul_add, ← mul_assoc, show (p-1)/2*2=p-1 by omega, mul_one,
      Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have hu := twisted_power hp3 (dvd_zero _) hd (dvd_mul_of_dvd_right hi _) hk
  simp only [map_zero,zero_mul,zero_add,← map_pow,Polynomial.map_C,C_injective.eq_iff] at hu
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hm
  rw [PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,RingHom.mem_ker,
    map_sub,sub_eq_zero]
  exact hu

end PaperLean.Symbols
