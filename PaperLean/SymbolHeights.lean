module

public import PaperLean.SymbolInvariance
public import PaperLean.SymbolOrder

/-!
# Heights of the partial modular-symbol operator

These are the finite identities of Appendices A and B. The only
geometric input is a free orbit basis at level L. The proof builds
both bases at level Lp, derives the value equation, and uses
independence of representatives to choose the precision of the
local calculation.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {a t : ℕ}
set_option synthInstance.maxSize 1024

def ordinary (hL : 4 ∣ L) (hc : Nat.Coprime L p) : Setup L p where
  four := hL
  coprime := hc
  precision := 2
  pos := by decide
  lift := Reciprocal.lift
  zero := Reciprocal.lift_zero
  red := Reciprocal.lift_red

def quadratic (hL : 4 ∣ L) (hc : Nat.Coprime L p) : Setup L p where
  four := hL
  coprime := hc
  precision := 2
  pos := by decide
  lift := teich
  zero := by simp [teich, Pairing.lift, zero_pow hp.out.ne_zero]
  red x := by
    rw [← Twisted.Weights.reduce_twice, teich_sq, Pairing.red_lift]

variable (u : Setup L p) (b : Frame L (Fin r)) (χ : ZMod L →* ℤ_[p])

local notation "N" => (p*p^a-t+1)
local notation "D" => ((p+1)/2)

include b in
/-- Equation localarea for actual integral partial modular symbols. -/
theorem localarea (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hn : N ≤ κ)
    (hw : p^(a+3) ∣ κ+t) (hk : p-1 ∣ κ+t) :
    OperatorHeight (u.hecke χ κ) N
      ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) := by
  let v := ordinary u.four u.coprime
  let e := weightOrder p r hn
  rw [u.hecke_eq v]
  refine ⟨_,inferInstance,inferInstance,(v.first b).coordinates e χ,?_⟩
  exact values_untwisted (m := id) (l := Prod.fst) hp5 ht htq hn hw hk
    (v.basis_polynomial b e χ) (v.basis_unit b e χ) v.padic_at (weight_values v b hn χ)

include b in
/-- Height of the quadratically twisted branch at a power cutoff. -/
theorem quadratic_area (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (hex : p=5 → 3 ≤ t) (hn : N ≤ κ)
    (hw : p^(a+3) ∣ κ+t) (hk : (κ+t) % (p-1) = (p-1)/2) :
    OperatorHeight (u.hecke χ κ) N
      ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(r*(D+1)*N)) := by
  let v := quadratic u.four u.coprime
  let e := weightOrder p r hn
  rw [u.hecke_eq v]
  refine ⟨_,inferInstance,inferInstance,(v.first b).coordinates e χ,?_⟩
  exact values_quadratic (m := id) (l := Prod.fst) hp5 ht htq hex hn hw hk
    (v.basis_polynomial b e χ) (v.basis_unit b e χ) v.padic_at (weight_values v b hn χ)

section Five
open Five.System
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "M" => (length (5^a) t)

def exceptional (hL : 4 ∣ L) (hc : Nat.Coprime L 5) : Setup L 5 where
  four := hL
  coprime := hc
  precision := 4
  pos := by decide
  lift := Five.System.lift
  zero := by simp [Five.System.lift, Five.System.rep]
  red := lift_red

/-- The exceptional height on the same symbol space, with no input
certificate, matrix comparison or assumption on the basis change. -/
theorem exceptional_area (u : Setup L 5) (b : Frame L (Fin r)) (χ : ZMod L →* ℤ_[5])
    (ht : t=1 ∨ t=2) (ha : 4 ≤ a) (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4=2) :
    ∃ loss : ℕ, loss ≤ 2*(6*r)*M ∧ OperatorHeight (u.hecke χ κ) (M+1)
      ((↑(6*r * ∑ j ∈ range M, (M+1-j)) : ℤ) - loss) := by
  let v := exceptional u.four u.coprime
  have h₀ := at_least_five ht hw
  have hn : M ≤ κ := by omega
  let e := exceptionalOrder r hn
  rw [u.hecke_eq v]
  have hh := values_exceptional ht ha (m := κ+1-M) (by omega)
    (g := v.padic) (ginv := v.inverse) v.padic_at hw hk
    (v.basis_polynomial b e χ) (v.basis_unit b e χ) (exceptional_values v b hn χ)
  exact ⟨_,hh.2,_,inferInstance,inferInstance,(v.first b).coordinates e χ,hh.1⟩

end Five

end PaperLean.Symbols
