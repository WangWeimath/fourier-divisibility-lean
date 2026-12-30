module

public import PaperLean.Character
public import PaperLean.Connecting

/-!
# Reading the divided output modulo p

A vector over the residue field has a preferred integral lift given by
least nonnegative representatives. If the matrix sends this lift into
p times the integral lattice, the second digit of the product modulo p²
gives the divided output before passage to the cokernel.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Pairing

open Matrix
variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
local notation "K" => ZMod p
local notation "R" => ZMod (p^2)
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
local notation "π" => (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) :
    ZMod (p^2) →+* ZMod p)

private theorem reduce_twice (a : ℤ_[p]) : π (ρ₂ a) = ρ a := by
  have h : (p : ℤ_[p]) ∣ a - ((ρ a).val : ℤ_[p]) := by
    rw [← Connecting.zero_iff_dvd, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have h' := map_dvd (RingHom.comp π ρ₂) h
  rwa [map_natCast, ZMod.natCast_self, zero_dvd_iff, map_sub, map_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero, RingHom.comp_apply] at h'

/-- The second digit of the product with the canonical lift of x. -/
def matrixDigit (M : Matrix I I R) (x : I → K) : I → K :=
  fun i => digit ((M *ᵥ (fun j => ((x j).val : R))) i)

/-- When the product is divisible by p, the finite digit calculation
recovers the reduction of its integral quotient. -/
theorem matrixDigit_eq {A : Matrix I I ℤ_[p]} {x : I → K} {y : I → ℤ_[p]}
    (hy : A *ᵥ (fun i => ((x i).val : ℤ_[p])) = (p : ℤ_[p]) • y) :
    matrixDigit (A.map ρ₂) x = Connecting.red y := by
  funext i
  have hi := congrArg ρ₂ (congrFun hy i)
  simp only [RingHom.map_mulVec, Function.comp_def, Pi.smul_apply, smul_eq_mul,
    map_mul, map_natCast] at hi
  exact (digit_of_mul _ hi).trans (reduce_twice (y i))

end PaperLean.Pairing
