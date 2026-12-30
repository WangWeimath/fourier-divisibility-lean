module

public import PaperLean.TwistedReduction
public import PaperLean.MonomialTests

/-!
# Lifting one monomial of the quadratic kernel

We prescribe the H-polynomials of an integral lift directly. Its
reduction is the inverse kernel coordinate of the chosen basis vector.
The output polynomials in G coordinates give the moments of the
connecting map after division by p.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Finset Matrix Coordinates Connecting Local
open Untwisted (Input Ix Square)
variable {p : ℕ} [Fact p.Prime] {d n r a : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

def atom (p : ℕ) [Fact p.Prime] (z : MonomialIndex d r n) (b : Fin r) (i : Fin n) : ℤ_[p] :=
  if (b,i) = z.1 then 1 else 0

def atomLift (u : K → R) (z : MonomialIndex d r n) : Input p r n :=
  (source u r n).symm (fun x =>
    (fun c => (u c)^z.2.val * atom p z x.1 x.2,
      (if z.2.val=d then 1 else 0) * atom p z x.1 x.2))

theorem atom_H (u : K → R) (z : MonomialIndex d r n) (b : Fin r) :
    H u (atomLift u z) b = fun c => C ((u c)^z.2.val) * poly (atom p z b) := by
  funext c
  simp only [H, atomLift, LinearEquiv.apply_symm_apply]
  rw [← smul_eq_C_mul, ← poly_smul]
  rfl

theorem atom_top (u : K → R) (z : MonomialIndex d r n) (b : Fin r) :
    top u (atomLift u z) b = C (if z.2.val=d then 1 else 0) * poly (atom p z b) := by
  simp only [top, atomLift, LinearEquiv.apply_symm_apply]
  rw [← smul_eq_C_mul, ← poly_smul]
  rfl

theorem atom_poly (z : MonomialIndex d r n) (b : Fin r) :
    (poly (atom p z b)).map ρ = if b = z.1.1 then X^z.1.2.val else 0 := by
  rcases z with ⟨⟨c,i⟩,j⟩
  by_cases hb : b=c <;> simp [poly_sum, atom, hb]

theorem atom_param (z : MonomialIndex d r n) (x : Fin r × Fin n) :
    param p d ((degreeLTEquiv K (d+1)).symm (axis p z x)) =
      (fun b => b^z.2.val * ρ (atom p z x.1 x.2),
       (if z.2.val=d then 1 else 0) * ρ (atom p z x.1 x.2)) := by
  have he : poly (axis p z x) = if x = z.1 then X^z.2.val else 0 := by
    rcases z with ⟨i,j⟩
    by_cases h : x=i <;> simp [axis, poly_sum, h]
  change ((fun b => (poly (axis p z x)).eval b), (poly (axis p z x)).coeff d) = _
  rw [he]
  by_cases hx : x = z.1 <;> simp [hx, atom, coeff_X_pow, eq_comm]

variable {u w : ZMod p → ℤ_[p]} {σ : ℤ_[p]}

theorem atom_red (a : ℕ) (hu : ∀ b, ρ (u b) = b)
    (hw : ∀ b, ρ (w b) = (b^d)⁻¹) (hs : ρ σ = (-1 : K)^d)
    (hd₀ : 0 < d) (hd : d < p-1) (z : MonomialIndex d r n) :
    red (atomLift u z) =
      (((matrixChart a r n hu hw hs).kernel hd₀ hd).symm (axis p z)).val := by
  let c := matrixChart a r n hu hw hs
  let v := (c.kernel hd₀ hd).symm (axis p z)
  apply (source id r n).injective
  funext x
  have he := c.kernel_spec hd₀ hd v x
  unfold v at he
  rw [LinearEquiv.apply_symm_apply, atom_param] at he
  rw [red_source hu]
  refine Eq.trans ?_ he
  simp only [atomLift, LinearEquiv.apply_symm_apply, Function.comp_def, map_mul,
    map_pow, hu, apply_ite ρ, map_one, map_zero]

/-- Summing the lifted rows before reduction gives the same polynomial
as reading the moments of the divided residue vector. -/
theorem moment_poly (hu : ∀ b, ρ (u b) = b) (y : Input p r n)
    (b : Fin r) (k : Fin (d+1)) :
    poly (fun i : Fin n => moments p d (target id r n (red y) (b,i)) k) =
      (∑ c : K, C (c^k.val) *
        (poly (fun i => (target u r n y (b,i)).1 c)).map ρ) +
      if k.val = d then (poly (fun i => (target u r n y (b,i)).2)).map ρ else 0 := by
  simp only [poly_map]
  simp only [red_target hu, moments, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, poly_sum, map_add, map_sum, map_mul,
    mul_sum, sum_mul, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp only [mul_assoc]
  · by_cases hk : k.val = d <;> simp [hk]

end PaperLean.Twisted
