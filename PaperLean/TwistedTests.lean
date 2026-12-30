module

public import PaperLean.MonomialLifts
public import PaperLean.QuadraticDigit

/-!
# The quadratic monomial tests hold for the integral Taylor matrix

An integral lift is chosen in the source chart. The moment of the
divided output is independent of this lift after passage to the
cokernel. The constant pairing and both shift computations then give
the required polynomial column.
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
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
variable {u w : ZMod p → ℤ_[p]} {σ : ℤ_[p]}

def Weights.chart (h : Weights u w σ d) (a r n : ℕ) :
    Chart ((matrix a r n u w σ).map ρ).mulVecLin d r n :=
  matrixChart a r n h.points_red h.reciprocal_red h.sign_red

/-- Output coordinates before dividing by p. -/
def out (u : K → R) (y : Input p r n) (b : Fin r) (c : K) : R[X] :=
  poly (fun i => (target u r n y (b,i)).1 c)

def last (u : K → R) (y : Input p r n) (b : Fin r) : R[X] :=
  poly (fun i => (target u r n y (b,i)).2)

theorem atom_finite {z : MonomialIndex d r n} {y : Input p r n}
    (hy : matrix a r n u w σ *ᵥ atomLift u z = (p : R) • y) (b : Fin r) (c : K) :
    C (p : R) * out u y b c = finiteRow a n u w
      (fun x => C ((u x)^z.2.val) * poly (atom p z b))
      (C (if z.2.val=d then 1 else 0) * poly (atom p z b)) c := by
  have he := matrix_finite a u w σ (atomLift u z) b c
  rw [hy, map_smul, atom_H, atom_top] at he
  rw [out, ← smul_eq_C_mul, ← poly_smul]
  exact he

theorem atom_infinity {z : MonomialIndex d r n} {y : Input p r n}
    (hy : matrix a r n u w σ *ᵥ atomLift u z = (p : R) • y) (b : Fin r) :
    C (p : R) * last u y b = infinityRow a u σ
      (fun x => C ((u x)^z.2.val) * poly (atom p z b)) := by
  have he := matrix_infinity a u w σ (atomLift u z) b
  rw [hy, map_smul, atom_H] at he
  rw [last, ← smul_eq_C_mul, ← poly_smul]
  exact he

theorem Weights.tests (h : Weights u w σ d) (a r n : ℕ) (hd₀ : 0 < d) (hd : d < p-1) :
    MonomialTests ((matrix a r n u w σ).map ρ₂) (h.chart a r n) hd₀ hd a := by
  intro z b k
  let A := matrix a r n u w σ
  let c := h.chart a r n
  let v := (c.kernel hd₀ hd).symm (axis p z)
  have hx : red (atomLift u z) = v.val :=
    atom_red a h.points_red h.reciprocal_red h.sign_red hd₀ hd z
  have hz : red (A *ᵥ atomLift u z) = 0 := by rw [presents_map, hx]; exact v.property
  obtain ⟨y,hy⟩ := (red_zero_iff _).mp hz
  rw [← measured_digit (presents_map A)]
  change readPoly p b k n (c.cokernel hd₀ hd (boundary (presents_map A) v)) = _
  rw [boundary_eq (presents_map A) hx hy]
  change poly (fun i => moments p d (target id r n (red y) (b,i)) k) = _
  rw [moment_poly h.points_red]
  have hm := h.monomial hd₀ hd (Nat.le_of_lt_succ z.2.isLt)
    (Nat.le_of_lt_succ k.isLt) (poly_degree (atom p z b))
    (Y := out u y b) (Z := last u y b) (atom_finite hy b) (atom_infinity hy b)
  rw [atom_poly] at hm
  refine Eq.trans hm ?_
  split
  · rfl
  · exact map_zero (columnMap p (p^a) n d z.2.val k.val)

def Weights.expansion (h : Weights u w σ d) {t : ℕ} (hp5 : 5 ≤ p)
    (hd₀ : 0 < d) (hd : d < p-1) (ht : 1 ≤ t) (htq : t ≤ p^a) (r : ℕ) :
    AppendixB.Expansion (presents_map (matrix a r (p*p^a-t+1) u w σ)) r d (p^a) t :=
  let hn := length_bound hp5 htq
  let hA := presents_map (matrix a r (p*p^a-t+1) u w σ)
  let mom := (monomial_iff hA).mp (h.tests a r _ hd₀ hd)
  Twisted.expansion hp5 hd₀ hd ht htq hA (h.chart a r _) hn (mom.comparison hn)

end PaperLean.Twisted
