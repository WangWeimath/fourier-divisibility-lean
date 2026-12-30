module

public import PaperLean.Bases
public import PaperLean.Residues

/-!
# Canonical coordinates on the two sides of the connecting map

The change from kernel polynomials to residue layers is an explicit
permutation of the coefficients. The output uses the quotient isomorphism
induced by the finite moments, with the factor of two in Appendix A.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Coordinates

open Polynomial Local Connecting Matrix
variable {p : ℕ} [Fact p.Prime] {n r q d : ℕ} {I : Type*}
  {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
local notation "K" => ZMod p

/-- Split every coefficient of the polynomial in b according to the
residue class of the exponent of X. -/
def layers (p d r : ℕ) [Fact p.Prime] (hq : q ≤ n) (hp : 0 < q) :
    Coeffs p d r n ≃ₗ[ZMod p] (Fin r → AppendixB.Layers p d q n) where
  toFun f b i j := Residues.split p q n hq hp (fun k => f (b,k) j) i
  invFun g z j := (Residues.split p q n hq hp).symm (fun i => g z.1 i j) z.2
  left_inv f := by
    funext ⟨b,k⟩ j
    exact congrFun ((Residues.split p q n hq hp).symm_apply_apply (fun l => f (b,l) j)) k
  right_inv g := by
    funext b i j
    exact congrFun ((Residues.split p q n hq hp).apply_symm_apply (fun l => g b l j)) i
  map_add' f g := by
    funext b i j
    exact congrFun (map_add (Residues.split p q n hq hp)
      (fun l => f (b,l) j) (fun l => g (b,l) j)) i
  map_smul' a f := by
    funext b i j
    exact congrFun (map_smul (Residues.split p q n hq hp) a (fun l => f (b,l) j)) i

def pairLayers (p q n r : ℕ) [Fact p.Prime] :
    (Fin r → AppendixB.Layers p 1 q n) ≃ₗ[ZMod p] (Fin r → Graded.Layers p q n) where
  toFun f b i := (f b i 0, f b i 1)
  invFun g b i j := if j = 0 then (g b i).1 else (g b i).2
  left_inv f := by
    funext b i j
    have h : j = 0 ∨ j = 1 := by revert j; decide
    rcases h with rfl|rfl <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def recordPair (p r n : ℕ) [Fact p.Prime] :
    Coeffs p 1 r n →ₗ[ZMod p] (Fin r → (ZMod p)[X] × (ZMod p)[X]) where
  toFun f b := (2*poly (fun i => f (b,i) 0), 2*poly (fun i => f (b,i) 1))
  map_add' f g := by
    funext b
    have ha (j : Fin 2) : (fun i => (f+g) (b,i) j) =
        (fun i => f (b,i) j) + (fun i => g (b,i) j) := rfl
    have hh (j : Fin 2) : 2 * poly (fun i => (f+g) (b,i) j) =
        2 * poly (fun i => f (b,i) j) + 2 * poly (fun i => g (b,i) j) := by
      rw [ha, poly, map_add, Submodule.coe_add, mul_add]
      rfl
    exact Prod.ext (hh 0) (hh 1)
  map_smul' a f := by
    funext b
    have hs (j : Fin 2) : (fun i => (a • f) (b,i) j) = a • (fun i => f (b,i) j) := rfl
    apply Prod.ext
    · change 2 * poly (fun i => (a • f) (b,i) 0) = a • (2*poly (fun i => f (b,i) 0))
      rw [hs 0, poly_smul, mul_smul_comm]
    · change 2 * poly (fun i => (a • f) (b,i) 1) = a • (2*poly (fun i => f (b,i) 1))
      rw [hs 1, poly_smul, mul_smul_comm]

def forgetBounds (p d q n r : ℕ) [Fact p.Prime] :
    (Fin r → AppendixB.Layers p d q n) →ₗ[ZMod p]
      (Fin r → Fin q → Fin (d+1) → (ZMod p)[X]) where
  toFun f b i j := (f b i j).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Chart

def affineInput (c : Chart F 1 r n) (hp5 : 5 ≤ p) (hq : q ≤ n) (hp : 0 < q) :
    F.ker ≃ₗ[K] (Fin r → Graded.Layers p q n) :=
  (c.kernel (by decide) (by omega)).trans
    ((layers p 1 r hq hp).trans (pairLayers p q n r))

def affineOutput (c : Chart F 1 r n) (hp5 : 5 ≤ p) :
    ((I → K) ⧸ F.range) →ₗ[K] (Fin r → K[X] × K[X]) :=
  (recordPair p r n).comp (c.cokernel (by decide) (by omega)).toLinearMap

theorem affine_spec (c : Chart F 1 r n) (hp5 : 5 ≤ p) (x : F.ker) (i : Fin r × Fin n) :
    let v := c.kernel (by decide) (by omega) x i
    (∀ b, (c.source x.val i).1 b = v 0 + b * v 1) ∧ (c.source x.val i).2 = v 1 := by
  let v := c.kernel (by decide) (by omega) x i
  have he : param p 1 ((degreeLTEquiv K 2).symm v) = c.source x.val i :=
    c.kernel_spec (by decide) (by omega) x i
  rw [← he]
  refine ⟨fun b => ?_, poly_coeff v 1⟩
  change (poly v).eval b = _
  rw [poly_sum, Fin.sum_univ_two]
  change (C (v 0) * X^0 + C (v 1) * X^1).eval b = v 0 + b * v 1
  rw [pow_zero, pow_one, mul_one, eval_add, eval_C, eval_mul, eval_C, eval_X, mul_comm (v 1)]

def twistedInput (c : Chart F d r n) (hd₀ : 0 < d) (hd : d < p-1)
    (hq : q ≤ n) (hp : 0 < q) :
    F.ker ≃ₗ[K] (Fin r → AppendixB.Layers p d q n) :=
  (c.kernel hd₀ hd).trans (layers p d r hq hp)

def twistedOutput (c : Chart F d r n) (hd₀ : 0 < d) (hd : d < p-1)
    (hq : q ≤ n) (hp : 0 < q) :
    ((I → K) ⧸ F.range) →ₗ[K] (Fin r → Fin q → Fin (d+1) → K[X]) :=
  (forgetBounds p d q n r).comp
    ((c.cokernel hd₀ hd).trans (layers p d r hq hp)).toLinearMap

end Chart
end PaperLean.Coordinates
