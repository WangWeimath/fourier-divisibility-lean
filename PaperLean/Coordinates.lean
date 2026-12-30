module

public import PaperLean.TaylorRows
public import PaperLean.Connecting

/-!
# Kernel and cokernel coordinates from the Taylor equations

This file works with any pair of coordinate changes in the source and target.
The only comparison is the action on individual coefficient rows. It gives
canonical coordinates for both the kernel and the actual quotient by the range.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Coordinates

open Polynomial Local Connecting Matrix
variable {p : ℕ} [Fact p.Prime] {d k e r n : ℕ} {I : Type*}
  {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
local notation "K" => ZMod p

abbrev Blocks (p r n : ℕ) := Fin r × Fin n → Points p
abbrev Coeffs (p d r n : ℕ) := Fin r × Fin n → Fin (d+1) → ZMod p

/-- The comparison describes the action in H and G coordinates on each copy. -/
structure Chart (F : (I → K) →ₗ[K] (I → K)) (d r n : ℕ) where
  source : (I → K) ≃ₗ[K] Blocks p r n
  target : (I → K) ≃ₗ[K] Blocks p r n
  action : ∀ x i, target (F x) i = point p d (source x i)

/-- The graph of the unreduced Taylor convolution implies the pointwise
description. In this statement the convolution itself takes values modulo p. -/
def ofTaylor (hn : n ≤ p^k) (hd : 0 < d) (hexp : e+d = 1 ∨ e+d = p)
    (source target : (I → K) ≃ₗ[K] Blocks p r n)
    (h : ∀ x b, TaylorRows.rows p k e (fun i => source x (b,i))
      (fun i => target (F x) (b,i))) : Chart F d r n where
  source := source
  target := target
  action x i := (TaylorRows.rows_iff hn hd hexp _ _).mp (h x i.1) i.2

namespace Chart
variable (c : Chart F d r n)

def toPointKernel : F.ker ≃ₗ[K] (Fin r × Fin n → (point p d).ker) where
  toFun x i := ⟨c.source x.val i, by
    rw [LinearMap.mem_ker, ← c.action, LinearMap.mem_ker.mp x.property, map_zero]
    rfl⟩
  invFun f := ⟨c.source.symm (fun i => (f i).val), by
    rw [LinearMap.mem_ker]
    apply c.target.injective
    rw [map_zero]
    funext i
    rw [c.action, c.source.apply_symm_apply]
    exact LinearMap.mem_ker.mp (f i).property⟩
  left_inv x := Subtype.ext (c.source.symm_apply_apply x.val)
  right_inv f := by
    funext i
    apply Subtype.ext
    exact congrFun (c.source.apply_symm_apply (fun j => (f j).val)) i
  map_add' x y := by
    funext i
    exact Subtype.ext (congrFun (map_add c.source x.val y.val) i)
  map_smul' a x := by
    funext i
    exact Subtype.ext (congrFun (map_smul c.source a x.val) i)

def interpolate (hd : 0 < d) (hd' : d < p-1) :
    (point p d).ker ≃ₗ[K] degreeLT K (d+1) :=
  (LinearEquiv.ofEq _ _ (ker_point hd hd')).trans
    (LinearEquiv.ofInjective (param p d) (param_injective hd')).symm

/-- Coordinates of a kernel vector, indexed by copy, degree in X, then
degree in the finite point variable b. -/
def kernel (hd : 0 < d) (hd' : d < p-1) : F.ker ≃ₗ[K] Coeffs p d r n :=
  c.toPointKernel.trans (LinearEquiv.piCongrRight fun _ =>
    (interpolate hd hd').trans (degreeLTEquiv K (d+1)))

theorem kernel_spec (hd : 0 < d) (hd' : d < p-1) (x : F.ker) (i : Fin r × Fin n) :
    param p d ((degreeLTEquiv K (d+1)).symm (c.kernel hd hd' x i)) = c.source x.val i := by
  let z := c.toPointKernel x i
  change param p d ((degreeLTEquiv K (d+1)).symm
    (degreeLTEquiv K (d+1) (interpolate hd hd' z))) = z.val
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val ((LinearEquiv.ofInjective (param p d) (param_injective hd')).apply_symm_apply
    ((LinearEquiv.ofEq _ _ (ker_point hd hd')) z))

def readMoments : (I → K) →ₗ[K] Coeffs p d r n where
  toFun y i := moments p d (c.target y i)
  map_add' x y := by funext i; simp
  map_smul' a x := by funext i; simp

theorem range_eq (hd : 0 < d) (hd' : d < p-1) : F.range = c.readMoments.ker := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    funext i
    change moments p d (c.target (F x) i) = 0
    rw [c.action, moments_point hd hd']
  · intro hy
    have h (i : Fin r × Fin n) : c.target y i ∈ (point p d).range := by
      rw [range_point hd hd', LinearMap.mem_ker]
      exact congrFun hy i
    choose f hf using (fun i => LinearMap.mem_range.mp (h i))
    refine ⟨c.source.symm f, c.target.injective ?_⟩
    funext i
    rw [c.action, c.source.apply_symm_apply, hf]

theorem read_surjective (hd' : d < p-1) : Function.Surjective c.readMoments := by
  intro y
  choose f hf using (fun i => moments_surjective hd' (y i))
  refine ⟨c.target.symm f, ?_⟩
  funext i
  change moments p d (c.target (c.target.symm f) i) = y i
  rw [c.target.apply_symm_apply, hf]

/-- The moment coordinates are an isomorphism on the entire cokernel. -/
def cokernel (hd : 0 < d) (hd' : d < p-1) : ((I → K) ⧸ F.range) ≃ₗ[K] Coeffs p d r n :=
  (Submodule.quotEquivOfEq _ _ (c.range_eq hd hd')).trans
    (c.readMoments.quotKerEquivOfSurjective (c.read_surjective hd'))

theorem cokernel_mk (hd : 0 < d) (hd' : d < p-1) (y : I → K) (i : Fin r × Fin n) :
    c.cokernel hd hd' (F.range.mkQ y) i = moments p d (c.target y i) := rfl

theorem boundary_moments [Fintype I] {A : Matrix I I ℤ_[p]} (hA : Presents A F)
    (hd : 0 < d) (hd' : d < p-1) {v : F.ker} {x y : I → ℤ_[p]}
    (hx : red x = v.val) (hy : A *ᵥ x = (p : ℤ_[p]) • y) (i : Fin r × Fin n) :
    c.cokernel hd hd' (boundary hA v) i = moments p d (c.target (red y) i) := by
  rw [boundary_eq hA hx hy, cokernel_mk]

end Chart
end PaperLean.Coordinates
