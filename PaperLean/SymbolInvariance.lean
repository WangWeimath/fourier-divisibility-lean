module

public import PaperLean.SymbolMatrix

/-!
# Independence of representatives and coefficient order

The double coset and equivariance imply that the action is independent
of the lifts and of their precision. The reversed characteristic
polynomial is also independent of the chosen coordinates.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix Polynomial Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

namespace Setup
variable {R : Type*} [CommRing R]

theorem hecke_eq (u v : Setup L p) (χ : ZMod L →* R) (κ : ℕ) :
    u.hecke χ κ = v.hecke χ κ := by
  have hh (a : K) := (v.double_coset _).mp (u.sigma_mem a)
  choose t h he using hh
  have ht : Function.Injective t := by
    intro a b e
    have hm : u.sigma a = ((h a)*(h b)⁻¹).mat * u.sigma b := by
      rw [he,he,Level.mul_mat,Matrix.mul_assoc,← Matrix.mul_assoc (h b)⁻¹.mat,
        Level.inv_mul_mat, Matrix.one_mul, e]
    exact u.disjoint (g := 1) (h := h a * (h b)⁻¹) ((Matrix.one_mul _).trans hm)
  let perm := Equiv.ofBijective t (Finite.injective_iff_bijective.mp ht)
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply LinearMap.ext
  intro D
  rw [hecke_apply, hecke_apply, ← Equiv.sum_comp perm
    (fun a => act χ (v.sigma a) (f.val (push (v.preservesSigma a) D)))]
  apply sum_congr rfl
  intro a _
  have hD : push (u.preservesSigma a) D =
      translate (push (v.preservesSigma (t a)) D) (h a)⁻¹ := by
    unfold translate
    rw [← push_mul]
    apply push_congr
    rw [inv_inv, he]
  rw [hD, equivariant, ← act_mul χ (h a)⁻¹.mat _ (h a)⁻¹.forget.lower, he,
    ← Matrix.mul_assoc, Level.inv_mul_mat, Matrix.one_mul]
  rfl

end Setup

section Invariance

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def inBasis (c : M ≃ₗ[R] (I → R)) (U : Module.End R M) : Matrix I I R :=
  LinearMap.toMatrix' (c.toLinearMap.comp (U.comp c.symm.toLinearMap))

theorem cyclic (A : Matrix I J R) (B : Matrix J I R) :
    (A*B).charpolyRev = (B*A).charpolyRev := by
  rw [charpolyRev, charpolyRev, Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul,
    det_one_sub_mul_comm, Matrix.mul_smul]

theorem invariant (c : M ≃ₗ[R] (I → R)) (d : M ≃ₗ[R] (J → R)) (U : Module.End R M) :
    (inBasis c U).charpolyRev = (inBasis d U).charpolyRev := by
  let A := LinearMap.toMatrix' (c.toLinearMap.comp (U.comp d.symm.toLinearMap))
  let B := LinearMap.toMatrix' (d.toLinearMap.comp c.symm.toLinearMap)
  have hc : inBasis c U = A * B := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [A,B,inBasis, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hd : inBasis d U = B * A := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [A,B,inBasis, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [hc, hd, cyclic]

end Invariance

/-- The coefficient definition of height on a finite free module.
The witness is a coordinate system, and the next theorem permits any
other coordinate system. -/
def OperatorHeight {M : Type*} [AddCommGroup M] [Module O M] (U : Module.End O M)
    (s : ℕ) (h : ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (c : M ≃ₗ[O] (I → O)),
    Height (inBasis c U) s h

theorem height_iff {M : Type*} [AddCommGroup M] [Module O M] (U : Module.End O M)
    {J : Type} [Fintype J] [DecidableEq J] (d : M ≃ₗ[O] (J → O)) (s : ℕ) (h : ℤ) :
    OperatorHeight U s h ↔ Height (inBasis d U) s h := by
  constructor
  · rintro ⟨I,hI,hI',c,hc⟩
    unfold Height at hc ⊢
    rwa [invariant c d] at hc
  · exact fun he => ⟨J,inferInstance,inferInstance,d,he⟩

end PaperLean.Symbols
