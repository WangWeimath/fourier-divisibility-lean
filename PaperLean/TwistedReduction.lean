module

public import PaperLean.TwistedMatrix

/-!
# Reduction of the twisted integral Taylor matrix

For any lifts of the points and weights with the stated residues, the
reduced action in H and G coordinates is the point matrix. This gives
the chart used to calculate the divided output.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Finset Matrix Coordinates Connecting Local
open Untwisted (Input Square reduce_series reduce_infinitySeries)
variable {p : ℕ} [Fact p.Prime] {d n r a : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
variable {u w : ZMod p → ℤ_[p]} {σ : ℤ_[p]}

theorem reduce_finite (a n : ℕ) (c : K) (v : K → R[X]) (g : R[X])
    (h : ∀ b, (v b).degree < n) (hg : g.degree < n)
    (hu : ∀ b, ρ (u b) = b) (hw : ∀ b, ρ (w b) = (b^d)⁻¹) :
    (finiteRow a n u w v g c).map ρ =
      g.map ρ + ∑ b, C (((b-c)^d)⁻¹) * (v b).map ρ := by
  rw [finiteRow, map_modByMonic ρ ((monic_X_sub_C _).pow n)]
  simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, map_C,
    hw, reduce_series, mul_one, Polynomial.map_pow, Polynomial.map_sub, map_X, hu]
  apply (modByMonic_eq_self_iff ((monic_X_sub_C c).pow n)).mpr
  rw [degree_pow, degree_X_sub_C]
  simp only [nsmul_eq_mul, mul_one]
  apply mem_degreeLT.mp
  apply Submodule.add_mem
  · exact mem_degreeLT.mpr (degree_map_le.trans_lt hg)
  · apply Submodule.sum_mem
    intro b _
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr (degree_map_le.trans_lt (h b)))

theorem reduce_infinity (a : ℕ) (u : K → R) (v : K → R[X])
    (hs : ρ σ = (-1 : K)^d) :
    (infinityRow a u σ v).map ρ = C ((-1 : K)^d) * ∑ b, (v b).map ρ := by
  rw [infinityRow, map_divByMonic ρ (monic_X_pow _)]
  simp only [Polynomial.map_mul, map_C, hs, Polynomial.map_sum, reduce_infinitySeries,
    Polynomial.map_pow, map_X]
  rw [← mul_sum, mul_left_comm, mul_divByMonic_cancel_left _ (monic_X_pow _)]

theorem red_source (hu : ∀ b, ρ (u b) = b) (x : Input p r n) (i : Fin r × Fin n) :
    source id r n (red x) i =
      (ρ ∘ (source u r n x i).1, ρ (source u r n x i).2) := by
  have he : ρ ∘ u = (id : K → K) := funext hu
  exact he ▸ source_map ρ u x i

theorem red_target (hu : ∀ b, ρ (u b) = b) (x : Input p r n) (i : Fin r × Fin n) :
    target id r n (red x) i =
      (ρ ∘ (target u r n x i).1, ρ (target u r n x i).2) := by
  have he : ρ ∘ u = (id : K → K) := funext hu
  exact he ▸ target_map ρ u x i

theorem matrix_point (a : ℕ) (hu : ∀ b, ρ (u b) = b)
    (hw : ∀ b, ρ (w b) = (b^d)⁻¹) (hs : ρ σ = (-1 : K)^d)
    (x : Input p r n) (b : Fin r) (i : Fin n) :
    target id r n (red (matrix a r n u w σ *ᵥ x)) (b,i) =
      point p d (source id r n (red x) (b,i)) := by
  rw [red_target hu, red_source hu]
  apply Prod.ext
  · funext c
    have hh := congrArg (fun f : R[X] => (f.map ρ).coeff i.val) (matrix_finite a u w σ x b c)
    rw [reduce_finite a n c (H u x b) (top u x b) (fun _ => poly_degree _) (poly_degree _) hu hw,
      coeff_map, poly_coeff, coeff_add, finsetSum_coeff] at hh
    simp only [H, top, coeff_C_mul, coeff_map, poly_coeff] at hh
    simp only [point, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, hh, div_eq_mul_inv]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · have hh := congrArg (fun f : R[X] => (f.map ρ).coeff i.val) (matrix_infinity a u w σ x b)
    rw [reduce_infinity _ _ _ hs, coeff_map, poly_coeff, coeff_C_mul, finsetSum_coeff] at hh
    simp only [H, coeff_map, poly_coeff] at hh
    exact hh

def matrixChart (a r n : ℕ) (hu : ∀ b, ρ (u b) = b)
    (hw : ∀ b, ρ (w b) = (b^d)⁻¹) (hs : ρ σ = (-1 : K)^d) :
    Chart ((matrix a r n u w σ).map ρ).mulVecLin d r n where
  source := source id r n
  target := target id r n
  action v i := by
    obtain ⟨x,rfl⟩ := red_surjective v
    rw [← presents_map]
    exact matrix_point a hu hw hs x i.1 i.2

end PaperLean.Twisted
