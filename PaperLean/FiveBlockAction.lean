module

public import PaperLean.FiveOutput

/-!
# Matrix identities for the four rectangular blocks

The polynomial identities hold on all input vectors. We identify
the coefficient maps with the integral blocks reduced modulo 625,
then specialize one input at a time.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset Matrix
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {a Q n t : ℕ}
local notation "q" => (5^a)
local notation "N" => (length q t)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)

theorem output_row (t : ℕ) (x : Low n → S) (z : Point → S)
    (c : Point) {i : ℕ} (hi : i < n+5) :
    (output t x z c).coeff i =
      (∑ j : Low n, φ (entry t i c j.1.val j.2) * x j) +
      ∑ b : Point, φ (entry t i c n b) * z b := by
  simp only [output, response, finsetSum_coeff, coeff_add, coeff_C_mul,
    column_coeff _ _ _ _ hi, sum_add_distrib, entry_mod, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [mul_comm]

theorem low_action (Q t : ℕ) (x : Low (length Q t) → S) (z : Point → S) :
    lowRows t x z = (blocks Q t).A.map φ *ᵥ x + (blocks Q t).C.map φ *ᵥ z := by
  funext ⟨i,c⟩
  exact output_row t x z c (i := i.val) (by omega)

theorem high_action (Q t : ℕ) (x : Low (length Q t) → S) (z : Point → S) :
    highRows t x z = (blocks Q t).R.map φ *ᵥ x + (blocks Q t).E.map φ *ᵥ z := by
  funext ⟨i,c⟩
  exact output_row t x z c (i := length Q t + i.val) (by omega)

theorem component_action {I J : Fin Q → Type*} [∀ r, Fintype (J r)]
    (M : ∀ r, Matrix (I r) (J r) S) (v : (Σ r, J r) → S) (r : Fin Q) (i : I r) :
    (blockDiagonal' M *ᵥ v) ⟨r,i⟩ = (M r *ᵥ fun j => v ⟨r,j⟩) i := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, sum_eq_single_of_mem r (mem_univ _)]
  · simp only [blockDiagonal'_apply_eq, mulVec, dotProduct]
  · intro s _ hs
    exact sum_eq_zero fun j _ => by rw [blockDiagonal'_apply_ne _ _ _ hs.symm, zero_mul]

theorem partLow_action (t : ℕ) (x : ComponentLow Q t → S) (z : ComponentPoint Q → S) :
    partLow t x z = componentA Q t *ᵥ x + componentC Q t *ᵥ z := by
  funext ⟨r,i⟩
  rw [Pi.add_apply, componentA, componentC, component_action, component_action]
  exact congrFun (low_action 1 (componentType t r) (piece x r) (fun b => z ⟨r,b⟩)) i

theorem partHigh_action (t : ℕ) (x : ComponentLow Q t → S) (z : ComponentPoint Q → S) :
    partHigh t x z = componentR Q t *ᵥ x + componentE Q t *ᵥ z := by
  funext ⟨r,i⟩
  rw [Pi.add_apply, componentR, componentE, component_action, component_action]
  exact congrFun (high_action 1 (componentType t r) (piece x r) (fun b => z ⟨r,b⟩)) i

/-- Matrix forms of the forward and inverse linear equivalences. -/
def coordinates {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : (I → S) ≃ₗ[S] (J → S)) : Coordinates I J where
  forward := LinearMap.toMatrix' e.toLinearMap
  backward := LinearMap.toMatrix' e.symm.toLinearMap
  right_inv := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, one_mulVec]
  left_inv := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, one_mulVec]

theorem coordinates_action {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : (I → S) ≃ₗ[S] (J → S)) (x : I → S) :
    (coordinates e).forward *ᵥ x = e x :=
  LinearMap.toMatrix'_mulVec _ _

theorem reassembly_low (ht : t=1 ∨ t=2) (ha : 4 ≤ a) :
    (blocks q t).A.map φ =
      (coordinates (separate target ht (q_pos a)).symm).forward *
        (componentA q t - LinearMap.toMatrix' (correction t (q_pos a)) * componentR q t) *
          (coordinates (separate source ht (q_pos a))).forward := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have he := reassembled_low ht ha (Pi.single j 1) 0
  simp only [low_action, partLow_action, partHigh_action, map_zero, mulVec_zero, add_zero] at he
  simp only [← mulVec_mulVec, sub_mulVec, LinearMap.toMatrix'_mulVec, coordinates, LinearEquiv.coe_coe]
  exact he

theorem reassembly_extra (ht : t=1 ∨ t=2) (ha : 4 ≤ a) :
    (blocks q t).C.map φ =
      (coordinates (separate target ht (q_pos a)).symm).forward *
        ((componentC q t - LinearMap.toMatrix' (correction t (q_pos a)) * componentE q t) *
          LinearMap.toMatrix' (distribute q t)) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have he := reassembled_low ht ha 0 (Pi.single j 1)
  simp only [low_action, partLow_action, partHigh_action, map_zero, mulVec_zero, zero_add] at he
  simp only [← mulVec_mulVec, sub_mulVec, LinearMap.toMatrix'_mulVec, coordinates, LinearEquiv.coe_coe]
  exact he

theorem reassembly_omitted (ht : t=1 ∨ t=2) (ha : 4 ≤ a) :
    (blocks q t).R.map φ = (LinearMap.toMatrix' (readTail q t) * componentR q t) *
      (coordinates (separate source ht (q_pos a))).forward := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have he := reassembled_high ht ha (Pi.single j 1) 0
  simp only [high_action, partHigh_action, map_zero, mulVec_zero, add_zero] at he
  simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, coordinates, LinearEquiv.coe_coe]
  exact he

theorem reassembly_corner (ht : t=1 ∨ t=2) (ha : 4 ≤ a) :
    (blocks q t).E.map φ = LinearMap.toMatrix' (readTail q t) * componentE q t *
      LinearMap.toMatrix' (distribute q t) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have he := reassembled_high ht ha 0 (Pi.single j 1)
  simp only [high_action, partHigh_action, map_zero, mulVec_zero, zero_add] at he
  simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exact he

end PaperLean.Five.System
