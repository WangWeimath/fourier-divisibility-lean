module

public import PaperLean.QuadraticRows
public import PaperLean.Canonical

/-!
# The integral matrix of the twisted Taylor system

We take the first n coefficients of the finite remainders and the
polynomial part at infinity in the target coordinates. The degree bounds
show that these coefficients recover the full rows. The construction
allows arbitrary point lifts, weights and sign.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Matrix Finset Coordinates
open Untwisted (Input Square)
variable {p : ℕ} [Fact p.Prime] {r n : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]

/-- Finite source component after coefficient reversal and substitution. -/
def H (u : K → R) (x : Input p r n) (b : Fin r) (c : K) : R[X] :=
  poly (fun i => (source u r n x (b,i)).1 c)

/-- Source component at infinity. -/
def top (u : K → R) (x : Input p r n) (b : Fin r) : R[X] :=
  poly (fun i => (source u r n x (b,i)).2)

private theorem poly_add (v w : Fin n → R) : poly (v+w) = poly v + poly w := by
  unfold poly
  rw [map_add]
  rfl

private theorem H_add (u : K → R) (x y : Input p r n) (b : Fin r) (c : K) :
    H u (x+y) b c = H u x b c + H u y b c := by
  rw [H, map_add]
  exact poly_add _ _

private theorem top_add (u : K → R) (x y : Input p r n) (b : Fin r) :
    top u (x+y) b = top u x b + top u y b := by
  rw [top, map_add]
  exact poly_add _ _

private theorem H_smul (u : K → R) (s : R) (x : Input p r n) (b : Fin r) (c : K) :
    H u (s • x) b c = s • H u x b c := by
  rw [H, map_smul]
  exact poly_smul _ _

private theorem top_smul (u : K → R) (s : R) (x : Input p r n) (b : Fin r) :
    top u (s • x) b = s • top u x b := by
  rw [top, map_smul]
  exact poly_smul _ _

/-- Read the coefficient of each target row in the Taylor coordinates. -/
def coefficientAction (a r n : ℕ) (u w : K → R) (σ : R) :
    Input p r n →ₗ[R] (Fin r × Fin n → (K → R) × R) where
  toFun x i := (fun c => (finiteRow a n u w (H u x i.1) (top u x i.1) c).coeff i.2.val,
    (infinityRow a u σ (H u x i.1)).coeff i.2.val)
  map_add' x y := by
    funext i
    apply Prod.ext
    · funext c
      simp only [Pi.add_apply, Prod.fst_add, finiteRow, top_add, H_add, mul_add,
        sum_add_distrib, add_add_add_comm (top u x i.1) (top u y i.1), add_modByMonic, coeff_add]
    · simp only [Pi.add_apply, Prod.snd_add, infinityRow, H_add, mul_add, sum_add_distrib,
        add_divByMonic, coeff_add]
  map_smul' s x := by
    funext i
    apply Prod.ext
    · funext c
      simp only [Pi.smul_apply, Prod.smul_fst, finiteRow, top_smul, H_smul, mul_smul_comm,
        ← smul_sum, ← smul_add, ← modByMonicHom_apply, map_smul,
        AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply]
    · simp only [Pi.smul_apply, Prod.smul_snd, infinityRow, H_smul, mul_smul_comm,
        ← smul_sum, ← divByMonicHom_apply, map_smul,
        AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply]

/-- The twisted matrix in the original coefficient basis. -/
def matrix (a r n : ℕ) (u w : K → R) (σ : R) : Square p r n :=
  LinearMap.toMatrix' ((target u r n).symm.toLinearMap.comp (coefficientAction a r n u w σ))

theorem matrix_action (a : ℕ) (u w : K → R) (σ : R) (x : Input p r n) :
    target u r n (matrix a r n u w σ *ᵥ x) = coefficientAction a r n u w σ x := by
  rw [matrix, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

private theorem recover (f : R[X]) (hf : f.degree < n) :
    poly (fun i : Fin n => f.coeff i.val) = f := by
  let v : degreeLT R n := ⟨f, mem_degreeLT.mpr hf⟩
  exact congrArg Subtype.val ((degreeLTEquiv R n).symm_apply_apply v)

/-- In each finite chart the matrix gives precisely the Taylor remainder. -/
theorem matrix_finite (a : ℕ) (u w : K → R) (σ : R) (x : Input p r n) (b : Fin r) (c : K) :
    poly (fun i => (target u r n (matrix a r n u w σ *ᵥ x) (b,i)).1 c) =
      finiteRow a n u w (H u x b) (top u x b) c := by
  rw [matrix_action]
  refine recover (n := n) (finiteRow a n u w (H u x b) (top u x b) c) ?_
  have he : ((X-C (u c))^n).degree = (n : WithBot ℕ) := by
    rw [degree_pow, degree_X_sub_C]
    simp
  rw [← he]
  exact degree_modByMonic_lt _ ((monic_X_sub_C _).pow n)

private theorem degree_infinity (a : ℕ) (u : K → R) (σ : R) (x : Input p r n) (b : Fin r) :
    (infinityRow a u σ (H u x b)).degree < n := by
  by_cases hn : n = 0
  · subst n
    have hh (z : K) : H u x b z = 0 := by rw [H, poly_sum]; simp
    simp [infinityRow, hh]
  unfold infinityRow
  apply degree_le_natDegree.trans_lt
  norm_cast
  rw [natDegree_divByMonic _ (monic_X_pow _), natDegree_X_pow]
  have hsum : (∑ z : K, Denominator.infinitySeries a (u z) * H u x b z).natDegree ≤
      p^(a+1) + (n-1) := by
    apply natDegree_sum_le_of_forall_le
    intro z _
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · unfold Denominator.infinitySeries
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    · by_cases hz : H u x b z = 0
      · simp [hz]
      have h := (natDegree_lt_iff_degree_lt hz).mpr (poly_degree _)
      omega
  exact (Nat.sub_le_sub_right ((natDegree_C_mul_le _ _).trans hsum) _).trans_lt (by omega)

/-- At infinity the matrix gives the polynomial part with its sign σ. -/
theorem matrix_infinity (a : ℕ) (u w : K → R) (σ : R) (x : Input p r n) (b : Fin r) :
    poly (fun i => (target u r n (matrix a r n u w σ *ᵥ x) (b,i)).2) =
      infinityRow a u σ (H u x b) := by
  rw [matrix_action]
  exact recover _ (degree_infinity a u σ x b)

end PaperLean.Twisted
