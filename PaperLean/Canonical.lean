module

public import PaperLean.UntwistedBoundary

/-!
# A matrix for the integral Taylor system

The target coefficients are read from the undoubled polynomial rows. At
infinity the numerator has degree strictly below P+n, so taking its
polynomial part after division by X^P leaves at most n coefficients.
Both row identities hold over the p-adic integers, before reduction.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Untwisted

open Polynomial Matrix Finset Coordinates
variable {p : ℕ} [Fact p.Prime] {r n a t : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]

private theorem poly_add (v w : Fin n → R) : poly (v+w) = poly v + poly w := by
  unfold poly
  rw [map_add]
  rfl

private theorem H_add (x y : Input p r n) (b : Fin r) (c : K) :
    H (x+y) b c = H x b c + H y b c := by
  unfold H
  rw [map_add]
  exact poly_add _ _

private theorem top_add (x y : Input p r n) (b : Fin r) :
    top (x+y) b = top x b + top y b := by
  unfold top
  rw [map_add]
  exact poly_add _ _

private theorem H_smul (s : R) (x : Input p r n) (b : Fin r) (c : K) :
    H (s • x) b c = s • H x b c := by
  unfold H
  rw [map_smul]
  exact poly_smul _ _

private theorem top_smul (s : R) (x : Input p r n) (b : Fin r) :
    top (s • x) b = s • top x b := by
  unfold top
  rw [map_smul]
  exact poly_smul _ _

/-- Finite polynomial row in G coordinates, with no doubling. -/
def finitePolynomial (a : ℕ) (b : Fin r) (c : K) : Input p r n →ₗ[R] R[X] where
  toFun x := modByMonicHom ((X-C (Reciprocal.lift c))^n)
    (top x b + ∑ z : K, C (Reciprocal.weight a (z-c)) *
      Denominator.series a (Reciprocal.lift ((z-c)⁻¹)) (X-C (Reciprocal.lift c)) * H x b z)
  map_add' x y := by
    simp only [top_add, H_add, mul_add, sum_add_distrib, map_add]
    rw [add_add_add_comm]
  map_smul' s x := by
    simp only [top_smul, H_smul, mul_smul_comm, ← smul_sum, ← smul_add, map_smul,
      RingHom.id_apply]

/-- The negative sign comes from the last row of the untwisted matrix. -/
def infinityPolynomial (a : ℕ) (b : Fin r) : Input p r n →ₗ[R] R[X] where
  toFun x := -divByMonicHom (X^(p^(a+1)))
    (∑ z : K, Denominator.infinitySeries a (Reciprocal.lift z) * H x b z)
  map_add' x y := by
    simp only [H_add, mul_add, sum_add_distrib, map_add, neg_add]
  map_smul' s x := by
    simp only [H_smul, mul_smul_comm, ← smul_sum, map_smul, smul_neg, RingHom.id_apply]

theorem degree_finitePolynomial (a : ℕ) (b : Fin r) (c : K) (x : Input p r n) :
    (finitePolynomial a b c x).degree < n := by
  have he : ((X-C (Reciprocal.lift c))^n).degree = (n : WithBot ℕ) := by
    rw [degree_pow, degree_X_sub_C]
    simp
  rw [← he]
  exact degree_modByMonic_lt _ ((monic_X_sub_C _).pow n)

private theorem infinitySeries_bound (a : ℕ) (v : R) :
    (Denominator.infinitySeries a v).natDegree ≤ p^(a+1) := by
  unfold Denominator.infinitySeries
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.sub_le _ _

theorem degree_infinityPolynomial (a : ℕ) (b : Fin r) (x : Input p r n) :
    (infinityPolynomial a b x).degree < n := by
  by_cases hn : n = 0
  · subst n
    have hh (z : K) : H x b z = 0 := by rw [H, poly_sum]; simp
    simp [infinityPolynomial, hh]
  simp only [infinityPolynomial, LinearMap.coe_mk, AddHom.coe_mk, degree_neg,
    divByMonicHom_apply]
  apply degree_le_natDegree.trans_lt
  norm_cast
  rw [natDegree_divByMonic _ (monic_X_pow _), natDegree_X_pow]
  have hsum : (∑ z : K, Denominator.infinitySeries a (Reciprocal.lift z) *
      H x b z).natDegree ≤ p^(a+1) + (n-1) := by
    apply natDegree_sum_le_of_forall_le
    intro z _
    apply natDegree_mul_le.trans
    apply Nat.add_le_add (infinitySeries_bound _ _)
    by_cases hz : H x b z = 0
    · simp [hz]
    have h := (natDegree_lt_iff_degree_lt hz).mpr (poly_degree _)
    omega
  omega

/-- Extract the first n coefficients of each target polynomial. -/
def coefficientAction (p r n a : ℕ) [Fact p.Prime] :
    Input p r n →ₗ[ℤ_[p]] (Fin r × Fin n → (ZMod p → ℤ_[p]) × ℤ_[p]) where
  toFun x i := (fun c => (finitePolynomial a i.1 c x).coeff i.2.val,
    (infinityPolynomial a i.1 x).coeff i.2.val)
  map_add' x y := by
    funext i
    exact Prod.ext (funext fun c => by simp) (by simp)
  map_smul' s x := by
    funext i
    exact Prod.ext (funext fun c => by simp) (by simp)

/-- The canonical integral matrix in the original coefficient basis. -/
def canonical (p r n a : ℕ) [Fact p.Prime] : Square p r n :=
  LinearMap.toMatrix' ((target Reciprocal.lift r n).symm.toLinearMap.comp
    (coefficientAction p r n a))

theorem canonical_action (a : ℕ) (x : Input p r n) :
    target Reciprocal.lift r n (canonical p r n a *ᵥ x) = coefficientAction p r n a x := by
  rw [canonical, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

private theorem recover (f : R[X]) (hf : f.degree < n) :
    poly (fun i : Fin n => f.coeff i.val) = f := by
  let v : degreeLT R n := ⟨f, mem_degreeLT.mpr hf⟩
  exact congrArg Subtype.val ((degreeLTEquiv R n).symm_apply_apply v)

/-- The doubled finite row agrees exactly with the prescribed Taylor remainder. -/
theorem canonical_finite (a : ℕ) (x : Input p r n) (b : Fin r) (c : K) :
    row (G (canonical p r n a *ᵥ x) b) c = integralFinite a n c (H x b) (top x b) := by
  unfold G row
  rw [canonical_action]
  change 2 * poly (fun i : Fin n => (finitePolynomial a b c x).coeff i.val) = _
  rw [recover _ (degree_finitePolynomial _ _ _ _)]
  rfl

/-- The doubled row at infinity agrees exactly with the signed polynomial part. -/
theorem canonical_infinity (a : ℕ) (x : Input p r n) (b : Fin r) :
    lastRow (G (canonical p r n a *ᵥ x) b) = integralInfinity a (H x b) := by
  unfold G lastRow
  rw [canonical_action]
  change 2 * poly (fun i : Fin n => (infinityPolynomial a b x).coeff i.val) = _
  rw [recover _ (degree_infinityPolynomial _ _ _)]
  simp only [infinityPolynomial, LinearMap.coe_mk, AddHom.coe_mk, integralInfinity,
    divByMonicHom_apply, mul_neg]

/-- The exact row identities imply the two congruences for every truncation length. -/
theorem canonical_law (p r n a : ℕ) [Fact p.Prime] :
    TaylorLaw (canonical p r n a) a where
  finite x b c := by rw [canonical_finite, sub_self]; exact dvd_zero _
  infinity x b := by rw [canonical_infinity, sub_self]; exact dvd_zero _

/-- The local determinant and integral inverse formula for the explicit
matrix, with only arithmetic assumptions on the parameters. -/
theorem canonical_valuation (r : ℕ) (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) :
    let n := p*p^a-t+1
    let A := canonical p r n a
    A.det ≠ 0 ∧ A.det.valuation = 2*r*n ∧
    ∃ B : Square p r n, B.map (algebraMap R ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap R ℚ_[p]))⁻¹ :=
  (canonical_law p r _ a).valuation hp5 ht htq

end PaperLean.Untwisted
