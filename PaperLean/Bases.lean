module

public import PaperLean.Coordinates

/-!
# The H and G changes of basis in Appendix A.2

A point is either a finite label or infinity. The finite substitutions
use arbitrary lifts of the labels, so the construction works over both
the p-adic integers and the residue field. No invertibility assumptions
are needed for these changes of basis.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Coordinates

open Polynomial Local Connecting Matrix
variable {R S β : Type*} [CommRing R] [CommRing S] {n r : ℕ}

abbrev Index (β : Type*) (r n : ℕ) := Fin r × Fin n × Option β

/-- The X-coefficient vector regarded as a polynomial. -/
def poly (v : Fin n → R) : R[X] := ((degreeLTEquiv R n).symm v).val

@[simp] theorem poly_coeff (v : Fin n → R) (i : Fin n) :
    (poly v).coeff i.val = v i := congrFun ((degreeLTEquiv R n).apply_symm_apply v) i

theorem poly_degree (v : Fin n → R) : (poly v).degree < n :=
  mem_degreeLT.mp ((degreeLTEquiv R n).symm v).property

theorem poly_sum (v : Fin n → R) : poly v = ∑ i, C (v i) * X^i.val := by
  simp only [C_mul_X_pow_eq_monomial]
  rfl

theorem poly_map (φ : R →+* S) (v : Fin n → R) :
    (poly v).map φ = poly (fun i => φ (v i)) := by
  rw [poly_sum, poly_sum, Polynomial.map_sum]
  simp

theorem poly_smul (a : R) (v : Fin n → R) : poly (a • v) = a • poly v := by
  unfold poly
  rw [map_smul]
  rfl

/-- Reversal of the n coefficient positions. -/
def reverse (R : Type*) [CommRing R] (n : ℕ) : (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun v i := v i.rev
  invFun v i := v i.rev
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def substitute (b : R) (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun v i := ((poly v).comp (C b - X)).coeff i.val
  map_add' v w := by funext i; simp [poly, add_comp]
  map_smul' a v := by funext i; simp [poly, smul_eq_C_mul, mul_comp]

theorem substitute_poly (b : R) (v : Fin n → R) :
    poly (substitute b n v) = (poly v).comp (C b-X) := by
  ext i
  by_cases hi : i < n
  · exact poly_coeff _ ⟨i,hi⟩
  rw [(degree_lt_iff_coeff_zero _ n).mp (poly_degree _) i (by omega)]
  symm
  by_cases hv : poly v = 0
  · simp [hv]
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt natDegree_comp_le
  have hs : (C b - X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have hn := (natDegree_lt_iff_degree_lt hv).mpr (poly_degree v)
  exact (Nat.mul_le_mul_left _ hs).trans_lt (by simpa using hn.trans_le (le_of_not_gt hi))

theorem substitute_inv (b : R) (v : Fin n → R) :
    substitute b n (substitute b n v) = v := by
  funext i
  rw [← poly_coeff (substitute b n (substitute b n v)) i, substitute_poly, substitute_poly,
    comp_assoc, sub_comp, C_comp, X_comp, sub_sub_cancel, comp_X, poly_coeff]

/-- The map v(X) ↦ v(b-X) is an involution over any commutative ring. -/
def atFinite (b : R) (n : ℕ) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.ofBijective (substitute b n) (Function.Involutive.bijective (substitute_inv b))

/-- Reindex the point and degree coordinates and apply the specified
change of basis on each point separately. -/
def transform (r : ℕ) (f : β → ((Fin n → R) ≃ₗ[R] (Fin n → R)))
    (g : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    (Index β r n → R) ≃ₗ[R] (Fin r × Fin n → (β → R) × R) where
  toFun x i := (fun b => f b (fun j => x (i.1,j,some b)) i.2,
    g (fun j => x (i.1,j,none)) i.2)
  invFun y i := match i.2.2 with
    | some b => (f b).symm (fun j => (y (i.1,j)).1 b) i.2.1
    | none => g.symm (fun j => (y (i.1,j)).2) i.2.1
  left_inv x := by
    funext ⟨a,i,b⟩
    cases b <;> simp
  right_inv y := by
    funext ⟨a,i⟩
    apply Prod.ext
    · funext b
      simp
    · simp
  map_add' x y := by
    funext ⟨a,i⟩
    apply Prod.ext
    · funext b
      exact congrFun (map_add (f b) (fun j => x (a,j,some b)) (fun j => y (a,j,some b))) i
    · exact congrFun (map_add g (fun j => x (a,j,none)) (fun j => y (a,j,none))) i
  map_smul' s x := by
    funext ⟨a,i⟩
    apply Prod.ext
    · funext b
      exact congrFun (map_smul (f b) s (fun j => x (a,j,some b))) i
    · exact congrFun (map_smul g s (fun j => x (a,j,none))) i

def source (b : β → R) (r n : ℕ) :=
  transform r (fun t => (reverse R n).trans (atFinite (b t) n)) (LinearEquiv.refl R _)

def target (b : β → R) (r n : ℕ) :=
  transform r (fun t => atFinite (b t) n) (reverse R n)

theorem source_finite (b : β → R) (x : Index β r n → R) (a : Fin r) (t : β) :
    poly (fun i => (source b r n x (a,i)).1 t) =
      ∑ j : Fin n, C (x (a,j,some t)) * (C (b t)-X)^j.rev.val := by
  change poly (substitute (b t) n (reverse R n (fun i => x (a,i,some t)))) = _
  rw [substitute_poly, poly_sum, sum_comp]
  rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j : Fin n =>
    C (x (a,j,some t)) * (C (b t)-X)^j.rev.val)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [reverse, mul_comp, pow_comp]

theorem target_finite (b : β → R) (y : Index β r n → R) (a : Fin r) (t : β) :
    poly (fun i => (target b r n y (a,i)).1 t) =
      ∑ j : Fin n, C (y (a,j,some t)) * (C (b t)-X)^j.val := by
  change poly (substitute (b t) n (fun i => y (a,i,some t))) = _
  rw [substitute_poly, poly_sum, sum_comp]
  simp [mul_comp, pow_comp]

theorem source_infinity (b : β → R) (x : Index β r n → R) (a : Fin r) :
    poly (fun i => (source b r n x (a,i)).2) =
      ∑ j : Fin n, C (x (a,j,none)) * X^j.val := poly_sum _

theorem target_infinity (b : β → R) (y : Index β r n → R) (a : Fin r) :
    poly (fun i => (target b r n y (a,i)).2) =
      ∑ j : Fin n, C (y (a,j,none)) * X^j.rev.val := by
  rw [poly_sum, ← Equiv.sum_comp (Fin.revPerm (n := n))
    (fun j : Fin n => C (y (a,j,none)) * X^j.rev.val)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [target, transform, reverse]

private theorem sub_map (φ : R →+* S) (b : R) (v : Fin n → R) (i : Fin n) :
    φ (substitute b n v i) = substitute (φ b) n (fun j => φ (v j)) i := by
  change φ (((poly v).comp (C b-X)).coeff i.val) = _
  rw [← coeff_map, Polynomial.map_comp, poly_map, Polynomial.map_sub, map_C, map_X]
  rfl

theorem source_map (φ : R →+* S) (b : β → R) (x : Index β r n → R) (i : Fin r × Fin n) :
    source (φ ∘ b) r n (φ ∘ x) i =
      (φ ∘ (source b r n x i).1, φ (source b r n x i).2) := by
  refine Prod.ext (funext fun t => ?_) rfl
  exact (sub_map φ (b t) (fun j => x (i.1,j.rev,some t)) i.2).symm

theorem target_map (φ : R →+* S) (b : β → R) (x : Index β r n → R) (i : Fin r × Fin n) :
    target (φ ∘ b) r n (φ ∘ x) i =
      (φ ∘ (target b r n x i).1, φ (target b r n x i).2) := by
  refine Prod.ext (funext fun t => ?_) rfl
  exact (sub_map φ (b t) (fun j => x (i.1,j,some t)) i.2).symm

variable {p : ℕ} [Fact p.Prime] {d k e : ℕ}
local notation "K" => ZMod p

/-- The Taylor equations for the concrete coefficient arrays of the paper. -/
def TaylorAction (A : Matrix (Index K r n) (Index K r n) ℤ_[p]) (k e : ℕ) : Prop :=
  ∀ (x : Index K r n → ℤ_[p]) (b : Fin r), TaylorRows.rows p k e
    (fun i => source id r n (red x) (b,i)) (fun i => target id r n (red (A *ᵥ x)) (b,i))

def TaylorAction.chart {A : Matrix (Index K r n) (Index K r n) ℤ_[p]}
    (h : TaylorAction A k e) (hn : n ≤ p^k) (hd : 0 < d) (hexp : e+d = 1 ∨ e+d = p) :
    Chart (A.map PadicInt.toZMod).mulVecLin d r n := by
  refine ofTaylor hn hd hexp (source id r n) (target id r n) ?_
  intro x b
  obtain ⟨y,rfl⟩ := red_surjective x
  simpa only [presents_map A y] using h y b

end PaperLean.Coordinates
