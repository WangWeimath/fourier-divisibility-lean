module

public import PaperLean.SymbolHecke

/-!
# The change of coordinates on symbol values

Both bases are integral. Their change of coordinates has unit
determinant, and each entry is an integral linear combination
of polynomial actions with lower left entry divisible by p.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {p L κ : ℕ} {I Ω R : Type*} [CommRing R]

/-- Ordering of the values and their monomial coefficients. -/
abbrev Order (Ω I : Type*) (κ : ℕ) := Ω ≃ I × Fin (κ+1)

def flatten (e : Order Ω I κ) (R : Type*) [CommRing R] :
    (I → Power R κ) ≃ₗ[R] (Ω → R) where
  toFun x i := x (e i).1 (e i).2
  invFun y i j := y (e.symm (i,j))
  left_inv x := by funext i j; simp
  right_inv y := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Frame

variable (b c : Frame (L*p) I) (e : Order Ω I κ) (χ : ZMod L →* R)

def coordinates : Symbol χ p κ ≃ₗ[R] (Ω → R) :=
  (b.evaluate χ κ).trans (flatten e R)

theorem coordinates_apply (f : Symbol χ p κ) (i : Ω) :
    b.coordinates e χ f i = f.val (b.base (e i).1) (e i).2 := rfl

variable [DecidableEq Ω]

theorem single_value [DecidableEq I] (i : I) (j : Ω) :
    b.evaluate χ κ ((b.coordinates e χ).symm (Pi.single j 1)) i =
      if i = (e j).1 then Pi.single (e j).2 1 else 0 := by
  funext l
  rw [coordinates, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  change (Pi.single j 1 : Ω → R) (e.symm (i,l)) = _
  by_cases h : i=(e j).1 <;> simp [h, Pi.single_apply, e.symm_apply_eq, Prod.ext_iff]

variable [Fintype Ω]

def transition : Matrix Ω Ω R :=
  LinearMap.toMatrix' ((b.coordinates e χ).symm.trans (c.coordinates e χ)).toLinearMap

theorem transition_action (v : Ω → R) :
    b.transition c e χ *ᵥ v = c.coordinates e χ ((b.coordinates e χ).symm v) :=
  LinearMap.toMatrix'_mulVec _ _

theorem transition_inverse :
    b.transition c e χ * c.transition b e χ = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec, transition_action, transition_action, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, one_mulVec]

theorem transition_unit : IsUnit (b.transition c e χ).det :=
  IsUnit.of_mul_eq_one _ (by rw [← det_mul, transition_inverse, det_one] :
    (b.transition c e χ).det * (c.transition b e χ).det = 1)

/-- Matrix entry of the change between two free divisor bases. -/
theorem transition_entry [DecidableEq I] (i j : Ω) :
    let w := b.orbit.repr (c.base (e i).1)
    b.transition c e χ i j =
      ∑ l ∈ w.support, (w l : R) * (if l.1 = (e j).1 then
        slash χ κ l.2.mat (e i).2 (e j).2 else 0) := by
  intro w
  rw [transition,LinearMap.toMatrix'_apply]
  change ((b.coordinates e χ).symm (Pi.single j 1)).val (c.base (e i).1) (e i).2 = _
  rw [b.expansion, Finset.sum_apply]
  apply sum_congr rfl
  intro l _
  rw [Pi.smul_apply, zsmul_eq_mul, single_value]
  split
  · rw [act_apply,mulVec_single_one]
    rfl
  · rw [map_zero,Pi.zero_apply]

open Truncation

variable [Fact p.Prime]

/-- The original action of the group ring satisfies the entrywise
hypothesis used to prove the crossing estimates at any precision. -/
theorem transition_polynomial (ψ : ZMod L →* ℤ_[p]) :
    PolynomialAction (b.transition c e ψ) (fun i => (e i).2.val) κ := by
  classical
  intro i j
  let w := b.orbit.repr (c.base (e i).1)
  let ι := ↥w.support
  let t : ι → Summand p := fun l => {
    coefficient := (w l : ℤ_[p]) * (if l.val.1 = (e j).1 then
      ψ (l.val.2.mat 1 1 : ZMod L) else 0)
    a := (l.val.2.mat 0 0 : ℤ_[p])
    b := (l.val.2.mat 0 1 : ℤ_[p])
    c := (l.val.2.mat 1 0 : ℤ_[p])
    d := (l.val.2.mat 1 1 : ℤ_[p])
    lower := by
      obtain ⟨a,ha⟩ := (Int.natCast_dvd_natCast.mpr (dvd_mul_left p L)).trans l.val.2.lower
      exact ⟨(a : ℤ_[p]),by rw [ha,Int.cast_mul,Int.cast_natCast]⟩ }
  let f := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,t ∘ f,?_⟩
  rw [transition_entry]
  rw [← Finset.sum_attach]
  refine (Equiv.sum_comp f (fun l : ι => (w l : ℤ_[p]) * (if l.val.1 = (e j).1 then
    slash ψ κ l.val.2.mat (e i).2 (e j).2 else 0))).symm.trans ?_
  refine sum_congr rfl fun a _ => ?_
  by_cases h : (f a).val.1 = (e j).1
  · simp [t, h, slash, symPower, Matrix.smul_apply, actionPolynomial,
      actionEntry, mul_assoc]
  · simp [t,h]

end Frame

end PaperLean.Symbols
