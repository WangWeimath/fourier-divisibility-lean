module

public import PaperLean.Operator
public import PaperLean.Projective
import Mathlib.Tactic.Ring

/-!
# The finite sum in equation values

Each column is a monomial at one projective point. The summand uses
the product of the change of representative and the double coset
matrix. Reindexing by the image of the point removes one term from
the projective line. Right multiplication by diag(p,1) then gives the
degree factor. The final theorems use an unsigned change of basis.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix Polynomial Truncation
open Untwisted (Ix)
variable {p : ℕ} [Fact p.Prime] {r n a t κ s : ℕ}
  {J H : Type*} {h : H → ℕ}
  {m : J → Fin r × Option (ZMod p)} {l : H → Fin r × Option (ZMod p)}
  {v : ZMod p → ℤ_[p]} {g ginv : Option (ZMod p) → Mat2 p}

local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "N" => (p*p^a-t+1)
local notation "D" => ((p+1)/2)
local notation "Ω" => ((Ix p r N ⊕ J) ⊕ H)

theorem scale_coeff (M : Mat2 p) (κ j i : ℕ) :
    (actionPolynomial (M * !![(p : R),0;0,1]) κ j).coeff i =
      (p : R)^i * (actionPolynomial M κ j).coeff i := by
  have he : actionPolynomial (M * !![(p : R),0;0,1]) κ j =
      (actionPolynomial M κ j).comp (C (p : R) * X) := by
    conv_lhs => rw [Matrix.eta_fin_two M, Matrix.mul_fin_two]
    simp [actionPolynomial, mul_comp, pow_comp, add_comp, mul_assoc]
  rw [he, comp_C_mul_X_coeff, mul_comm]

/-- Contribution of a single input monomial to the sum over the p cosets.
The product is (g_b⁻¹ g_c g_u)(g_u⁻¹ g₀ d_p). -/
def valueEntry (κ : ℕ) (g ginv : Option K → Mat2 p) (x y : Symmetry.Index p) : R :=
  ∑ u : K, if point x.2 u = y.2 then
    (actionPolynomial ((ginv y.2 * g x.2 * g (some u)) *
      (ginv (some u) * g (some 0) * !![(p : R),0;0,1])) κ y.1).coeff x.1
    else 0

theorem RepresentativesAt.value (hg : RepresentativesAt s v g ginv)
    (κ : ℕ) (x y : Symmetry.Index p) :
    (-1 : R)^(κ+x.1) * valueEntry κ g ginv x y =
      (p : R)^x.1 * signedEntry κ g ginv x y := by
  let f : Option K → R := fun b => if b = y.2 then
    (actionPolynomial (ginv y.2 * g x.2 * g (some 0) * !![(p : R),0;0,1]) κ y.1).coeff x.1
    else 0
  have hv : valueEntry κ g ginv x y = ∑ u : K, f (point x.2 u) := by
    apply Finset.sum_congr rfl
    intro u _
    have hi : g (some u) * ginv (some u) = 1 := mul_eq_one_comm.mp (hg.inverse _)
    have he : (ginv y.2 * g x.2 * g (some u)) *
        (ginv (some u) * g (some 0) * !![(p : R),0;0,1]) =
        ginv y.2 * g x.2 * g (some 0) * !![(p : R),0;0,1] := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (ginv y.2 * g x.2), hi,
        Matrix.mul_one]
    rw [he]
  rw [hv, point_sum, Finset.sum_eq_single_of_mem y.2 (Finset.mem_univ _)]
  · simp only [f, ite_true, scale_coeff, signedEntry]
    split <;> ring
  · intro b _ hb
    simp [f,hb]

/-- Equation values in the original, unsigned polynomial coordinates. -/
def values (n κ : ℕ) (h : H → ℕ) (m : J → Fin r × Option K)
    (l : H → Fin r × Option K) (g ginv : Option K → Mat2 p) :
    Matrix ((Ix p r n ⊕ J) ⊕ H) ((Ix p r n ⊕ J) ⊕ H) R :=
  Matrix.of fun i j =>
    let x := address n h m l i
    let y := address n h m l j
    if x.1 = y.1 then valueEntry κ g ginv x.2 y.2 else 0

section Signs
variable {I : Type*} [Fintype I] [DecidableEq I] {B : Matrix I I ℤ_[p]} {e : I → ℕ}

def signs (p : ℕ) [Fact p.Prime] (κ : ℕ) (e : I → ℕ) : Matrix I I ℤ_[p] :=
  diagonal fun i => (-1 : ℤ_[p])^(κ+e i)

theorem signs_unit (unit : IsUnit B.det) (e : I → ℕ) (κ : ℕ) :
    IsUnit (signs p κ e * B).det := by
  rw [det_mul, signs, det_diagonal]
  exact IsUnit.mul (IsUnit.prod_iff.mpr fun i _ => (isUnit_one.neg).pow _) unit

theorem signs_action (act : PolynomialAction B e κ) :
    PolynomialAction (signs p κ e * B) e κ := by
  intro i j
  obtain ⟨k,w,hw⟩ := act i j
  refine ⟨k,fun a => {w a with coefficient := (-1 : R)^(κ+e i)*(w a).coefficient},?_⟩
  rw [signs, diagonal_mul, hw, Finset.mul_sum]
  simp only [mul_assoc]

end Signs

variable [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

theorem RepresentativesAt.values (hg : RepresentativesAt s v g ginv)
    (n κ : ℕ) (h : H → ℕ) (m : J → Fin r × Option K) (l : H → Fin r × Option K) :
    signs p κ (degrees p r n J h) * LocalMatrix.values n κ h m l g ginv =
      scaled h (signedMatrix n κ h m l g ginv) := by
  apply Matrix.ext
  intro i j
  simp only [signs, scaled, diagonal_mul, LocalMatrix.values, signedMatrix, of_apply]
  split
  · simpa only [address_degree] using hg.value κ (address n h m l i).2 (address n h m l j).2
  · simp

theorem values_untwisted {B U : Matrix Ω Ω R}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hn : N ≤ κ)
    (hw : p^(a+3) ∣ κ+t) (hk : p-1 ∣ κ+t)
    (act : PolynomialAction B (degrees p r N J h) κ) (unit : IsUnit B.det)
    (hg : Representatives Reciprocal.lift g ginv)
    (eqn : B * U = values N κ h m l g ginv) :
    Height U N ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) := by
  apply untwisted_weight_height hp5 ht htq hn hw hk (signs_action act) (signs_unit unit _ _) _
    (hg.signed_agreement hn h m l)
  rw [Matrix.mul_assoc, eqn]
  exact hg.values _ _ _ _ _

theorem values_quadratic {B U : Matrix Ω Ω R}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hex : p = 5 → 3 ≤ t)
    (hn : N ≤ κ) (hw : p^(a+3) ∣ κ+t) (hk : (κ+t) % (p-1) = (p-1)/2)
    (act : PolynomialAction B (degrees p r N J h) κ) (unit : IsUnit B.det)
    (hg : Representatives teich g ginv)
    (eqn : B * U = values N κ h m l g ginv) :
    Height U N ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(r*(D+1)*N)) := by
  apply quadratic_weight_height hp5 ht htq hex hn hw hk (signs_action act) (signs_unit unit _ _) _
    (hg.signed_agreement hn h m l)
  rw [Matrix.mul_assoc, eqn]
  exact hg.values _ _ _ _ _

end PaperLean.LocalMatrix
