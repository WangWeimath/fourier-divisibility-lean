module

public import PaperLean.SymbolCoordinates
public import PaperLean.EquationValues

/-!
# The value matrix of the Hecke action

The coefficient formula is obtained by evaluating the genuine
double-coset action on each basis vector. The group-ring expansion
proves the change of basis hypothesis for every ordering of the
coefficient indices.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {R : Type*} [CommRing R]

/-- Matrix of an endomorphism in the specified coefficient coordinates. -/
def matrixIn {χ : ZMod L →* R} (b : Frame (L*p) I) (e : Order Ω I κ)
    (U : Module.End R (Symbol χ p κ)) : Matrix Ω Ω R :=
  let c := b.coordinates e χ
  LinearMap.toMatrix' (c.toLinearMap.comp (U.comp c.symm.toLinearMap))

omit hp in
theorem matrix_action {χ : ZMod L →* R} (b c : Frame (L*p) I) (e : Order Ω I κ)
    (U : Module.End R (Symbol χ p κ)) (i j : Ω) :
    (b.transition c e χ * matrixIn b e U) i j =
      c.evaluate χ κ (U ((b.coordinates e χ).symm (Pi.single j 1))) (e i).1 (e i).2 := by
  have he : (b.transition c e χ * matrixIn b e U) *ᵥ Pi.single j 1 =
      c.coordinates e χ (U ((b.coordinates e χ).symm (Pi.single j 1))) := by
    rw [← mulVec_mulVec, Frame.transition_action, matrixIn, LinearMap.toMatrix'_mulVec]
    exact congrArg (c.coordinates e χ) ((b.coordinates e χ).symm_apply_apply _)
  rw [mulVec_single_one] at he
  exact congrFun he i

namespace Setup
variable (u : Setup L p)

def padic (b : Option K) : Mat2 p := (u.rep b).mat.map (Int.castRingHom O)

def inverse (b : Option K) : Mat2 p := (u.rep b)⁻¹.mat.map (Int.castRingHom O)

theorem padic_at : RepresentativesAt u.precision u.lift u.padic u.inverse := by
  have hi : u.inverse = fun b => (integralInverse L u.precision u.lift b).map
      (Int.castRingHom O) := by funext b; rw [inverse,inv_rep_mat]
  rw [hi]
  exact integralFamily_at _ _ u.zero u.coprime

/-- The product in equation values has trivial character. -/
theorem two_actions (χ : ZMod L →* O) (κ : ℕ) (c : Option K) (a : K) :
    slash χ κ (u.sigma a) * slash χ κ (u.change c a).mat =
      symPower κ ((u.inverse (point c a) * u.padic c * u.padic (some a)) *
        (u.inverse (some a) * u.padic (some 0) * !![(p : O),0;0,1])) := by
  rw [slash_trivial _ _ (u.sigma_character a), slash_trivial _ _ (u.change_level c a).bottom,
    ← symPower_mul, change_mat, sigma, W, ← Matrix.mul_assoc (u.rep (some a))⁻¹.mat]
  have hd : (diagonalP p).map (Int.castRingHom O) = !![(p : O),0;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalP]
  simp only [Matrix.map_mul, hd, inverse, padic]

variable (b : Frame L (Fin r)) (e : Order Ω (Fin r × Option (ZMod p)) κ)

def basisChange (χ : ZMod L →* R) : Matrix Ω Ω R :=
  (u.first b).transition (u.second (u.first b)) e χ

def matrix (χ : ZMod L →* R) : Matrix Ω Ω R :=
  matrixIn (u.first b) e (u.hecke χ κ)

theorem basis_unit (χ : ZMod L →* R) : IsUnit (u.basisChange b e χ).det :=
  Frame.transition_unit _ _ _ _

theorem basis_polynomial (χ : ZMod L →* O) :
    Truncation.PolynomialAction (u.basisChange b e χ) (fun i => (e i).2.val) κ :=
  Frame.transition_polynomial _ _ _ _

theorem equation_values (χ : ZMod L →* O) (i j : Ω) :
    (u.basisChange b e χ * u.matrix b e χ) i j =
      if (e i).1.1 = (e j).1.1 then
        valueEntry κ u.padic u.inverse ((e i).2.val, (e i).1.2) ((e j).2.val, (e j).1.2)
      else 0 := by
  rw [basisChange, matrix, matrix_action]
  let f := ((u.first b).coordinates e χ).symm (Pi.single j 1)
  have he := u.hecke_second b f (e i).1.1 (e i).1.2
  rw [Prod.mk.eta] at he
  rw [he, Finset.sum_apply]
  by_cases h : (e i).1.1 = (e j).1.1
  · rw [ite_eq_left h, valueEntry]
    apply sum_congr rfl
    intro a _
    dsimp only [f]
    rw [Frame.single_value, act_apply, act_apply, mulVec_mulVec, two_actions]
    by_cases ha : point (e i).1.2 a = (e j).1.2
    · have hit : ((e i).1.1,point (e i).1.2 a) = (e j).1 := by
        apply Prod.ext
        · exact h
        · exact ha
      rw [ite_eq_left hit, ite_eq_left ha, mulVec_single_one, ha]
      rfl
    · have hn : ((e i).1.1,point (e i).1.2 a) ≠ (e j).1 :=
        fun heq => ha (congrArg Prod.snd heq)
      rw [ite_eq_right hn, mulVec_zero, ite_eq_right ha, Pi.zero_apply]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro a _
    have hn : ((e i).1.1,point (e i).1.2 a) ≠ (e j).1 :=
      fun heq => by have hx := congrArg Prod.fst heq; exact h hx
    dsimp only [f]
    rw [Frame.single_value, ite_eq_right hn, map_zero, map_zero, Pi.zero_apply]

end Setup

end PaperLean.Symbols
