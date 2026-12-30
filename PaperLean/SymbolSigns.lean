module

public import PaperLean.ChangeScalars
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.Ring

/-!
# The central signs and the classical character convention

The sign-normalized definition is equivalent to equivariance under
all of Γ₀(Lp) at the correct parity. A Dirichlet character contributes
its inverse to the slash action, including after extension to the field.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix LocalMatrix Polynomial


variable {R : Type*} [CommRing R] {L p κ : ℕ} {χ : ZMod L →* R}

def inverseFactor (ψ : DirichletCharacter R L) := (ψ⁻¹).toMonoidHom

theorem quadratic_factor {ψ : DirichletCharacter R L} (hψ : ψ.IsQuadratic) :
    inverseFactor ψ = ψ.toMonoidHom := by rw [inverseFactor,hψ.inv]

theorem neg_symPower (A : Two R) (κ : ℕ) :
    symPower κ (-A) = (-1 : R)^κ • symPower κ A := by
  apply Matrix.ext
  intro i j
  have he : actionPolynomial (-A) κ j.val =
      C ((-1 : R)^κ) * actionPolynomial A κ j.val := by
    have hs (a b : R) : C (-a)*X + C (-b) = (-1 : R[X])*(C a*X+C b) := by
      rw [map_neg,map_neg]
      ring
    rw [actionPolynomial,actionPolynomial]
    simp only [Matrix.neg_apply,hs]
    rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt),
      map_pow,map_neg,map_one]
  rw [symPower,of_apply,he,coeff_C_mul,Matrix.smul_apply,symPower,of_apply,smul_eq_mul]

theorem neg_slash (hc : χ (-1) = (-1 : R)^κ) (A : IntMat2) :
    slash χ κ (-A) = slash χ κ A := by
  rw [slash,slash, Matrix.map_neg _ (map_neg _),neg_symPower,Matrix.neg_apply,
    Int.cast_neg,← neg_one_mul (A 1 1 : ZMod L),map_mul,hc,smul_smul,
    mul_right_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem push_neg {A : IntMat2} (ha : Preserves A) (hb : Preserves (-A)) (D : Divisor) :
    push hb D = push ha D := by
  have hs : Preserves (-(1 : IntMat2)) := by
    constructor
    · simp only [Matrix.neg_apply,Matrix.one_apply,ite_true, Int.cast_neg,Int.cast_one]
      decide
    · simp
  rw [push_congr hb (hs.mul ha) (by rw [Matrix.neg_mul,Matrix.one_mul]),push_mul]
  exact push_scalar hs (z := -1) (by simp) _

theorem neg_adj (A : IntMat2) : (-A).adjugate = -A.adjugate := by
  rw [adjugate_fin_two,adjugate_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Equivariance for every determinant-one representative at level Lp. -/
theorem full_equivariance (hL : 4 ∣ L) (hc : χ (-1) = (-1 : R)^κ)
    (f : Divisor →ₗ[ℤ] Power R κ) :
    f ∈ space χ p κ ↔ ∀ A : IntMat2, A.det=1 → ((L*p : ℕ) : ℤ) ∣ A 1 0 →
      ∀ ha : Preserves A.adjugate, ∀ D : Divisor, f (push ha D) = act χ A (f D) := by
  constructor
  · intro hf A hd hl ha D
    obtain ⟨g,rfl|rfl⟩ := Level.exists_sign (hL.trans (dvd_mul_right _ _)) hd hl
    · exact hf D g
    · have he : (-g.mat).adjugate = -g⁻¹.mat := neg_adj _
      have hh : Preserves (-g⁻¹.mat) := he ▸ ha
      rw [push_congr ha hh he,push_neg g⁻¹.preserves hh,act_apply,neg_slash hc]
      exact hf D g
  · intro hf D g
    exact hf g.mat g.det g.lower g⁻¹.preserves D

variable [hp : Fact p.Prime]

theorem field_character (ψ : DirichletCharacter ℤ_[p] L) (a : ZMod L) :
    changeCharacter PadicInt.Coe.ringHom (inverseFactor ψ) a =
      (↑(ψ a) : ℚ_[p])⁻¹ := by
  let f := PadicInt.Coe.ringHom (p := p)
  change f (ψ⁻¹ a) = (f (ψ a))⁻¹
  by_cases ha : IsUnit a
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,← MulChar.mul_apply,inv_mul_cancel,MulChar.one_apply ha,map_one]
  · rw [MulChar.map_nonunit ψ ha,MulChar.map_nonunit ψ⁻¹ ha,map_zero,_root_.inv_zero]


end PaperLean.Symbols
