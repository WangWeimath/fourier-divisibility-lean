module

public import PaperLean.IntegralRepresentatives
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Even-denominator cusps and degree-zero divisors

An even-denominator cusp is a projective pair with odd numerator
and even denominator. Representatives need not be primitive.
The equivalence relation is equality of cross products, so integral
matrices act without a choice of reduced fractions. The pair (1,0)
represents infinity.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

/-- A representative of a cusp with even denominator. -/
structure Pair where
  x : ℤ
  y : ℤ
  top : (x : ZMod 2) = 1
  bottom : (y : ZMod 2) = 0

theorem Pair.ne_zero (v : Pair) : v.x ≠ 0 := by
  intro h
  have he := v.top
  rw [h, Int.cast_zero] at he
  exact zero_ne_one he

def projective : Setoid Pair where
  r v w := v.x * w.y = v.y * w.x
  iseqv := by
    refine ⟨fun v => mul_comm _ _, ?_, ?_⟩
    · intro v w h
      rw [mul_comm, ← h, mul_comm]
    · intro u v w h k
      apply mul_left_cancel₀ v.ne_zero
      linear_combination w.x * h + u.x * k

def Cusp := Quotient projective

def infinity : Cusp := Quotient.mk projective ⟨1,0,by simp,by simp⟩

/-- The parity conditions on the first column preserve the cusp set. -/
structure Preserves (M : IntMat2) : Prop where
  top : (M 0 0 : ZMod 2) = 1
  bottom : (M 1 0 : ZMod 2) = 0

theorem Preserves.one : Preserves 1 := by constructor <;> simp

variable {M N : IntMat2}

theorem Preserves.mul (hM : Preserves M) (hN : Preserves N) : Preserves (M*N) := by
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hM.top, hM.bottom, hN.top, hN.bottom]

def pushPair (h : Preserves M) (v : Pair) : Pair where
  x := M 0 0 * v.x + M 0 1 * v.y
  y := M 1 0 * v.x + M 1 1 * v.y
  top := by simp [h.top, v.top, v.bottom]
  bottom := by simp [h.bottom, v.top, v.bottom]

def onCusps (h : Preserves M) : Cusp → Cusp :=
  Quotient.map (pushPair h) (by
    intro v w he
    change v.x*w.y = v.y*w.x at he
    change (pushPair h v).x * (pushPair h w).y = (pushPair h v).y * (pushPair h w).x
    dsimp [pushPair]
    linear_combination (M 0 0 * M 1 1 - M 0 1 * M 1 0) * he)

theorem onCusps_one : onCusps Preserves.one = id := by
  funext c
  induction c using Quotient.inductionOn with
  | _ v =>
    apply Quotient.sound
    change (pushPair Preserves.one v).x*v.y = (pushPair Preserves.one v).y*v.x
    simp [pushPair,mul_comm]

theorem onCusps_mul (hM : Preserves M) (hN : Preserves N) :
    onCusps (hM.mul hN) = onCusps hM ∘ onCusps hN := by
  funext c
  induction c using Quotient.inductionOn with
  | _ v =>
    have he : pushPair (hM.mul hN) v = pushPair hM (pushPair hN v) := by
      simp only [pushPair, Matrix.mul_apply, Fin.sum_univ_two, Pair.mk.injEq]
      constructor <;> ring
    exact congrArg (Quotient.mk projective) he

theorem onCusps_scalar (z : ℤ) (h : Preserves (z • (1 : IntMat2))) :
    onCusps h = id := by
  funext c
  induction c using Quotient.inductionOn with
  | _ v =>
    apply Quotient.sound
    change (pushPair h v).x*v.y = (pushPair h v).y*v.x
    simp [pushPair, Matrix.smul_apply]
    ring

/-- Integral divisors of degree zero on the even-denominator cusps. -/
def augmentation : (Cusp →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => (1 : ℤ)

abbrev Divisor := LinearMap.ker augmentation

/-- Covariant action on divisors. The right action of a determinant-one
matrix is obtained by pushing along its adjugate. -/
def push (h : Preserves M) : Divisor →ₗ[ℤ] Divisor where
  toFun D := ⟨Finsupp.lmapDomain ℤ ℤ (onCusps h) D.val,by
    rw [LinearMap.mem_ker, Finsupp.lmapDomain_apply, augmentation,
      Finsupp.linearCombination_mapDomain]
    exact D.property⟩
  map_add' D E := Subtype.ext (map_add (Finsupp.lmapDomain ℤ ℤ (onCusps h)) D.val E.val)
  map_smul' a D := Subtype.ext (map_smul (Finsupp.lmapDomain ℤ ℤ (onCusps h)) a D.val)

theorem push_one (D : Divisor) : push Preserves.one D = D := by
  apply Subtype.ext
  change Finsupp.lmapDomain ℤ ℤ (onCusps Preserves.one) D.val = D.val
  rw [onCusps_one, Finsupp.lmapDomain_id, LinearMap.id_apply]

theorem push_mul (hM : Preserves M) (hN : Preserves N) (D : Divisor) :
    push (hM.mul hN) D = push hM (push hN D) := by
  apply Subtype.ext
  change Finsupp.lmapDomain ℤ ℤ (onCusps (hM.mul hN)) D.val = _
  rw [onCusps_mul, Finsupp.lmapDomain_comp]
  rfl

theorem push_congr (hM : Preserves M) (hN : Preserves N) (e : M=N) (D : Divisor) :
    push hM D = push hN D := by subst N; rfl

theorem push_scalar (hM : Preserves M) {z : ℤ} (e : M = z • (1 : IntMat2))
    (D : Divisor) : push hM D = D := by
  subst M
  apply Subtype.ext
  change Finsupp.lmapDomain ℤ ℤ (onCusps hM) D.val = D.val
  rw [onCusps_scalar, Finsupp.lmapDomain_id, LinearMap.id_apply]

/-- The inverse is a projective inverse, so a nonunit determinant is allowed. -/
def pushEquiv (h : Preserves M) (hi : Preserves M.adjugate) : Divisor ≃ₗ[ℤ] Divisor where
  toLinearMap := push h
  invFun := push hi
  left_inv D := by
    change push hi (push h D) = D
    rw [← push_mul]
    exact push_scalar _ (adjugate_mul _) D
  right_inv D := by
    change push h (push hi D) = D
    rw [← push_mul]
    exact push_scalar _ (mul_adjugate _) D

end PaperLean.Symbols
