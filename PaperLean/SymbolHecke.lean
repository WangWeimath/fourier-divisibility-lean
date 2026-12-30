module

public import PaperLean.DoubleCoset

/-!
# The Hecke action on partial modular symbols

Each summand first pushes the divisor forward and then acts on the
polynomial. The permutation of the left cosets proves equivariance
of the sum. Evaluation in the transformed basis cancels the projective
Atkin–Lehner factors.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

namespace Setup

variable (u : Setup L p) {R : Type*} [CommRing R] {χ : ZMod L →* R}

def applySum (f : Symbol χ p κ) : Divisor →ₗ[ℤ] Power R κ :=
  ∑ a : K, ((act χ (u.sigma a)).restrictScalars ℤ).comp
    (f.val.comp (push (u.preservesSigma a)))

theorem applySum_apply (f : Symbol χ p κ) (D : Divisor) :
    u.applySum f D = ∑ a : K, act χ (u.sigma a) (f.val (push (u.preservesSigma a) D)) := by
  rw [applySum, LinearMap.sum_apply]
  rfl

private theorem translated (g h : Level (L*p)) (a b : K)
    (he : u.sigma b * g.mat = h.mat * u.sigma a) (D : Divisor) :
    push (u.preservesSigma a) (translate D g) =
      translate (push (u.preservesSigma b) D) h := by
  unfold translate
  rw [← push_mul, ← push_mul]
  apply push_congr
  rw [← Matrix.one_mul (u.sigma a * g⁻¹.mat), ← Level.inv_mul_mat h, Matrix.mul_assoc,
    ← Matrix.mul_assoc h.mat, ← he, Matrix.mul_assoc (u.sigma b), Level.mul_inv_mat, Matrix.mul_one]

theorem applySum_mem (f : Symbol χ p κ) : u.applySum f ∈ space χ p κ := by
  intro D g
  rw [applySum_apply, applySum_apply, map_sum, ← Equiv.sum_comp (u.perm g)
    (fun a => act χ g.mat (act χ (u.sigma a) (f.val (push (u.preservesSigma a) D))))]
  apply sum_congr rfl
  intro a _
  obtain ⟨h,he⟩ := u.perm_equation g a
  rw [u.translated g h a _ he, equivariant, ← act_mul χ h.mat _ h.forget.lower,
    ← act_mul χ _ _ (u.sigma_lower _), he]

/-- The double-coset operator U'_p. -/
def hecke (χ : ZMod L →* R) (κ : ℕ) : Module.End R (Symbol χ p κ) where
  toFun f := ⟨u.applySum f, u.applySum_mem f⟩
  map_add' f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro D
    change u.applySum (f+g) D = u.applySum f D + u.applySum g D
    simp only [applySum_apply, Submodule.coe_add, LinearMap.add_apply, map_add, sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro D
    change u.applySum (c • f) D = c • u.applySum f D
    simp only [applySum_apply, Submodule.coe_smul, LinearMap.smul_apply, map_smul, smul_sum]

theorem hecke_apply (f : Symbol χ p κ) (D : Divisor) :
    (u.hecke χ κ f).val D =
      ∑ a : K, act χ (u.sigma a) (f.val (push (u.preservesSigma a) D)) :=
  u.applySum_apply f D

theorem cancel_W (D : Divisor) (a : K) :
    push (u.preservesSigma a) (push u.preservesAdj D) =
      translate D (u.rep (some a)) := by
  have he : Preserves ((p : ℤ) • (1 : IntMat2)) := by
    rw [← u.atkin.det, ← mul_adjugate]
    exact u.preservesW.mul u.preservesAdj
  rw [← push_mul]
  have hh : u.sigma a * u.W.adjugate =
      (u.rep (some a))⁻¹.mat * ((p : ℤ) • (1 : IntMat2)) := by
    rw [sigma, Matrix.mul_assoc, mul_adjugate, u.atkin.det]
  rw [push_congr _ ((u.rep (some a))⁻¹.preserves.mul he) hh,
    push_mul (u.rep (some a))⁻¹.preserves he, push_scalar he rfl]
  rfl

/-- The integral stabilizer element in the change from c to g_c a. -/
def change (c : Option K) (a : K) : Level (L*p) :=
  let h := (u.rep (point c a))⁻¹ * u.rep c * u.rep (some a)
  ⟨h.mat,h.four,by
    have he := (cosetChange_stabilizer u.pos u.red u.zero u.coprime c a).2.2
    dsimp only [h]
    rw [Level.mul_mat, Level.mul_mat, inv_rep_mat]
    exact he⟩

theorem change_mat (c : Option K) (a : K) :
    (u.change c a).mat = (u.rep (point c a))⁻¹.mat * (u.rep c).mat * (u.rep (some a)).mat := rfl

theorem change_level (c : Option K) (a : K) : GammaOne L (u.change c a).mat := by
  rw [change_mat]
  exact ((u.inv_rep_level _).mul (u.rep_level _)).mul (u.rep_level _)

theorem input_divisor (D : Divisor) (c : Option K) (a : K) :
    translate (translate D (u.rep c)) (u.rep (some a)) =
      translate (translate D (u.rep (point c a))) (u.change c a) := by
  change _ = translate (translate D (u.rep (point c a)))
    ((u.rep (point c a))⁻¹ * u.rep c * u.rep (some a))
  rw [← translate_mul, ← translate_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The first equality in equation values, followed by equivariance. -/
theorem hecke_second {I : Type*} (b : Frame L I) (f : Symbol χ p κ) (i : I) (c : Option K) :
    (u.second (u.first b)).evaluate χ κ (u.hecke χ κ f) (i,c) =
      ∑ a : K, act χ (u.sigma a) (act χ (u.change c a).mat
        ((u.first b).evaluate χ κ f (i,point c a))) := by
  rw [Frame.evaluate_apply, hecke_apply]
  apply sum_congr rfl
  intro a _
  change act χ (u.sigma a)
    (f.val (push (u.preservesSigma a) (push u.preservesAdj (translate (b.base i) (u.rep c))))) = _
  rw [cancel_W, input_divisor, equivariant]
  rfl

end Setup

end PaperLean.Symbols
