module

public import PaperLean.SecondBasis

/-!
# The double coset of diag(p,1)

Right multiplication by a level-Lp element permutes the p left
cosets. Translations act transitively on the affine line after
Atkin–Lehner conjugation. This gives both inclusions and disjointness
in the double-coset formula.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

namespace Setup

variable (u : Setup L p)

theorem bottom_ne (g : Level (L*p)) : (g.mat 1 1 : K) ≠ 0 := by
  have h := top_ne g⁻¹
  rw [Level.inv_mat,adjugate_fin_two] at h
  exact h

/-- The affine action of an upper triangular reduction. -/
def affine (g : Level (L*p)) : Equiv.Perm K :=
  Equiv.ofBijective (fun a => ((g.mat 0 0 : K) * a + g.mat 0 1) / g.mat 1 1) (by
    apply (Finite.injective_iff_bijective).mp
    intro a b he
    exact mul_left_cancel₀ (top_ne g)
      (add_right_cancel ((div_left_inj₀ (bottom_ne g)).mp he)))

theorem label_mul (g : Level (L*p)) (a : K) :
    label p (g.forget * u.rep (some a)) = some (affine g a) := by
  simp only [label, Level.mul_mat, Matrix.mul_apply, Fin.sum_univ_two, Level.forget, Level.down,
    Int.cast_add, Int.cast_mul, finite_top, finite_lower, lower_zero, zero_mul, mul_one,
    zero_add, ite_eq_right (bottom_ne g)]
  rfl

def perm (g : Level (L*p)) : Equiv.Perm K :=
  affine (u.atkin.conjugate u.four g)

theorem perm_equation (g : Level (L*p)) (a : K) :
    ∃ h : Level (L*p), u.sigma (u.perm g a) * g.mat = h.mat * u.sigma a := by
  let f := u.atkin.conjugate u.four g
  let x := f.forget * u.rep (some a)
  let h := u.residualElement x
  have he : u.rep (some (u.perm g a)) * h.forget = f.forget * u.rep (some a) := by
    have eq := u.factor (f.forget * u.rep (some a))
    rw [label_mul] at eq
    exact eq
  have hm : (u.rep (some (u.perm g a)))⁻¹ * f.forget = h.forget * (u.rep (some a))⁻¹ := by
    apply mul_right_cancel (b := u.rep (some a))
    rw [inv_mul_cancel_right, mul_assoc, ← he, inv_mul_cancel_left]
  refine ⟨h,?_⟩
  have hf : u.W*g.mat = f.mat*u.W := u.atkin.conjugate_mat u.four g
  rw [sigma, sigma, Matrix.mul_assoc, hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (fun y : Level L => y.mat*u.W) hm

theorem sigma_zero : u.sigma 0 = diagonalP p := by
  rw [sigma, W, ← Matrix.mul_assoc, Level.inv_mul_mat, Matrix.one_mul]

private def translation (L p : ℕ) [Fact p.Prime] (a : ZMod p) : Level (L*p) :=
  ⟨!![1,(a.val : ℤ);0,1],by constructor <;> simp [det_fin_two_of],by simp⟩

theorem perm_transitive (a : K) : ∃ g : Level (L*p), u.perm g 0 = a := by
  refine ⟨(u.atkin.conjugate u.four).symm (translation L p a),?_⟩
  rw [perm, Equiv.apply_symm_apply]
  simp [affine, translation]

theorem sigma_mem (a : K) :
    ∃ f g : Level (L*p), u.sigma a = f.mat * diagonalP p * g.mat := by
  obtain ⟨g,hg⟩ := u.perm_transitive a
  obtain ⟨f,hf⟩ := u.perm_equation g 0
  rw [hg, sigma_zero] at hf
  refine ⟨f,g⁻¹,?_⟩
  rw [← hf, Matrix.mul_assoc, Level.mul_inv_mat, Matrix.mul_one]

theorem double_coset (M : IntMat2) :
    (∃ f g : Level (L*p), M = f.mat * diagonalP p * g.mat) ↔
    ∃ (a : K) (h : Level (L*p)), M = h.mat * u.sigma a := by
  constructor
  · rintro ⟨f,g,rfl⟩
    let a := (u.perm g).symm 0
    obtain ⟨h,he⟩ := u.perm_equation g a
    rw [show u.perm g a = 0 from Equiv.apply_symm_apply _ _, sigma_zero] at he
    exact ⟨a,f*h,by rw [Level.mul_mat,Matrix.mul_assoc,Matrix.mul_assoc,he]⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨f,g,he⟩ := u.sigma_mem a
    exact ⟨h*f,g,by rw [he,Level.mul_mat,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]⟩

theorem disjoint {a b : K} {g h : Level (L*p)}
    (he : g.mat * u.sigma a = h.mat * u.sigma b) : a=b := by
  rw [sigma, sigma, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at he
  have e : g.forget * (u.rep (some a))⁻¹ = h.forget * (u.rep (some b))⁻¹ :=
    Level.ext (u.atkin.cancel_right he)
  have ei := congrArg Inv.inv e
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv] at ei
  have el := congrArg (label p) ei
  change label p (u.rep (some a) * g⁻¹.forget) = label p (u.rep (some b) * h⁻¹.forget) at el
  rw [label_coset, label_coset] at el
  exact Option.some.inj el

end Setup

end PaperLean.Symbols
