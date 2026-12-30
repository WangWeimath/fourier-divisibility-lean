module

public import PaperLean.SymbolCosets
import Mathlib.Tactic.Ring

/-!
# Integral normalization at p

The proof uses an explicit integral formula for conjugation. It
also works for the adjugate. The two conjugations are inverse to
each other because a scalar matrix commutes with every element.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

variable {L p : ℕ} {W : IntMat2}

/-- Shape of the Atkin–Lehner matrix at p. -/
structure Atkin (L p : ℕ) (W : IntMat2) : Prop where
  det : W.det = (p : ℤ)
  top : (p : ℤ) ∣ W 0 0
  lower : ((L*p : ℕ) : ℤ) ∣ W 1 0
  bottom : (p : ℤ) ∣ W 1 1

namespace Atkin

theorem adj (h : Atkin L p W) : Atkin L p W.adjugate := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [det_adjugate, Fintype.card_fin, h.det]
    simp
  · rw [adjugate_fin_two]; exact h.bottom
  · rw [adjugate_fin_two]; exact dvd_neg.mpr h.lower
  · rw [adjugate_fin_two]; exact h.top

variable [hp : Fact p.Prime]

private theorem prime_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

theorem cancel_right (h : Atkin L p W) {A B : IntMat2} (he : A*W = B*W) : A=B := by
  have e := congrArg (fun M : IntMat2 => M * W.adjugate) he
  simp only [Matrix.mul_assoc, mul_adjugate, h.det, Matrix.mul_smul, Matrix.mul_one] at e
  exact smul_right_injective IntMat2 (prime_ne (p := p)) e

theorem cancel_left (h : Atkin L p W) {A B : IntMat2} (he : W*A = W*B) : A=B := by
  have e := congrArg (fun M : IntMat2 => W.adjugate * M) he
  simp only [← Matrix.mul_assoc, adjugate_mul, h.det, Matrix.smul_mul, Matrix.one_mul] at e
  exact smul_right_injective IntMat2 (prime_ne (p := p)) e

private theorem shape (h : Atkin L p W) :
    ∃ a b c d : ℤ, W = !![(p : ℤ)*a,b; (L : ℤ)*p*c,(p : ℤ)*d] ∧
      (p : ℤ)*a*d - L*b*c = 1 := by
  obtain ⟨a,ha⟩ := h.top
  obtain ⟨c,hc⟩ := h.lower
  obtain ⟨d,hd⟩ := h.bottom
  rw [Nat.cast_mul] at hc
  refine ⟨a,W 0 1,c,d,?_,?_⟩
  · rw [← ha, ← hc, ← hd]
    exact Matrix.eta_fin_two W
  · have he := h.det
    rw [det_fin_two, ha, hc, hd] at he
    apply mul_left_cancel₀ (prime_ne (p := p))
    rw [mul_one]
    linear_combination he

/-- The conjugate is integral and has the same level and sign convention. -/
theorem normalizes (h : Atkin L p W) (hL : 4 ∣ L) (g : Level (L*p)) :
    ∃ f : Level (L*p), W*g.mat = f.mat*W := by
  obtain ⟨a,b,c,d,hW,he⟩ := h.shape
  obtain ⟨z,hz⟩ := g.lower
  rw [Nat.cast_mul] at hz
  let u := g.mat 0 0
  let v := g.mat 0 1
  let t := g.mat 1 1
  let x := a*u+L*b*z
  let y := p*a*v+b*t
  let s := c*u+p*d*z
  let r := L*c*v+d*t
  let B : IntMat2 := !![p*x*d-y*L*c, -x*b+y*a; (L : ℤ)*p*(s*d-r*c), -(L : ℤ)*s*b+p*r*a]
  have hf : W*g.mat = B*W := by
    have hmatrix : g.mat = !![u,v; (L : ℤ)*p*z,t] := by
      rw [← hz]; exact Matrix.eta_fin_two g.mat
    rw [hW, hmatrix]
    dsimp [B]
    rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
    have hm : !![p*x, y; (L : ℤ)*p*s, p*r] = !![p*a,b; (L : ℤ)*p*c,p*d] *
        !![u,v; (L : ℤ)*p*z,t] := by
      rw [Matrix.mul_fin_two]
      dsimp [x,y,s,r]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [Matrix.mul_fin_two] at hm
    rw [← hm]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | linear_combination -(p : ℤ)*x*he | linear_combination -y*he |
        linear_combination -(L : ℤ)*p*s*he | linear_combination -(p : ℤ)*r*he
  have hdet : B.det = 1 := by
    have eq := congrArg Matrix.det hf
    rw [det_mul, det_mul, h.det, g.det] at eq
    exact mul_right_cancel₀ (prime_ne (p := p)) (eq.symm.trans (mul_comm _ _))
  have h₄ : (4 : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr hL
  have hl : ((L*p : ℕ) : ℤ) ∣ B 1 0 := by
    rw [Nat.cast_mul]; exact dvd_mul_right _ _
  refine ⟨⟨B, ⟨hdet,?_, h₄.trans (dvd_trans (Int.natCast_dvd_natCast.mpr
    (dvd_mul_right L p)) hl),?_⟩, hl⟩,hf⟩
  · have hu : (4 : ℤ) ∣ u-1 := g.four.top
    have htop : B 0 0 - 1 = u-1 + L*(p*b*z*d-y*c+u*b*c) := by
      change p*x*d - y*L*c - 1 = _
      dsimp [x]
      linear_combination u*he
    rw [htop]
    exact dvd_add hu (h₄.mul_right _)
  · have ht : (4 : ℤ) ∣ t-1 := g.four.bottom
    have hbot : B 1 1 - 1 = t-1 + L*(-s*b+p*c*v*a+t*b*c) := by
      change -(L : ℤ)*s*b+p*r*a - 1 = _
      dsimp [r]
      linear_combination t*he
    rw [hbot]
    exact dvd_add ht (h₄.mul_right _)

theorem reverse (h : Atkin L p W) {A B : IntMat2} (he : W*A=B*W) :
    W.adjugate*B=A*W.adjugate := by
  apply h.cancel_left
  rw [← Matrix.mul_assoc, mul_adjugate, ← Matrix.mul_assoc W A, he, Matrix.mul_assoc,
    mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

def conjugate (h : Atkin L p W) (hL : 4 ∣ L) : Level (L*p) ≃ Level (L*p) where
  toFun g := (h.normalizes hL g).choose
  invFun g := (h.adj.normalizes hL g).choose
  left_inv g := by
    apply Level.ext
    apply h.adj.cancel_right
    exact (h.adj.normalizes hL _).choose_spec.symm.trans (h.reverse (h.normalizes hL g).choose_spec)
  right_inv g := by
    apply Level.ext
    apply h.adj.cancel_left
    exact (h.reverse (h.normalizes hL _).choose_spec).trans
      (h.adj.normalizes hL g).choose_spec.symm

theorem conjugate_mat (h : Atkin L p W) (hL : 4 ∣ L) (g : Level (L*p)) :
    W * g.mat = (h.conjugate hL g).mat * W := (h.normalizes hL _).choose_spec

theorem conjugate_inv (h : Atkin L p W) (hL : 4 ∣ L) (g : Level (L*p)) :
    W * g⁻¹.mat = (h.conjugate hL g)⁻¹.mat * W := by
  have he := h.conjugate_mat hL g
  rw [← Matrix.one_mul (W*g⁻¹.mat), ← Level.inv_mul_mat (h.conjugate hL g),
    Matrix.mul_assoc, ← Matrix.mul_assoc (h.conjugate hL g).mat, ← he, Matrix.mul_assoc W,
    Level.mul_inv_mat, Matrix.mul_one]

end Atkin

end PaperLean.Symbols
