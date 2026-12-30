module

public import PaperLean.Monomials
public import PaperLean.MatrixDigit

/-!
# A finite test modulo p² for the quadratic moments

The digit of a lifted product need not be linear on all residue vectors.
On the kernel, taking the moments of that digit agrees with the linear
connecting map followed by the cokernel coordinates. This permits
testing a monomial basis without assuming linearity of digit extraction.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Connecting Coordinates Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n d r a : ℕ}
  {I : Type*} [Fintype I] {A : Matrix I I ℤ_[p]}
  {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
  {c : Chart F d r n} {hd₀ : 0 < d} {hd : d < p-1}
local notation "K" => ZMod p
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)

/-- Measure a divided output by lifting to the kernel, applying the
connecting map, and then using the moment coordinates of the quotient. -/
def measured (hA : Presents A F) (c : Chart F d r n) (hd₀ : 0 < d) (hd : d < p-1)
    (b : Fin r) (k : Fin (d+1)) : Coeffs p d r n →ₗ[K] K[X] :=
  (readPoly p b k n).comp ((c.cokernel hd₀ hd).toLinearMap.comp
    ((boundary hA).comp (c.kernel hd₀ hd).symm.toLinearMap))

theorem measured_digit (hA : Presents A F) (c : Chart F d r n) (hd₀ : 0 < d) (hd : d < p-1)
    (b : Fin r) (k : Fin (d+1)) (u : Coeffs p d r n) :
    measured hA c hd₀ hd b k u =
      readPoly p b k n (c.readMoments
        (Pairing.matrixDigit (A.map ρ₂) ((c.kernel hd₀ hd).symm u).val)) := by
  let v := (c.kernel hd₀ hd).symm u
  let x := fun i => ((v.val i).val : ℤ_[p])
  have hx : red x = v.val := by funext i; simp [x, red]
  have hz : red (A *ᵥ x) = 0 := by rw [hA, hx]; exact v.property
  obtain ⟨y,hy⟩ := (red_zero_iff _).mp hz
  change readPoly p b k n (c.cokernel hd₀ hd (boundary hA v)) = _
  rw [boundary_eq hA hx hy, Pairing.matrixDigit_eq (x := v.val) hy]
  rfl

/-- There are r*n*(d+1) input columns. The right side on each copy is
one polynomial column or zero. All matrix entries live modulo p². -/
def MonomialTests (M : Matrix I I (ZMod (p^2))) (c : Chart F d r n)
    (hd₀ : 0 < d) (hd : d < p-1) (a : ℕ) : Prop :=
  ∀ (z : MonomialIndex d r n) (b : Fin r) (k : Fin (d+1)),
    readPoly p b k n (c.readMoments
      (Pairing.matrixDigit M ((c.kernel hd₀ hd).symm (axis p z)).val)) =
      if b = z.1.1 then polynomialColumn (p^a) n d z.2.val k.val (X^z.1.2.val) else 0

theorem monomial_iff (hA : Presents A F) :
    MonomialTests (A.map ρ₂) c hd₀ hd a ↔ PolynomialMoments A c hd₀ hd a := by
  constructor
  · intro ht
    have he (b : Fin r) (k : Fin (d+1)) :
        measured hA c hd₀ hd b k = predicted p (p^a) n b k := by
      apply eq_of_axis
      intro z
      rw [measured_digit, predicted_axis]
      exact ht z b k
    intro v
    obtain ⟨⟨x,y⟩,hx,hy⟩ := lift_exists hA v
    refine ⟨x,y,hx,hy,fun b k => ?_⟩
    have hm := DFunLike.congr_fun (he b k) (c.kernel hd₀ hd v)
    change readPoly p b k n (c.cokernel hd₀ hd
      (boundary hA ((c.kernel hd₀ hd).symm (c.kernel hd₀ hd v)))) = _ at hm
    rw [LinearEquiv.symm_apply_apply, boundary_eq hA hx hy, predicted_apply] at hm
    exact hm
  · intro hm z b k
    rw [← measured_digit hA, ← predicted_axis]
    let v := (c.kernel hd₀ hd).symm (axis p z)
    obtain ⟨x,y,hx,hy,h⟩ := hm v
    change readPoly p b k n (c.cokernel hd₀ hd (boundary hA v)) = _
    rw [boundary_eq hA hx hy, predicted_apply]
    have h' := h b k
    dsimp only [v] at h'
    rw [LinearEquiv.apply_symm_apply] at h'
    exact h'

end PaperLean.Twisted
