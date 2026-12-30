module

public import PaperLean.OriginalMoments

/-!
# Monomial tests for the quadratic comparison

The kernel coordinates are an array of coefficients. Both the predicted
polynomial and the observed moment of the divided output are linear in
this array. It therefore suffices to test the individual monomials.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Finset Graded Connecting Coordinates Matrix
variable {p : ℕ} [Fact p.Prime] {n d r a q : ℕ}
local notation "K" => ZMod p

abbrev MonomialIndex (d r n : ℕ) := (Fin r × Fin n) × Fin (d+1)

/-- A single copy, degree in X and degree in the point variable. -/
def axis (p : ℕ) (z : MonomialIndex d r n) : Coeffs p d r n :=
  fun i j => if (i,j) = z then 1 else 0

theorem axis_sum (u : Coeffs p d r n) :
    (∑ z : MonomialIndex d r n, u z.1 z.2 • axis p z) = u := by
  funext i j
  simp [axis]

def readPoly (p : ℕ) [Fact p.Prime] (b : Fin r) (j : Fin (d+1)) (n : ℕ) :
    Coeffs p d r n →ₗ[ZMod p] (ZMod p)[X] where
  toFun u := poly (fun i => u (b,i) j)
  map_add' u v := by
    change poly ((fun i => u (b,i) j) + (fun i => v (b,i) j)) = _
    rw [poly, map_add]
    rfl
  map_smul' x u := poly_smul x (fun i => u (b,i) j)

def columnMap (p q n d j k : ℕ) [Fact p.Prime] :
    (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X] where
  toFun := polynomialColumn q n d j k
  map_add' f g := by
    unfold polynomialColumn cut
    split <;> simp only [← modByMonicHom_apply, ← divByMonicHom_apply, mul_add, map_add,
      sum_add_distrib] <;> abel
  map_smul' u f := by
    unfold polynomialColumn cut
    split <;> simp only [RingHom.id_apply, ← modByMonicHom_apply, ← divByMonicHom_apply,
      mul_smul_comm, map_smul, smul_add, smul_sum, smul_zero]

def predicted (p q n : ℕ) [Fact p.Prime] (b : Fin r) (k : Fin (d+1)) :
    Coeffs p d r n →ₗ[ZMod p] (ZMod p)[X] :=
  ∑ j : Fin (d+1), (columnMap p q n d j.val k.val).comp (readPoly p b j n)

theorem predicted_apply (q : ℕ) (b : Fin r) (k : Fin (d+1)) (u : Coeffs p d r n) :
    predicted p q n b k u = ∑ j : Fin (d+1),
      polynomialColumn q n d j.val k.val (poly (fun i => u (b,i) j)) := by
  rw [predicted, LinearMap.sum_apply]
  rfl

theorem predicted_axis (p q : ℕ) [Fact p.Prime] (b : Fin r) (k : Fin (d+1))
    (z : MonomialIndex d r n) :
    predicted p q n b k (axis p z) = if b = z.1.1 then
      polynomialColumn q n d z.2.val k.val (X^z.1.2.val : (ZMod p)[X]) else 0 := by
  rcases z with ⟨⟨b',i⟩,j⟩
  rw [predicted, LinearMap.sum_apply]
  have he (s : Fin (d+1)) :
      readPoly p b s n (axis p ((b',i),j)) =
        if b=b' ∧ s=j then X^i.val else 0 := by
    change poly (fun l => axis p ((b',i),j) (b,l) s) = _
    rw [poly_sum]
    by_cases hb : b=b' <;> by_cases hs : s=j <;>
      simp [axis, hb, hs]
  simp only [LinearMap.comp_apply, he]
  by_cases hb : b=b'
  · rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp only [hb, and_self, ↓reduceIte]
      rfl
    · intro s _ hs
      simp [hs]
  · simp [hb]

/-- Equality on the monomial basis suffices for any two linear maps. -/
theorem eq_of_axis {f g : Coeffs p d r n →ₗ[K] K[X]}
    (he : ∀ z, f (axis p z) = g (axis p z)) : f = g := by
  apply LinearMap.ext
  intro u
  rw [← axis_sum u, map_sum, map_sum]
  exact sum_congr rfl fun z _ => by rw [map_smul, map_smul, he]

end PaperLean.Twisted
