module

public import PaperLean.CuspBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single orbit of free generators at level four

Pushing [∞]−[1/2] by the matrices at level four realizes the
basis obtained from the cusp tree. Inverting the matrix changes
the left action to the right action used for symbols.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

namespace CuspTree


def halfCusp : Cusp := Quotient.mk projective ⟨1,2,by simp,by decide⟩

def generator := diff infinity halfCusp

theorem push_diff {A : IntMat2} (h : Preserves A) (a b : Cusp) :
    push h (diff a b) = diff (onCusps h a) (onCusps h b) := by
  apply Subtype.ext
  change Finsupp.lmapDomain ℤ ℤ (onCusps h) (Finsupp.single a 1 - Finsupp.single b 1) = _
  rw [map_sub]
  simp [diff,Finsupp.lmapDomain_apply]

theorem start_cusp (g : Level 4) : onCusps g.preserves infinity = (start g).cusp := by
  apply Quotient.sound
  change (g.mat 0 0 * 1 + g.mat 0 1 * 0) * (2*y₀ g) =
    (g.mat 1 0 * 1 + g.mat 1 1 * 0) * g.mat 0 0
  rw [twice_y]
  ring

theorem finish_cusp (g : Level 4) : onCusps g.preserves halfCusp = (finish g).cusp := by
  apply Quotient.sound
  change (g.mat 0 0 * 1 + g.mat 0 1 * 2) * (2*(y₀ g+g.mat 1 1)) =
    (g.mat 1 0 * 1 + g.mat 1 1 * 2) * (g.mat 0 0+2*g.mat 0 1)
  rw [mul_add 2,twice_y]
  ring

theorem translate_generator (g : Level 4) : translate generator g = edge g⁻¹ := by
  rw [translate,generator,push_diff,start_cusp,finish_cusp]
  rfl

def orbit : Module.Basis (Level 4) ℤ Divisor := basis.reindex (Equiv.inv (Level 4))

@[simp] theorem orbit_apply (g : Level 4) : orbit g = translate generator g := by
  rw [orbit,Module.Basis.reindex_apply,basis_apply,translate_generator]
  rfl

def frameFour : Frame 4 Unit where
  base _ := generator
  orbit := orbit.reindex (Equiv.punitProd _).symm
  orbit_eq i g := by rw [Module.Basis.reindex_apply,orbit_apply]; rfl

end CuspTree

end PaperLean.Symbols
