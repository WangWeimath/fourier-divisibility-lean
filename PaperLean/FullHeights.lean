module

public import PaperLean.LocalHeights

/-!
# Explicit finite matrices attaining the local heights

Take every entry of the finite matrix from equation local and multiply
each row by p raised to its degree. This is the identity basis change.
The statements for a general change of basis are in LocalHeights.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Truncation Matrix
open Untwisted (Ix)
variable {p : ℕ} [Fact p.Prime] {r n a t : ℕ}
  {J H : Type*} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "N" => (p*p^a-t+1)
local notation "D" => ((p+1)/2)
local notation "Ω" => ((Ix p r n ⊕ J) ⊕ H)

/-- Scale each row of V by p raised to its original degree. -/
def scaled (h : H → ℕ) (V : Matrix Ω Ω R) : Matrix Ω Ω R :=
  diagonal (fun i => (p : R)^(degrees p r n J h i)) * V

theorem scaled_basis (h : H → ℕ) (V : Matrix Ω Ω R) :
    BasisData (scaled h V) 1 V (degrees p r n J h) r n where
  ranges := degree_ranges
  unit := by simp
  action := by rw [Matrix.one_mul]; rfl
  lower := by constructor <;> intros <;> simp
  multiplicity := degree_multiplicity

theorem full_untwisted (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (h : H → ℕ) (m : J → Fin r × Option K) (l : H → Fin r × Option K) :
    Height (scaled h (full N h m l Reciprocal.lift (fun _ => 1) t)) N
      ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) :=
  untwisted_height hp5 ht htq (scaled_basis h _) (full_agreement _ h m l _ _ _)

theorem full_quadratic (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (hex : p = 5 → 3 ≤ t)
    (h : H → ℕ) (m : J → Fin r × Option K) (l : H → Fin r × Option K) :
    Height (scaled h (full N h m l teich chi t)) N
      ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(r*(D+1)*N)) :=
  quadratic_height hp5 ht htq hex (scaled_basis h _) (full_agreement _ h m l _ _ _)

end PaperLean.LocalMatrix
