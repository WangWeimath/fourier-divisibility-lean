module

public import PaperLean.FiveWeight
public import PaperLean.FiveReassembly
public import PaperLean.Operator

/-!
# The signed action at the exceptional cutoff

The comparison has precision four and includes the five omitted rows
and the extra column. A certificate for the local system therefore
applies to the signed polynomial action for any representatives with
the required reductions. The basis change has the same precision
across this cutoff.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Matrix LocalMatrix Truncation
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "O" => ℤ_[5]
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
variable {a κ t i j : ℕ} {g ginv : Point → Mat2 5}
local notation "N" => (length (5^a) t)

/-- The coefficient comparison holds through degree D+5, including
the zero entries at coincident points. -/
theorem signed_mod (hg : RepresentativesAt 4 lift g ginv)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2)
    (ht : 1 ≤ t) (hj : j ≤ κ) (hi : i ≤ 250*5^a+5) (c b : Point) :
    φ (signedEntry κ g ginv (i,c) (j,b)) = φ (entry t i c j b) := by
  rw [entry_mod, ← positive_mod hw hk ht hj hi]
  simp only [signedEntry]
  split
  · rename_i h
    subst b
    cases c <;> simp [positive]
  · exact hg.signed_coeff hj i (by assumption)

/-- The four blocks of the signed action in degree-major order. -/
def signedBlocks (n κ : ℕ) (g ginv : Point → Mat2 5) : Blocks n where
  A := Matrix.of fun i j => signedEntry κ g ginv (i.1.val,i.2) (j.1.val,j.2)
  C := Matrix.of fun i b => signedEntry κ g ginv (i.1.val,i.2) (n,b)
  R := Matrix.of fun i j => signedEntry κ g ginv (n+i.1.val,i.2) (j.1.val,j.2)
  E := Matrix.of fun i b => signedEntry κ g ginv (n+i.1.val,i.2) (n,b)

theorem signed_agreement (hg : RepresentativesAt 4 lift g ginv)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2) (ht : 1 ≤ t) (hn : N ≤ κ) :
    Agreement (5^a) t (signedBlocks N κ g ginv) := by
  have hN : N ≤ 250*5^a+1 := by unfold length; omega
  constructor <;> ext i j <;>
    simp only [signedBlocks, blocks, Matrix.map_apply, Matrix.of_apply] <;>
    apply signed_mod hg hw hk ht <;> omega

/-- Transfer the determinant, inverse and last-column bounds to the
original polynomial action using one certificate at the stated size. -/
theorem signed_large (hg : RepresentativesAt 4 lift g ginv)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2) (ht : 1 ≤ t) (hn : N ≤ κ)
    (cert : Cert (5^a) t) : Large (signedBlocks N κ g ginv) :=
  (signed_agreement hg hw hk ht hn).large cert

/-- Apply the two base certificates after identifying the component
maps. This form separates the two finite checks from the polynomial
identities that depend on the size of the cutoff. -/
theorem Reassembly.signed_large (r : Reassembly (5^a) t)
    (full : Cert 1 1) (short : Cert 1 2)
    (hg : RepresentativesAt 4 lift g ginv)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2) (ht : 1 ≤ t) (hn : N ≤ κ) :
    Large (signedBlocks N κ g ginv) :=
  r.large_of_agreement full short (signed_agreement hg hw hk ht hn)

/-- The lower left block of the basis change in equation model. -/
theorem crossing {α : Type*} {B : Matrix α α O} {e : α → ℕ}
    (hB : PolynomialAction B e κ) (hw : 5^(a+7) ∣ κ+t) (ht : t ≤ 2)
    (x y : α) (hx : N ≤ e x) (hy : e y < N) :
    (625 : O) ∣ B x y := by
  have hq : 0 < 5^a := pow_pos (by decide) _
  have hdiv : 5^3 ∣ κ-(N-1) := by
    rw [show κ-(N-1) = κ+t-250*5^a by unfold length; omega]
    exact Nat.dvd_sub ((pow_dvd_pow 5 (show 3 ≤ a+7 by omega)).trans hw)
      (dvd_mul_of_dvd_left (by decide) _)
  rw [show (625 : O) = (5 : O)^(3+1 : ℕ) by norm_num]
  exact hB.crossing hdiv (by decide) x y hx hy

end PaperLean.Five.System
