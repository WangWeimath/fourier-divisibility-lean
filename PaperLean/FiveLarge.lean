module

public import PaperLean.FiveBase
public import PaperLean.FiveTerminal
public import PaperLean.FiveOperator

/-!
# Appendix B.3, the large exceptional system

The finite row witnesses and all reassembly maps are constructed in
the imported modules. No certificate or change of coordinates is
required from a caller.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open LocalMatrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {a t κ : ℕ} {g ginv : Point → Mat2 5}
local notation "N" => (length (5^a) t)

/-- Equation small at every exceptional cutoff. -/
def certificate (ht : t=1 ∨ t=2) (ha : 4 ≤ a) : Cert (5^a) t :=
  (reassembly ht ha).certificate fullCertificate shortCertificate

/-- Lemma five-large for the local matrix itself. -/
theorem five_large (ht : t=1 ∨ t=2) (ha : 4 ≤ a) : Large (blocks (5^a) t) :=
  large (certificate ht ha)

/-- Lemma five-large for any integral model agreeing to precision four. -/
theorem five_large_of_agreement (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    {V : Blocks N} (hv : Agreement (5^a) t V) : Large V :=
  hv.large (certificate ht ha)

/-- Lemma five-large for the signed polynomial action at the original weight. -/
theorem five_large_signed (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    (hg : RepresentativesAt 4 lift g ginv)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2) (hn : N ≤ κ) :
    Large (signedBlocks N κ g ginv) :=
  signed_large hg hw hk (by omega) hn (certificate ht ha)

end PaperLean.Five.System
