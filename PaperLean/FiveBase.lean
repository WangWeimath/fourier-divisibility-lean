module

public import PaperLean.FiveProducts
public import PaperLean.VerifyOne
public import PaperLean.VerifyTwo

/-!
# The two base certificates of Appendix B.3

These are closed proofs for the blocks at D = 250. The verified
natural number checks are converted into all four matrix equations
over Z/625. No assumption on the witness generator is used.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

/-- The 1500 by 1500 system, with five omitted degree rows. -/
def fullCertificate : Cert 1 1 :=
  Check.Verified.certificate (t := 1) (by decide) (by decide) (by decide) Check.verifiedOne

/-- The 1494 by 1494 system, with five omitted degree rows. -/
def shortCertificate : Cert 1 2 :=
  Check.Verified.certificate (t := 2) (by decide) (by decide) (by decide) Check.verifiedTwo

theorem full_large : Large (blocks 1 1) := large fullCertificate
theorem short_large : Large (blocks 1 2) := large shortCertificate

end PaperLean.Five.System
