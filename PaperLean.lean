module

public import Mathlib.Data.Nat.Prime.Infinite
public import PaperLean.Common
public import PaperLean.FilteredBoundary
public import PaperLean.FivePrecision
public import PaperLean.ShortEquivalence
public import PaperLean.SymbolShift
public import PaperLean.QuadraticShift
public import PaperLean.Manuscript

/-!
# Local calculations for the divisibility of Fourier coefficients

The library proves the elementary divisor formulas for the local
matrices, their application to partial modular symbols, and the
sharp estimates along both weight branches. The statements in
PaperLean.Manuscript use the signed parameters of the paper. The
classical comparison can start from equivariant maps, the trace
identities and a dimension bound as in Appendix.CuspData.
-/

namespace PaperLean

public theorem prime_at_least (n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p :=
  Nat.exists_infinite_primes n

end PaperLean
