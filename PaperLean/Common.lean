module

public import PaperLean.PackedMatrix
public import PaperLean.PadicWitness
public import PaperLean.CheckRows
public import PaperLean.FreeFrame
public import PaperLean.SymbolSigns
public import PaperLean.TwistLimit
public import PaperLean.LocalDeterminant
public import PaperLean.DegreeTransfer

/-!
# Reusable interfaces for related local calculations

This entry point omits the large witnesses for the exceptional
prime. It provides the following independent tools.

* Packed congruence checks for rectangular matrices over ZMod m.
* Exact lifting of scaled inverse and row certificates at any prime.
* Sign-normalized divisor frames at levels divisible by four.
* Change of coefficients for symbol operators and their determinants.
* Integral normalization of a truncated determinant.
* Height truncation and the exact shift for finite families.
* The quadratic unit limit at every odd prime.
* Gauss-norm comparison for old and new matrices.

Each theorem retains its own hypotheses. In particular the level
and coprimality hypotheses on the symbol construction are explicit.
-/
