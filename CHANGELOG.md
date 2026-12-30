# Changelog

## 0.1.0

First release of the Lean formalization accompanying [arXiv:2612.46162v1](https://arxiv.org/abs/2612.46162v1).

* Construct partial modular symbols on the even-denominator cusps and the operator $U'_p$ for the levels used in the paper.
* Prove the elementary divisor and determinant formulas of Appendix A and the exact height formula in Lemma 4.10.
* Prove the quadratic-branch estimate on symbols in Appendix B. Verify both finite systems in equation (B.5) modulo $625$ and extend the calculation to the general cutoffs of Lemma B.3.
* Derive the estimate of Proposition B.1 for a family of classical Hecke matrices from the trace, dimension and equivariance hypotheses in [`CuspData`](PaperLean/CuspData.lean).
* Include a [worked example](examples/LevelFour.lean), [verification commands](docs/Verification.md) and [reusable matrix checks](PaperLean/Common.lean).

This release uses Lean and Mathlib v4.36.0. The classical realization of the comparison data and the main theorems of the paper remain outside its scope.
