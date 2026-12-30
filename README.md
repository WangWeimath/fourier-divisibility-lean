# Fourier divisibility and partial modular symbols in Lean 4

**Wei Wang** · [arXiv:2612.46162v1](https://arxiv.org/abs/2612.46162v1) · [Paper DOI](https://doi.org/10.48550/arXiv.2612.46162) · [Apache-2.0](LICENSE)

This repository formalizes the local determinant calculations in Appendices A and B of *Divisibility of Fourier coefficients and the $U_p$-operator on weakly holomorphic modular forms*. It includes the [two finite checks modulo $625$](https://arxiv.org/pdf/2612.46162v1#page=82) left to the reader in the proof of Lemma B.3.

[Main statements](PaperLean/Manuscript.lean) · [Paper to Lean](docs/AppendixLean.md) · [Symbols and classical hypotheses](docs/Symbols.md) · [Verification](docs/Verification.md)

## What is proved

The statements in [`PaperLean.Manuscript`](PaperLean/Manuscript.lean) use the paper's weights. References below follow [the first arXiv version](https://arxiv.org/pdf/2612.46162v1).

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Lemma 4.10, equation (4.22), proved in Appendix A | [`lemma_local`](PaperLean/Manuscript.lean#L76) | Exact height of the partial-symbol operator at the specified cutoffs. |
| Local argument in Appendix B | [`quadratic_symbols`](PaperLean/Manuscript.lean#L105) | Quadratic estimate with a uniform linear error on one divergent sequence of radii, including the exceptional cases at five. |
| Proposition B.1 | [`proposition_quadratic`](PaperLean/Manuscript.lean#L128) | Estimate for a family of classical Hecke matrices under the explicit hypotheses in [`CuspData`](PaperLean/CuspData.lean). |

The first two results use the symbol spaces, bases and operators constructed here. The library proves the finite certificates internally. The third result requires the classical trace and old-space identities, a uniform dimension bound and a Hecke-equivariant subquotient. The construction of the classical cusp spaces, verification of those inputs for them, and Theorems A–C of the paper are outside this release.

### The two local estimates

Let $p\ge 5$ be prime, $4\mid L$, $p\nmid L$, and put $r_L=[\mathrm{SL}_2(\mathbb Z):\Gamma_0(L)]/6$ and $d_L=(p+1)r_L$. Fix the tame character. Write $\mathcal H_k(s)$ for the base-$p$ logarithm of the Gauss norm of $\det(1-ZU'_p)$ on partial modular symbols of weight $k$ at radius $p^s$.

Set $k=w+(p-1)J$, where $J$ tends to infinity in $\mathbb R$ and to zero in $\mathbb Q_p$.

**Integral branch.** For integral $J$ and $w\le 1$, put $n=p^j+w-1$. For every sufficiently large $j$, the following equality holds eventually along the family of weights, with the threshold allowed to depend on $j$.

$$
\mathcal H_k(n)=\frac{d_L}{2}n(n+1)-2r_Ln.
$$

**Quadratic branch.** For $J\in\mathbb Z+\tfrac12$ and any integer $w$, there are nonnegative integers $S_j\to\infty$ and a constant $A$ such that for each $j$ the following estimate holds eventually along the family of weights.

$$
\left|\mathcal H_k(S_j)-\frac{d_L}{2}S_j^2\right|\le A S_j.
$$

With the parity and classical hypotheses in `proposition_quadratic`, the leading coefficient for $T(p)$ is $d_L/4$. The [symbol guide](docs/Symbols.md) explains the factor of two and the change of weight.

## Run the proofs

Install [Elan](https://github.com/leanprover/elan) and Git. Run the commands from the repository root using the pinned [Lean toolchain](lean-toolchain) and [Mathlib revisions](lake-manifest.json). To check only the two finite systems, skip to [Lemma B.3](#reproduce-the-finite-checks-in-lemma-b3).

```sh
lake exe cache get
lake build PaperLean checkFive
lake env lean examples/LevelFour.lean
lake env lean scripts/CommonAudit.lean
lake env lean scripts/AppendixAudit.lean
```

The [level-four example](examples/LevelFour.lean) proves $\mathcal H_{2500}(24)=1752$ for $p=5$ with trivial character. The audit checks the library's axiom dependencies. The first build can take time and memory, particularly in `VerifyOne` and `VerifyTwo`. See the [verification guide](docs/Verification.md) for a smaller build, expected output and optional kernel replay.

### Reproduce the finite checks in Lemma B.3

The two base systems in [equation (B.5)](https://arxiv.org/pdf/2612.46162v1#page=81) have sizes $1500$ and $1494$. The numerical check can run on its own, before building the proof library.

```sh
lake exe checkFive --emit
lake env lean --run scripts/CompareWitnesses.lean
```

Expect two `PASS` lines and two `MATCH` lines. The [executable](CheckFive.lean) regenerates the data under `.lake/generated/`. To verify the proof of the identities in Lean, build the library as above. The [Lean proof](PaperLean/FiveBase.lean) checks the stored data independently of the executable. [Lemma B.3 in Lean](PaperLean/FiveLarge.lean) extends the calculation to the full family.

## Reading and reusing the code

* [Local calculations](docs/AppendixLean.md) maps manuscript labels to Lean declarations and follows the elementary divisors, cutoff rows and determinants.
* [From the cusp tree to the height estimates](docs/Symbols.md) explains the choice of divisors, the Hecke action, the two weight limits and the comparison with cusp forms.
* Use `import PaperLean` for the full library or `import PaperLean.Common` for [shared results](PaperLean/Common.lean) without the two large witnesses.

## Citation and authorship

For the mathematical results, cite Wei Wang, [*Divisibility of Fourier coefficients and the $U_p$-operator on weakly holomorphic modular forms*](https://doi.org/10.48550/arXiv.2612.46162), arXiv:2612.46162 (2026). For the code, cite the version used and its Git commit or archived software DOI. [CITATION.cff](CITATION.cff) provides the software citation.

OpenAI Codex was used extensively to develop the Lean statements and proofs and to implement the finite checks. Lean checks the formal proofs. Comparing their statements and hypotheses with the paper is a separate mathematical task. Reproducing the checks requires no AI service.

Copyright 2026 Wei Wang. The code and accompanying documentation in this repository are licensed under the [Apache License 2.0](LICENSE).
