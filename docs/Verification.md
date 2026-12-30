# Reproducing the checks

[Overview](../README.md) · [Local calculations](AppendixLean.md) · [Symbols and hypotheses](Symbols.md)

Run the commands below from the repository root. They require Git and [Elan](https://github.com/leanprover/elan). The repository pins [Lean](../lean-toolchain) and [Mathlib](../lake-manifest.json) at v4.36.0. Keep the manifest when reproducing a release. The optional cache download fetches precompiled Mathlib dependencies.

## Choose a check

| Goal | What to run |
| --- | --- |
| Inspect the formal claims without building | Read [Manuscript.lean](../PaperLean/Manuscript.lean) and [CuspData.lean](../PaperLean/CuspData.lean). |
| Use only the shared constructions | Build `PaperLean.Common` and run the small audit below. This avoids both large finite witnesses. |
| Check the appendix proofs | Build `PaperLean` and run the example and both audits. |
| Recompute the finite data in Lemma B.3 | Run the executable and compare the regenerated files. |
| Recheck the compiled declarations | Run the optional serial kernel replay after building. |

### Shared constructions only

```sh
lake exe cache get
lake build PaperLean.Common
lake env lean scripts/CommonAudit.lean
```

[CommonAudit.lean](../scripts/CommonAudit.lean) checks that the two large witnesses and their verification modules are absent from this import. Its examples exercise the modular product checker, an incorrect product, an excessive carry bound, scaled inverse lifting at two and three, and the quadratic unit limit at three. These examples test the shared tools. The appendix theorems here concern $p\ge5$.

### Full library

```sh
lake exe cache get
lake build PaperLean checkFive
lake env lean examples/LevelFour.lean
lake env lean scripts/CommonAudit.lean
lake env lean scripts/AppendixAudit.lean
```

The [worked example](../examples/LevelFour.lean) specializes the local theorem at $L=4$, $p=5$, $\kappa=2498$ and $n=24$. Successful elaboration verifies the value $1752$.

[AppendixAudit.lean](../scripts/AppendixAudit.lean) checks the examples, reports the axiom dependencies of the named results, and checks that the root import covers every library source module. It then visits every non-internal declaration in the `PaperLean` namespace. The audit fails if any depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The audit for version 0.1.0 reports

```text
Imported all 194 source modules
Checked 2621 declarations, including 1685 theorems
```

**How to interpret the audit.** An explicit hypothesis remains part of a theorem even if the axiom check passes. In particular, the classical result takes [`CuspData`](../PaperLean/CuspData.lean) as an argument. See [the comparison with cusp forms](Symbols.md#the-comparison-with-cusp-forms) for the required input.

### Regenerate the two witnesses

In the proof of Lemma B.3 the paper leaves the two base cases of [equation (B.5)](https://arxiv.org/pdf/2612.46162v1#page=81) to the reader. With the executable built, run

```sh
lake exe checkFive --emit
lake env lean --run scripts/CompareWitnesses.lean
```

[CheckFive.lean](../CheckFive.lean) computes both systems modulo $625$ and verifies the products by substitution. It writes only to `.lake/generated/`. Expect one `PASS` line per system. [CompareWitnesses.lean](../scripts/CompareWitnesses.lean) then compares both files byte for byte with the data in `PaperLean/` and prints two `MATCH` lines. The comparison exits with an error if a file is missing, empty or different.

| $t$ | $n$ | Matrix size | Pivots of valuation 0, 1, 2 | Witness |
| --- | --- | --- | --- | --- |
| 1 | 250 | 1500 | 1250, 0, 250 | [WitnessOne.lean](../PaperLean/WitnessOne.lean) |
| 2 | 249 | 1494 | 1245, 4, 245 | [WitnessTwo.lean](../PaperLean/WitnessTwo.lean) |

The checked-in files have the following SHA-256 digests, with LF line endings.

```text
0940746a14a3aca58c69d6ab80a2b2e50c6f52e619d273ebdfe60d9ebc3807b5  PaperLean/WitnessOne.lean
7d01a93066852b4f0d0a2df6e8c32fa1ea3fa8e193a51c659478ddc6482b1524  PaperLean/WitnessTwo.lean
```

The executable is separate from the proofs. [VerifyOne.lean](../PaperLean/VerifyOne.lean) and [VerifyTwo.lean](../PaperLean/VerifyTwo.lean) check the stored products inside Lean. [FiveBase.lean](../PaperLean/FiveBase.lean) constructs the two certificates, and [FiveLarge.lean](../PaperLean/FiveLarge.lean) applies the reassembly argument. The [local guide](AppendixLean.md#what-the-executable-checks) describes the four congruences and their relation to the paper.

### Optional kernel replay

```sh
lake env lean --run scripts/ReplayAll.lean
```

[ReplayAll.lean](../scripts/ReplayAll.lean) visits all 194 library modules and the root module. The [worker](../scripts/Replay.lean) invokes `replayFromImports` from the Lean distribution in a fresh process for each module. The serial order limits peak memory. To replay only selected modules, supply their full names.

```sh
lake env lean --run scripts/ReplayAll.lean PaperLean.CuspData PaperLean.Manuscript
```

## Resource use and automation

Checking the large products accounts for much of the first build. To limit concurrency, set `LEAN_NUM_THREADS=2` in the environment before building. In PowerShell use `$env:LEAN_NUM_THREADS = "2"`. In a POSIX shell use `export LEAN_NUM_THREADS=2`. Subsequent builds can reuse local artifacts.

The [GitHub Actions workflow](../.github/workflows/verify.yml) runs the build, example, audits and regeneration checks on pushes and pull requests. A manual run can also request the full serial replay. Checking an existing release requires no AI service.
