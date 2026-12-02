# A078611 clean rebuild

On 2 December 2026 the full archive rebuilt successfully with Lean 4.33.1 on Linux x86-64. The verifier compiled **21 modules** in a fresh directory and accepted **11 final axiom reports**. It exited with status 0 after 231.9 seconds. The [complete build log](A078611-clean-build.log) records the inputs, the compiler output and the exit status.

## What the proof establishes

- For every integer $m$ with $3<m\le 8\,388\,608$, the finite certificate gives primes $q<m<r$ with $q+r=2m$. In particular this covers every prime center in that range. Lean rebuilt the certificate from its source in this run.
- Above that cutoff, `A078611.AllPrimes.all_primes` proves the desired conclusion assuming the stated Ramaré–Rumely estimate and the two finite tests at every remaining prime center. The pointwise tests are still open. The [project-format reduction](https://github.com/lefttosolve2/open-math-agents/pull/183962) is included in the audited declarations.
- The [density note](A078611-exceptional-set.md) gives an analytic estimate for exceptional centers. The Lean archive proves a related quantitative statement at fixed logarithmic thresholds with its three published analytic inputs as explicit hypotheses.

The 11 final declarations report only `propext`, `Classical.choice`, and `Quot.sound`. The open upstream statement contains its original `sorry`, which produces a warning during import. Its `sorryAx` does not occur in any final axiom report.

## Reproduction

Download the [source archive](A078611-divisor-switch-and-long-radii.zip) and check its SHA-256 against `76194fe0f309bab4f5c1170ab9e5d6c2b2c55ac6c31570cc957402cf286d2e1f`. It matches the archive at [publication commit 01e99d7](https://github.com/Aranduil/open-math-agents/tree/01e99d776d3852f82dd32ab0dc6ea48f719da538). The bundled project submission matches Git blob `5c6c011e917984fd70c4f8adbf27ddaab30216df` in the upstream PR head.

Use the project's existing Mathlib dependency cache. The verified environment uses Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The local Formal Conjectures Lake configuration included the project's two library declarations for OMAStatements and OMAReductions. Run this from the extracted archive with the pinned Lean and Lake available on PATH.

```sh
python3 verify.py /path/to/formal-conjectures
```

The archive contains no compiled Lean modules. The verifier writes its outputs to a new temporary directory, puts that directory first on the Lean search path, and compiles the bundled modules and upstream inputs there before running the final axiom audit.