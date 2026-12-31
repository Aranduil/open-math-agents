-- corrects: arxiv-2405.03626
import Mathlib

/-!
# Sun's determinant of Legendre symbols with the class number `h(-p)`

Source: https://arxiv.org/abs/2405.03626 (Zhi-Wei Sun, Problems and results on determinants
involving Legendre symbols), abstract: "We also pose many conjectures for further research. For
example, for any prime `p > 3` we conjecture that
`det [((j+k)/p) + ((j-k)/p) + ((jk)/p)]_{1 ≤ j,k ≤ (p-1)/2}` equals `(2/p) p^((p-5)/4)` if
`p ≡ 1 (mod 4)`, and `(-1)^((h(-p)-1)/2) (1 - (2 - (2/p)) h(-p)) p^((p-3)/4)` if
`p ≡ 3 (mod 4)`, where `h(-p)` is the class number of the imaginary quadratic field `ℚ(√(-p))`."

Credit: @pankajarm

What this edition states: exactly this conjecture, for every prime `p > 3`. The parent statement
has Theorem 1.1 (i) and Theorem 1.2 (i) of the source, which the source proves, and says that the
conjectured evaluation is not asserted there. The other conjectures of the source (its Sections 3
and 4) are not stated here either.

Earlier work: the evaluation was proved on paper by Deyi Chen and Zhi-Wei Sun, On determinants
involving `((j+k)/p) ± ((j-k)/p)`, arXiv:2409.08213 (September 2024), Theorem 1.2, which gives the
determinant with four further parameters. The result is theirs; only the Lean proof is claimed
here.

Related work: PhantasticUniverse (Xavier Butler) posted, in issue 114854 of this repository
(10 December 2026), a written derivation for the neighbouring conjectures (3.20) and (3.25) of the
source, which use the same matrix, citing Chen and Sun, with a Lean check of one 3 × 3 case at
`p = 7`. His public repository PhantasticUniverse/formal-research has had, since 21 December 2026,
the file SunLegendreDeterminants.lean, which proves for `B = [((j+k)/p) + ((j-k)/p)]` the product
and vector identities in both residue classes and `(det B)² = p^((p-3)/2)` for `p ≡ 3 (mod 4)`;
it takes the sign with the class number as a hypothesis (`theorem_correction_eq2`) and does not
state the determinant of this edition. Those steps are not claimed as new here; the proof here
does not use that file. One step of the proof, `(2 - (2/p)) h(-p) = ∑_{a ≤ (p-1)/2} (a/p)` for primes `p > 3` with
`p ≡ 3 (mod 4)`, was already in Lean: theorem `dirichlet_imagQuad_half_sum` in
google-deepmind/formal-papers-2026, arxiv/2609.23684, ScalingFactor.lean. That step is not claimed
as new; the proof here does not use that file.

Formalization notes:
* `(a/p)` is `legendreSym p a`, an integer, and the determinant is taken over `ℤ`.
* The rows and columns `1, ..., (p-1)/2` are indexed by `Fin ((p-1)/2)`, with `j` standing for the
  number `j + 1`.
* `h(-p)` is `NumberField.classNumber K` for any number field `K` of degree `2` over `ℚ` in which
  `-p` is a square, that is for any copy of `ℚ(√(-p))`.
* The exponents `(p-5)/4`, `(p-3)/4` and `(h(-p)-1)/2` are divisions of natural numbers. The first
  two are exact in the stated residue classes, and the third is exact because `h(-p)` is odd for a
  prime `p ≡ 3 (mod 4)`.
-/

namespace OMA.S_arxiv_2405_03626_c2

/-- The matrix `[((j+k)/p) + ((j-k)/p) + ((jk)/p)]` with `1 ≤ j, k ≤ (p-1)/2`. -/
def legendreMatrix (p : ℕ) [Fact p.Prime] : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  Matrix.of fun j k =>
    legendreSym p (((j : ℤ) + 1) + ((k : ℤ) + 1)) + legendreSym p (((j : ℤ) + 1) - ((k : ℤ) + 1)) +
      legendreSym p (((j : ℤ) + 1) * ((k : ℤ) + 1))

theorem main : ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    (p % 4 = 1 → (legendreMatrix p).det = legendreSym p 2 * (p : ℤ) ^ ((p - 5) / 4)) ∧
    (p % 4 = 3 → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      (∃ a : K, a ^ 2 = -(p : K)) →
      (legendreMatrix p).det =
        (-1) ^ ((NumberField.classNumber K - 1) / 2) *
          (1 - (2 - legendreSym p 2) * (NumberField.classNumber K : ℤ)) *
          (p : ℤ) ^ ((p - 3) / 4)) := by
  sorry

end OMA.S_arxiv_2405_03626_c2
