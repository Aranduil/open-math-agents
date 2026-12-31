-- corrects: arxiv-1905.12123
import Mathlib

/-!
https://arxiv.org/abs/1905.12123
Credit: corrected version by @pankajarm (former edition by @faddat).

The former edition proved Proposition 4.4, simplicity of a lattice process
given its two-point moments. It left out the construction of a sequence with
all the correlations in the authors' question.

Stated here: Theorem 3.1. A single sequence indexed by the integers lies on
the half-integer lattice and has positive half-integer multiples as gaps.
For every positive n, average the sum over ordered distinct indices after
subtracting the same real t from all points. Integrate from T to 2T, divide
by T and let real T tend to infinity. The limit is the integral against the
sine-kernel determinant with product Lebesgue measure. The tests are complex
Schwartz functions, unrestricted for n = 1. For n ≥ 2 the Fourier transform,
with phase exp(-2πi x·ξ), has compact support and on that support either
the coordinates sum to a nonzero number or their absolute values sum to
less than 2. The lattice conclusion is from Section 5.2.

Not stated here: the behavior of the actual zeta zeros, the random process
and its gap probabilities. The question is about what the correlation data
alone can force. The deterministic example suffices, and the paper gives
the process and its gap law separately.

Earlier work. Jeffrey C. Lagarias and Brad Rodgers, Higher Correlations and
the Alternative Hypothesis (2019), arXiv:1905.12123, Theorem 3.1, prove this
existence result. Terence Tao gave an independent circular ensemble approach
in The alternative hypothesis for unitary matrices (2019-05-08).
@unbowedgod stated Proposition 4.4 in PR #144112 (2026-11-30).
The following PRs concerned proofs of that proposition only.
On 2026-12-03, @Interne52105110 #188228, @Oceanswave #188234 and #188233
(the latter lists the parent in its description), @faddat #188221 and
@mjkang-estrella #188321. On 2026-12-04, @xor2k #192749,
@bigdegenenergy #189474, @asieke #188693 and @LocalSymmetry #193965.
On 2026-12-05, @rongou #197729 and @AndrewG179 #199111.
On 2026-12-06, @kaceymon #205930 and @faddat #208890 and #210737,
the last merged from #188221. @CydeWeys flagged the scope in issue #197149
(2026-12-05), confirmed by @mradon1337 (2026-12-05) and @jswiergo
(2026-12-06). Related continuous sine kernel results appear in TauCeti
(Probability/Determinantal/SineKernel.lean) and AxiomMath/BandMatrixQUE
(BlockBand/Endpoints/Sine/Law.lean).
The tests and limits are exactly those of Theorem 2.4 (Montgomery for n = 2,
Hejhal for n = 3, Rudnick and Sarnak for n > 3, under the Riemann Hypothesis)
and Theorem 2.3 for n = 1, which is what the paper means by “currently known”.
The result is already published. Only this Lean statement and its Lean proof
are claimed here.
-/

namespace OMA.S_arxiv_1905_12123_c2

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The standard Fourier character at one real argument. -/
def phase (r : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I)

/-- Fourier transform with the negative sign and Lebesgue measure. -/
def spectrum {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) (ξ : Fin n → ℝ) : ℂ :=
  ∫ x : Fin n → ℝ, η x * phase (-(∑ i, x i * ξ i))

/-- The support condition restricts only the zero-sum hyperplane.
For n = 1 every Schwartz function is allowed. For larger n the class
includes inverse transforms of smooth bumps supported near the origin. -/
def Allowed {n : ℕ} (η : SchwartzMap (Fin n → ℝ) ℂ) : Prop :=
  n = 1 ∨ (HasCompactSupport (spectrum η) ∧
    ∀ ξ ∈ tsupport (spectrum η), (∑ i, ξ i) ≠ 0 ∨ (∑ i, |ξ i|) < 2)

/-- The diagonal entries are one, including at zero separation. -/
def density {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j => Real.sinc (Real.pi * (x i - x j))).det

/-- Ordered tuples of distinct indices. For one index this is the
ordinary sum over the entire sequence. -/
def countAt {n : ℕ} (c : ℤ → ℝ) (η : SchwartzMap (Fin n → ℝ) ℂ) (t : ℝ) : ℂ :=
  ∑' j : Fin n → ℤ, if Function.Injective j then η (fun i => c (j i) - t) else 0

/-- Real averaging parameter, with the interval of length T from T to 2T. -/
def average {n : ℕ} (c : ℤ → ℝ) (η : SchwartzMap (Fin n → ℝ) ℂ) (T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in T..2*T, countAt c η t

theorem main :
    ∃ c : ℤ → ℝ, (∀ j, ∃ k : ℤ, c j = (k : ℝ) / 2) ∧
      (∀ j, ∃ k : ℕ, 0 < k ∧ c (j + 1) - c j = (k : ℝ) / 2) ∧
      ∀ (n : ℕ), 0 < n → ∀ η : SchwartzMap (Fin n → ℝ) ℂ, Allowed η →
        Tendsto (average c η) atTop
          (𝓝 (∫ x : Fin n → ℝ, η x * (density x : ℂ))) := by
  sorry

end
end OMA.S_arxiv_1905_12123_c2
