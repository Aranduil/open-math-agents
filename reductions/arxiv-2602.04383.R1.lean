import OMAStatements.S_arxiv_2602_04383

/-!
Reduction R1 for `arxiv-2602.04383`.

Decouples the de Almeida-Thouless line equivalence for the SK replica-symmetric free energy:
* `H1`: RS free-energy convergence implies the AT stability condition `β² E[sech⁴(...)] ≤ 1`;
* `H2`: the AT stability condition `β² E[sech⁴(...)] ≤ 1` implies RS free-energy convergence.
-/

namespace OMA.R_arxiv_2602_04383_R1

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2602_04383

/-- Forward direction: RS convergence implies the de Almeida-Thouless condition. -/
def H1 : Prop :=
  ∀ β h q : ℝ, 0 < β → 0 < h → 0 ≤ q →
    q = (∫ z, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1)) →
    Filter.Tendsto (fun N : ℕ => F N β h) Filter.atTop (nhds (RS β h q)) →
      β ^ 2 * (∫ z, 1 / Real.cosh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) ≤ 1

/-- Reverse direction: the de Almeida-Thouless condition implies RS convergence. -/
def H2 : Prop :=
  ∀ β h q : ℝ, 0 < β → 0 < h → 0 ≤ q →
    q = (∫ z, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1)) →
    β ^ 2 * (∫ z, 1 / Real.cosh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) ≤ 1 →
      Filter.Tendsto (fun N : ℕ => F N β h) Filter.atTop (nhds (RS β h q))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_04383.main := by
  intro h1 h2 β h q hβ hh hq hfix
  exact ⟨h1 β h q hβ hh hq hfix, h2 β h q hβ hh hq hfix⟩

end OMA.R_arxiv_2602_04383_R1
