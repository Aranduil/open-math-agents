import OMAStatements.S_arxiv_2403_18075

-- Reduction arxiv-2403.18075.R1 of Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple $T$-Values
-- Credit: @adavidzh

namespace OMA.R_arxiv_2403_18075_R1
open OMA.S_arxiv_2403_18075
open Filter
open scoped BigOperators Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (w : ℕ), w % 2 = 0 → 0 < w →
      let products := ordinarySpan ((w : ℤ) - 2) (Real.pi ^ 2 / 6)
      ordinarySpan w 1 = symmetricSpan w ⊔ products ∧
      ∀ c : EulerWord →₀ ℤ, (∀ s ∈ c.support, weight s = w) →
        ((∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, reduceCombination p hp c = 0) ↔
          (c.sum fun s a => (a : ℝ) * symmetric s) ∈ products)

/-- Second half. -/
def H2 : Prop :=
  ∀ (w : ℕ), w % 2 ≠ 0 → 0 < w →
      let products := ordinarySpan ((w : ℤ) - 2) (Real.pi ^ 2 / 6)
      ordinarySpan w 1 = symmetricSpan w ⊔ products ∧
      ∀ c : EulerWord →₀ ℤ, (∀ s ∈ c.support, weight s = w) →
        ((∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, reduceCombination p hp c = 0) ↔
          (c.sum fun s a => (a : ℝ) * symmetric s) ∈ products)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2403_18075.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro w
  by_cases hc : w % 2 = 0
  · exact @h1 w hc
  · exact @h2 w hc

end OMA.R_arxiv_2403_18075_R1
