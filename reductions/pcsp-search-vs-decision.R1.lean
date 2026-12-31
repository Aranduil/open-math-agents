import OMAStatements.S_pcsp_search_vs_decision

-- Reduction pcsp-search-vs-decision.R1 of Search vs decision for finite promise CSPs
-- Credit: @adavidzh

namespace OMA.R_pcsp_search_vs_decision_R1
open OMA.S_pcsp_search_vs_decision
open Turing

/-- First half. -/
def H1 : Prop :=
  ∀ (σ : Sig), Nonempty (Sig) → (∀ r ∈ σ, 0 < r) → ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, Preserves A B h) →
      PromiseInP (csp A) (cspNo B) → ∃ g, PolyTime g ∧ SolvesSearch A B g

/-- Second half. -/
def H2 : Prop :=
  ∀ (σ : Sig), ¬ Nonempty (Sig) → (∀ r ∈ σ, 0 < r) → ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, Preserves A B h) →
      PromiseInP (csp A) (cspNo B) → ∃ g, PolyTime g ∧ SolvesSearch A B g

theorem main : H1 → H2 →
    type_of% @OMA.S_pcsp_search_vs_decision.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro σ
  by_cases hc : Nonempty (Sig)
  · exact @h1 σ hc
  · exact @h2 σ hc

end OMA.R_pcsp_search_vs_decision_R1
