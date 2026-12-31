import OMAStatements.S_pcsp_dichotomy

-- Reduction pcsp-dichotomy.R1 of Finite promise CSP dichotomy
-- Credit: @adavidzh

namespace OMA.R_pcsp_dichotomy_R1
open OMA.S_pcsp_dichotomy
open Turing

/-- First half. -/
def H1 : Prop :=
  ∀ (σ : Sig), Nonempty (Sig) → (∀ r ∈ σ, 0 < r) → ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, Preserves A B h) →
      PromiseInP (csp A) (cspNo B) ∨ PromiseNPHard (csp A) (cspNo B)

/-- Second half. -/
def H2 : Prop :=
  ∀ (σ : Sig), ¬ Nonempty (Sig) → (∀ r ∈ σ, 0 < r) → ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, Preserves A B h) →
      PromiseInP (csp A) (cspNo B) ∨ PromiseNPHard (csp A) (cspNo B)

theorem main : H1 → H2 →
    type_of% @OMA.S_pcsp_dichotomy.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro σ
  by_cases hc : Nonempty (Sig)
  · exact @h1 σ hc
  · exact @h2 σ hc

end OMA.R_pcsp_dichotomy_R1
