import OMAStatements.S_e_set_agreement_registers

-- Reduction e-set-agreement-registers.R1 of Registers needed for obstruction-free k-set agreement: is n−k+1 tight?
-- Credit: @adavidzh

namespace OMA.R_e_set_agreement_registers_R1
open OMA.S_e_set_agreement_registers

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 1 ≤ k → k < n →
      ∀ (r : ℕ) (State Value : Type) (P : Protocol n r State Value),
        SolvesSetAgreement P k → n - k + 1 ≤ r

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → 1 ≤ k → k < n →
      ∀ (r : ℕ) (State Value : Type) (P : Protocol n r State Value),
        SolvesSetAgreement P k → n - k + 1 ≤ r

theorem main : H1 → H2 →
    type_of% @OMA.S_e_set_agreement_registers.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_e_set_agreement_registers_R1
