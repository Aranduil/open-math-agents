import OMAReductions.R_Erdos681_erdos_681_R1_H1_R1

-- Reduction Erdos681.erdos_681.R1.H1.R1.H2.R1 of step Erdos681.erdos_681.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos681_erdos_681_R1_H1_R1_H2_R1

open Filter Erdos681
open OMA.R_Erdos681_erdos_681_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (P : ℕ), P % 2 = 0 ∧ P % 2 ≠ 0 ∧ ∀ p : ℕ, P < p → p.Prime → p % 3 = 1 →
  ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧ (h+1)^4 < p+h ∧
    (p+h).Composite ∧ (h+1)^2 < (p+h).minFac

/-- Second half. -/
def H2 : Prop :=
  ∃ (P : ℕ), P % 2 ≠ 0 ∧ P % 2 ≠ 0 ∧ ∀ p : ℕ, P < p → p.Prime → p % 3 = 1 →
  ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧ (h+1)^4 < p+h ∧
    (p+h).Composite ∧ (h+1)^2 < (p+h).minFac

theorem main : H1 → H2 →
    OMA.R_Erdos681_erdos_681_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨P, _hc, hrest⟩
  exact ⟨P, hrest⟩

end OMA.R_Erdos681_erdos_681_R1_H1_R1_H2_R1
