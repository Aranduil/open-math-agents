import OMAReductions.R_Erdos681_erdos_681_R2_H2_R1_H3_R1

-- Reduction Erdos681.erdos_681.R2.H2.R1.H3.R1.H2.R1 of step Erdos681.erdos_681.R2.H2.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos681_erdos_681_R2_H2_R1_H3_R1_H2_R1

open OMA.R_Erdos681_erdos_681_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (B : ℕ), B % 2 = 0 ∧ B % 2 ≠ 0 ∧ ∀ p : ℕ, B < p → p.Prime → p % 3 = 2 → 7 ∣ p + 2 → ¬ 5 ∣ p + 2 →
  ((p + 6).Prime ∨ (p + 6).minFac ≤ 49) →
  ((p + 8).Prime ∨ (p + 8).minFac ≤ 81) →
  ∃ h : ℕ, 12 ≤ h ∧ h % 2 = 0 ∧ (p + h).Composite ∧ (h + 1) ^ 2 < (p + h).minFac

/-- Second half. -/
def H2 : Prop :=
  ∃ (B : ℕ), B % 2 ≠ 0 ∧ B % 2 ≠ 0 ∧ ∀ p : ℕ, B < p → p.Prime → p % 3 = 2 → 7 ∣ p + 2 → ¬ 5 ∣ p + 2 →
  ((p + 6).Prime ∨ (p + 6).minFac ≤ 49) →
  ((p + 8).Prime ∨ (p + 8).minFac ≤ 81) →
  ∃ h : ℕ, 12 ≤ h ∧ h % 2 = 0 ∧ (p + h).Composite ∧ (h + 1) ^ 2 < (p + h).minFac

theorem main : H1 → H2 →
    OMA.R_Erdos681_erdos_681_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨B, _hc, hrest⟩
  exact ⟨B, hrest⟩

end OMA.R_Erdos681_erdos_681_R2_H2_R1_H3_R1_H2_R1
