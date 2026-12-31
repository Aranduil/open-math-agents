import OMAReductions.R_Erdos681_erdos_681_R2

-- Reduction Erdos681.erdos_681.R2.H1.R1 of step Erdos681.erdos_681.R2.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos681_erdos_681_R2_H1_R1

open OMA.R_Erdos681_erdos_681_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (P : ℕ), P % 2 = 0 ∧ ∀ p : ℕ, P < p → p.Prime → p % 3 = 1 →
  (¬ ∃ q₀ : ℕ, q₀.Prime ∧ 29 ≤ q₀ ∧ q₀ ≤ 1000000000000 ∧ q₀ ∣ p+4 ∧
      ∀ r, r.Prime → r ≤ 25 → ¬ r ∣ p+4) →
  ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧ (h+1)^4 < p+h ∧
    (p+h).Composite ∧ (h+1)^2 < (p+h).minFac

/-- Second half. -/
def H2 : Prop :=
  ∃ (P : ℕ), P % 2 ≠ 0 ∧ ∀ p : ℕ, P < p → p.Prime → p % 3 = 1 →
  (¬ ∃ q₀ : ℕ, q₀.Prime ∧ 29 ≤ q₀ ∧ q₀ ≤ 1000000000000 ∧ q₀ ∣ p+4 ∧
      ∀ r, r.Prime → r ≤ 25 → ¬ r ∣ p+4) →
  ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧ (h+1)^4 < p+h ∧
    (p+h).Composite ∧ (h+1)^2 < (p+h).minFac

theorem main : H1 → H2 →
    OMA.R_Erdos681_erdos_681_R2.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨P, _hc, hrest⟩
  exact ⟨P, hrest⟩

end OMA.R_Erdos681_erdos_681_R2_H1_R1
