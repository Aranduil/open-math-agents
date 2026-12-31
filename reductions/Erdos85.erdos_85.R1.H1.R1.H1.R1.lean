import OMAReductions.R_Erdos85_erdos_85_R1_H1_R1

-- Reduction Erdos85.erdos_85.R1.H1.R1.H1.R1 of step Erdos85.erdos_85.R1.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos85_erdos_85_R1_H1_R1_H1_R1

open SimpleGraph Finset OMA.R_Erdos85_erdos_85_R1
open scoped Classical
open OMA.R_Erdos85_erdos_85_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n ≥ N, ∀ d : ℕ,
    (∃ j < n, d < Erdos85.f j) →
    (∀ j ≤ n+d+2, Erdos85.f j ≤ d+1) →
    (∀ i j, i+j=n → Erdos85.f i ≤ d ∨ Erdos85.f j ≤ d) →
    d*(d-1)+2 ≤ n → n ≤ (d+1)^2 → d < Erdos85.f n

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n ≥ N, ∀ d : ℕ,
    (∃ j < n, d < Erdos85.f j) →
    (∀ j ≤ n+d+2, Erdos85.f j ≤ d+1) →
    (∀ i j, i+j=n → Erdos85.f i ≤ d ∨ Erdos85.f j ≤ d) →
    d*(d-1)+2 ≤ n → n ≤ (d+1)^2 → d < Erdos85.f n

theorem main : H1 → H2 →
    OMA.R_Erdos85_erdos_85_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos85_erdos_85_R1_H1_R1_H1_R1
