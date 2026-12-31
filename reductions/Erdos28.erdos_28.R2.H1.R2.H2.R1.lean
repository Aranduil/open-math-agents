import OMAReductions.R_Erdos28_erdos_28_R2_H1_R2

-- Reduction Erdos28.erdos_28.R2.H1.R2.H2.R1 of step Erdos28.erdos_28.R2.H1.R2.H2
-- Credit: @adavidzh

open AdditiveCombinatorics Finset
open scoped Classical

namespace OMA.R_Erdos28_erdos_28_R2_H1_R2_H2_R1

open OMA.R_Erdos28_erdos_28_R2
open OMA.R_Erdos28_erdos_28_R2_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (B : Set ℕ) (M : ℕ), B.Nonempty → (∀ n, 1 ≤ sumRep B n ∧ sumRep B n ≤ M) →
    ∃ K : ℕ, ∀ N ≥ K,
      (∑ n ∈ range (N+1), if Odd n ∧ sumRep B n = 2 then 2 else 0) ≤
      ∑ n ∈ range (N+1), if Odd n then sumRep B n - 4 else 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (B : Set ℕ) (M : ℕ), ¬ B.Nonempty → (∀ n, 1 ≤ sumRep B n ∧ sumRep B n ≤ M) →
    ∃ K : ℕ, ∀ N ≥ K,
      (∑ n ∈ range (N+1), if Odd n ∧ sumRep B n = 2 then 2 else 0) ≤
      ∑ n ∈ range (N+1), if Odd n then sumRep B n - 4 else 0

theorem main : H1 → H2 →
    OMA.R_Erdos28_erdos_28_R2_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B M
  by_cases hc : B.Nonempty
  · exact @h1 B M hc
  · exact @h2 B M hc

end OMA.R_Erdos28_erdos_28_R2_H1_R2_H2_R1
