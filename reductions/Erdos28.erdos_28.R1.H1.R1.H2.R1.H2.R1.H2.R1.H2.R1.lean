import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos28.erdos_28.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos28.erdos_28.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open AdditiveCombinatorics

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → r % 2 ≠ 0 → 302 < r → ∀ L : ℕ, ∃ M : ℕ, ∀ (d : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Iic d → (∀ j ≤ d, ∃ u ∈ S, ∃ v ∈ S, u + v = j) → (∀ x ∈ S, ¬ (∀ j ≤ d, ∃ u ∈ (S.erase x), ∃ v ∈ (S.erase x), u + v = j)) →
    (∀ n, sumRep (S : Set ℕ) n ≤ 2*r+3) →
    (∃ n ≤ L, 2*r+1 < sumRep (S : Set ℕ) n) →
    ((Finset.Ioc L d).filter (fun n => sumRep (S : Set ℕ) n ≤ 2)).card ≤ M

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → r % 2 ≠ 0 → 302 < r → ∀ L : ℕ, ∃ M : ℕ, ∀ (d : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Iic d → (∀ j ≤ d, ∃ u ∈ S, ∃ v ∈ S, u + v = j) → (∀ x ∈ S, ¬ (∀ j ≤ d, ∃ u ∈ (S.erase x), ∃ v ∈ (S.erase x), u + v = j)) →
    (∀ n, sumRep (S : Set ℕ) n ≤ 2*r+3) →
    (∃ n ≤ L, 2*r+1 < sumRep (S : Set ℕ) n) →
    ((Finset.Ioc L d).filter (fun n => sumRep (S : Set ℕ) n ≤ 2)).card ≤ M

theorem main : H1 → H2 →
    OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
