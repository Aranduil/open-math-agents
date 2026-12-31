import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1

-- Reduction Erdos28.erdos_28.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos28.erdos_28.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1_H2_R1

open Finset AdditiveCombinatorics
open scoped Classical
open OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (G : ℕ), G % 2 = 0 → 25 ≤ G → ∃ C : ℕ, ∀ (m : ℕ) (F : Finset ℕ) (B : Set ℕ),
    56 < m → F ⊆ range m → 0 ∈ F → 1 ∈ F → 0 ∈ B → 1 ∈ B →
    (∀ r < m, 1 ≤ sumRep (F : Set ℕ) r) →
    (∀ q, 1 ≤ sumRep B q) →
    (∀ s, 5 * sumRep (F : Set ℕ) s ≤ G) →
    (∀ q, 5 * sumRep B q ≤ G) →
    m ≤ F.card ^ 2 →
    5 * F.card ^ 2 ≤ (2 * m - 1) * G →
    (∃ q ≤ 56, 5 ≤ sumRep B q) →
    (∃ r ≤ 56, 5 ≤ sumRep (F : Set ℕ) r) →
    (∀ q r, r < m →
      let c := sumRep (F : Set ℕ) r * sumRep B q +
        if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)
      1 ≤ c ∧ c ≤ G) →
    (∀ s ≤ 2 * m - 2, 1 ≤ sumRep (F : Set ℕ) s) →
    2 * m - 1 ≤ F.card ^ 2 →
    F.card ≤ C

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : ℕ), G % 2 ≠ 0 → 25 ≤ G → ∃ C : ℕ, ∀ (m : ℕ) (F : Finset ℕ) (B : Set ℕ),
    56 < m → F ⊆ range m → 0 ∈ F → 1 ∈ F → 0 ∈ B → 1 ∈ B →
    (∀ r < m, 1 ≤ sumRep (F : Set ℕ) r) →
    (∀ q, 1 ≤ sumRep B q) →
    (∀ s, 5 * sumRep (F : Set ℕ) s ≤ G) →
    (∀ q, 5 * sumRep B q ≤ G) →
    m ≤ F.card ^ 2 →
    5 * F.card ^ 2 ≤ (2 * m - 1) * G →
    (∃ q ≤ 56, 5 ≤ sumRep B q) →
    (∃ r ≤ 56, 5 ≤ sumRep (F : Set ℕ) r) →
    (∀ q r, r < m →
      let c := sumRep (F : Set ℕ) r * sumRep B q +
        if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)
      1 ≤ c ∧ c ≤ G) →
    (∀ s ≤ 2 * m - 2, 1 ≤ sumRep (F : Set ℕ) s) →
    2 * m - 1 ≤ F.card ^ 2 →
    F.card ≤ C

theorem main : H1 → H2 →
    OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G
  by_cases hc : G % 2 = 0
  · exact @h1 G hc
  · exact @h2 G hc

end OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1_H2_R1
