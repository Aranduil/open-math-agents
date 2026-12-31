import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos1029.erdos_1029.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos1029.erdos_1029.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → a % 2 ≠ 0 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ G : SimpleGraph (Fin (3 * n)), ∀ C : SimpleGraph (Fin (3 * n)),
      C = G ∨ C = Gᶜ → ∀ F : Finset (Finset (Fin (3 * n))),
      (∀ S ∈ F, C.IsNClique k S) →
      (F : Set (Finset (Fin (3 * n)))).PairwiseDisjoint id → F.card * k ≤ n

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → a % 2 ≠ 0 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ G : SimpleGraph (Fin (3 * n)), ∀ C : SimpleGraph (Fin (3 * n)),
      C = G ∨ C = Gᶜ → ∀ F : Finset (Finset (Fin (3 * n))),
      (∀ S ∈ F, C.IsNClique k S) →
      (F : Set (Finset (Fin (3 * n)))).PairwiseDisjoint id → F.card * k ≤ n

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos1029_erdos_1029_R1_H2_R2_H2_R1_H2_R1_H2_R1
