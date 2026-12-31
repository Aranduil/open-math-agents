import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1

-- Reduction Erdos1029.erdos_1029.R1.H1.R1.H2.R3.H2.R1.H1.R1.H2.R1 of step Erdos1029.erdos_1029.R1.H1.R1.H2.R3.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators
set_option maxHeartbeats 1000000 in
open OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (a N : ℕ), a % 2 = 0 → a % 2 ≠ 0 → ∃ s : ℕ,
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    N ≤ s ∧ ∃ G : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a N : ℕ), a % 2 ≠ 0 → a % 2 ≠ 0 → ∃ s : ℕ,
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    N ≤ s ∧ ∃ G : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a N
  by_cases hc : a % 2 = 0
  · exact @h1 a N hc
  · exact @h2 a N hc

end OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1
