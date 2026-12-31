import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R3

-- Reduction Erdos1029.erdos_1029.R1.H2.R3.H2.R1 of step Erdos1029.erdos_1029.R1.H2.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R1

open SimpleGraph
open OMA.R_Erdos1029_erdos_1029_R1_H2_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
    ∃ Φ : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → ℝ,
      Φ ∅ ∅ < 1 ∧
      (∀ R B : Finset (Fin n × Fin n), R ⊆ E → B ⊆ E → Disjoint R B → R ∪ B ≠ E →
        ∃ e ∈ E \ (R ∪ B), min (Φ (insert e R) B) (Φ R (insert e B)) ≤ Φ R B) ∧
      (∀ R : Finset (Fin n × Fin n), R ⊆ E →
        ∀ S : Finset (Fin n), S.card = k →
          ((∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ R) ∨
           (∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ E \ R)) →
          1 ≤ Φ R (E \ R))

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
    ∃ Φ : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → ℝ,
      Φ ∅ ∅ < 1 ∧
      (∀ R B : Finset (Fin n × Fin n), R ⊆ E → B ⊆ E → Disjoint R B → R ∪ B ≠ E →
        ∃ e ∈ E \ (R ∪ B), min (Φ (insert e R) B) (Φ R (insert e B)) ≤ Φ R B) ∧
      (∀ R : Finset (Fin n × Fin n), R ⊆ E →
        ∀ S : Finset (Fin n), S.card = k →
          ((∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ R) ∨
           (∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ E \ R)) →
          1 ≤ Φ R (E \ R))

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R1_H2_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R1
