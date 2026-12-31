import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos568.erdos_568.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos568.erdos_568.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1 (ramsey_embed_of_le)
open OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ), Nonempty V → 0 < a →
    3 ≤ Fintype.card V →
    (∀ n : ℕ, (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ a * (n : ℝ) ^ 2) →
    (∀ s : Finset V, 3 ≤ s.card →
      (∑ x ∈ s, (s.filter (G.Adj x)).card) + 6 ≤ 4 * s.card) →
    ∀ L : ℕ, ∃ t ≥ max L 1, ∀ (m : ℕ) (U W : Type) [Fintype U] [Fintype W]
        (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj],
      H.Connected →
      (∑ x, H.degree x) ≤ m →
      (∀ x, t ≤ H.degree x) →
      (t + 1) * m ≤ Fintype.card W →
      (∀ x, R.degree x ≤ m) →
      ∀ S : Finset U,
        (∀ x ∈ S, t < (S.filter (H.Adj x)).card) →
        (Fintype.card W : ℝ) < a * (Fintype.card (S : Set U) : ℝ) ^ 2 →
        G.IsContained R ∨ (H.induce (S : Set U)).IsContained Rᶜ

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ), ¬ Nonempty V → 0 < a →
    3 ≤ Fintype.card V →
    (∀ n : ℕ, (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ a * (n : ℝ) ^ 2) →
    (∀ s : Finset V, 3 ≤ s.card →
      (∑ x ∈ s, (s.filter (G.Adj x)).card) + 6 ≤ 4 * s.card) →
    ∀ L : ℕ, ∃ t ≥ max L 1, ∀ (m : ℕ) (U W : Type) [Fintype U] [Fintype W]
        (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj],
      H.Connected →
      (∑ x, H.degree x) ≤ m →
      (∀ x, t ≤ H.degree x) →
      (t + 1) * m ≤ Fintype.card W →
      (∀ x, R.degree x ≤ m) →
      ∀ S : Finset U,
        (∀ x ∈ S, t < (S.filter (H.Adj x)).card) →
        (Fintype.card W : ℝ) < a * (Fintype.card (S : Set U) : ℝ) ^ 2 →
        G.IsContained R ∨ (H.induce (S : Set U)).IsContained Rᶜ

theorem main : H1 → H2 →
    OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G _inst3 a
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G _inst3 a hc
  · exact @h2 V _inst1 G _inst3 a hc

end OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1_H2_R1
