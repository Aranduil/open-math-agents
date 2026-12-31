import OMAReductions.R_Erdos667_erdos_667_R1_H2_R1_H2_R1

-- Reduction Erdos667.erdos_667.R1.H2.R1.H2.R1.H2.R1 of step Erdos667.erdos_667.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh

open scoped Classical

namespace OMA.R_Erdos667_erdos_667_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (p q : ℕ), p % 2 = 0 → p % 2 ≠ 0 → 3 ≤ p → 1 ≤ q → q ≤ Nat.choose (p - 1) 2 →
    ∀ D : ℕ, ∃ b ≥ D, ∃ L : ℕ, ∀ n ≥ L, ∀ m a : ℕ,
      (∃ G : SimpleGraph (Fin n),
          (∀ uSet : Finset (Fin n), uSet.card = p →
            (q + 1) ≤ ((uSet ×ˢ uSet).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
          (∀ t : Finset (Fin n), t.card = m + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) → m ^ b ≤ n ^ (a + 2) →
      ∃ r ≥ n, ∃ s : ℕ, (∃ G : SimpleGraph (Fin r),
          (∀ uSet : Finset (Fin r), uSet.card = p →
            q ≤ ((uSet ×ˢ uSet).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
          (∀ t : Finset (Fin r), t.card = s + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) ∧ s ^ b ≤ r ^ a

/-- Second half. -/
def H2 : Prop :=
  ∀ (p q : ℕ), p % 2 ≠ 0 → p % 2 ≠ 0 → 3 ≤ p → 1 ≤ q → q ≤ Nat.choose (p - 1) 2 →
    ∀ D : ℕ, ∃ b ≥ D, ∃ L : ℕ, ∀ n ≥ L, ∀ m a : ℕ,
      (∃ G : SimpleGraph (Fin n),
          (∀ uSet : Finset (Fin n), uSet.card = p →
            (q + 1) ≤ ((uSet ×ˢ uSet).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
          (∀ t : Finset (Fin n), t.card = m + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) → m ^ b ≤ n ^ (a + 2) →
      ∃ r ≥ n, ∃ s : ℕ, (∃ G : SimpleGraph (Fin r),
          (∀ uSet : Finset (Fin r), uSet.card = p →
            q ≤ ((uSet ×ˢ uSet).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
          (∀ t : Finset (Fin r), t.card = s + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) ∧ s ^ b ≤ r ^ a

theorem main : H1 → H2 →
    OMA.R_Erdos667_erdos_667_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q
  by_cases hc : p % 2 = 0
  · exact @h1 p q hc
  · exact @h2 p q hc

end OMA.R_Erdos667_erdos_667_R1_H2_R1_H2_R1_H2_R1
