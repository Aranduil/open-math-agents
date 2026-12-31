import OMAReductions.R_Erdos82_erdos_82_R2_H2_R1_H2_R1

-- Reduction Erdos82.erdos_82.R2.H2.R1.H2.R1.H1.R1 of step Erdos82.erdos_82.R2.H2.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos82_erdos_82_R2_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset Filter Erdos82
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → 1 ≤ M → M ≤ 301 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      G.indepNum < M * (Nat.log 2 n + 1) → G.cliqueNum < M * (Nat.log 2 n + 1) →
      4 * G.edgeFinset.card ≤ n * (n - 1) →
      (¬ ∃ d : ℕ, ∀ u : Fin n, (Finset.univ.filter fun v => G.Adj u v).card = d) →
      (∃ a b c d : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      G.Connected →
      ∃ S : Finset (Fin n),
        M * (Nat.log 2 n + 1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : ℕ), M % 2 ≠ 0 → 1 ≤ M → M ≤ 301 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      G.indepNum < M * (Nat.log 2 n + 1) → G.cliqueNum < M * (Nat.log 2 n + 1) →
      4 * G.edgeFinset.card ≤ n * (n - 1) →
      (¬ ∃ d : ℕ, ∀ u : Fin n, (Finset.univ.filter fun v => G.Adj u v).card = d) →
      (∃ a b c d : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      G.Connected →
      ∃ S : Finset (Fin n),
        M * (Nat.log 2 n + 1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

theorem main : H1 → H2 →
    OMA.R_Erdos82_erdos_82_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M
  by_cases hc : M % 2 = 0
  · exact @h1 M hc
  · exact @h2 M hc

end OMA.R_Erdos82_erdos_82_R2_H2_R1_H2_R1_H1_R1
