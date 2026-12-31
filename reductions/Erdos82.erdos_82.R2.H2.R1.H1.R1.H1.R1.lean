import OMAReductions.R_Erdos82_erdos_82_R2_H2_R1_H1_R1

/-!
Bisect H1 band [1, 301] at M = 151.
-/

namespace OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset Filter Erdos82
open scoped Classical

def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M → M ≤ 151 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      G.indepNum < M * (Nat.log 2 n + 1) → G.cliqueNum < M * (Nat.log 2 n + 1) →
      4 * G.edgeFinset.card ≤ n * (n - 1) →
      (¬ ∃ d : ℕ, ∀ u : Fin n, (Finset.univ.filter fun v => G.Adj u v).card = d) →
      (∃ a b c d : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      ¬ G.Connected →
      ∃ S : Finset (Fin n),
        M * (Nat.log 2 n + 1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

def H2 : Prop :=
  ∀ M : ℕ, 151 < M → M ≤ 301 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      G.indepNum < M * (Nat.log 2 n + 1) → G.cliqueNum < M * (Nat.log 2 n + 1) →
      4 * G.edgeFinset.card ≤ n * (n - 1) →
      (¬ ∃ d : ℕ, ∀ u : Fin n, (Finset.univ.filter fun v => G.Adj u v).card = d) →
      (∃ a b c d : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      ¬ G.Connected →
      ∃ S : Finset (Fin n),
        M * (Nat.log 2 n + 1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

theorem main : H1 → H2 → OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 M hlo hhi
  by_cases h : M ≤ 151
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R1_H1_R1
