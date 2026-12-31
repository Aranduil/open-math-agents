import OMAReductions.R_arxiv_2608_27718_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_arxiv_2608_27718_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators
open OMA.S_arxiv_2608_27718

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (ℕ × ℕ), S.card ^ k ≤ n ∧
      ∀ σ : SymmetricGroup n, ZeroFree (ConjClasses.mk σ) →
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) ∧
        (σ.cycleType.count 2, σ.cycleType.count 3) ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (ℕ × ℕ), S.card ^ k ≤ n ∧
      ∀ σ : SymmetricGroup n, ZeroFree (ConjClasses.mk σ) →
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) ∧
        (σ.cycleType.count 2, σ.cycleType.count 3) ∈ S

theorem main : H1 → H2 → OMA.R_arxiv_2608_27718_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2608_27718_R1_H1_R1_H1_R1_H2_R1
