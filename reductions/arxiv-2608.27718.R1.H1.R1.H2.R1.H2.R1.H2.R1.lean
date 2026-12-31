import OMAReductions.R_arxiv_2608_27718_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_arxiv_2608_27718_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2608_27718
open Representation
open Equiv.Perm

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (ℕ × ℕ), S.card ^ k ≤ n ∧
      ∀ σ : SymmetricGroup n, sign σ = 1 →
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) →
        (σ.cycleType.count 2, σ.cycleType.count 3) ∉ S →
          ∃ f : SymmetricGroup n → ℤ, f ≠ 0 ∧
            ∀ x, (∑ g : SymmetricGroup n, f ((g * σ * g⁻¹)⁻¹ * x)) = 0

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (ℕ × ℕ), S.card ^ k ≤ n ∧
      ∀ σ : SymmetricGroup n, sign σ = 1 →
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) →
        (σ.cycleType.count 2, σ.cycleType.count 3) ∉ S →
          ∃ f : SymmetricGroup n → ℤ, f ≠ 0 ∧
            ∀ x, (∑ g : SymmetricGroup n, f ((g * σ * g⁻¹)⁻¹ * x)) = 0

theorem main : H1 → H2 → OMA.R_arxiv_2608_27718_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2608_27718_R1_H1_R1_H2_R1_H2_R1_H2_R1
