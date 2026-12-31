import OMAReductions.R_arxiv_1905_06031_R3_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_arxiv_1905_06031_R3_H2_R1_H2_R1_H1_R1

open OMA.S_arxiv_1905_06031 Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2) →
    (¬ ∃ b : ℕ, 0 < b ∧ b < 2 ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2 - b)) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*2/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2) →
    (¬ ∃ b : ℕ, 0 < b ∧ b < 2 ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2 - b)) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*2/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

theorem main : H1 → H2 → OMA.R_arxiv_1905_06031_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1905_06031_R3_H2_R1_H2_R1_H1_R1
