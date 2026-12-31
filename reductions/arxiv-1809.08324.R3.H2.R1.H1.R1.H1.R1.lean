import OMAReductions.R_arxiv_1809_08324_R3_H2_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_arxiv_1809_08324_R3_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → 3 ≤ k → ∀ (A : Type) [Fintype A] [Nonempty A] (D : A → A → Prop),
    (∀ x, ∃ S : Finset A, Fintype.card A ≤ k * S.card ∧ ∀ y ∈ S, D x y) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ a : ℕ → A, a j = a 0 ∧ ∀ i < j, D (a i) (a (i + 1))

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → 3 ≤ k → ∀ (A : Type) [Fintype A] [Nonempty A] (D : A → A → Prop),
    (∀ x, ∃ S : Finset A, Fintype.card A ≤ k * S.card ∧ ∀ y ∈ S, D x y) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ a : ℕ → A, a j = a 0 ∧ ∀ i < j, D (a i) (a (i + 1))

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1809_08324_R3_H2_R1_H1_R1_H1_R1
