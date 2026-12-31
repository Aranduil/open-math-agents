import OMAReductions.R_opg_adams_conjecture_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_opg_adams_conjecture_R1_H2_R1_H1_R1_H1_R1

open OMA.S_opg_adams_conjecture

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ u v : Fin n, Relation.ReflTransGen adj u v) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ u v : Fin n, Relation.ReflTransGen adj u v) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_adams_conjecture_R1_H2_R1_H1_R1_H1_R1
