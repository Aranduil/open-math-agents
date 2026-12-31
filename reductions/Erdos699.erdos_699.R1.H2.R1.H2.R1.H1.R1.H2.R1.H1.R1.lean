import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n p q a b : ℕ, n ≤ 150 → 15000000 ≤ Nat.log 2 n → (p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 2) →
    (∃ r : ℕ, r < 4 ∧ p^a ∣ n-r) → (∃ s : ℕ, s < 4 ∧ q^b ∣ n-s) →
    ((p^a)^5 * (q^b)^4)^100 ≤ n^699

def H2 : Prop :=
  ∀ n p q a b : ℕ, 150 < n → n ≤ 300 → 15000000 ≤ Nat.log 2 n → (p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 2) →
    (∃ r : ℕ, r < 4 ∧ p^a ∣ n-r) → (∃ s : ℕ, s < 4 ∧ q^b ∣ n-s) →
    ((p^a)^5 * (q^b)^4)^100 ≤ n^699

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n p q a b hhi
  by_cases h : n ≤ 150
  · exact h1 n p q a b h
  · exact h2 n p q a b (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
