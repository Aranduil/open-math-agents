import OMAReductions.R_Erdos675_erdos_675_parts_i_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1300.
-/

namespace OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 650 < n → n ≤ 1300 → (∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (a = 1 ∨ a.Prime) → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)) →
    ∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → (∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (a = 1 ∨ a.Prime) → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)) →
    ∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)

theorem main : H1 → H2 → OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1
