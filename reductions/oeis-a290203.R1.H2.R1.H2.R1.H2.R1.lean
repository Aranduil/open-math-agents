import OMAReductions.R_oeis_a290203_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1208.
-/

namespace OMA.R_oeis_a290203_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 604 < m → m ≤ 1208 → ¬ (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k

def H2 : Prop :=
  ∀ m : ℕ, 1208 < m → ¬ (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k

theorem main : H1 → H2 → OMA.R_oeis_a290203_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1208
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a290203_R1_H2_R1_H2_R1_H2_R1
