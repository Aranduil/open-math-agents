import OMAReductions.R_oeis_a260888_R1_H2_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_oeis_a260888_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 150 → 0 < a → 0 < b → Nat.Coprime a b → ∀ c : ℤ, c < 0 → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℤ) * Nat.primeCounting (p * n) - b * Nat.primeCounting (q * n) = c

def H2 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → 0 < a → 0 < b → Nat.Coprime a b → ∀ c : ℤ, c < 0 → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℤ) * Nat.primeCounting (p * n) - b * Nat.primeCounting (q * n) = c

theorem main : H1 → H2 → OMA.R_oeis_a260888_R1_H2_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 150
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a260888_R1_H2_R1_H1_R1
