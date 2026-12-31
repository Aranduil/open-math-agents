import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ {a b x y p k : ℕ}, a ≤ 300 → 0 < a → 0 < b → 4 ≤ x → 4 ≤ y → 2 < k →
    Even a → Odd b → 6 ≤ a →
    Nat.Coprime a b → Nat.Coprime a p → Nat.Coprime b p →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → Nat.gcd x y = 2 →
    p % 4 = 1 → p ^ k % 8 = 1 → (Odd k → p % 8 = 1) →
    a ^ x + b ^ y ≠ p ^ k

def H2 : Prop :=
  ∀ {a b x y p k : ℕ}, 300 < a → 0 < a → 0 < b → 4 ≤ x → 4 ≤ y → 2 < k →
    Even a → Odd b → 6 ≤ a →
    Nat.Coprime a b → Nat.Coprime a p → Nat.Coprime b p →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → Nat.gcd x y = 2 →
    p % 4 = 1 → p ^ k % 8 = 1 → (Odd k → p % 8 = 1) →
    a ^ x + b ^ y ≠ p ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2.H2 := by
  intro h1 h2 a b x y p k
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2_H2_R1
