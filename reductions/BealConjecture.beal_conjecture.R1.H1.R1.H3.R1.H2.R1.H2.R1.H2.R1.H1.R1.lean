import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b c p l : ℕ, 300 < a → a ≤ 450 → 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 127 ≤ p → p % 4 = 3 → b % 2 = 1 → b.Coprime 15 →
    ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c → ¬ 5 ∣ c → 5 ∣ a → 3125 ∣ a ^ 5 →
    b ^ p % 3125 = c ^ 3 % 3125 →
    ((29 ∣ a ∧ ¬ 29 ∣ c) ∨ (29 ∣ c ∧ ¬ 29 ∣ a)) → (11 ∣ c ∨ 19 ∣ a) →
    ((2 ∣ a ∧ c % 2 = 1 ∧ 32 ∣ a ^ 5 ∧ b % 8 = c % 8) ∨
      (a % 2 = 1 ∧ 2 ∣ c ∧ 8 ∣ c ^ 3 ∧ a % 8 + b % 8 = 8 ∧ 8 ∣ a + b)) →
    ((3 ∣ a ∧ 243 ∣ a ^ 5 ∧ ((c % 3 = 1 ∧ b % 9 = 1) ∨ (c % 3 = 2 ∧ b % 9 = 8))) ∨
      (a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 2 ∧ c % 3 = 1)) →
    a ^ 5 + b ^ p = c ^ 3 →
    l.Prime → l ∣ b → 7 ≤ l → l ≠ p → (l % 5 = 2 ∨ l % 5 = 3) → False

def H2 : Prop :=
  ∀ a b c p l : ℕ, 450 < a → a ≤ 600 → 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 127 ≤ p → p % 4 = 3 → b % 2 = 1 → b.Coprime 15 →
    ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 3 ∣ c → ¬ 5 ∣ c → 5 ∣ a → 3125 ∣ a ^ 5 →
    b ^ p % 3125 = c ^ 3 % 3125 →
    ((29 ∣ a ∧ ¬ 29 ∣ c) ∨ (29 ∣ c ∧ ¬ 29 ∣ a)) → (11 ∣ c ∨ 19 ∣ a) →
    ((2 ∣ a ∧ c % 2 = 1 ∧ 32 ∣ a ^ 5 ∧ b % 8 = c % 8) ∨
      (a % 2 = 1 ∧ 2 ∣ c ∧ 8 ∣ c ^ 3 ∧ a % 8 + b % 8 = 8 ∧ 8 ∣ a + b)) →
    ((3 ∣ a ∧ 243 ∣ a ^ 5 ∧ ((c % 3 = 1 ∧ b % 9 = 1) ∨ (c % 3 = 2 ∧ b % 9 = 8))) ∨
      (a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 2 ∧ c % 3 = 1)) →
    a ^ 5 + b ^ p = c ^ 3 →
    l.Prime → l ∣ b → 7 ≤ l → l ≠ p → (l % 5 = 2 ∨ l % 5 = 3) → False

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b c p l hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b c p l hlo h
  · exact h2 a b c p l (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
