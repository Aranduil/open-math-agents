import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c x y z p q : ℕ, 600 < a → a ≤ 1200 → 3 ≤ a → 3 ≤ b → 6 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    2 ∣ c → Odd a → Odd b → 2 ^ z ∣ a ^ x + b ^ y →
    ((x = 4 ∧ y.Prime ∧ Odd y ∧ z.Prime ∧ Odd z ∧
        b % 8 = 7 ∧ (5 ≤ z → b % 16 = 15 ∧ 32 ∣ a ^ 4 + b ^ y)) ∨
      (x.Prime ∧ Odd x ∧ y = 4 ∧ z.Prime ∧ Odd z ∧
        a % 8 = 7 ∧ (5 ≤ z → a % 16 = 15 ∧ 32 ∣ a ^ x + b ^ 4)) ∨
      (x.Prime ∧ Odd x ∧ y.Prime ∧ Odd y ∧ z = 4 ∧
        16 ∣ a ^ x + b ^ y ∧ 8 ∣ a + b)) →
    a ^ x + b ^ y ≠ c ^ z

def H2 : Prop :=
  ∀ a b c x y z p q : ℕ, 1200 < a → 3 ≤ a → 3 ≤ b → 6 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    2 ∣ c → Odd a → Odd b → 2 ^ z ∣ a ^ x + b ^ y →
    ((x = 4 ∧ y.Prime ∧ Odd y ∧ z.Prime ∧ Odd z ∧
        b % 8 = 7 ∧ (5 ≤ z → b % 16 = 15 ∧ 32 ∣ a ^ 4 + b ^ y)) ∨
      (x.Prime ∧ Odd x ∧ y = 4 ∧ z.Prime ∧ Odd z ∧
        a % 8 = 7 ∧ (5 ≤ z → a % 16 = 15 ∧ 32 ∣ a ^ x + b ^ 4)) ∨
      (x.Prime ∧ Odd x ∧ y.Prime ∧ Odd y ∧ z = 4 ∧
        16 ∣ a ^ x + b ^ y ∧ 8 ∣ a + b)) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 a b c x y z p q hlo
  by_cases h : a ≤ 1200
  · exact h1 a b c x y z p q hlo h
  · exact h2 a b c x y z p q (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1
