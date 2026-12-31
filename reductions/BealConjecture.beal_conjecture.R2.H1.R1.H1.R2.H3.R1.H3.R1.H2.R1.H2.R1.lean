import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H3_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c x y z p q : ℕ, 600 < a → a ≤ 1200 → 3 ≤ a → 6 ≤ b → 15 ≤ c →
    Odd a → 2 ∣ b → Odd c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) →
    ((x = 4 ∧ y = 4 ∧ z.Prime ∧ Odd z ∧ 697 ≤ c ∧ c % 16 = 1 ∧
        ∀ r : ℕ, r.Prime → r ∣ c → r % 8 = 1) ∨
      (x = 4 ∧ y.Prime ∧ Odd y ∧ z.Prime ∧ Odd z ∧
        c % 8 = 1 ∧ (5 ≤ y → c % 16 = 1)) ∨
      (x.Prime ∧ Odd x ∧ y = 4 ∧ z.Prime ∧ Odd z ∧
        a % 8 = c % 8 ∧ a ^ x % 16 = c ^ z % 16) ∨
      (x.Prime ∧ Odd x ∧ y.Prime ∧ Odd y ∧ z = 4 ∧
        a % 8 = 1 ∧ (5 ≤ y → a % 16 = 1))) →
    a ^ x + b ^ y ≠ c ^ z

def H2 : Prop :=
  ∀ a b c x y z p q : ℕ, 1200 < a → 3 ≤ a → 6 ≤ b → 15 ≤ c →
    Odd a → 2 ∣ b → Odd c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) →
    ((x = 4 ∧ y = 4 ∧ z.Prime ∧ Odd z ∧ 697 ≤ c ∧ c % 16 = 1 ∧
        ∀ r : ℕ, r.Prime → r ∣ c → r % 8 = 1) ∨
      (x = 4 ∧ y.Prime ∧ Odd y ∧ z.Prime ∧ Odd z ∧
        c % 8 = 1 ∧ (5 ≤ y → c % 16 = 1)) ∨
      (x.Prime ∧ Odd x ∧ y = 4 ∧ z.Prime ∧ Odd z ∧
        a % 8 = c % 8 ∧ a ^ x % 16 = c ^ z % 16) ∨
      (x.Prime ∧ Odd x ∧ y.Prime ∧ Odd y ∧ z = 4 ∧
        a % 8 = 1 ∧ (5 ≤ y → a % 16 = 1))) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 a b c x y z p q hlo
  by_cases h : a ≤ 1200
  · exact h1 a b c x y z p q hlo h
  · exact h2 a b c x y z p q (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1
