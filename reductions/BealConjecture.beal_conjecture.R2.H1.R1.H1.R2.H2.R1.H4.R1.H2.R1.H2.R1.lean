import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H4_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c x y z p q : ℕ, 600 < a → a ≤ 1200 → 3 ≤ a → 3 ≤ b → 6 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    x.Prime → Odd x → y.Prime → Odd y → z.Prime → Odd z →
    ¬ (x = y ∧ y = z) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    2 ∣ c → Odd a → Odd b → 8 ∣ a + b → 2 ^ z ∣ a ^ x + b ^ y →
    (5 ≤ z → 32 ∣ a ^ x + b ^ y) →
    a ^ x + b ^ y ≠ c ^ z

def H2 : Prop :=
  ∀ a b c x y z p q : ℕ, 1200 < a → 3 ≤ a → 3 ≤ b → 6 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    x.Prime → Odd x → y.Prime → Odd y → z.Prime → Odd z →
    ¬ (x = y ∧ y = z) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    2 ∣ c → Odd a → Odd b → 8 ∣ a + b → 2 ^ z ∣ a ^ x + b ^ y →
    (5 ≤ z → 32 ∣ a ^ x + b ^ y) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 a b c x y z p q hlo
  by_cases h : a ≤ 1200
  · exact h1 a b c x y z p q hlo h
  · exact h2 a b c x y z p q (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1
