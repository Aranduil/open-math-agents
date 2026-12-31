import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1

/-!
Split H4 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ {a b c x y z : ℕ}, a ≤ 300 → 0 < a → 0 < b → 2 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 < x → x.Prime → x < y → 7 ≤ y → y.Prime → 2 < z → z.Prime → z ≠ x → z ≠ y →
    (x = 3 → 7 ≤ z) → (z = 3 → 7 ≤ x ∧ 11 ≤ y ∧ 7 ≤ c) →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 2 ^ x ∣ a ^ x ∧
       (5 ≤ x → 32 ∣ a ^ x ∧ b ^ y % 32 = c ^ z % 32)) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ x % 128 = c ^ z % 128) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 2 ^ z ∣ c ^ z ∧
       (5 ≤ z → 32 ∣ c ^ z ∧ 32 ∣ a ^ x + b ^ y ∧ (x % 4 = y % 4 → 16 ∣ a + b)))) →
    (x = 3 → 3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8)) →
    (x = 3 → 3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1)) →
    (z = 3 → 3 ∣ a → (c % 3 = 1 → b % 9 = 1) ∧ (c % 3 = 2 → b % 9 = 8)) →
    (z = 3 → 3 ∣ b → (c % 3 = 1 → a % 9 = 1) ∧ (c % 3 = 2 → a % 9 = 8)) →
    a ^ x + b ^ y ≠ c ^ z

def H2 : Prop :=
  ∀ {a b c x y z : ℕ}, 300 < a → 0 < a → 0 < b → 2 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 < x → x.Prime → x < y → 7 ≤ y → y.Prime → 2 < z → z.Prime → z ≠ x → z ≠ y →
    (x = 3 → 7 ≤ z) → (z = 3 → 7 ≤ x ∧ 11 ≤ y ∧ 7 ≤ c) →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 2 ^ x ∣ a ^ x ∧
       (5 ≤ x → 32 ∣ a ^ x ∧ b ^ y % 32 = c ^ z % 32)) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ x % 128 = c ^ z % 128) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 2 ^ z ∣ c ^ z ∧
       (5 ≤ z → 32 ∣ c ^ z ∧ 32 ∣ a ^ x + b ^ y ∧ (x % 4 = y % 4 → 16 ∣ a + b)))) →
    (x = 3 → 3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8)) →
    (x = 3 → 3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1)) →
    (z = 3 → 3 ∣ a → (c % 3 = 1 → b % 9 = 1) ∧ (c % 3 = 2 → b % 9 = 8)) →
    (z = 3 → 3 ∣ b → (c % 3 = 1 → a % 9 = 1) ∧ (c % 3 = 2 → a % 9 = 8)) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1.H4 := by
  intro h1 h2 a b c x y z
  by_cases h : a ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1_H4_R1
