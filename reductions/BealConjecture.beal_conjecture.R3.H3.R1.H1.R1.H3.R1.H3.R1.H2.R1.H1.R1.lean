import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
Bisect H1 band (0, 10] at a = 5.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b r s t : ℕ, 0 < a → a ≤ 5 → 0 < b → a.Coprime b → r.Prime → 7 ≤ r →
    ¬ 5 ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * 5 + 1 ≤ t →
    t % (2 * 5) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * 5 ∣ q - 1) →
    t < s ^ (5 - 1) → (s ^ (5 - 1)) ^ r ≤ 2 ^ (5 - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨
      (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    t ^ r ≡ 5 * b ^ (5 - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (5 : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (2 ∣ s → t % 8 = 5 % 8) →
    t ^ r + 5 * (a * b) * (s ^ r) ^ 2 = (s ^ r) ^ 4 + 5 * (a * b) ^ 2 →
    t ^ r ≡ 5 * (a * b) ^ 2 [MOD (s ^ r) ^ 2] →
    (a ^ 5 + b ^ 5) / (a + b) ≠ t ^ r

def H2 : Prop :=
  ∀ a b r s t : ℕ, 5 < a → a ≤ 10 → 0 < b → a.Coprime b → r.Prime → 7 ≤ r →
    ¬ 5 ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * 5 + 1 ≤ t →
    t % (2 * 5) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * 5 ∣ q - 1) →
    t < s ^ (5 - 1) → (s ^ (5 - 1)) ^ r ≤ 2 ^ (5 - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨
      (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    t ^ r ≡ 5 * b ^ (5 - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (5 : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (2 ∣ s → t % 8 = 5 % 8) →
    t ^ r + 5 * (a * b) * (s ^ r) ^ 2 = (s ^ r) ^ 4 + 5 * (a * b) ^ 2 →
    t ^ r ≡ 5 * (a * b) ^ 2 [MOD (s ^ r) ^ 2] →
    (a ^ 5 + b ^ 5) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 a b r s t hlo hhi
  by_cases h : a ≤ 5
  · exact h1 a b r s t hlo h
  · exact h2 a b r s t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
