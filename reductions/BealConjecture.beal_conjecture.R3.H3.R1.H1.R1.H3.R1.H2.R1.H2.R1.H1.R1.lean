import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (0, 10] at a = 5.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → a ≤ 5 → 0 < b → a.Coprime b → k.Prime → 5 ≤ k → k ≠ 7 →
    r.Prime → Odd r → r < k → ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    r = 5 → 11 ≤ k → (a * b) ^ 2 < (s * t) ^ 2 →
    t ^ r ≡ k * b ^ (k - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (k : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (r ∣ k - 1 → ∃ z : ZMod (s ^ r), z ^ r = (k : ZMod (s ^ r))) →
    (2 ∣ s → t % 8 = k % 8) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

def H2 : Prop :=
  ∀ a b k r s t : ℕ, 5 < a → a ≤ 10 → 0 < b → a.Coprime b → k.Prime → 5 ≤ k → k ≠ 7 →
    r.Prime → Odd r → r < k → ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    r = 5 → 11 ≤ k → (a * b) ^ 2 < (s * t) ^ 2 →
    t ^ r ≡ k * b ^ (k - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (k : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (r ∣ k - 1 → ∃ z : ZMod (s ^ r), z ^ r = (k : ZMod (s ^ r))) →
    (2 ∣ s → t % 8 = k % 8) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b k r s t hlo hhi
  by_cases h : a ≤ 5
  · exact h1 a b k r s t hlo h
  · exact h2 a b k r s t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
