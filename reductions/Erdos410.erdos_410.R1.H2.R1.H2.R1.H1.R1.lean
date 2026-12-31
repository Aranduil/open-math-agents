import OMAReductions.R_Erdos410_erdos_410_R1_H2_R1_H2_R1

/-!
Bisect H1 band [2, 302] at n = 152.
-/

namespace OMA.R_Erdos410_erdos_410_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 152 → ∀ B : ℕ, ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    B ^ a ≤ (sigma 1)^[a] n →
    (∃ b : ℕ, a < b ∧ B ^ b ≤ (sigma 1)^[b] n) →
    ∃ b : ℕ, a < b ∧ b ≤ 2 * a + 1 ∧ B ^ b ≤ (sigma 1)^[b] n

def H2 : Prop :=
  ∀ n : ℕ, 152 < n → n ≤ 302 → ∀ B : ℕ, ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    B ^ a ≤ (sigma 1)^[a] n →
    (∃ b : ℕ, a < b ∧ B ^ b ≤ (sigma 1)^[b] n) →
    ∃ b : ℕ, a < b ∧ b ≤ 2 * a + 1 ∧ B ^ b ≤ (sigma 1)^[b] n

theorem main : H1 → H2 → OMA.R_Erdos410_erdos_410_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 152
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos410_erdos_410_R1_H2_R1_H2_R1_H1_R1
