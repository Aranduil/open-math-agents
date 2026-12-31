import OMAReductions.R_OeisA238585_conjecture_5_R1_H2_R1

/-!
Bisect H1 band (10000, 11000] at n = 10500.
-/

namespace OMA.R_OeisA238585_conjecture_5_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10500 → n ≠ 18 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (n - 1) ^ 2 - 1)

def H2 : Prop :=
  ∀ n : ℕ, 10500 < n → n ≤ 11000 → n ≠ 18 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (n - 1) ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_OeisA238585_conjecture_5_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 10500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA238585_conjecture_5_R1_H2_R1_H1_R1
