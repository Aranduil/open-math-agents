import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 44004.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 22002 < n → n ≤ 44004 → n % 6 = 3 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 11 ≤ q ∧ p % 6 = q % 6 ∧ p + 2 * q = n

def H2 : Prop :=
  ∀ n : ℕ, 44004 < n → n % 6 = 3 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 11 ≤ q ∧ p % 6 = q % 6 ∧ p + 2 * q = n

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 44004
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1
