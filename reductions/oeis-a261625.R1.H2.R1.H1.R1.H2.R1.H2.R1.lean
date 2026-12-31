import OMAReductions.R_oeis_a261625_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 8004.
-/

namespace OMA.R_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4002 < n → n ≤ 8004 → n % 3 = 2 →
    ¬ (n + 1).Prime → ¬ (2 * n + 1).Prime →
    ∃ k : ℕ, 0 < k ∧ 6 * k + 1 ≤ n ∧ (6 * k + 1).Prime ∧
      (6 * k * n + 1).Coprime (6 * k * n + 1).sqrt.factorial

def H2 : Prop :=
  ∀ n : ℕ, 8004 < n → n % 3 = 2 →
    ¬ (n + 1).Prime → ¬ (2 * n + 1).Prime →
    ∃ k : ℕ, 0 < k ∧ 6 * k + 1 ≤ n ∧ (6 * k + 1).Prime ∧
      (6 * k * n + 1).Coprime (6 * k * n + 1).sqrt.factorial

theorem main : H1 → H2 → OMA.R_oeis_a261625_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8004
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1
