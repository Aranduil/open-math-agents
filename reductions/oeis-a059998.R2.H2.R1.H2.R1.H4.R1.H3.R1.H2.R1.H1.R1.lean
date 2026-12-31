import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → 4000000 < 6*k + 4 → ¬ (3*k + 2).Prime →
    (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k + 4 - p).Prime) →
    ∃ a b : ℕ, a + b + 1 = k ∧ (6*a + 5).Prime ∧ (6*b + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → 4000000 < 6*k + 4 → ¬ (3*k + 2).Prime →
    (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k + 4 - p).Prime) →
    ∃ a b : ℕ, a + b + 1 = k ∧ (6*a + 5).Prime ∧ (6*b + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
