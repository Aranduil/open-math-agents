import OMAReductions.R_oeis_a092938_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a092938_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → 2 * 10^18 < 6*k+1 → (6*k+1).Prime → ¬ (12*k-1).Prime →
    ∃ d : ℕ, 0 < d ∧ d < k ∧ (6*(k-d)+1).Prime ∧ (6*(k+d)+1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → 2 * 10^18 < 6*k+1 → (6*k+1).Prime → ¬ (12*k-1).Prime →
    ∃ d : ℕ, 0 < d ∧ d < k ∧ (6*(k-d)+1).Prime ∧ (6*(k+d)+1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a092938_R1_H1_R1_H2_R1_H2_R1
