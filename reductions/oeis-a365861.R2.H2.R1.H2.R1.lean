import OMAReductions.R_oeis_a365861_R2_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a365861_R2_H2_R1_H2_R1

open OMA.S_oeis_a365861

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → IsSemi k → k % 2 = 0 → ∃ n : ℕ, (terms n).getLastD 0 = k

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → IsSemi k → k % 2 = 0 → ∃ n : ℕ, (terms n).getLastD 0 = k

theorem main : H1 → H2 → OMA.R_oeis_a365861_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a365861_R2_H2_R1_H2_R1
