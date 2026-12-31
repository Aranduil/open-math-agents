import OMAReductions.R_oeis_a279040_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 8000000000000004000.
-/

namespace OMA.R_oeis_a279040_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a279040

def H1 : Prop :=
  ∀ k : ℕ, 4000000000000002000 < k → k ≤ 8000000000000004000 → (∃ p : ℕ, p.Prime ∧ (2 * k - p).Prime) →
    ∃ q : ℕ, q.Prime ∧ (2 * k - q).Prime ∧ q ^ 2 < k

def H2 : Prop :=
  ∀ k : ℕ, 8000000000000004000 < k → (∃ p : ℕ, p.Prime ∧ (2 * k - p).Prime) →
    ∃ q : ℕ, q.Prime ∧ (2 * k - q).Prime ∧ q ^ 2 < k

theorem main : H1 → H2 → OMA.R_oeis_a279040_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 8000000000000004000
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a279040_R1_H2_R1_H2_R1_H2_R1_H2_R1
