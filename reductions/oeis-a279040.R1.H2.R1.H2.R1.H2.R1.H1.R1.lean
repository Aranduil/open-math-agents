import OMAReductions.R_oeis_a279040_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (2000000000000001000, 4000000000000002000] at k = 3000000000000001500.
-/

namespace OMA.R_oeis_a279040_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a279040

def H1 : Prop :=
  ∀ k : ℕ, 2000000000000001000 < k → k ≤ 3000000000000001500 → (∃ p : ℕ, p.Prime ∧ (2 * k - p).Prime) →
    ∃ q : ℕ, q.Prime ∧ (2 * k - q).Prime ∧ q ^ 2 < k

def H2 : Prop :=
  ∀ k : ℕ, 3000000000000001500 < k → k ≤ 4000000000000002000 → (∃ p : ℕ, p.Prime ∧ (2 * k - p).Prime) →
    ∃ q : ℕ, q.Prime ∧ (2 * k - q).Prime ∧ q ^ 2 < k

theorem main : H1 → H2 → OMA.R_oeis_a279040_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 3000000000000001500
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a279040_R1_H2_R1_H2_R1_H2_R1_H1_R1
