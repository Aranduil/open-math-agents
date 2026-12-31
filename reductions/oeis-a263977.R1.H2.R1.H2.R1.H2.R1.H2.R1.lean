import OMAReductions.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d q : ℕ, 600 < d → d ≤ 1200 → 300 < d → Even d → q.Prime →
    (∃ p : ℕ, p.Prime ∧ ((d * q) ^ 2 + p ^ 2).Prime) →
    ∃ p : ℕ, p.Prime ∧ (d ^ 2 + p ^ 2).Prime

def H2 : Prop :=
  ∀ d q : ℕ, 1200 < d → 300 < d → Even d → q.Prime →
    (∃ p : ℕ, p.Prime ∧ ((d * q) ^ 2 + p ^ 2).Prime) →
    ∃ p : ℕ, p.Prime ∧ (d ^ 2 + p ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d q hlo
  by_cases h : d ≤ 1200
  · exact h1 d q hlo h
  · exact h2 d q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1_H2_R1
