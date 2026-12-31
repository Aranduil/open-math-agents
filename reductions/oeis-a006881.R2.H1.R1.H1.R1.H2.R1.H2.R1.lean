import OMAReductions.R_oeis_a006881_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 404000.
-/

namespace OMA.R_oeis_a006881_R2_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 202000 < m → m ≤ 404000 → m % 6 = 0 →
    ¬ (m - 7).Prime → ¬ (m - 11).Prime → ¬ (m - 13).Prime → ¬ (m - 17).Prime → ¬ (m - 19).Prime → ¬ (m - 23).Prime → ¬ (m - 29).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 41).Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ m = q + r

def H2 : Prop :=
  ∀ m : ℕ, 404000 < m → m % 6 = 0 →
    ¬ (m - 7).Prime → ¬ (m - 11).Prime → ¬ (m - 13).Prime → ¬ (m - 17).Prime → ¬ (m - 19).Prime → ¬ (m - 23).Prime → ¬ (m - 29).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 41).Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ m = q + r

theorem main : H1 → H2 → OMA.R_oeis_a006881_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 404000
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a006881_R2_H1_R1_H1_R1_H2_R1_H2_R1
