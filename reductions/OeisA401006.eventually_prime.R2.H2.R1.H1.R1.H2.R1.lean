import OMAReductions.R_OeisA401006_eventually_prime_R2_H2_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_OeisA401006_eventually_prime_R2_H2_R1_H1_R1_H2_R1

open OeisA401006

def H1 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → q.Prime → 2 < p → p ≤ q → ∃ t : ℕ,
    ((a^[t]) (p * q)).Prime ∨ ∃ r s : ℕ,
      r.Prime ∧ s.Prime ∧ 2 < r ∧ r ≤ s ∧ r < p ∧ (a^[t]) (p * q) = r * s

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p ≤ 300 → p.Prime → q.Prime → 2 < p → p ≤ q → ∃ t : ℕ,
    ((a^[t]) (p * q)).Prime ∨ ∃ r s : ℕ,
      r.Prime ∧ s.Prime ∧ 2 < r ∧ r ≤ s ∧ r < p ∧ (a^[t]) (p * q) = r * s

theorem main : H1 → H2 → OMA.R_OeisA401006_eventually_prime_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 300
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_OeisA401006_eventually_prime_R2_H2_R1_H1_R1_H2_R1
