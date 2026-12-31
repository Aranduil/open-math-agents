import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, 600 < n → n ≤ 1200 → p.Prime → Odd p → p ∣ n → p < n → n % 4 = p % 4 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n p : ℕ, 1200 < n → p.Prime → Odd p → p ∣ n → p < n → n % 4 = p % 4 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 1200
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1_H2_R1
