import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 150 → p.Prime → Odd p → p ∣ n → p < n → n % 4 = p % 4 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n p : ℕ, 150 < n → n ≤ 300 → p.Prime → Odd p → p ∣ n → p < n → n % 4 = p % 4 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n p hhi
  by_cases h : n ≤ 150
  · exact h1 n p h
  · exact h2 n p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H1_R1
