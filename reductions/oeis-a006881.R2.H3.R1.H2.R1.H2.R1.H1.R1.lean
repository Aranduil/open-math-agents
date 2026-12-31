import OMAReductions.R_oeis_a006881_R2_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (100000300, 200000600] at n = 150000450.
-/

namespace OMA.R_oeis_a006881_R2_H3_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a006881

def H1 : Prop :=
  ∀ n : ℕ, 100000300 < n → n ≤ 150000450 → n % 4 = 2 → n % 3 = 0 →
    (¬ ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ r ∧ p ≠ s ∧ n = p * (r + s)) →
    IsSumOfTwo n

def H2 : Prop :=
  ∀ n : ℕ, 150000450 < n → n ≤ 200000600 → n % 4 = 2 → n % 3 = 0 →
    (¬ ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ r ∧ p ≠ s ∧ n = p * (r + s)) →
    IsSumOfTwo n

theorem main : H1 → H2 → OMA.R_oeis_a006881_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 150000450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006881_R2_H3_R1_H2_R1_H2_R1_H1_R1
