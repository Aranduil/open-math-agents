import OMAReductions.R_oeis_a185091_R1_H2_R1

-- Reduction oeis-a185091.R1.H2.R1.H2.R2 of step oeis-a185091.R1.H2.R1.H2
-- Credit: @Gonhog-Creator
-- Band split at n = 1000: the parent proves 400 < n <= 600 by per-n
-- witness theorems; the 600 < n <= 1000 band extends the same pattern
-- (verified externally: every n has a noncomposite pair). Tail stays open.

namespace OMA.R_oeis_a185091_R1_H2_R1_H2_R2

open OMA.S_oeis_a185091

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 1000 →
  ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

def H2 : Prop := ∀ n : ℕ, 1000 < n →
  ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

theorem main : H1 → H2 → OMA.R_oeis_a185091_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a185091_R1_H2_R1_H2_R2
