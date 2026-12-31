import OMAReductions.R_oeis_a394508_R1

-- Reduction oeis-a394508.R1.H2.R2 of step oeis-a394508.R1.H2
-- Credit: @Gonhog-Creator

/-!
Parity case split of the compositeness claim for the iterated
prime antidiagonal A394508 (a n composite for every n > 1).
Even-indexed terms are always even and exceed two - a congruence
obstruction provable from the recurrence - while odd indices have
no fixed congruence obstruction (a 5 = 11^2, a 7 = 3 * 863) and
form the open case.
-/

namespace OMA.R_oeis_a394508_R1_H2_R2

open OMA.S_oeis_a394508

/-- Even indices: a n even and > 2, hence composite. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → ¬ (a n).Prime

/-- Odd indices: the open case. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a394508_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a394508_R1_H2_R2
