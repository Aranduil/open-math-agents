import OMAReductions.R_oeis_a401609_R1

namespace OMA.R_oeis_a401609_R1_H2_R1

open OMA.S_oeis_a401609

/-- Positivity at all relevant indices through 25. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 25 → n ≠ 1 → n ≠ 32 → 0 < a n

/-- Positivity at larger indices. -/
def H2 : Prop := ∀ n : ℕ, 25 < n → n ≠ 1 → n ≠ 32 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a401609_R1.H2 := by
  intro finite tail n hn h
  rcases le_or_gt n 25 with lo | hi
  · exact finite n hn lo h.1 h.2
  · exact tail n hi h.1 h.2

end OMA.R_oeis_a401609_R1_H2_R1
