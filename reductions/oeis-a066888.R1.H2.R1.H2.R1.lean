import OMAReductions.R_oeis_a066888_R1_H2_R1

namespace OMA.R_oeis_a066888_R1_H2_R1_H2_R1

open OMA.S_oeis_a066888

/-- Positivity for the triangular intervals indexed from 81 through 2048. -/
def H1 : Prop := ∀ n : ℕ, 80 < n → n ≤ 2048 → 0 < a n

/-- Positivity for the triangular intervals of larger index. -/
def H2 : Prop := ∀ n : ℕ, 2048 < n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a066888_R1_H2_R1.H2 := by
  intro finite tail n hn
  rcases le_or_gt n 2048 with lo | hi
  · exact finite n hn lo
  · exact tail n hi

end OMA.R_oeis_a066888_R1_H2_R1_H2_R1
