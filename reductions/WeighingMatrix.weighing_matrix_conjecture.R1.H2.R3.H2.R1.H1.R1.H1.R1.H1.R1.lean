import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H2_R1_H1_R1_H1_R1_H1_R1

open WeighingMatrix Matrix

def H1 : Prop :=
  ∀ m w : ℕ, m ≤ 75 → 12 ≤ m → m % 4 = 0 → w % 2 = 1 → 2*m < w → w < 4*m-1 →
    ∃ W, IsWeighingMatrix (n := 4*m) w W

def H2 : Prop :=
  ∀ m w : ℕ, 75 < m → m ≤ 150 → 12 ≤ m → m % 4 = 0 → w % 2 = 1 → 2*m < w → w < 4*m-1 →
    ∃ W, IsWeighingMatrix (n := 4*m) w W

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m w hhi
  by_cases h : m ≤ 75
  · exact h1 m w h
  · exact h2 m w (Nat.lt_of_not_ge h) hhi

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H2_R1_H1_R1_H1_R1_H1_R1
