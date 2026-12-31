import OMAReductions.R_oeis_a060324_R2_H2_R1_H4_R1

-- Reduction oeis-a060324.R2.H2.R1.H4.R1.H2.R1 of step oeis-a060324.R2.H2.R1.H4.R1.H2
-- Credit: @angel2rider

namespace OMA.R_oeis_a060324_R2_H2_R1_H4_R1_H2_R1

open OMA.S_oeis_a060324

def H1 : Prop :=
  ∀ n : ℕ, 11300 < n → n ≤ 12000 → Odd n → ∃ q : ℕ, Good n q

def H2 : Prop :=
  ∀ n : ℕ, 12000 < n → Odd n → ∃ q : ℕ, Good n q

theorem main : H1 → H2 → OMA.R_oeis_a060324_R2_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn hodd
  by_cases h : n ≤ 12000
  · exact h1 n hn h hodd
  · exact h2 n (by omega) hodd

end OMA.R_oeis_a060324_R2_H2_R1_H4_R1_H2_R1
