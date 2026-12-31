import OMAReductions.R_oeis_a306790_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 90004000.
-/

namespace OMA.R_oeis_a306790_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 45002000 < n → n ≤ 90004000 → ¬ 3 ∣ n → ¬ IsSquare (24*n+1) →
    ∃ y z q : ℕ,
      12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)) < 24*n ∧
      24*n+1 < 73*q^2 ∧
      q^2 ∣ 24*n+1 - (12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)))

def H2 : Prop :=
  ∀ n : ℕ, 90004000 < n → ¬ 3 ∣ n → ¬ IsSquare (24*n+1) →
    ∃ y z q : ℕ,
      12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)) < 24*n ∧
      24*n+1 < 73*q^2 ∧
      q^2 ∣ 24*n+1 - (12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2)))

theorem main : H1 → H2 → OMA.R_oeis_a306790_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 90004000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a306790_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
