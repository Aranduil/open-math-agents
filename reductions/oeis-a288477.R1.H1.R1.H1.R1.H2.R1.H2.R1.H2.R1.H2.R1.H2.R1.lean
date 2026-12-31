import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 79936.
-/

namespace OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 39968 < m → m ≤ 79936 → m < 247371098958 → m % 4 = 0 → m % 3 = 0 → ∃ k : ℕ, 1 ≤ k ∧ (if k % 2 = 0 then (m + 2 ^ k + 1).Prime else (m + 2 ^ k - 1).Prime)

def H2 : Prop :=
  ∀ m : ℕ, 79936 < m → m < 247371098958 → m % 4 = 0 → m % 3 = 0 → ∃ k : ℕ, 1 ≤ k ∧ (if k % 2 = 0 then (m + 2 ^ k + 1).Prime else (m + 2 ^ k - 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 79936
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
