import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (306, 612] at k = 459.
-/

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 306 < k → k ≤ 459 → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ t : ℕ, m ^ (k - 1) ≤ t → t ≤ 4 ^ k * m ^ (k - 1) →
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧
          ∀ p : ℕ, p.Prime → p * p ≤ t * m + d → ¬ p * p ∣ t * m + d

def H2 : Prop :=
  ∀ k : ℕ, 459 < k → k ≤ 612 → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ t : ℕ, m ^ (k - 1) ≤ t → t ≤ 4 ^ k * m ^ (k - 1) →
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧
          ∀ p : ℕ, p.Prime → p * p ≤ t * m + d → ¬ p * p ∣ t * m + d

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 459
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
