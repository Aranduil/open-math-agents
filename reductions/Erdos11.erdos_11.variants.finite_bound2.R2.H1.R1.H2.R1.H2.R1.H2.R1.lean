import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n → 2 ^ 34 ≤ n → n < 2 ^ 50 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Odd n → 2 ^ 34 ≤ n → n < 2 ^ 50 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H2_R1_H2_R1_H2_R1
