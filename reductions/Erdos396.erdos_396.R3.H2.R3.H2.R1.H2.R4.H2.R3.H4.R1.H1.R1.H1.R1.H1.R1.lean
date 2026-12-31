import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3_H4_R1_H1_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k B T : ℕ, k ≤ 75 → k + 1 ≤ B →
    ∃ X ≥ T, ∃ n ∈ Ico X (2 * X),
      k < n ∧ B.factorial ^ 2 ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
        p ^ 2 ≤ 2 * (n - i)

def H2 : Prop :=
  ∀ k B T : ℕ, 75 < k → k ≤ 150 → k + 1 ≤ B →
    ∃ X ≥ T, ∃ n ∈ Ico X (2 * X),
      k < n ∧ B.factorial ^ 2 ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
        p ^ 2 ≤ 2 * (n - i)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k B T hhi
  by_cases h : k ≤ 75
  · exact h1 k B T h
  · exact h2 k B T (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1
