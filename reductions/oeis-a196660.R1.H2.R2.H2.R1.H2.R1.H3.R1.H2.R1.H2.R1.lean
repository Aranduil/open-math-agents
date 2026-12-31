import OMAReductions.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 81200.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 40600 < n → n ≤ 81200 → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) →
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n

set_option maxHeartbeats 4000000 in

def H2 : Prop :=
  ∀ n : ℕ, 81200 < n → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) →
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n

set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 81200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
