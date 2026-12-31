import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 14000.
-/

namespace OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Erdos414

def H1 : Prop :=
  ∀ n : ℕ, 7000 < n → n ≤ 14000 → (¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ h m = n) →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ∃ i j : ℕ, h^[i] n = h^[j] m

def H2 : Prop :=
  ∀ n : ℕ, 14000 < n → (¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ h m = n) →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ∃ i j : ℕ, h^[i] n = h^[j] m

theorem main : H1 → H2 → OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 14000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
