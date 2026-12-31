import OMAReductions.R_Erdos410_erdos_410_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 22.
-/

namespace OMA.R_Erdos410_erdos_410_R2_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ n : ℕ, 11 < n → n ≤ 22 → ∃ c : ℕ, ∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ≤ c * ((range k).filter fun i => r.factorial ∣ (sigma 1)^[i] n).card

def H2 : Prop :=
  ∀ n : ℕ, 22 < n → ∃ c : ℕ, ∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ≤ c * ((range k).filter fun i => r.factorial ∣ (sigma 1)^[i] n).card

theorem main : H1 → H2 → OMA.R_Erdos410_erdos_410_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 22
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos410_erdos_410_R2_H2_R1_H2_R1_H2_R1
