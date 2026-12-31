import OMAReductions.R_oeis_a166945_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 2000.
-/

namespace OMA.R_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a166945

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → (∀ k : ℕ, 2 ≤ k → k < n → diff k < diff n) → 5 < diff n →
    ∃ m : ℕ, 6 ∣ m ∧ a m = 2 * m ∧ n = m + 3

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → (∀ k : ℕ, 2 ≤ k → k < n → diff k < diff n) → 5 < diff n →
    ∃ m : ℕ, 6 ∣ m ∧ a m = 2 * m ∧ n = m + 3

theorem main : H1 → H2 → OMA.R_oeis_a166945_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1
