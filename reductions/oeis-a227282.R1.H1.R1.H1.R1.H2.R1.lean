import OMAReductions.R_oeis_a227282_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 314.
-/

namespace OMA.R_oeis_a227282_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 157 < k → k ≤ 314 → k ≤ 307 → ∃ a : ℕ, ∀ i : ℕ, i < k → (a + i * primorial k).Prime

def H2 : Prop :=
  ∀ k : ℕ, 314 < k → k ≤ 307 → ∃ a : ℕ, ∀ i : ℕ, i < k → (a + i * primorial k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227282_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 314
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a227282_R1_H1_R1_H1_R1_H2_R1
