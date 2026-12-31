import OMAReductions.R_oeis_a227282_R1_H1_R1_H1_R1

/-!
Bisect H1 band (7, 157] at k = 82.
-/

namespace OMA.R_oeis_a227282_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 7 < k → k ≤ 82 → ∃ a : ℕ, ∀ i : ℕ, i < k → (a + i * primorial k).Prime

def H2 : Prop :=
  ∀ k : ℕ, 82 < k → k ≤ 157 → ∃ a : ℕ, ∀ i : ℕ, i < k → (a + i * primorial k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227282_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 82
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a227282_R1_H1_R1_H1_R1_H1_R1
