import OMAReductions.R_oeis_a177356_R5_H1_R1_H2_R1

/-!
Refine H2 at n = 1212.
-/

namespace OMA.R_oeis_a177356_R5_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 606 < n → n ≤ 1212 → n % 2 = 1 →
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq 2 n 1 m = 0

def H2 : Prop :=
  ∀ n : ℕ, 1212 < n → n % 2 = 1 →
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq 2 n 1 m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R5_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1212
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R5_H1_R1_H2_R1_H2_R1
