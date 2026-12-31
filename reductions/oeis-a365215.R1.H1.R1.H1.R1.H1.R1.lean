import OMAReductions.R_oeis_a365215_R1_H1_R1_H1_R1

/-!
Bisect H1 at i = 75.
-/

namespace OMA.R_oeis_a365215_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a365215

def H1 : Prop :=
  ∀ i : ℕ, i ≤ 75 → i < 28 → L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i

def H2 : Prop :=
  ∀ i : ℕ, 75 < i → i ≤ 150 → i < 28 → L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i

theorem main : H1 → H2 → OMA.R_oeis_a365215_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 i hhi
  by_cases h : i ≤ 75
  · exact h1 i h
  · exact h2 i (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a365215_R1_H1_R1_H1_R1_H1_R1
