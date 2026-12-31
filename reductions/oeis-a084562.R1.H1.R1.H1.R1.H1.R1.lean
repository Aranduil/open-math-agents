import OMAReductions.R_oeis_a084562_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a084562_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → Even n → n ≤ 2000 →
    (OMA.S_oeis_a084562.numPartitions n ≤ 2 ↔
      n ∈ ({2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → Even n → n ≤ 2000 →
    (OMA.S_oeis_a084562.numPartitions n ≤ 2 ↔
      n ∈ ({2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a084562_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a084562_R1_H1_R1_H1_R1_H1_R1
