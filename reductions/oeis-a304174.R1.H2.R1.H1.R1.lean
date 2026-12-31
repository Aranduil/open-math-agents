import OMAReductions.R_oeis_a304174_R1_H2_R1

/-!
Bisect H1 at row = 150.
-/

namespace OMA.R_oeis_a304174_R1_H2_R1_H1_R1

open OMA.S_oeis_a304174

def H1 : Prop :=
  ∀ row tail : ℕ, row ≤ 150 → T^[tail] (9*row+7) = 1 → (∀ step < tail, T^[step] (9*row+7) ≠ 1) →
    (2:ℚ)^(halvings (9*row+7) tail+2) / (3^(tail-halvings (9*row+7) tail+1) * (12*(row:ℚ)+9)) ≤
      2^61 / (3^32*993)

def H2 : Prop :=
  ∀ row tail : ℕ, 150 < row → row ≤ 300 → T^[tail] (9*row+7) = 1 → (∀ step < tail, T^[step] (9*row+7) ≠ 1) →
    (2:ℚ)^(halvings (9*row+7) tail+2) / (3^(tail-halvings (9*row+7) tail+1) * (12*(row:ℚ)+9)) ≤
      2^61 / (3^32*993)

theorem main : H1 → H2 → OMA.R_oeis_a304174_R1_H2_R1.H1 := by
  intro h1 h2 row tail hhi
  by_cases h : row ≤ 150
  · exact h1 row tail h
  · exact h2 row tail (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a304174_R1_H2_R1_H1_R1
