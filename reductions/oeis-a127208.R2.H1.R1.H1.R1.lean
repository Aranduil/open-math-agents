import OMAReductions.R_oeis_a127208_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a127208_R2_H1_R1_H1_R1

open OMA.S_oeis_a127208 (window lucas)
open OMA.S_oeis_a127208 (window lucas)
open OMA.S_oeis_a127208 (lucas)
open NoePostLucasReduction (prefix_eq strict_index)

def H1 : Prop :=
  ∀ n m k j : ℕ, n ≤ 150 → 2 ≤ n → n < m → n < k → m < j → lucas n k = lucas m j →
    m ≤ 18 ∧ k ≤ 67 ∧ j ≤ 34

def H2 : Prop :=
  ∀ n m k j : ℕ, 150 < n → n ≤ 300 → 2 ≤ n → n < m → n < k → m < j → lucas n k = lucas m j →
    m ≤ 18 ∧ k ≤ 67 ∧ j ≤ 34

theorem main : H1 → H2 → OMA.R_oeis_a127208_R2_H1_R1.H1 := by
  intro h1 h2 n m k j hhi
  by_cases h : n ≤ 150
  · exact h1 n m k j h
  · exact h2 n m k j (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a127208_R2_H1_R1_H1_R1
