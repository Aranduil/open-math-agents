import OMAReductions.R_oeis_a214196_R1_H1_R1

/-!
Bisect H1 band [104, 404] at n = 254.
-/

namespace OMA.R_oeis_a214196_R1_H1_R1_H1_R1

open OMA.S_oeis_a214196

def H1 : Prop :=
  ∀ n : ℕ, 104 ≤ n → n ≤ 254 → ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime (n-1) ≤ q ∧
    q ≤ n^2 / (n.log2+1) ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
      ¬ (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD q]

def H2 : Prop :=
  ∀ n : ℕ, 254 < n → n ≤ 404 → ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime (n-1) ≤ q ∧
    q ≤ n^2 / (n.log2+1) ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
      ¬ (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD q]

theorem main : H1 → H2 → OMA.R_oeis_a214196_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 254
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a214196_R1_H1_R1_H1_R1
