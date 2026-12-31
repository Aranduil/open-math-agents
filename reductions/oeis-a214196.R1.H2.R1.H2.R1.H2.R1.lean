import OMAReductions.R_oeis_a214196_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a214196_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a214196

def H1 : Prop :=
  ∀ n z : ℕ, 600 < n → n ≤ 1200 → 104 ≤ n → 1 < z → (if Even z then 2 else 3)*z < n^2 / (n.log2+1) →
    n-1 ≤ z → (¬z.Coprime 6 ∨ n^2 / (n.log2+1) ≤ 5*z) →
    (∀ k : ℕ, 2 ≤ k → k < n → Nat.nth Nat.Prime k ∣ z →
      n-k ≤ z / Nat.nth Nat.Prime k) →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ n ∧
      (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD z]

def H2 : Prop :=
  ∀ n z : ℕ, 1200 < n → 104 ≤ n → 1 < z → (if Even z then 2 else 3)*z < n^2 / (n.log2+1) →
    n-1 ≤ z → (¬z.Coprime 6 ∨ n^2 / (n.log2+1) ≤ 5*z) →
    (∀ k : ℕ, 2 ≤ k → k < n → Nat.nth Nat.Prime k ∣ z →
      n-k ≤ z / Nat.nth Nat.Prime k) →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ n ∧
      (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD z]

theorem main : H1 → H2 → OMA.R_oeis_a214196_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n z hlo
  by_cases h : n ≤ 1200
  · exact h1 n z hlo h
  · exact h2 n z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a214196_R1_H2_R1_H2_R1_H2_R1
