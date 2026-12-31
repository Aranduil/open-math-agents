import OMAReductions.R_oeis_a214196_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a214196_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a214196

def H1 : Prop :=
  ∀ n z : ℕ, 300 < n → n ≤ 450 → 104 ≤ n → 1 < z → (if Even z then 2 else 3)*z < n^2 / (n.log2+1) →
    n-1 ≤ z → (¬z.Coprime 6 ∨ n^2 / (n.log2+1) ≤ 5*z) →
    (∀ k : ℕ, 2 ≤ k → k < n → Nat.nth Nat.Prime k ∣ z →
      n-k ≤ z / Nat.nth Nat.Prime k) →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ n ∧
      (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD z]

def H2 : Prop :=
  ∀ n z : ℕ, 450 < n → n ≤ 600 → 104 ≤ n → 1 < z → (if Even z then 2 else 3)*z < n^2 / (n.log2+1) →
    n-1 ≤ z → (¬z.Coprime 6 ∨ n^2 / (n.log2+1) ≤ 5*z) →
    (∀ k : ℕ, 2 ≤ k → k < n → Nat.nth Nat.Prime k ∣ z →
      n-k ≤ z / Nat.nth Nat.Prime k) →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ n ∧
      (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD z]

theorem main : H1 → H2 → OMA.R_oeis_a214196_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n z hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n z hlo h
  · exact h2 n z (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a214196_R1_H2_R1_H2_R1_H1_R1
