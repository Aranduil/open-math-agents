import OMAReductions.R_oeis_a164338_R2_H2_R3_H1_R1

/-!
Refine H3 at n = 10.
-/

namespace OMA.R_oeis_a164338_R2_H2_R3_H1_R1_H3_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 1 →
    (∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B ≤ (Nat.digits 10 ((rats^[j]) n)).length) →
    ∃ s k : ℕ,
      let f := fun j : ℕ => (Nat.digits 10 ((rats^[s + j]) n)).length
      241 ≤ f 0 ∧ 2 ^ 23 * (f 0 + k) < 2 ^ k ∧
      ∀ i : ℕ, i < k → f (2 * i + 1) = f (2 * i) ∧ f (2 * i + 2) = f (2 * i) + 1

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 1 →
    (∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B ≤ (Nat.digits 10 ((rats^[j]) n)).length) →
    ∃ s k : ℕ,
      let f := fun j : ℕ => (Nat.digits 10 ((rats^[s + j]) n)).length
      241 ≤ f 0 ∧ 2 ^ 23 * (f 0 + k) < 2 ^ k ∧
      ∀ i : ℕ, i < k → f (2 * i + 1) = f (2 * i) ∧ f (2 * i + 2) = f (2 * i) + 1

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R3_H1_R1.H3 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a164338_R2_H2_R3_H1_R1_H3_R1
