import OMAReductions.R_oeis_a260080_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 20.
-/

namespace OMA.R_oeis_a260080_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a260080 (prime)

def H1 : Prop :=
  ∀ n i : ℕ, 10 < n → n ≤ 20 → 0 < i →
    let q := prime (i * n)
    2 < q → ∀ a < q, a ^ 2 % q = 2 →
      let C := {c : ℕ | 0 < c ∧ ∃ t k j : ℕ, 0 < k ∧ i < j ∧
        prime (k * n) = a + q * t ∧
        q * t ^ 2 + 2 * a * t + a ^ 2 / q = prime (j * n) * c}
      ∀ c ∈ C, 1 < c → ∃ d ∈ C, d < c

def H2 : Prop :=
  ∀ n i : ℕ, 20 < n → 0 < i →
    let q := prime (i * n)
    2 < q → ∀ a < q, a ^ 2 % q = 2 →
      let C := {c : ℕ | 0 < c ∧ ∃ t k j : ℕ, 0 < k ∧ i < j ∧
        prime (k * n) = a + q * t ∧
        q * t ^ 2 + 2 * a * t + a ^ 2 / q = prime (j * n) * c}
      ∀ c ∈ C, 1 < c → ∃ d ∈ C, d < c

theorem main : H1 → H2 → OMA.R_oeis_a260080_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n i hlo
  by_cases h : n ≤ 20
  · exact h1 n i hlo h
  · exact h2 n i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a260080_R1_H2_R1_H2_R1_H2_R1
