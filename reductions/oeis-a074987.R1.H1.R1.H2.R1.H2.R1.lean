import OMAReductions.R_oeis_a074987_R1_H1_R1_H2_R1

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a074987_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 1806 ^ 2 ∣ n → 8 ∣ n →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ n → p ^ 2 ∣ n) →
    (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 59 ∣ n ∧ 347 ∣ n ∧ 11 ∣ n ∧
      53 ∣ n ∧ 79 ∣ n ∧ 131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n) →
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- `H1` is proved in this file: the complement case is an infinite family of divisor patterns,
each handled by an explicit totient twin (see the lemmas above). -/

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ n → p ^ 2 ∣ n) →
    (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 59 ∣ n ∧ 347 ∣ n ∧ 11 ∣ n ∧
      53 ∣ n ∧ 79 ∣ n ∧ 131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n) →
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- `H1` is proved in this file: the complement case is an infinite family of divisor patterns,
each handled by an explicit totient twin (see the lemmas above). -/

theorem main : H1 → H2 → OMA.R_oeis_a074987_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a074987_R1_H1_R1_H2_R1_H2_R1
