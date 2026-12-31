import OMAReductions.R_oeis_a291635_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 20380.
-/

namespace OMA.R_oeis_a291635_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10190 < n → n ≤ 20380 → ¬ 4 ∣ n →
    (∀ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n →
      x + 2 * y + 5 * z ∉ ([7, 13, 19, 43, 103, 229, 349] : List ℕ)) →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧
      Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) ∧
      Nat.Prime (x + 2 * y + 5 * z + 10)

def H2 : Prop :=
  ∀ n : ℕ, 20380 < n → ¬ 4 ∣ n →
    (∀ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n →
      x + 2 * y + 5 * z ∉ ([7, 13, 19, 43, 103, 229, 349] : List ℕ)) →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧
      Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) ∧
      Nat.Prime (x + 2 * y + 5 * z + 10)

theorem main : H1 → H2 → OMA.R_oeis_a291635_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 20380
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a291635_R1_H2_R1_H2_R1_H2_R1
