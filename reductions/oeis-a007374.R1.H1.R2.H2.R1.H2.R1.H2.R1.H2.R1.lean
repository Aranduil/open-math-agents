import OMAReductions.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 600 < x → x ≤ 1200 → 1806 ^ 2 ∣ x → 8 ∣ x → 16 ∣ x → 27 ∣ x →
    (∀ q : ℕ, q.Prime → (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) → q ∣ x → q ^ 2 ∣ x) →
    (5 ^ 2 ∣ x ∧ 11 ^ 2 ∣ x ∧ 13 ^ 2 ∣ x ∧ 19 ^ 2 ∣ x ∧ 29 ^ 2 ∣ x ∧ 31 ^ 2 ∣ x ∧ 37 ^ 2 ∣ x ∧ 41 ^ 2 ∣ x ∧ 53 ^ 2 ∣ x ∧ 59 ^ 2 ∣ x ∧ 71 ^ 2 ∣ x ∧ 73 ^ 2 ∣ x ∧ 79 ^ 2 ∣ x ∧ 89 ^ 2 ∣ x ∧ 127 ^ 2 ∣ x ∧ 131 ^ 2 ∣ x ∧ 157 ^ 2 ∣ x ∧ 173 ^ 2 ∣ x ∧ 211 ^ 2 ∣ x ∧ 281 ^ 2 ∣ x ∧ 313 ^ 2 ∣ x ∧ 347 ^ 2 ∣ x ∧ 431 ^ 2 ∣ x ∧ 521 ^ 2 ∣ x ∧ 547 ^ 2 ∣ x ∧ 937 ^ 2 ∣ x ∧ 1033 ^ 2 ∣ x ∧ 1549 ^ 2 ∣ x ∧ 3613 ^ 2 ∣ x ∧ 5419 ^ 2 ∣ x ∧ 10837 ^ 2 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H2 : Prop :=
  ∀ x : ℕ, 1200 < x → 1806 ^ 2 ∣ x → 8 ∣ x → 16 ∣ x → 27 ∣ x →
    (∀ q : ℕ, q.Prime → (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) → q ∣ x → q ^ 2 ∣ x) →
    (5 ^ 2 ∣ x ∧ 11 ^ 2 ∣ x ∧ 13 ^ 2 ∣ x ∧ 19 ^ 2 ∣ x ∧ 29 ^ 2 ∣ x ∧ 31 ^ 2 ∣ x ∧ 37 ^ 2 ∣ x ∧ 41 ^ 2 ∣ x ∧ 53 ^ 2 ∣ x ∧ 59 ^ 2 ∣ x ∧ 71 ^ 2 ∣ x ∧ 73 ^ 2 ∣ x ∧ 79 ^ 2 ∣ x ∧ 89 ^ 2 ∣ x ∧ 127 ^ 2 ∣ x ∧ 131 ^ 2 ∣ x ∧ 157 ^ 2 ∣ x ∧ 173 ^ 2 ∣ x ∧ 211 ^ 2 ∣ x ∧ 281 ^ 2 ∣ x ∧ 313 ^ 2 ∣ x ∧ 347 ^ 2 ∣ x ∧ 431 ^ 2 ∣ x ∧ 521 ^ 2 ∣ x ∧ 547 ^ 2 ∣ x ∧ 937 ^ 2 ∣ x ∧ 1033 ^ 2 ∣ x ∧ 1549 ^ 2 ∣ x ∧ 3613 ^ 2 ∣ x ∧ 5419 ^ 2 ∣ x ∧ 10837 ^ 2 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 1200
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
