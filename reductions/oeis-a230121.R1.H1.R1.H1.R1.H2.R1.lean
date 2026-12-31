import OMAReductions.R_oeis_a230121_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a230121_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 10 = 0 → 10 < n →
    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →
    n % 11 ≠ 9 → n % 11 ≠ 10 →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 10 = 0 → 10 < n →
    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →
    n % 11 ≠ 9 → n % 11 ≠ 10 →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a230121_R1_H1_R1_H1_R1_H2_R1
