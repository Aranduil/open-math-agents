import OMAReductions.R_oeis_a163511_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at u = 1200.
-/

namespace OMA.R_oeis_a163511_R2_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a163511

def H1 : Prop :=
  ∀ u y : ℕ, 600 < u → u ≤ 1200 → 3 ≤ u → Odd u →
    (u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28) →
    (∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (16 * w + 1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → 5 ∣ s - 1) →
    a (u ^ 5) ≠ y ^ 5

def H2 : Prop :=
  ∀ u y : ℕ, 1200 < u → 3 ≤ u → Odd u →
    (u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28) →
    (∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (16 * w + 1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → 5 ∣ s - 1) →
    a (u ^ 5) ≠ y ^ 5

theorem main : H1 → H2 → OMA.R_oeis_a163511_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 u y hlo
  by_cases h : u ≤ 1200
  · exact h1 u y hlo h
  · exact h2 u y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a163511_R2_H1_R1_H1_R1_H2_R1_H2_R1
