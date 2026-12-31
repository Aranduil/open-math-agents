import OMAReductions.R_oeis_a210471_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1240.
-/

namespace OMA.R_oeis_a210471_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 620 < m → m ≤ 1240 → m % 2 = 1 →
    (∀ r : ℕ, 1 ≤ r → 5 * (4 * m + 3) + 9 ≠ 2 ^ (4 * r + 2)) →
    (¬ ∃ r u a : ℕ, 5 * m + 6 = 2 ^ r * u ∧ u % 2 = 1 ∧
      3 * u + (4 * m + 3) = 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) % 2 = 1 →
      (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) ≤ B

def H2 : Prop :=
  ∀ m : ℕ, 1240 < m → m % 2 = 1 →
    (∀ r : ℕ, 1 ≤ r → 5 * (4 * m + 3) + 9 ≠ 2 ^ (4 * r + 2)) →
    (¬ ∃ r u a : ℕ, 5 * m + 6 = 2 ^ r * u ∧ u % 2 = 1 ∧
      3 * u + (4 * m + 3) = 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) % 2 = 1 →
      (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a210471_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1240
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a210471_R1_H2_R1_H2_R1_H2_R1_H2_R1
