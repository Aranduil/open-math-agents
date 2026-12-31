import OMAReductions.R_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1604.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OeisA103151

def H1 : Prop :=
  ∀ m : ℕ, 802 < m → m ≤ 1604 → m % 2 = 1 → ¬ m.Prime → ¬ (3 ∣ m) →
    (∀ r : ℕ, r ≤ 97 → r.Prime → r ≠ 2 →
      ¬ (3 * m - 2 * r).Prime ∧ ¬ ((3 * m - r) / 2).Prime) →
    ∃ k : ℕ, 0 < k ∧ k.Coprime m ∧
      ((97 < m - 2 * k ∧ (m - 2 * k).Prime ∧ (m + 4 * k).Prime) ∨
       (97 < m - 4 * k ∧ (m + 2 * k).Prime ∧ (m - 4 * k).Prime))

def H2 : Prop :=
  ∀ m : ℕ, 1604 < m → m % 2 = 1 → ¬ m.Prime → ¬ (3 ∣ m) →
    (∀ r : ℕ, r ≤ 97 → r.Prime → r ≠ 2 →
      ¬ (3 * m - 2 * r).Prime ∧ ¬ ((3 * m - r) / 2).Prime) →
    ∃ k : ℕ, 0 < k ∧ k.Coprime m ∧
      ((97 < m - 2 * k ∧ (m - 2 * k).Prime ∧ (m + 4 * k).Prime) ∨
       (97 < m - 4 * k ∧ (m + 2 * k).Prime ∧ (m - 4 * k).Prime))

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1604
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA103151_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
