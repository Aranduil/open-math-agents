import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, 600 < p → p ≤ 1200 → 4111 ≤ p → p.Prime → q.Prime → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →
    500 ≤ q - p →
    (Nat.log 2 (p + 1)) ^ 2 < q - p - 1 →
    q - p ≤ 2 * p.sqrt →
    (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

def H2 : Prop :=
  ∀ p q : ℕ, 1200 < p → 4111 ≤ p → p.Prime → q.Prime → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →
    500 ≤ q - p →
    (Nat.log 2 (p + 1)) ^ 2 < q - p - 1 →
    q - p ≤ 2 * p.sqrt →
    (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 1200
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H2_R1_H2_R1
