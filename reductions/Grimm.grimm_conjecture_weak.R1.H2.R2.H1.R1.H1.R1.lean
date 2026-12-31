import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 150 → 4111 ≤ p → p.Prime → q.Prime → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →
    500 ≤ q - p →
    (Nat.log 2 (p + 1)) ^ 2 < q - p - 1 →
    q - p ≤ 2 * p.sqrt →
    (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

def H2 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → 4111 ≤ p → p.Prime → q.Prime → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →
    500 ≤ q - p →
    (Nat.log 2 (p + 1)) ^ 2 < q - p - 1 →
    q - p ≤ 2 * p.sqrt →
    (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 150
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1_H1_R1
