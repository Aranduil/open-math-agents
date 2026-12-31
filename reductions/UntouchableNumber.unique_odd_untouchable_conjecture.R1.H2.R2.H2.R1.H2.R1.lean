import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1

/-!
Refine H2 at m = 858.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 429 < m → m ≤ 858 → m % 4 = 3 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in

def H2 : Prop :=
  ∀ m : ℕ, 858 < m → m % 4 = 3 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in

theorem main : H1 → H2 → OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 858
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1_H2_R1
