import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at q = 1200.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (a_eq_div_gcd prime_target_iff)
open OMA.R_OeisA135508_conjecture_R1_H2_R1 (witness_divides_later)
open OMA.R_OeisA135508_conjecture_R1_H2_R1 (divides_later three_persists)
open Filter
open scoped Topology
open scoped Classical

def H1 : Prop :=
  ∀ q s : ℕ, 600 < q → q ≤ 1200 → q.Prime → 1000000 < q → q ≠ 480059959 →
    s.Prime → 5 < s → s % 3 = 2 → q ∣ s+2 →
    (∀ t : ℕ, t.Prime → 5 < t → t % 3 = 2 → q ∣ t+2 → s ≤ t) →
    ∀ p : ℕ, p ≤ s+2 → p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p-2).Prime → (p-2).minFac = q →
      ∃ d : ℕ, d.Prime ∧ d ∣ p-2 ∧
        ∃ t : ℕ, t.Prime ∧ 5 < t ∧ t < p-2 ∧ t % 3 = 2 ∧ d ∣ t+2

def H2 : Prop :=
  ∀ q s : ℕ, 1200 < q → q.Prime → 1000000 < q → q ≠ 480059959 →
    s.Prime → 5 < s → s % 3 = 2 → q ∣ s+2 →
    (∀ t : ℕ, t.Prime → 5 < t → t % 3 = 2 → q ∣ t+2 → s ≤ t) →
    ∀ p : ℕ, p ≤ s+2 → p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p-2).Prime → (p-2).minFac = q →
      ∃ d : ℕ, d.Prime ∧ d ∣ p-2 ∧
        ∃ t : ℕ, t.Prime ∧ 5 < t ∧ t < p-2 ∧ t % 3 = 2 ∧ d ∣ t+2

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q s hlo
  by_cases h : q ≤ 1200
  · exact h1 q s hlo h
  · exact h2 q s (Nat.lt_of_not_ge h)

end OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
