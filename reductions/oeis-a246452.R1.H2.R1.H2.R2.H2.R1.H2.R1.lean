import OMAReductions.R_oeis_a246452_R1_H2_R1_H2_R2_H2_R1

/-!
Refine H2 at m = 2200.
-/

namespace OMA.R_oeis_a246452_R1_H2_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a246452 Finset
open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ, 1100 < m → m ≤ 2200 → InA m → (m % 10 = 4 ∨ m % 10 = 6) →
    let D := m / (Nat.log 2 m)^2
    let pass (z : ℕ) := ∀ q : ℕ, q.Prime → (q + q ≤ z ∨ q + D < z) → ¬ q ∣ z^2 + 1
    D/2 < ((Icc 1 (m-1)).filter fun x => x % 10 = 0 ∧ pass x ∧ pass (m-x)).card

def H2 : Prop :=
  ∀ m : ℕ, 2200 < m → InA m → (m % 10 = 4 ∨ m % 10 = 6) →
    let D := m / (Nat.log 2 m)^2
    let pass (z : ℕ) := ∀ q : ℕ, q.Prime → (q + q ≤ z ∨ q + D < z) → ¬ q ∣ z^2 + 1
    D/2 < ((Icc 1 (m-1)).filter fun x => x % 10 = 0 ∧ pass x ∧ pass (m-x)).card

theorem main : H1 → H2 → OMA.R_oeis_a246452_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 2200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a246452_R1_H2_R1_H2_R2_H2_R1_H2_R1
