import OMAReductions.R_mo_506044_R3_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at v = 75.
-/

namespace OMA.R_mo_506044_R3_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_506044

def H1 : Prop :=
  ∀ v k : ℕ, v ≤ 75 → 3 ≤ k → 2 * k ≤ v → ∀ w : Finset (Fin v) → ℝ, 0 < moment k 2 w →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      moment k 4 w / moment k 2 w ^ 2 ≤
        moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b) ^ 2

def H2 : Prop :=
  ∀ v k : ℕ, 75 < v → v ≤ 150 → 3 ≤ k → 2 * k ≤ v → ∀ w : Finset (Fin v) → ℝ, 0 < moment k 2 w →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      moment k 4 w / moment k 2 w ^ 2 ≤
        moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b) ^ 2

theorem main : H1 → H2 → OMA.R_mo_506044_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 v k hhi
  by_cases h : v ≤ 75
  · exact h1 v k h
  · exact h2 v k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_506044_R3_H1_R1_H1_R1_H1_R1_H1_R1
