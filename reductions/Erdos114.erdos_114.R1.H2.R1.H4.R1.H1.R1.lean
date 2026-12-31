import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R1

/-!
Bisect H1 band [3, 303] at n = 153.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R1_H1_R1

open Polynomial MeasureTheory Set

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 153 → n ≤ 27 →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 303 → n ≤ 27 →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 153
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R1_H1_R1
