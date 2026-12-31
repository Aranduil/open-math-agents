import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (328, 656] at n = 492.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open Polynomial MeasureTheory Set Filter Topology Real
open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 328 < n → n ≤ 492 → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 492 < n → n ≤ 656 → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 492
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
