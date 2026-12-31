import OMAReductions.R_mo_264083_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_264083_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_264083 (ChartPair SphereMetric CurvatureSign SmoothTopologyPath)

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 8 ≤ n → ∀ g : ChartPair n, SphereMetric g → CurvatureSign g false →
    (¬ ∃ w : Bool → OMA.S_mo_264083.Point n → ℝ,
      ∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin n) (Fin n) ℝ)) →
    ∃ path : unitInterval → ChartPair n,
      path 0 = g ∧ SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      CurvatureSign (path 1) true

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 8 ≤ n → ∀ g : ChartPair n, SphereMetric g → CurvatureSign g false →
    (¬ ∃ w : Bool → OMA.S_mo_264083.Point n → ℝ,
      ∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin n) (Fin n) ℝ)) →
    ∃ path : unitInterval → ChartPair n,
      path 0 = g ∧ SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      CurvatureSign (path 1) true

theorem main : H1 → H2 → OMA.R_mo_264083_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_264083_R1_H2_R1_H2_R1_H1_R1
