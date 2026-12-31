import OMAReductions.R_mo_366431_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_366431_R1_H2_R1_H1_R1_H1_R1

open scoped ContDiff Manifold RealInnerProductSpace
open OMA.S_mo_366431 (E Sphere TwoPointMorse FamilyDimensions)

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    n ≤ 3 →
    Nonempty (ContinuousMap.HomotopyEquiv M (Sphere n)) →
    IsGreatest (FamilyDimensions n M) n →
    (¬ ∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)) →
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    n ≤ 3 →
    Nonempty (ContinuousMap.HomotopyEquiv M (Sphere n)) →
    IsGreatest (FamilyDimensions n M) n →
    (¬ ∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)) →
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞)

theorem main : H1 → H2 → OMA.R_mo_366431_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_366431_R1_H2_R1_H1_R1_H1_R1
