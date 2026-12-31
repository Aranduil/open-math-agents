import OMAReductions.R_wp_fujita_conjecture_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_fujita_conjecture_R1_H2_R1_H1_R1_H1_R1

open OMA.S_wp_fujita_conjecture
open scoped Manifold ContDiff BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L →
    ∀ y : M, ∃ d : ℕ, 0 < d ∧
      ∃ s : GlobalSection L (fun i j x => L.transition i j x ^ d),
        s.val y (L.chart y y) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L →
    ∀ y : M, ∃ d : ℕ, 0 < d ∧
      ∃ s : GlobalSection L (fun i j x => L.transition i j x ^ d),
        s.val y (L.chart y y) ≠ 0

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_fujita_conjecture_R1_H2_R1_H1_R1_H1_R1
