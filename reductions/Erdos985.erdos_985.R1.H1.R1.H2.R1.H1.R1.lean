import OMAReductions.R_Erdos985_erdos_985_R1_H1_R1_H2_R1

/-!
Bisect H1 at M = 150.
-/

namespace OMA.R_Erdos985_erdos_985_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 150 → ∀ [NeZero M] (ψ : DirichletCharacter ℂ M),
    ψ.IsPrimitive → 1 < M →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → ψ.LFunction s ≠ 0

def H2 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → ∀ [NeZero M] (ψ : DirichletCharacter ℂ M),
    ψ.IsPrimitive → 1 < M →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → ψ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos985_erdos_985_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 150
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos985_erdos_985_R1_H1_R1_H2_R1_H1_R1
