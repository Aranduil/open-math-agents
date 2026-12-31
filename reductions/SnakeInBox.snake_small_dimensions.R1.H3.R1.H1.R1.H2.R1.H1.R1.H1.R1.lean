import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at u = 75.
-/

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph SnakeInBox

def H1 : Prop :=
  ∀ u v : ℕ, u ≤ 75 → u ≤ 50 → v ≤ 50 → u + v ≥ 98 →
    ¬ ∃ s a b : Finset (Fin 7),
      ∃ leftWalk : (Hypercube 7).Walk s a,
      ∃ rightWalk : (Hypercube 7).Walk s b,
        leftWalk.IsPath ∧ leftWalk.toSubgraph.IsInduced ∧
        rightWalk.IsPath ∧ rightWalk.toSubgraph.IsInduced ∧
        leftWalk.length = u ∧ rightWalk.length = v ∧
        (∀ x ∈ leftWalk.support, x ∈ rightWalk.support → x = s)

def H2 : Prop :=
  ∀ u v : ℕ, 75 < u → u ≤ 150 → u ≤ 50 → v ≤ 50 → u + v ≥ 98 →
    ¬ ∃ s a b : Finset (Fin 7),
      ∃ leftWalk : (Hypercube 7).Walk s a,
      ∃ rightWalk : (Hypercube 7).Walk s b,
        leftWalk.IsPath ∧ leftWalk.toSubgraph.IsInduced ∧
        rightWalk.IsPath ∧ rightWalk.toSubgraph.IsInduced ∧
        leftWalk.length = u ∧ rightWalk.length = v ∧
        (∀ x ∈ leftWalk.support, x ∈ rightWalk.support → x = s)

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u v hhi
  by_cases h : u ≤ 75
  · exact h1 u v h
  · exact h2 u v (Nat.lt_of_not_ge h) hhi

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
