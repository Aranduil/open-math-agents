import OMAStatements.S_positional_nash_reachability_games
import Mathlib

namespace OMA.R_positional_nash_reachability_games_R4

open OMA.S_positional_nash_reachability_games

/-- The statement for games with at most seven vertices. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k), m ≤ 7 → ∃ σ, IsPositionalNash G σ

/-- The statement for games with at least eight vertices. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (G : Game m k), 8 ≤ m → ∃ σ, IsPositionalNash G σ

/-- A split of the problem by the number of vertices. It proves nothing by itself. It does not make
the open part easier either: a small game can be enlarged by unreachable vertices, so H2 already
implies the whole statement. H1 records the finite range that can be proved now. -/
theorem main : H1 → H2 → type_of% @OMA.S_positional_nash_reachability_games.main := by
  intro small large m k G
  by_cases h : m ≤ 7
  · exact small m k G h
  · exact large m k G (Nat.lt_of_not_ge h)

end OMA.R_positional_nash_reachability_games_R4
