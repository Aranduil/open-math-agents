import FormalConjectures.ErdosProblems.«839»

/-!
Splits Erdős Problem 839 Part (ii) according to whether the initial term is `a 0 = 1` (`H1`)
or `2 ≤ a 0` (`H2`).
-/

namespace OMA.R_Erdos839_erdos_839_parts_ii_R2

open Erdos839

/-- Sequences starting at `a 0 = 1`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), (∀ n, 1 ≤ a n) → StrictMono a → SumOfConsecutiveFree a →
    a 0 = 1 → Set.HasLogDensity (Set.range a) 0

/-- Sequences starting at `2 ≤ a 0`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), (∀ n, 1 ≤ a n) → StrictMono a → SumOfConsecutiveFree a →
    2 ≤ a 0 → Set.HasLogDensity (Set.range a) 0

theorem main : H1 → H2 → type_of% @Erdos839.erdos_839.parts.ii := by
  intro h1 h2 a hge1 hmono hfree
  by_cases ha0 : a 0 = 1
  · exact h1 a hge1 hmono hfree ha0
  · have := hge1 0
    exact h2 a hge1 hmono hfree (by omega)

end OMA.R_Erdos839_erdos_839_parts_ii_R2
