import FormalConjectures.ErdosProblems.«213»

/-!
Separates the known small-configuration regime `4 ≤ n ≤ 7` (`H1`) from the open regime
`8 ≤ n` (`H2`).
-/

namespace OMA.R_Erdos213_erdos_213_R2

open Erdos213

/-- Known bounded sizes `4 ≤ n ≤ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 7 → Erdos213For n

/-- Open regime `8 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Erdos213For n

theorem main : H1 → H2 → type_of% @Erdos213.erdos_213 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 7
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_Erdos213_erdos_213_R2
