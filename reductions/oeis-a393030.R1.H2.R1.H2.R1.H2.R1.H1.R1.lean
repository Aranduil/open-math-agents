import OMAReductions.R_oeis_a393030_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (2300, 4600] at t = 3450.
-/

namespace OMA.R_oeis_a393030_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a393030

def H1 : Prop :=
  ∀ t : ℕ, 2300 < t → t ≤ 3450 → Set.ncard {r : ℕ | t^6 ≤ 8*r ∧ 8*r ≤ 7*t^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} ≤ t^5 / 257

def H2 : Prop :=
  ∀ t : ℕ, 3450 < t → t ≤ 4600 → Set.ncard {r : ℕ | t^6 ≤ 8*r ∧ 8*r ≤ 7*t^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} ≤ t^5 / 257

theorem main : H1 → H2 → OMA.R_oeis_a393030_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 t hlo hhi
  by_cases h : t ≤ 3450
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a393030_R1_H2_R1_H2_R1_H2_R1_H1_R1
