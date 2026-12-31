import OMAReductions.R_oeis_a393030_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at t = 9200.
-/

namespace OMA.R_oeis_a393030_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a393030

def H1 : Prop :=
  ∀ t : ℕ, 4600 < t → t ≤ 9200 → Set.ncard {r : ℕ | t^6 ≤ 8*r ∧ 8*r ≤ 7*t^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} ≤ t^5 / 257

def H2 : Prop :=
  ∀ t : ℕ, 9200 < t → Set.ncard {r : ℕ | t^6 ≤ 8*r ∧ 8*r ≤ 7*t^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} ≤ t^5 / 257

theorem main : H1 → H2 → OMA.R_oeis_a393030_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 9200
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a393030_R1_H2_R1_H2_R1_H2_R1_H2_R1
