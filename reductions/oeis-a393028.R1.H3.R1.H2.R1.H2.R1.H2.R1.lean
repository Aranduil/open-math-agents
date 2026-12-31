import OMAReductions.R_oeis_a393028_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at t = 1264.
-/

namespace OMA.R_oeis_a393028_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a393028

def H1 : Prop :=
  ∀ t : ℕ, 632 < t → t ≤ 1264 → ∀ j : ℕ, 1 ≤ j → j ≤ 22*t^12 →
    8 * j.divisors.card *
      Set.ncard {r : ℕ | 4*t^12 ≤ r ∧ r ≤ 64*t^12 ∧
        ¬ ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 5 ≤ p.2) ∧
          L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (L.map (fun p => p.1 ^ p.2)).sum = r} ≤ 15*t^12

def H2 : Prop :=
  ∀ t : ℕ, 1264 < t → ∀ j : ℕ, 1 ≤ j → j ≤ 22*t^12 →
    8 * j.divisors.card *
      Set.ncard {r : ℕ | 4*t^12 ≤ r ∧ r ≤ 64*t^12 ∧
        ¬ ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 5 ≤ p.2) ∧
          L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (L.map (fun p => p.1 ^ p.2)).sum = r} ≤ 15*t^12

theorem main : H1 → H2 → OMA.R_oeis_a393028_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 1264
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a393028_R1_H3_R1_H2_R1_H2_R1_H2_R1
