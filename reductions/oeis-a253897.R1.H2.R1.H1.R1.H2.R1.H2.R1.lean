import OMAReductions.R_oeis_a253897_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a253897_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a253897 OMA.R_oeis_a253897_R1 Finset

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → ((fun l => l ++ [next l])^[n] (List.range' 1 50)).Perm (List.range' 1 (n + 50)) →
    (n + 52).Prime → (n + 52) % 4 = 1 →
    ∃ k : ℕ, 0 < k ∧
      ((fun l => l ++ [next l])^[n + k] (List.range' 1 50)).Perm (List.range' 1 (n + k + 50))

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → ((fun l => l ++ [next l])^[n] (List.range' 1 50)).Perm (List.range' 1 (n + 50)) →
    (n + 52).Prime → (n + 52) % 4 = 1 →
    ∃ k : ℕ, 0 < k ∧
      ((fun l => l ++ [next l])^[n + k] (List.range' 1 50)).Perm (List.range' 1 (n + k + 50))

theorem main : H1 → H2 → OMA.R_oeis_a253897_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a253897_R1_H2_R1_H1_R1_H2_R1_H2_R1
