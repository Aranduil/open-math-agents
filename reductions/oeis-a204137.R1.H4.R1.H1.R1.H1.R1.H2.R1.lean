import OMAReductions.R_oeis_a204137_R1_H4_R1_H1_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_oeis_a204137_R1_H4_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a204137 (T Valid row rowList tab)

def H1 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → ¬ m.Prime → Odd m → (∀ r : ℕ, 0 < r → T r 0 ≠ m) →
    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 300 → ¬ m.Prime → Odd m → (∀ r : ℕ, 0 < r → T r 0 ≠ m) →
    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m

theorem main : H1 → H2 → OMA.R_oeis_a204137_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 300
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a204137_R1_H4_R1_H1_R1_H1_R1_H2_R1
