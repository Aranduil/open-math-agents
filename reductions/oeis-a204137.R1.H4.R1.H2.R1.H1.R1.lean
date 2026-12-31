import OMAReductions.R_oeis_a204137_R1_H4_R1_H2_R1

/-!
Bisect H1 band (0, 300] at m = 150.
-/

namespace OMA.R_oeis_a204137_R1_H4_R1_H2_R1_H1_R1

open OMA.S_oeis_a204137 (T Valid row rowList tab)

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → ¬ m.Prime → Odd m →
    (∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m) →
    ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m ∧
      ∀ q : ℕ, q < p → ¬ (q.Prime ∧ Valid (rowList n ++ [q]))

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ¬ m.Prime → Odd m →
    (∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m) →
    ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m ∧
      ∀ q : ℕ, q < p → ¬ (q.Prime ∧ Valid (rowList n ++ [q]))

theorem main : H1 → H2 → OMA.R_oeis_a204137_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 150
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a204137_R1_H4_R1_H2_R1_H1_R1
