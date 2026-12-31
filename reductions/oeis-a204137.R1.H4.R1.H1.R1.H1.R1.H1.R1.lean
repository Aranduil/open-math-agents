import OMAReductions.R_oeis_a204137_R1_H4_R1_H1_R1_H1_R1

/-!
Bisect H1 band (0, 150] at m = 75.
-/

namespace OMA.R_oeis_a204137_R1_H4_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a204137 (T Valid row rowList tab)

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 75 → ¬ m.Prime → Odd m → (∀ r : ℕ, 0 < r → T r 0 ≠ m) →
    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m

def H2 : Prop :=
  ∀ m : ℕ, 75 < m → m ≤ 150 → ¬ m.Prime → Odd m → (∀ r : ℕ, 0 < r → T r 0 ≠ m) →
    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧
      Valid (rowList n ++ [p]) ∧
      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m

theorem main : H1 → H2 → OMA.R_oeis_a204137_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 75
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a204137_R1_H4_R1_H1_R1_H1_R1_H1_R1
