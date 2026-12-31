import OMAReductions.R_oeis_a354575_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (0, 10] at m = 5.
-/

namespace OMA.R_oeis_a354575_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a354575

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 5 → ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, m.Coprime (a (n + 1)) ∧ ∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K

def H2 : Prop :=
  ∀ m : ℕ, 5 < m → m ≤ 10 → ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, m.Coprime (a (n + 1)) ∧ ∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K

theorem main : H1 → H2 → OMA.R_oeis_a354575_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 5
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a354575_R1_H2_R1_H2_R1_H1_R1_H1_R1
