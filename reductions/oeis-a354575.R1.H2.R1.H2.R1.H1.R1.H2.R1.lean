import OMAReductions.R_oeis_a354575_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 20.
-/

namespace OMA.R_oeis_a354575_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a354575

def H1 : Prop :=
  ∀ m : ℕ, 10 < m → m ≤ 20 → m ≤ 20 → ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, m.Coprime (a (n + 1)) ∧ ∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K

def H2 : Prop :=
  ∀ m : ℕ, 20 < m → m ≤ 20 → ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, m.Coprime (a (n + 1)) ∧ ∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K

theorem main : H1 → H2 → OMA.R_oeis_a354575_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 20
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354575_R1_H2_R1_H2_R1_H1_R1_H2_R1
