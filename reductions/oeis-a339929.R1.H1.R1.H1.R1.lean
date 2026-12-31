import OMAReductions.R_oeis_a339929_R1_H1_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_oeis_a339929_R1_H1_R1_H1_R1

open OMA.S_oeis_a339929

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ C : ℕ, ∀ n : ℕ, a n ≤ B → a (n + 1) ≤ C

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ C : ℕ, ∀ n : ℕ, a n ≤ B → a (n + 1) ≤ C

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1_H1_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a339929_R1_H1_R1_H1_R1
