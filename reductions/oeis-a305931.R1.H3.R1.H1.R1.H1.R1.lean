import OMAReductions.R_oeis_a305931_R1_H3_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a305931_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → {k : ℕ | (Nat.digits 10 (3 ^ k)).count 0 = n}.Finite

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → {k : ℕ | (Nat.digits 10 (3 ^ k)).count 0 = n}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a305931_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a305931_R1_H3_R1_H1_R1_H1_R1
