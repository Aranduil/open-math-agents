import OMAReductions.R_oeis_a263319_R1_H3_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a263319_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a263319

def H1 : Prop :=
  ∀ m n : ℕ, 600 < m → m ≤ 1200 → 0 < m → 0 < n →
    Nat.totient (m ^ 2) * Nat.primeCounting (m ^ 2) =
      Nat.totient (n ^ 2) * Nat.primeCounting (n ^ 2) → m = n

def H2 : Prop :=
  ∀ m n : ℕ, 1200 < m → 0 < m → 0 < n →
    Nat.totient (m ^ 2) * Nat.primeCounting (m ^ 2) =
      Nat.totient (n ^ 2) * Nat.primeCounting (n ^ 2) → m = n

theorem main : H1 → H2 → OMA.R_oeis_a263319_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 1200
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a263319_R1_H3_R1_H2_R1_H2_R1
