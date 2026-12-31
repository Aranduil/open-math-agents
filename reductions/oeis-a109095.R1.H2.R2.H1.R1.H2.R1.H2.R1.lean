import OMAReductions.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at N = 1200.
-/

namespace OMA.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ N a : ℕ, 600 < N → N ≤ 1200 → 6 ≤ a → a + 2 ≤ N →
    4 * a.factorial + 1 = (2 * N - 1) ^ 2 →
    ∃ x : ℕ, N = x.factorial

def H2 : Prop :=
  ∀ N a : ℕ, 1200 < N → 6 ≤ a → a + 2 ≤ N →
    4 * a.factorial + 1 = (2 * N - 1) ^ 2 →
    ∃ x : ℕ, N = x.factorial

theorem main : H1 → H2 → OMA.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 N a hlo
  by_cases h : N ≤ 1200
  · exact h1 N a hlo h
  · exact h2 N a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1_H2_R1
