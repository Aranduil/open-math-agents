import OMAReductions.R_Erdos241_erdos_241_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at k = 451.
-/

namespace OMA.R_Erdos241_erdos_241_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Filter Finset
open scoped Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 451 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N

def H2 : Prop :=
  ∀ k : ℕ, 451 < k → k ≤ 602 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 451
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos241_erdos_241_R2_H2_R1_H2_R1_H2_R1_H1_R1
