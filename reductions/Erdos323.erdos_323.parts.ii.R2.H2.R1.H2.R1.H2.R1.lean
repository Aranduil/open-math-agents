import OMAReductions.R_Erdos323_erdos_323_parts_ii_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R1_H2_R1_H2_R1

open Filter
open scoped Asymptotics

def H1 : Prop :=
  ∀ k m : ℕ, 600 < k → k ≤ 1200 → 1 ≤ m → m < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ m ≤ C ^ k * Erdos323.f k m x ^ k

def H2 : Prop :=
  ∀ k m : ℕ, 1200 < k → 1 ≤ m → m < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ m ≤ C ^ k * Erdos323.f k m x ^ k

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k m hlo
  by_cases h : k ≤ 1200
  · exact h1 k m hlo h
  · exact h2 k m (Nat.lt_of_not_ge h)

end OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R1_H2_R1_H2_R1
