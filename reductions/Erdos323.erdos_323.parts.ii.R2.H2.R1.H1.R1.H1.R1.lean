import OMAReductions.R_Erdos323_erdos_323_parts_ii_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R1_H1_R1_H1_R1

open Filter
open scoped Asymptotics

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 75 → 1 ≤ m → m < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ m ≤ C ^ k * Erdos323.f k m x ^ k

def H2 : Prop :=
  ∀ k m : ℕ, 75 < k → k ≤ 150 → 1 ≤ m → m < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ m ≤ C ^ k * Erdos323.f k m x ^ k

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k m hhi
  by_cases h : k ≤ 75
  · exact h1 k m h
  · exact h2 k m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R1_H1_R1_H1_R1
