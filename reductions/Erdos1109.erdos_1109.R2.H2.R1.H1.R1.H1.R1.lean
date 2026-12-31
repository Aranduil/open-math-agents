import OMAReductions.R_Erdos1109_erdos_1109_R2_H2_R1_H1_R1

/-!
Bisect H1 band (0, 5] at k = 2.
-/

namespace OMA.R_Erdos1109_erdos_1109_R2_H2_R1_H1_R1_H1_R1

open Filter Asymptotics
open scoped Pointwise

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 2 → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N

def H2 : Prop :=
  ∀ k : ℕ, 2 < k → k ≤ 5 → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 2
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1109_erdos_1109_R2_H2_R1_H1_R1_H1_R1
