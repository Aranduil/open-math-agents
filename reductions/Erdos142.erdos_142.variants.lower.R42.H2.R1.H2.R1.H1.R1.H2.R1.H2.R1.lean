import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1216.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

def H1 : Prop :=
  ∀ k : ℕ, 608 < k → k ≤ 1216 → ∃ C : ℕ, ∀ t N : ℕ, 2 ≤ t →
    2 ^ ((Nat.log 2 t + 2) ^ C) ≤ N → t * r k N < N

def H2 : Prop :=
  ∀ k : ℕ, 1216 < k → ∃ C : ℕ, ∀ t N : ℕ, 2 ≤ t →
    2 ^ ((Nat.log 2 t + 2) ^ C) ≤ N → t * r k N < N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1216
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
