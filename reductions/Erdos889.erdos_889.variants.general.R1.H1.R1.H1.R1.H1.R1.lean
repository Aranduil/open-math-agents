import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1

/-!
Bisect H1 at M = 150.
-/

namespace OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1_H1_R1

open Filter
open scoped BigOperators ENat

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 150 → ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ,
    K * (M + 1) < ((n + K).choose K).primeFactors.card

def H2 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ,
    K * (M + 1) < ((n + K).choose K).primeFactors.card

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 150
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1_H1_R1
