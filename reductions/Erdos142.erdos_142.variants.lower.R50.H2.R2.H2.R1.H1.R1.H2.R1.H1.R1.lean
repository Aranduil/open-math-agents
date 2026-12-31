import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → ∃ C c e : ℝ, 0 < C ∧ 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N →
      C * exp (-c * (log N) ^ e) * N < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → ∃ C c e : ℝ, 0 < C ∧ 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N →
      C * exp (-c * (log N) ^ e) * N < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
