import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at K = 450.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 450 → ∃ k : ℕ, K ≤ k ∧ 4 ≤ k ∧ ∃ A : ℝ, 1 ≤ A ∧
    ∀ q : ℕ, 0 < q → ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 ⌈exp (A * (2 + log (q : ℝ)) ^ A)⌉₊ ∧
        c (a + i * d) = c a

def H2 : Prop :=
  ∀ K : ℕ, 450 < K → K ≤ 600 → ∃ k : ℕ, K ≤ k ∧ 4 ≤ k ∧ ∃ A : ℝ, 1 ≤ A ∧
    ∀ q : ℕ, 0 < q → ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 ⌈exp (A * (2 + log (q : ℝ)) ^ A)⌉₊ ∧
        c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 K hlo hhi
  by_cases h : K ≤ 450
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
