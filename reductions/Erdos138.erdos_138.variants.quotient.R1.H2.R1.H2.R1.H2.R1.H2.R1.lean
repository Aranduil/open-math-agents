import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 1208.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 604 < r → r ≤ 1208 → ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
    ∃ c' : Finset.Icc 1 (2 ^ r * Erdos138.W k) → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1)

def H2 : Prop :=
  ∀ r : ℕ, 1208 < r → ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
    ∃ c' : Finset.Icc 1 (2 ^ r * Erdos138.W k) → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1208
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1_H2_R1_H2_R1_H2_R1
