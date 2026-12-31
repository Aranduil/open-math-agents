import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 →
    ∀ᶠ m : ℕ in atTop, ∀ c : ℕ → Fin ((m + 1) ^ 6),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 →
    ∀ᶠ m : ℕ in atTop, ∀ c : ℕ → Fin ((m + 1) ^ 6),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
