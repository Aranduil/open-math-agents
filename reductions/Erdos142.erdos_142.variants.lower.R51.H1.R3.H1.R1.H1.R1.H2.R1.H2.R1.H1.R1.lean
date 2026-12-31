import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 →
    ∀ᶠ m : ℕ in atTop, ∀ c : ℕ → Fin ((m + 1) ^ 6),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 →
    ∀ᶠ m : ℕ in atTop, ∀ c : ℕ → Fin ((m + 1) ^ 6),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
