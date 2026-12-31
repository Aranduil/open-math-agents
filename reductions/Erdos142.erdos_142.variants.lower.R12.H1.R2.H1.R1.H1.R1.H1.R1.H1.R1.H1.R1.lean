import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → k.Prime → 3 ≤ k → ∃ D : ℕ, ∀ᶠ s : ℕ in atTop,
    ∀ N : ℕ, 2 ^ (s ^ D) ≤ N → ∀ f : ℕ → Fin (2 ^ s),
      ∃ i, ¬ ({x : ℕ | x ∈ Finset.Icc 1 N ∧ f x = i} : Set ℕ).IsAPOfLengthFree k

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → k.Prime → 3 ≤ k → ∃ D : ℕ, ∀ᶠ s : ℕ in atTop,
    ∀ N : ℕ, 2 ^ (s ^ D) ≤ N → ∀ f : ℕ → Fin (2 ^ s),
      ∃ i, ¬ ({x : ℕ | x ∈ Finset.Icc 1 N ∧ f x = i} : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
