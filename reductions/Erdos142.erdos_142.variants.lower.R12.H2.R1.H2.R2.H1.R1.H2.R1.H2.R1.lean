import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ¬ Nat.Prime k → ∀ᶠ m : ℕ in atTop,
    ∀ r : ℕ, r < m ^ 3 → ∀ c : ZMod (4 * 2 ^ m + 1) → Fin r,
      ∃ i, ¬ {x | c x = i}.IsAPOfLengthFree k

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ¬ Nat.Prime k → ∀ᶠ m : ℕ in atTop,
    ∀ r : ℕ, r < m ^ 3 → ∀ c : ZMod (4 * 2 ^ m + 1) → Fin r,
      ∃ i, ¬ {x | c x = i}.IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
