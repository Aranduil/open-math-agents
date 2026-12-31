import OMAReductions.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 3 → P ≤ p →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (k : ℤ) * ((p : ℤ) - (T.card : ℤ) ^ 2) ≤ (p : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 3 → P ≤ p →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (k : ℤ) * ((p : ℤ) - (T.card : ℤ) ^ 2) ≤ (p : ℤ)

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H2_R1_H2_R1_H1_R1
