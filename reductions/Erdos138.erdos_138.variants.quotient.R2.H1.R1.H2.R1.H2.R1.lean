import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H2_R1

/-!
Refine H2 at B = 1200.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H2_R1_H2_R1

open Erdos138 Filter

def H1 : Prop :=
  ∀ B C : ℕ, 600 < B → B ≤ 1200 → 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

def H2 : Prop :=
  ∀ B C : ℕ, 1200 < B → 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 B C hlo
  by_cases h : B ≤ 1200
  · exact h1 B C hlo h
  · exact h2 B C (Nat.lt_of_not_ge h)

end OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H2_R1_H2_R1
