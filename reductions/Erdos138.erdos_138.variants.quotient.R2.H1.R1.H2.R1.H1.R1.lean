import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at B = 450.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H2_R1_H1_R1

open Erdos138 Filter

def H1 : Prop :=
  ∀ B C : ℕ, 300 < B → B ≤ 450 → 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

def H2 : Prop :=
  ∀ B C : ℕ, 450 < B → B ≤ 600 → 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 B C hlo hhi
  by_cases h : B ≤ 450
  · exact h1 B C hlo h
  · exact h2 B C (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H2_R1_H1_R1
