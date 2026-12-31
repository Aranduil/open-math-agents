import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H1_R1

/-!
Bisect H1 at B = 75.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H1_R1_H1_R1

open Erdos138 Filter

def H1 : Prop :=
  ∀ B C : ℕ, B ≤ 75 → 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

def H2 : Prop :=
  ∀ B C : ℕ, 75 < B → B ≤ 150 → 0 < B → ∀ᶠ k : ℕ in atTop, C * B ^ k < W k

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 B C hhi
  by_cases h : B ≤ 75
  · exact h1 B C h
  · exact h2 B C (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos138_erdos_138_variants_quotient_R2_H1_R1_H1_R1_H1_R1
