import OMAReductions.R_oeis_a113918_R1_H2_R1_H2_R1

/-!
Refine H2 at b = 1208.
-/

namespace OMA.R_oeis_a113918_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a113918

def H1 : Prop :=
  ∀ b : ℕ, 604 < b → b ≤ 1208 → ∃ B : ℕ, ∀ x ∈ Reach b, 0 ∈ b.digits (x^2) →
    ∀ y : ℕ, isChunk b x y → y ≤ B

def H2 : Prop :=
  ∀ b : ℕ, 1208 < b → ∃ B : ℕ, ∀ x ∈ Reach b, 0 ∈ b.digits (x^2) →
    ∀ y : ℕ, isChunk b x y → y ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a113918_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 1208
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a113918_R1_H2_R1_H2_R1_H2_R1
