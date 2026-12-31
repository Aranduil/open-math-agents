import OMAReductions.R_oeis_a113918_R1_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at b = 453.
-/

namespace OMA.R_oeis_a113918_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a113918

def H1 : Prop :=
  ∀ b : ℕ, 302 < b → b ≤ 453 → ∃ B : ℕ, ∀ x ∈ Reach b, 0 ∈ b.digits (x^2) →
    ∀ y : ℕ, isChunk b x y → y ≤ B

def H2 : Prop :=
  ∀ b : ℕ, 453 < b → b ≤ 604 → ∃ B : ℕ, ∀ x ∈ Reach b, 0 ∈ b.digits (x^2) →
    ∀ y : ℕ, isChunk b x y → y ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a113918_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 b hlo hhi
  by_cases h : b ≤ 453
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a113918_R1_H2_R1_H2_R1_H1_R1
