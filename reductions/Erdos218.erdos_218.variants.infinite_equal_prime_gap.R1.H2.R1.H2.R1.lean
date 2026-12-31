import OMAReductions.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1_H2_R1
import Mathlib

/-!
Threshold split for H2 of Erdos218.erdos_218.variants.infinite_equal_prime_gap.R1.H2.R1
at B = 19963. For B ≤ 19963 take k = 19963: 4192277, 4192283 and 4192289 are prime
(checked by norm_num). The leftover is the same statement for B > 19963.
-/

namespace OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 19963 → ∃ k : ℕ, B ≤ k ∧
    (210 * k + 47).Prime ∧ (210 * k + 53).Prime ∧ (210 * k + 59).Prime

def H2 : Prop :=
  ∀ B : ℕ, 19963 < B → ∃ k : ℕ, B ≤ k ∧
    (210 * k + 47).Prime ∧ (210 * k + 53).Prime ∧ (210 * k + 59).Prime

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨19963, hB, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1_H2_R1.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 19963 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1_H2_R1_H2_R1
