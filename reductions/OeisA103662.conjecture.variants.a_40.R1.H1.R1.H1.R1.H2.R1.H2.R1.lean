import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_OeisA103662_conjecture_variants_a_40_R1 (zero_mem_digits_of_div_mod_zero)

def H1 : Prop :=
  ∀ k s : ℕ, 600 < k → k ≤ 1200 → 1024 ≤ k → ¬ 5 ∣ k →
    s < 10 ^ 229 → 2 ^ 229 ∣ s →
    s ≡ 2 ^ (40 * (k % 5 ^ 227)) [MOD 5 ^ 229] →
    (∀ i < 229, (s / 10 ^ i) % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (2 ^ (40 * k))

def H2 : Prop :=
  ∀ k s : ℕ, 1200 < k → 1024 ≤ k → ¬ 5 ∣ k →
    s < 10 ^ 229 → 2 ^ 229 ∣ s →
    s ≡ 2 ^ (40 * (k % 5 ^ 227)) [MOD 5 ^ 229] →
    (∀ i < 229, (s / 10 ^ i) % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (2 ^ (40 * k))

theorem main : H1 → H2 → OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k s hlo
  by_cases h : k ≤ 1200
  · exact h1 k s hlo h
  · exact h2 k s (Nat.lt_of_not_ge h)

end OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1_H2_R1_H2_R1
