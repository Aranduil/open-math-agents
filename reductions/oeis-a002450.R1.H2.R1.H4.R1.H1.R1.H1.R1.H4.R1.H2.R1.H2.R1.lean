import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ) →
    (0xea88fac6da88cac6aa48d28ee886dac0dd10db581d511f58db511958d5491a513effeebe7ca7fe6ffebe7eee7ebffaeeffdd7cf94ffcdffd7cfddcfd7ff5dc7ddfffffdfffdbffffffdfffffffdf7dff234a3ba21b6b03aa23eb1b6a232b1aa981d511f58db511958d5491a51dd10db5a88fac6da88cac6aa48d28ee886dac0ea3ba21b6b03aa23eb1b6a232b1aa9234447d636d4465635524694774436d6075fffffffffffffffffffffffffdffffff51dd10db581d511f58db511958d5491aa232b1aa9234a3ba21b6b03aa23eb1b68008a0808000a088a00080880080a008694774436d6075447d636d4465635524ffffffffffffff7fffffffffffffffffcac6aa48d28ee886dac0ea88fac6da88 : ℕ).testBit (([18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ) →
    (0xea88fac6da88cac6aa48d28ee886dac0dd10db581d511f58db511958d5491a513effeebe7ca7fe6ffebe7eee7ebffaeeffdd7cf94ffcdffd7cfddcfd7ff5dc7ddfffffdfffdbffffffdfffffffdf7dff234a3ba21b6b03aa23eb1b6a232b1aa981d511f58db511958d5491a51dd10db5a88fac6da88cac6aa48d28ee886dac0ea3ba21b6b03aa23eb1b6a232b1aa9234447d636d4465635524694774436d6075fffffffffffffffffffffffffdffffff51dd10db581d511f58db511958d5491aa232b1aa9234a3ba21b6b03aa23eb1b68008a0808000a088a00080880080a008694774436d6075447d636d4465635524ffffffffffffff7fffffffffffffffffcac6aa48d28ee886dac0ea88fac6da88 : ℕ).testBit (([18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
