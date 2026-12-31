import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775] : List ℕ) →
    (0xdb511958d5491a51dd10db581d511f588d28ee886dac0ea88fac6da88cac6aa4cfd7ff5dc7dffdd7cf94ffcdffd7cfddd7cf94ffcdffd7cfddcfd7ff5dc7dffdff9bffaf9fbb9faffebb8fbffbaf9f2991a51dd10db581d511f58db511958d54fffbefbffbfffffbfffb7ffffffbffff080a0088008a0808000a088a000808805635524694774436d6075447d636d446b1b6a232b1aa9234a3ba21b6b03aa23e7cf94ffcdffd7cfddcfd7ff5dc7dffddffffbfffffffbefbffbfffffbfffb7ff6ffebe7eee7ebffaee3effeebe7ca7fea00080880080a0088008a0808000a0887d636d4465635524694774436d6075445447d636d4465635524694774436d607dac0ea88fac6da88cac6aa48d28ee886fbfffb7ffffffbfffffffbefbffbffff3f773f5ffd771f7ff75f3e53ff37ff5f : ℕ).testBit (([10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775] : List ℕ) →
    (0xdb511958d5491a51dd10db581d511f588d28ee886dac0ea88fac6da88cac6aa4cfd7ff5dc7dffdd7cf94ffcdffd7cfddd7cf94ffcdffd7cfddcfd7ff5dc7dffdff9bffaf9fbb9faffebb8fbffbaf9f2991a51dd10db581d511f58db511958d54fffbefbffbfffffbfffb7ffffffbffff080a0088008a0808000a088a000808805635524694774436d6075447d636d446b1b6a232b1aa9234a3ba21b6b03aa23e7cf94ffcdffd7cfddcfd7ff5dc7dffddffffbfffffffbefbffbfffffbfffb7ff6ffebe7eee7ebffaee3effeebe7ca7fea00080880080a0088008a0808000a0887d636d4465635524694774436d6075445447d636d4465635524694774436d607dac0ea88fac6da88cac6aa48d28ee886fbfffb7ffffffbfffffffbefbffbffff3f773f5ffd771f7ff75f3e53ff37ff5f : ℕ).testBit (([10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
