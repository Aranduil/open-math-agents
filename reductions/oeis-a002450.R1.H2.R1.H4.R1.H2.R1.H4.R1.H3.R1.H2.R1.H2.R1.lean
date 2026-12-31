import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] : List ℕ) →
    (0xf3e53ff37ff5f3f773f5ffd771f7ff7535524694774436d6075447d636d44656fffffefbeffefffffefffedffffffeffc7dffdd7cf94ffcdffd7cfddcfd7ff5d22280020220020280220022820200028dc7dffdd7cf94ffcdffd7cfddcfd7ff5bfffffbfffb7ffffffbfffffffbefbff008a0808000a088a00080880080a0088fffb7ffffffbfffffffbefbffbfffffb5447d636d4465635524694774436d60729ff9bffaf9fbb9faffebb8fbffbaf9fb581d511f58db511958d5491a51dd10debe7ca7fe6ffebe7eee7ebffaee3effe20220020280220022820200028222800eee7ebffaee3effeebe7ca7fe6ffebe780080a0088008a0808000a088a0008083e53ff37ff5f3f773f5ffd771f7ff75f6d4465635524694774436d6075447d63fffffbefbffbfffffbfffb7ffffffbff : ℕ).testBit (([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] : List ℕ) →
    (0xf3e53ff37ff5f3f773f5ffd771f7ff7535524694774436d6075447d636d44656fffffefbeffefffffefffedffffffeffc7dffdd7cf94ffcdffd7cfddcfd7ff5d22280020220020280220022820200028dc7dffdd7cf94ffcdffd7cfddcfd7ff5bfffffbfffb7ffffffbfffffffbefbff008a0808000a088a00080880080a0088fffb7ffffffbfffffffbefbffbfffffb5447d636d4465635524694774436d60729ff9bffaf9fbb9faffebb8fbffbaf9fb581d511f58db511958d5491a51dd10debe7ca7fe6ffebe7eee7ebffaee3effe20220020280220022820200028222800eee7ebffaee3effeebe7ca7fe6ffebe780080a0088008a0808000a088a0008083e53ff37ff5f3f773f5ffd771f7ff75f6d4465635524694774436d6075447d63fffffbefbffbfffffbfffb7ffffffbff : ℕ).testBit (([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
