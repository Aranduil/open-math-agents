import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ) →
    (0x29ff9bffaf9fbb9faffebb8fbffbaf9fffffffffffffffeffffffffffffffffff5ffd771f7ff75f3e53ff37ff5f3f7737d636d4465635524694774436d6075441011001014011001141010001411140088008a0808000a088a00080880080a00e7ebffaee3effeebe7ca7fe6ffebe7eeffffffbefbffbfffffbfffb7ffffffbfffffffffffffffffffffffffffffbfff880080a0088008a0808000a088a00080c0ea88fac6da88cac6aa48d28ee886daffffbfffffffbefbffbfffffbfffb7ff002022002028022002282020002822287ff5f3f773f5ffd771f7ff75f3e53ff3ffffffffffffffffffffffffffffffffb9faffebb8fbffbaf9f29ff9bffaf9fb524694774436d6075447d636d446563550004044004050044004504040005044511958d5491a51dd10db581d511f58db : ℕ).testBit (([26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ) →
    (0x29ff9bffaf9fbb9faffebb8fbffbaf9fffffffffffffffeffffffffffffffffff5ffd771f7ff75f3e53ff37ff5f3f7737d636d4465635524694774436d6075441011001014011001141010001411140088008a0808000a088a00080880080a00e7ebffaee3effeebe7ca7fe6ffebe7eeffffffbefbffbfffffbfffb7ffffffbfffffffffffffffffffffffffffffbfff880080a0088008a0808000a088a00080c0ea88fac6da88cac6aa48d28ee886daffffbfffffffbefbffbfffffbfffb7ff002022002028022002282020002822287ff5f3f773f5ffd771f7ff75f3e53ff3ffffffffffffffffffffffffffffffffb9faffebb8fbffbaf9f29ff9bffaf9fb524694774436d6075447d636d446563550004044004050044004504040005044511958d5491a51dd10db581d511f58db : ℕ).testBit (([26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
