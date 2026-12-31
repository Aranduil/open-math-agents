import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] : List ℕ) →
    (0xaa48d28ee886dac0ea88fac6da88cac6bffbaf9f29ff9bffaf9fbb9faffebb8fffffbefbffbfffffbfffb7ffffffbfff020002822280020220020280220022825524694774436d6075447d636d446563f5dc7dffdd7cf94ffcdffd7cfddcfd7f1f7ff75f3e53ff37ff5f3f773f5ffd77450004044004050044004504040005047cf94ffcdffd7cfddcfd7ff5dc7dffddfffffff7df7ff7fffff7fff6fffffff711f58db511958d5491a51dd10db581d5fffefbeffefffffefffedffffffefffff9f29ff9bffaf9fbb9faffebb8fbffba0880080a0088008a0808000a088a0008511958d5491a51dd10db581d511f58db0044004504040005044500040440040575f3e53ff37ff5f3f773f5ffd771f7ffd636d4465635524694774436d6075447ffffffffffffffffffffffffffff7fff : ℕ).testBit (([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] : List ℕ) →
    (0xaa48d28ee886dac0ea88fac6da88cac6bffbaf9f29ff9bffaf9fbb9faffebb8fffffbefbffbfffffbfffb7ffffffbfff020002822280020220020280220022825524694774436d6075447d636d446563f5dc7dffdd7cf94ffcdffd7cfddcfd7f1f7ff75f3e53ff37ff5f3f773f5ffd77450004044004050044004504040005047cf94ffcdffd7cfddcfd7ff5dc7dffddfffffff7df7ff7fffff7fff6fffffff711f58db511958d5491a51dd10db581d5fffefbeffefffffefffedffffffefffff9f29ff9bffaf9fbb9faffebb8fbffba0880080a0088008a0808000a088a0008511958d5491a51dd10db581d511f58db0044004504040005044500040440040575f3e53ff37ff5f3f773f5ffd771f7ffd636d4465635524694774436d6075447ffffffffffffffffffffffffffff7fff : ℕ).testBit (([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
