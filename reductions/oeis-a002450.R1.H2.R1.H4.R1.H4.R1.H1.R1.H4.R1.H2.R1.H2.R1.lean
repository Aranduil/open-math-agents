import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ) →
    (0x10140110011410100014111400101100befbffbfffffbfffb7ffffffbfffffffffffffffffffffffffffffffffffffffb511958d5491a51dd10db581d511f58dffbfffffbfffb7ffffffbfffffffbefb36d4465635524694774436d6075447d6f7ff75f3e53ff37ff5f3f773f5ffd771faf9fbb9faffebb8fbffbaf9f29ff9bfffffffbfffffffbefbffbfffffbfffb7e3effeebe7ca7fe6ffebe7eee7ebffae1f58db511958d5491a51dd10db581d51fefffffffefbeffefffffefffedfffff10db581d511f58db511958d5491a51dd4450004044004050044004504040005000450404000504450004044004050044efffffffffffffffffffffffffffffffb8fbffbaf9f29ff9bffaf9fbb9faffeb4774436d6075447d636d446563552469 : ℕ).testBit (([31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ) →
    (0x10140110011410100014111400101100befbffbfffffbfffb7ffffffbfffffffffffffffffffffffffffffffffffffffb511958d5491a51dd10db581d511f58dffbfffffbfffb7ffffffbfffffffbefb36d4465635524694774436d6075447d6f7ff75f3e53ff37ff5f3f773f5ffd771faf9fbb9faffebb8fbffbaf9f29ff9bfffffffbfffffffbefbffbfffffbfffb7e3effeebe7ca7fe6ffebe7eee7ebffae1f58db511958d5491a51dd10db581d51fefffffffefbeffefffffefffedfffff10db581d511f58db511958d5491a51dd4450004044004050044004504040005000450404000504450004044004050044efffffffffffffffffffffffffffffffb8fbffbaf9f29ff9bffaf9fbb9faffeb4774436d6075447d636d446563552469 : ℕ).testBit (([31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
