import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ) →
    (0x9faffebb8fbffbaf9f29ff9bffaf9fbb774436d6075447d636d4465635524694f5dc7dffdd7cf94ffcdffd7cfddcfd7f7ebffaee3effeebe7ca7fe6ffebe7eee3f5ffd771f7ff75f3e53ff37ff5f3f773e53ff37ff5f3f773f5ffd771f7ff75fa7fe6ffebe7eee7ebffaee3effeebe7c000282228002022002028022002282028db511958d5491a51dd10db581d511f5405004400450404000504450004044008ee886dac0ea88fac6da88cac6aa48d2d636d4465635524694774436d6075447fdfffffdfffdbffffffdfffffffdf7dfc6aa48d28ee886dac0ea88fac6da88ca4ffcdffd7cfddcfd7ff5dc7dffdd7cf90808000a088a00080880080a0088008aeffeebe7ca7fe6ffebe7eee7ebffaee3fd7ff5dc7dffdd7cf94ffcdffd7cfddcbffbfffffbfffb7ffffffbfffffffbef : ℕ).testBit (([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ) →
    (0x9faffebb8fbffbaf9f29ff9bffaf9fbb774436d6075447d636d4465635524694f5dc7dffdd7cf94ffcdffd7cfddcfd7f7ebffaee3effeebe7ca7fe6ffebe7eee3f5ffd771f7ff75f3e53ff37ff5f3f773e53ff37ff5f3f773f5ffd771f7ff75fa7fe6ffebe7eee7ebffaee3effeebe7c000282228002022002028022002282028db511958d5491a51dd10db581d511f5405004400450404000504450004044008ee886dac0ea88fac6da88cac6aa48d2d636d4465635524694774436d6075447fdfffffdfffdbffffffdfffffffdf7dfc6aa48d28ee886dac0ea88fac6da88ca4ffcdffd7cfddcfd7ff5dc7dffdd7cf90808000a088a00080880080a0088008aeffeebe7ca7fe6ffebe7eee7ebffaee3fd7ff5dc7dffdd7cf94ffcdffd7cfddcbffbfffffbfffb7ffffffbfffffffbef : ℕ).testBit (([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
