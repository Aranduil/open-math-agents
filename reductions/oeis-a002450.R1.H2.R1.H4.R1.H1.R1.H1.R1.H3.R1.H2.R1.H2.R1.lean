import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] : List ℕ) →
    (0xffdfffffffffffffffffffffffffffff71f7ff75f3e53ff37ff5f3f773f5ffd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7dd7cf94ffcdffd7cfddcfd7ff5dc7dff1a51dd10db581d511f58db511958d5490ea88fac6da88cac6aa48d28ee886dac03aa23eb1b6a232b1aa9234a3ba21b6bfe6ffebe7eee7ebffaee3effeebe7ca735524694774436d6075447d636d446567fffffffffffffffffffffffffffffff808000a088a00080880080a0088008a05ffd771f7ff75f3e53ff37ff5f3f773f44500040440040500440045040400050636d4465635524694774436d6075447df5f3f773f5ffd771f7ff75f3e53ff37fa7fe6ffebe7eee7ebffaee3effeebe7c5635524694774436d6075447d636d446 : ℕ).testBit (([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] : List ℕ) →
    (0xffdfffffffffffffffffffffffffffff71f7ff75f3e53ff37ff5f3f773f5ffd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7dd7cf94ffcdffd7cfddcfd7ff5dc7dff1a51dd10db581d511f58db511958d5490ea88fac6da88cac6aa48d28ee886dac03aa23eb1b6a232b1aa9234a3ba21b6bfe6ffebe7eee7ebffaee3effeebe7ca735524694774436d6075447d636d446567fffffffffffffffffffffffffffffff808000a088a00080880080a0088008a05ffd771f7ff75f3e53ff37ff5f3f773f44500040440040500440045040400050636d4465635524694774436d6075447df5f3f773f5ffd771f7ff75f3e53ff37fa7fe6ffebe7eee7ebffaee3effeebe7c5635524694774436d6075447d636d446 : ℕ).testBit (([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
