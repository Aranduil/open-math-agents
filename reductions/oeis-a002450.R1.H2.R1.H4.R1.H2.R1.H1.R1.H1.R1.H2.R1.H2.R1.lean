import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] : List ℕ) →
    (0x6d6075447d636d4465635524694774434a3ba21b6b03aa23eb1b6a232b1aa923f5ffd771f7ff75f3e53ff37ff5f3f77320020280220022820200028222800202fd7cfddcfd7ff5dc7dffdd7cf94ffcdffddcfd7ff5dc7dffdd7cf94ffcdffd7cbe7eee7ebffaee3effeebe7ca7fe6ffe8db511958d5491a51dd10db581d511f5f3e53ff37ff5f3f773f5ffd771f7ff75ffff7fff6fffffff7fffffff7df7ff7f21b6b03aa23eb1b6a232b1aa9234a3ba886dac0ea88fac6da88cac6aa48d28eeffdfffffdfffdbffffffdfffffffdf7dffffdfffffffdf7dffdfffffdfffdbffeebe7ca7fe6ffebe7eee7ebffaee3eff771f7ff75f3e53ff37ff5f3f773f5ffde886dac0ea88fac6da88cac6aa48d28e74436d6075447d636d44656355246947f773f5ffd771f7ff75f3e53ff37ff5f3 : ℕ).testBit (([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] : List ℕ) →
    (0x6d6075447d636d4465635524694774434a3ba21b6b03aa23eb1b6a232b1aa923f5ffd771f7ff75f3e53ff37ff5f3f77320020280220022820200028222800202fd7cfddcfd7ff5dc7dffdd7cf94ffcdffddcfd7ff5dc7dffdd7cf94ffcdffd7cbe7eee7ebffaee3effeebe7ca7fe6ffe8db511958d5491a51dd10db581d511f5f3e53ff37ff5f3f773f5ffd771f7ff75ffff7fff6fffffff7fffffff7df7ff7f21b6b03aa23eb1b6a232b1aa9234a3ba886dac0ea88fac6da88cac6aa48d28eeffdfffffdfffdbffffffdfffffffdf7dffffdfffffffdf7dffdfffffdfffdbffeebe7ca7fe6ffebe7eee7ebffaee3eff771f7ff75f3e53ff37ff5f3f773f5ffde886dac0ea88fac6da88cac6aa48d28e74436d6075447d636d44656355246947f773f5ffd771f7ff75f3e53ff37ff5f3 : ℕ).testBit (([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
