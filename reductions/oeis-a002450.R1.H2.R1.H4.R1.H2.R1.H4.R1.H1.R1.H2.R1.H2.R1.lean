import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] : List ℕ) →
    (0x447d636d4465635524694774436d607588a00080880080a0088008a0808000a05ffd771f7ff75f3e53ff37ff5f3f773fc0ea88fac6da88cac6aa48d28ee886daac0ea88fac6da88cac6aa48d28ee886da3ba21b6b03aa23eb1b6a232b1aa923428ee886dac0ea88fac6da88cac6aa48dfcdffd7cfddcfd7ff5dc7dffdd7cf94fa0088008a0808000a088a00080880080ebe7eee7ebffaee3effeebe7ca7fe6ffeffeebe7ca7fe6ffebe7eee7ebffaee3f9bffaf9fbb9faffebb8fbffbaf9f29febb8fbffbaf9f29ff9bffaf9fbb9faffb6a232b1aa9234a3ba21b6b03aa23eb1fdd7cf94ffcdffd7cfddcfd7ff5dc7dfc7dffdd7cf94ffcdffd7cfddcfd7ff5d450404000504450004044004050044007ff5dc7dffdd7cf94ffcdffd7cfddcfdcf94ffcdffd7cfddcfd7ff5dc7dffdd7 : ℕ).testBit (([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] : List ℕ) →
    (0x447d636d4465635524694774436d607588a00080880080a0088008a0808000a05ffd771f7ff75f3e53ff37ff5f3f773fc0ea88fac6da88cac6aa48d28ee886daac0ea88fac6da88cac6aa48d28ee886da3ba21b6b03aa23eb1b6a232b1aa923428ee886dac0ea88fac6da88cac6aa48dfcdffd7cfddcfd7ff5dc7dffdd7cf94fa0088008a0808000a088a00080880080ebe7eee7ebffaee3effeebe7ca7fe6ffeffeebe7ca7fe6ffebe7eee7ebffaee3f9bffaf9fbb9faffebb8fbffbaf9f29febb8fbffbaf9f29ff9bffaf9fbb9faffb6a232b1aa9234a3ba21b6b03aa23eb1fdd7cf94ffcdffd7cfddcfd7ff5dc7dfc7dffdd7cf94ffcdffd7cfddcfd7ff5d450404000504450004044004050044007ff5dc7dffdd7cf94ffcdffd7cfddcfdcf94ffcdffd7cfddcfd7ff5dc7dffdd7 : ℕ).testBit (([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
