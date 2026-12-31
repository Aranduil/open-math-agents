import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671] : List ℕ) →
    (0xfffffefffffffffffffffffffffffffffdfffffffdf7dffdfffffdfffdbfffff1f7ff75f3e53ff37ff5f3f773f5ffd7714101000141114001011001014011001fdd7cf94ffcdffd7cfddcfd7ff5dc7df3aa23eb1b6a232b1aa9234a3ba21b6b0fbfffffffbefbffbfffffbfffb7fffff465635524694774436d6075447d636d46075447d636d4465635524694774436d773f5ffd771f7ff75f3e53ff37ff5f3f020280220022820200028222800202206075447d636d4465635524694774436d94774436d6075447d636d4465635524624694774436d6075447d636d44656355fffffffefbeffefffffefffedffffffefbfffffbfffb7ffffffbfffffffbefbf58d5491a51dd10db581d511f58db5119ee7ebffaee3effeebe7ca7fe6ffebe7ecdffd7cfddcfd7ff5dc7dffdd7cf94ff : ℕ).testBit (([14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671] : List ℕ) →
    (0xfffffefffffffffffffffffffffffffffdfffffffdf7dffdfffffdfffdbfffff1f7ff75f3e53ff37ff5f3f773f5ffd7714101000141114001011001014011001fdd7cf94ffcdffd7cfddcfd7ff5dc7df3aa23eb1b6a232b1aa9234a3ba21b6b0fbfffffffbefbffbfffffbfffb7fffff465635524694774436d6075447d636d46075447d636d4465635524694774436d773f5ffd771f7ff75f3e53ff37ff5f3f020280220022820200028222800202206075447d636d4465635524694774436d94774436d6075447d636d4465635524624694774436d6075447d636d44656355fffffffefbeffefffffefffedffffffefbfffffbfffb7ffffffbfffffffbefbf58d5491a51dd10db581d511f58db5119ee7ebffaee3effeebe7ca7fe6ffebe7ecdffd7cfddcfd7ff5dc7dffdd7cf94ff : ℕ).testBit (([14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
