import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495] : List ℕ) →
    (0xfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffac0ea88fac6da88cac6aa48d28ee886d0020220020280220022820200028222801100114101000141114001011001014f773f5ffd771f7ff75f3e53ff37ff5f321b6b03aa23eb1b6a232b1aa9234a3baffffffffffffffffffffffffffffffffddcfd7ff5dc7dffdd7cf94ffcdffd7cfeee7ebffaee3effeebe7ca7fe6ffebe7ebe7ca7fe6ffebe7eee7ebffaee3effee6ffebe7eee7ebffaee3effeebe7ca7f2002282020002822280020220020280214111400101100101401100114101000dac0ea88fac6da88cac6aa48d28ee8861a51dd10db581d511f58db511958d549fdd7cf94ffcdffd7cfddcfd7ff5dc7dffaee3effeebe7ca7fe6ffebe7eee7ebf20020280220022820200028222800202 : ℕ).testBit (([104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495] : List ℕ) →
    (0xfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffac0ea88fac6da88cac6aa48d28ee886d0020220020280220022820200028222801100114101000141114001011001014f773f5ffd771f7ff75f3e53ff37ff5f321b6b03aa23eb1b6a232b1aa9234a3baffffffffffffffffffffffffffffffffddcfd7ff5dc7dffdd7cf94ffcdffd7cfeee7ebffaee3effeebe7ca7fe6ffebe7ebe7ca7fe6ffebe7eee7ebffaee3effee6ffebe7eee7ebffaee3effeebe7ca7f2002282020002822280020220020280214111400101100101401100114101000dac0ea88fac6da88cac6aa48d28ee8861a51dd10db581d511f58db511958d549fdd7cf94ffcdffd7cfddcfd7ff5dc7dffaee3effeebe7ca7fe6ffebe7eee7ebf20020280220022820200028222800202 : ℕ).testBit (([104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
