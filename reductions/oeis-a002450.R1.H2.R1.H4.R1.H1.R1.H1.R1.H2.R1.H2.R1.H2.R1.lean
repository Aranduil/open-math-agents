import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ) →
    (0xff7fffffff7df7ff7fffff7fff6ffffffaee3effeebe7ca7fe6ffebe7eee7ebf200202802200228202000282228002029faffebb8fbffbaf9f29ff9bffaf9fbb0080880080a0088008a0808000a088a07ff5dc7dffdd7cf94ffcdffd7cfddcfd03aa23eb1b6a232b1aa9234a3ba21b6bfffdfffdbffffffdfffffffdf7dffdfffffefffffffefbeffefffffefffedfffac0ea88fac6da88cac6aa48d28ee886da0088008a0808000a088a00080880080df7dffdfffffdfffdbffffffdfffffff40010110010140110011410100014111ebe7ca7fe6ffebe7eee7ebffaee3effe5ffd771f7ff75f3e53ff37ff5f3f773ff7fff6fffffff7fffffff7df7ff7fffffdfffffffdf7dffdfffffdfffdbfffff22800202200202802200228202000282 : ℕ).testBit (([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ) →
    (0xff7fffffff7df7ff7fffff7fff6ffffffaee3effeebe7ca7fe6ffebe7eee7ebf200202802200228202000282228002029faffebb8fbffbaf9f29ff9bffaf9fbb0080880080a0088008a0808000a088a07ff5dc7dffdd7cf94ffcdffd7cfddcfd03aa23eb1b6a232b1aa9234a3ba21b6bfffdfffdbffffffdfffffffdf7dffdfffffefffffffefbeffefffffefffedfffac0ea88fac6da88cac6aa48d28ee886da0088008a0808000a088a00080880080df7dffdfffffdfffdbffffffdfffffff40010110010140110011410100014111ebe7ca7fe6ffebe7eee7ebffaee3effe5ffd771f7ff75f3e53ff37ff5f3f773ff7fff6fffffff7fffffff7df7ff7fffffdfffffffdf7dffdfffffdfffdbfffff22800202200202802200228202000282 : ℕ).testBit (([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
