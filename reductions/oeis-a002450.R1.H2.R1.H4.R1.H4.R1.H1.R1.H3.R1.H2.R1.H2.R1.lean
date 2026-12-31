import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] : List ℕ) →
    (0x491a51dd10db581d511f58db511958d5bb9faffebb8fbffbaf9f29ff9bffaf9ffbfffffffbefbffbfffffbfffb7fffff75f3e53ff37ff5f3f773f5ffd771f7ffaa9234a3ba21b6b03aa23eb1b6a232b136d4465635524694774436d6075447d6ffffffffff7fffffffffffffffffffff8fac6da88cac6aa48d28ee886dac0ea8ffefffedffffffefffffffefbeffefff1b6a232b1aa9234a3ba21b6b03aa23ebffffffffffffffffffffffffffffeffffffbfffffffbefbffbfffffbfffb7fff86dac0ea88fac6da88cac6aa48d28ee81010001411140010110010140110011424694774436d6075447d636d44656355491a51dd10db581d511f58db511958d5447d636d4465635524694774436d6075fffff7fffffff7df7ff7fffff7fff6ff58d5491a51dd10db581d511f58db5119 : ℕ).testBit (([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] : List ℕ) →
    (0x491a51dd10db581d511f58db511958d5bb9faffebb8fbffbaf9f29ff9bffaf9ffbfffffffbefbffbfffffbfffb7fffff75f3e53ff37ff5f3f773f5ffd771f7ffaa9234a3ba21b6b03aa23eb1b6a232b136d4465635524694774436d6075447d6ffffffffff7fffffffffffffffffffff8fac6da88cac6aa48d28ee886dac0ea8ffefffedffffffefffffffefbeffefff1b6a232b1aa9234a3ba21b6b03aa23ebffffffffffffffffffffffffffffeffffffbfffffffbefbffbfffffbfffb7fff86dac0ea88fac6da88cac6aa48d28ee81010001411140010110010140110011424694774436d6075447d636d44656355491a51dd10db581d511f58db511958d5447d636d4465635524694774436d6075fffff7fffffff7df7ff7fffff7fff6ff58d5491a51dd10db581d511f58db5119 : ℕ).testBit (([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
