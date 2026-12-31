import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] : List ℕ) →
    (0x228202000282228002022002028022dffdd7cf94ffcdffd7cfddcfd7ff5dc7dd10db581d511f58db511958d5491a51d771f7ff75f3e53ff37ff5f3f773f5ff74436d6075447d636d4465635524694744004504040005044500040440040500774436d6075447d636d4465635524694fffffdfffffffdf7dffdfffffdfffdbfffd7cfddcfd7ff5dc7dffdd7cf94ffcd48d28ee886dac0ea88fac6da88cac6aaf7dffdfffffdfffdbffffffdfffffffdb1aa9234a3ba21b6b03aa23eb1b6a232fffffdffffffffffffffffffffffffff773f5ffd771f7ff75f3e53ff37ff5f3fb1aa9234a3ba21b6b03aa23eb1b6a232d7ff5dc7dffdd7cf94ffcdffd7cfddcffbefbffbfffffbfffb7ffffffbffffff802200228202000282228002022002025dc7dffdd7cf94ffcdffd7cfddcfd7ff : ℕ).testBit (([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] : List ℕ) →
    (0x228202000282228002022002028022dffdd7cf94ffcdffd7cfddcfd7ff5dc7dd10db581d511f58db511958d5491a51d771f7ff75f3e53ff37ff5f3f773f5ff74436d6075447d636d4465635524694744004504040005044500040440040500774436d6075447d636d4465635524694fffffdfffffffdf7dffdfffffdfffdbfffd7cfddcfd7ff5dc7dffdd7cf94ffcd48d28ee886dac0ea88fac6da88cac6aaf7dffdfffffdfffdbffffffdfffffffdb1aa9234a3ba21b6b03aa23eb1b6a232fffffdffffffffffffffffffffffffff773f5ffd771f7ff75f3e53ff37ff5f3fb1aa9234a3ba21b6b03aa23eb1b6a232d7ff5dc7dffdd7cf94ffcdffd7cfddcffbefbffbfffffbfffb7ffffffbffffff802200228202000282228002022002025dc7dffdd7cf94ffcdffd7cfddcfd7ff : ℕ).testBit (([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
