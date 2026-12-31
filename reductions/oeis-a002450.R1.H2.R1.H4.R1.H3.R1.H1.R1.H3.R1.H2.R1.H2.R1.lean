import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] : List ℕ) →
    (0x8000a088a00080880080a0088008a080ffffffffffffffffffffffffffffffff7dffdd7cf94ffcdffd7cfddcfd7ff5dc6aa48d28ee886dac0ea88fac6da88cace7ebffaee3effeebe7ca7fe6ffebe7ee8fac6da88cac6aa48d28ee886dac0ea8dd10db581d511f58db511958d5491a5103aa23eb1b6a232b1aa9234a3ba21b6bf3f773f5ffd771f7ff75f3e53ff37ff5ac6aa48d28ee886dac0ea88fac6da88cff75f3e53ff37ff5f3f773f5ffd771f748d28ee886dac0ea88fac6da88cac6aaebe7ca7fe6ffebe7eee7ebffaee3effe000a088a00080880080a0088008a0808771f7ff75f3e53ff37ff5f3f773f5ffda3ba21b6b03aa23eb1b6a232b1aa9234effeebe7ca7fe6ffebe7eee7ebffaee3fefffedffffffefffffffefbeffeffffe7ca7fe6ffebe7eee7ebffaee3effeeb : ℕ).testBit (([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] : List ℕ) →
    (0x8000a088a00080880080a0088008a080ffffffffffffffffffffffffffffffff7dffdd7cf94ffcdffd7cfddcfd7ff5dc6aa48d28ee886dac0ea88fac6da88cace7ebffaee3effeebe7ca7fe6ffebe7ee8fac6da88cac6aa48d28ee886dac0ea8dd10db581d511f58db511958d5491a5103aa23eb1b6a232b1aa9234a3ba21b6bf3f773f5ffd771f7ff75f3e53ff37ff5ac6aa48d28ee886dac0ea88fac6da88cff75f3e53ff37ff5f3f773f5ffd771f748d28ee886dac0ea88fac6da88cac6aaebe7ca7fe6ffebe7eee7ebffaee3effe000a088a00080880080a0088008a0808771f7ff75f3e53ff37ff5f3f773f5ffda3ba21b6b03aa23eb1b6a232b1aa9234effeebe7ca7fe6ffebe7eee7ebffaee3fefffedffffffefffffffefbeffeffffe7ca7fe6ffebe7eee7ebffaee3effeeb : ℕ).testBit (([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
