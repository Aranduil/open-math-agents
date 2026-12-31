import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 131072 ∈ ([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] : List ℕ) →
    (0xf5dc7dffdd7cf94ffcdffd7cfddcfd7f7ca7fe6ffebe7eee7ebffaee3effeebe3f5ffd771f7ff75f3e53ff37ff5f3f774450004044004050044004504040005004000504450004044004050044004504088008a0808000a088a00080880080a07cf94ffcdffd7cfddcfd7ff5dc7dffdd35524694774436d6075447d636d4465688cac6aa48d28ee886dac0ea88fac6da7ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff34ffcdffd7cfddcfd7ff5dc7dffdd7cf98000a088a00080880080a0088008a080ebe7eee7ebffaee3effeebe7ca7fe6ffffff7fff6fffffff7fffffff7df7ff7ffffffff7df7ff7fffff7fff6fffffff7ac0ea88fac6da88cac6aa48d28ee886d6b03aa23eb1b6a232b1aa9234a3ba21bffd7cfddcfd7ff5dc7dffdd7cf94ffcd : ℕ).testBit (([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 131072 ∈ ([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] : List ℕ) →
    (0xf5dc7dffdd7cf94ffcdffd7cfddcfd7f7ca7fe6ffebe7eee7ebffaee3effeebe3f5ffd771f7ff75f3e53ff37ff5f3f774450004044004050044004504040005004000504450004044004050044004504088008a0808000a088a00080880080a07cf94ffcdffd7cfddcfd7ff5dc7dffdd35524694774436d6075447d636d4465688cac6aa48d28ee886dac0ea88fac6da7ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff34ffcdffd7cfddcfd7ff5dc7dffdd7cf98000a088a00080880080a0088008a080ebe7eee7ebffaee3effeebe7ca7fe6ffffff7fff6fffffff7fffffff7df7ff7ffffffff7df7ff7fffff7fff6fffffff7ac0ea88fac6da88cac6aa48d28ee886d6b03aa23eb1b6a232b1aa9234a3ba21bffd7cfddcfd7ff5dc7dffdd7cf94ffcd : ℕ).testBit (([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
