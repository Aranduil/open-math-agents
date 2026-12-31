import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H4.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H4
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 600000 ≤ n →
  n % 8192 ∈ ([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ) →
  (0x82e28262e2e28062e2e282626262820231717141313131410141714131717140ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018b576f6f6d7763777d756c7f7d776f7f7d5c500c5c5c504c4c4c5040505c504c5c2e282626262820282e28262e2e28062e04c5c5c500c5c5c504c4c4c5040505c5b8b8a0989898a080a0b8a098b8b8a018a098b8b8a018b8b8a0989898a080a0b8fddffffffdfffffffdfdfcfffd7fffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbd63fbebbb7bfbeabb7b7b6bbb1bbbebab062e2e282626262820282e28262e2e2818b8b8a0989898a080a0b8a098b8b8a0fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7ffffffbfffffffbfbf9fffafffffffbbbebbb7bfbeabb7b7b6bbb1bbbebab63f0282e28262e2e28062e2e28262626282d776f7f7d576f6f6d7763777d756c7f7080a0b8a098b8b8a018b8b8a0989898a8b8a0989898a080a0b8a098b8b8a018b : ℕ).testBit (([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  5948 ≤ k →
  collatzStep^[k] n = n →
  let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  2301 ≤ o →
  3647 ≤ e →
  1054 * o < 665 * e →
  1636 * e < 2593 * o →
  3 ^ o < 2 ^ e →
  2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
  ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → 600000 ≤ n →
  n % 8192 ∈ ([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ) →
  (0x82e28262e2e28062e2e282626262820231717141313131410141714131717140ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018b576f6f6d7763777d756c7f7d776f7f7d5c500c5c5c504c4c4c5040505c504c5c2e282626262820282e28262e2e28062e04c5c5c500c5c5c504c4c4c5040505c5b8b8a0989898a080a0b8a098b8b8a018a098b8b8a018b8b8a0989898a080a0b8fddffffffdfffffffdfdfcfffd7fffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbd63fbebbb7bfbeabb7b7b6bbb1bbbebab062e2e282626262820282e28262e2e2818b8b8a0989898a080a0b8a098b8b8a0fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7ffffffbfffffffbfbf9fffafffffffbbbebbb7bfbeabb7b7b6bbb1bbbebab63f0282e28262e2e28062e2e28262626282d776f7f7d576f6f6d7763777d756c7f7080a0b8a098b8b8a018b8b8a0989898a8b8a0989898a080a0b8a098b8b8a018b : ℕ).testBit (([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  5948 ≤ k →
  collatzStep^[k] n = n →
  let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  2301 ≤ o →
  3647 ≤ e →
  1054 * o < 665 * e →
  1636 * e < 2593 * o →
  3 ^ o < 2 ^ e →
  2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
  ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
