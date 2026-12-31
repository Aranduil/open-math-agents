import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 600000 ≤ n →
  n % 8192 ∈ ([2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335] : List ℕ) →
  (0xaedededaeec6eefaead8fefaeedefefa71413131314101417141317171403171062e2e282626262820282e28262e2e28262e2e28062e2e282626262820282e28ffffffbfffffffbfbf9fffafffffffbbebbb7bfbeabb7b7b6bbb1bbbebab63fba080a0b8a098b8b8a018b8b8a098989862820282e28262e2e28062e2e28262625d5b1fdf5ddbdfdf55dbdbdb5dd8dddfb1bbbebab63fbebbb7bfbeabb7b7b6bb3777d756c7f7d776f7f7d576f6f6d776fffffeeffffffefffffffefefe7ffebf1417141317171403171714131313141003171714131313141014171413171714e282626262820282e28262e2e28062e23fbebbb7bfbeabb7b7b6bbb1bbbebab68b8b8a0989898a080a0b8a098b8b8a0126262820282e28262e2e28062e2e2826faead8fefaeedefefaaedededaeec6ee2e2e28062e2e282626262820282e282671714131313141014171413171714031fffffbfbf9fffafffffffbbffffffbff262e2e28062e2e282626262820282e28 : ℕ).testBit (([2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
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
  n % 8192 ∈ ([2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335] : List ℕ) →
  (0xaedededaeec6eefaead8fefaeedefefa71413131314101417141317171403171062e2e282626262820282e28262e2e28262e2e28062e2e282626262820282e28ffffffbfffffffbfbf9fffafffffffbbebbb7bfbeabb7b7b6bbb1bbbebab63fba080a0b8a098b8b8a018b8b8a098989862820282e28262e2e28062e2e28262625d5b1fdf5ddbdfdf55dbdbdb5dd8dddfb1bbbebab63fbebbb7bfbeabb7b7b6bb3777d756c7f7d776f7f7d576f6f6d776fffffeeffffffefffffffefefe7ffebf1417141317171403171714131313141003171714131313141014171413171714e282626262820282e28262e2e28062e23fbebbb7bfbeabb7b7b6bbb1bbbebab68b8b8a0989898a080a0b8a098b8b8a0126262820282e28262e2e28062e2e2826faead8fefaeedefefaaedededaeec6ee2e2e28062e2e282626262820282e282671714131313141014171413171714031fffffbfbf9fffafffffffbbffffffbff262e2e28062e2e282626262820282e28 : ℕ).testBit (([2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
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
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
