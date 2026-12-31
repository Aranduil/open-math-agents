import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 600000 ≤ n →
  n % 8192 ∈ ([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ) →
  (0x3777d756c7f7d776f7f7d576f6f6d776b7bfbeabb7b7b6bbb1bbbebab63fbebbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbefdfdfcfffd7ffffffddffffffdfffffffaead8fefaeedefefaaedededaeec6eeffefefe7ffebffffffeeffffffefffff014171413171714031717141313131412e282626262820282e28262e2e28062e040505c504c5c5c500c5c5c504c4c4c5ededaeec6eefaead8fefaeedefefaaed500c5c5c504c4c4c5040505c504c5c5cffffefffffffffffffffffffffffffff82e28262e2e28062e2e2826262628202ffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffeff8b8b8a0989898a080a0b8a098b8b8a01b7bfbeabb7b7b6bbb1bbbebab63fbebbfffff7fffffff7f7f3fff5fffffff77fdf55dbdbdb5dd8dddf5d5b1fdf5ddbdf40505c504c5c5c500c5c5c504c4c4c50c4c5040505c504c5c5c500c5c5c504c4 : ℕ).testBit (([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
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
  n % 8192 ∈ ([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ) →
  (0x3777d756c7f7d776f7f7d576f6f6d776b7bfbeabb7b7b6bbb1bbbebab63fbebbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbefdfdfcfffd7ffffffddffffffdfffffffaead8fefaeedefefaaedededaeec6eeffefefe7ffebffffffeeffffffefffff014171413171714031717141313131412e282626262820282e28262e2e28062e040505c504c5c5c500c5c5c504c4c4c5ededaeec6eefaead8fefaeedefefaaed500c5c5c504c4c4c5040505c504c5c5cffffefffffffffffffffffffffffffff82e28262e2e28062e2e2826262628202ffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffeff8b8b8a0989898a080a0b8a098b8b8a01b7bfbeabb7b7b6bbb1bbbebab63fbebbfffff7fffffff7f7f3fff5fffffff77fdf55dbdbdb5dd8dddf5d5b1fdf5ddbdf40505c504c5c5c500c5c5c504c4c4c50c4c5040505c504c5c5c500c5c5c504c4 : ℕ).testBit (([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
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
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
