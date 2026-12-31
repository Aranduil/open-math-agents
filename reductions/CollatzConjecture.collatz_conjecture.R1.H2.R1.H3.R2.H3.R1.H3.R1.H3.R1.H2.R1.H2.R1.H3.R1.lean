import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 600000 ≤ n → n % 8192 ∈ ([4187, 4207, 4263, 4423, 4511, 4543, 4607, 4635, 4775, 4891, 4991, 5211, 5231, 5287, 5351, 5447, 5535, 5567, 5631, 5659, 5915, 6015, 6207] : List ℕ) →
    Nat.testBit 0x5c5c504c4c4c5040505c504c5c5c500c31717140317171413131314101417141ffffff77ffffff7fffffff7f7f3fff5fc504c4c4c5040505c504c5c5c500c5c582e28262e2e28062e2e2826262628202bfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffddbdfdf55dbdbdb5dd8dddf5d5b1fdf5d7b6bbb1bbbebab63fbebbb7bfbeabb7b03171714131313141014171413171714e2e282626262820282e28262e2e28062bb7b7b6bbb1bbbebab63fbebbb7bfbead8fefaeedefefaaedededaeec6eefaea17171403171714131313141014171413504c5c5c500c5c5c504c4c4c5040505c505c504c5c5c500c5c5c504c4c4c5040ddf5d5b1fdf5ddbdfdf55dbdbdb5dd8d0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f63141014171413171714031717141313155dbdbdb5dd8dddf5d5b1fdf5ddbdfdf7b7b6bbb1bbbebab63fbebbb7bfbeabb2e28262e2e28062e2e28262626282028 (128 * ([4187, 4207, 4263, 4423, 4511, 4543, 4607, 4635, 4775, 4891, 4991, 5211, 5231, 5287, 5351, 5447, 5535, 5567, 5631, 5659, 5915, 6015, 6207] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → 600000 ≤ n → n % 8192 ∈ ([4187, 4207, 4263, 4423, 4511, 4543, 4607, 4635, 4775, 4891, 4991, 5211, 5231, 5287, 5351, 5447, 5535, 5567, 5631, 5659, 5915, 6015, 6207] : List ℕ) →
    Nat.testBit 0x5c5c504c4c4c5040505c504c5c5c500c31717140317171413131314101417141ffffff77ffffff7fffffff7f7f3fff5fc504c4c4c5040505c504c5c5c500c5c582e28262e2e28062e2e2826262628202bfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffddbdfdf55dbdbdb5dd8dddf5d5b1fdf5d7b6bbb1bbbebab63fbebbb7bfbeabb7b03171714131313141014171413171714e2e282626262820282e28262e2e28062bb7b7b6bbb1bbbebab63fbebbb7bfbead8fefaeedefefaaedededaeec6eefaea17171403171714131313141014171413504c5c5c500c5c5c504c4c4c5040505c505c504c5c5c500c5c5c504c4c4c5040ddf5d5b1fdf5ddbdfdf55dbdbdb5dd8d0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f63141014171413171714031717141313155dbdbdb5dd8dddf5d5b1fdf5ddbdfdf7b7b6bbb1bbbebab63fbebbb7bfbeabb2e28262e2e28062e2e28262626282028 (128 * ([4187, 4207, 4263, 4423, 4511, 4543, 4607, 4635, 4775, 4891, 4991, 5211, 5231, 5287, 5351, 5447, 5535, 5567, 5631, 5659, 5915, 6015, 6207] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
