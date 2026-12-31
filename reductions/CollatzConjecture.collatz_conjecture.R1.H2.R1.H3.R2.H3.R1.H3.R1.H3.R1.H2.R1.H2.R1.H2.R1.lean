import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 600000 ≤ n → n % 8192 ∈ ([2159, 2215, 2279, 2375, 2463, 2495, 2559, 2727, 2811, 2843, 2943, 3055, 3163, 3183, 3239, 3303, 3399, 3487, 3519, 3583, 3611, 3751, 3867, 3931] : List ℕ) →
    Nat.testBit 0x76f7f7d576f6f6d7763777d756c7f7d78fefaeedefefaaedededaeec6eefaeadc5c504c4c4c5040505c504c5c5c500c5282e28262e2e28062e2e282626262820abb7b7b6bbb1bbbebab63fbebbb7bfbe76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c5017171403171714131313141014171413e282626262820282e28262e2e28062e298a080a0b8a098b8b8a018b8b8a098981014171413171714031717141313131462e2e282626262820282e28262e2e280ddbdfdf55dbdbdb5dd8dddf5d5b1fdf5ddffffffdfffffffdfdfcfffd7ffffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbdad8fefaeedefefaaedededaeec6eefaee2e282626262820282e28262e2e28062ffffffffffffffffffffffffffffffeffefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c5dbdfdf55dbdbdb5dd8dddf5d5b1fdf5d282e28262e2e28062e2e2826262628206d7763777d756c7f7d776f7f7d576f6fec6eefaead8fefaeedefefaaedededae (128 * ([2159, 2215, 2279, 2375, 2463, 2495, 2559, 2727, 2811, 2843, 2943, 3055, 3163, 3183, 3239, 3303, 3399, 3487, 3519, 3583, 3611, 3751, 3867, 3931] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → 600000 ≤ n → n % 8192 ∈ ([2159, 2215, 2279, 2375, 2463, 2495, 2559, 2727, 2811, 2843, 2943, 3055, 3163, 3183, 3239, 3303, 3399, 3487, 3519, 3583, 3611, 3751, 3867, 3931] : List ℕ) →
    Nat.testBit 0x76f7f7d576f6f6d7763777d756c7f7d78fefaeedefefaaedededaeec6eefaeadc5c504c4c4c5040505c504c5c5c500c5282e28262e2e28062e2e282626262820abb7b7b6bbb1bbbebab63fbebbb7bfbe76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c5017171403171714131313141014171413e282626262820282e28262e2e28062e298a080a0b8a098b8b8a018b8b8a098981014171413171714031717141313131462e2e282626262820282e28262e2e280ddbdfdf55dbdbdb5dd8dddf5d5b1fdf5ddffffffdfffffffdfdfcfffd7ffffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbdad8fefaeedefefaaedededaeec6eefaee2e282626262820282e28262e2e28062ffffffffffffffffffffffffffffffeffefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c5dbdfdf55dbdbdb5dd8dddf5d5b1fdf5d282e28262e2e28062e2e2826262628206d7763777d756c7f7d776f7f7d576f6fec6eefaead8fefaeedefefaaedededae (128 * ([2159, 2215, 2279, 2375, 2463, 2495, 2559, 2727, 2811, 2843, 2943, 3055, 3163, 3183, 3239, 3303, 3399, 3487, 3519, 3583, 3611, 3751, 3867, 3931] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
