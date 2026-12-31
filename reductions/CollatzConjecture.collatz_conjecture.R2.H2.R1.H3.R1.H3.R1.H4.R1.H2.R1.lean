import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 50000 ≤ n → n % 8192 ∈ ([2159, 2255, 2367, 2463, 2495, 2651, 2815, 2843, 2879, 2919, 2943, 2983, 3163, 3183, 3263, 3279, 3391, 3487, 3519, 3839, 3867, 3943, 4007, 4187, 4207] : List ℕ) →
    Nat.testBit 0x7b7b6bbb1bbbebab63fbebbb7bfbeabb2e28262e2e28062e2e28262626282028262e2e28062e2e282626262820282e28fffffffffffffffffffffffffbffffff8fefaeedefefaaedededaeec6eefaeadffffffbfffffffbfbf9fffafffffffbb76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c50efaaedededaeec6eefaead8fefaeedef14171413171714031717141313131410031717141313131410141714131717141014171413171714031717141313131462e2e282626262820282e28262e2e280e282626262820282e28262e2e28062e2ddffffffdfffffffdfdfcfffd7ffffffbbbebab63fbebbb7bfbeabb7b7b6bbb13fbebbb7bfbeabb7b7b6bbb1bbbebab6b5dd8dddf5d5b1fdf5ddbdfdf55dbdbd8b8b8a0989898a080a0b8a098b8b8a01098b8b8a018b8b8a0989898a080a0b8afefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c580a0b8a098b8b8a018b8b8a0989898a00a0b8a098b8b8a018b8b8a0989898a08ec6eefaead8fefaeedefefaaedededae (128 * ([2159, 2255, 2367, 2463, 2495, 2651, 2815, 2843, 2879, 2919, 2943, 2983, 3163, 3183, 3263, 3279, 3391, 3487, 3519, 3839, 3867, 3943, 4007, 4187, 4207] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 50000 ≤ n → n % 8192 ∈ ([2159, 2255, 2367, 2463, 2495, 2651, 2815, 2843, 2879, 2919, 2943, 2983, 3163, 3183, 3263, 3279, 3391, 3487, 3519, 3839, 3867, 3943, 4007, 4187, 4207] : List ℕ) →
    Nat.testBit 0x7b7b6bbb1bbbebab63fbebbb7bfbeabb2e28262e2e28062e2e28262626282028262e2e28062e2e282626262820282e28fffffffffffffffffffffffffbffffff8fefaeedefefaaedededaeec6eefaeadffffffbfffffffbfbf9fffafffffffbb76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c50efaaedededaeec6eefaead8fefaeedef14171413171714031717141313131410031717141313131410141714131717141014171413171714031717141313131462e2e282626262820282e28262e2e280e282626262820282e28262e2e28062e2ddffffffdfffffffdfdfcfffd7ffffffbbbebab63fbebbb7bfbeabb7b7b6bbb13fbebbb7bfbeabb7b7b6bbb1bbbebab6b5dd8dddf5d5b1fdf5ddbdfdf55dbdbd8b8b8a0989898a080a0b8a098b8b8a01098b8b8a018b8b8a0989898a080a0b8afefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c580a0b8a098b8b8a018b8b8a0989898a00a0b8a098b8b8a018b8b8a0989898a08ec6eefaead8fefaeedefefaaedededae (128 * ([2159, 2255, 2367, 2463, 2495, 2651, 2815, 2843, 2879, 2919, 2943, 2983, 3163, 3183, 3263, 3279, 3391, 3487, 3519, 3839, 3867, 3943, 4007, 4187, 4207] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
