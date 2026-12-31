import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H3
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 50000 ≤ n → n % 8192 ∈ ([4287, 4303, 4415, 4511, 4543, 4699, 4863, 4891, 4967, 4991, 5211, 5231, 5311, 5503, 5535, 5567, 5735, 5887, 5915, 5991, 6015, 6055, 6139, 6235, 6255] : List ℕ) →
    Nat.testBit 0x28262e2e28062e2e282626262820282e7ffebffffffeeffffffefffffffefefe03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbe317171403171714131313141014171416c7f7d776f7f7d576f6f6d7763777d75ffffff77ffffff7fffffff7f7f3fff5ffdfdfcfffd7ffffffddffffffdffffff01417141317171403171714131313141bfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffd040505c504c5c5c500c5c5c504c4c4c582e28262e2e28062e2e2826262628202e2e282626262820282e28262e2e28062bb7b7b6bbb1bbbebab63fbebbb7bfbead8fefaeedefefaaedededaeec6eefaeaedaeec6eefaead8fefaeedefefaaeded17171403171714131313141014171413ffffffbfffffffbfbf9fffafffffffbbaeedefefaaedededaeec6eefaead8fef0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f6fbf9fffafffffffbbffffffbfffffffb71413131314101417141317171403171062e2e282626262820282e28262e2e28 (128 * ([4287, 4303, 4415, 4511, 4543, 4699, 4863, 4891, 4967, 4991, 5211, 5231, 5311, 5503, 5535, 5567, 5735, 5887, 5915, 5991, 6015, 6055, 6139, 6235, 6255] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 50000 ≤ n → n % 8192 ∈ ([4287, 4303, 4415, 4511, 4543, 4699, 4863, 4891, 4967, 4991, 5211, 5231, 5311, 5503, 5535, 5567, 5735, 5887, 5915, 5991, 6015, 6055, 6139, 6235, 6255] : List ℕ) →
    Nat.testBit 0x28262e2e28062e2e282626262820282e7ffebffffffeeffffffefffffffefefe03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbe317171403171714131313141014171416c7f7d776f7f7d576f6f6d7763777d75ffffff77ffffff7fffffff7f7f3fff5ffdfdfcfffd7ffffffddffffffdffffff01417141317171403171714131313141bfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffd040505c504c5c5c500c5c5c504c4c4c582e28262e2e28062e2e2826262628202e2e282626262820282e28262e2e28062bb7b7b6bbb1bbbebab63fbebbb7bfbead8fefaeedefefaaedededaeec6eefaeaedaeec6eefaead8fefaeedefefaaeded17171403171714131313141014171413ffffffbfffffffbfbf9fffafffffffbbaeedefefaaedededaeec6eefaead8fef0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f6fbf9fffafffffffbbffffffbfffffffb71413131314101417141317171403171062e2e282626262820282e28262e2e28 (128 * ([4287, 4303, 4415, 4511, 4543, 4699, 4863, 4891, 4967, 4991, 5211, 5231, 5311, 5503, 5535, 5567, 5735, 5887, 5915, 5991, 6015, 6055, 6139, 6235, 6255] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
