import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H4.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 50000 ≤ n → n % 8192 ∈ ([6351, 6463, 6527, 6591, 6759, 6911, 6939, 6975, 7015, 7039, 7163, 7279, 7359, 7487, 7551, 7583, 7615, 7783, 7935, 7963, 7999, 8039, 8063, 8187] : List ℕ) →
    Nat.testBit 0x82e28262e2e28062e2e2826262628202262820282e28262e2e28062e2e282626fffffffbbffffffbfffffffbfbf9fffa31717141313131410141714131717140fbfffffffbfbf9fffafffffffbbfffffffffffffffffffffdfffffffffffffff2e282626262820282e28262e2e28062efffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeecb8b8a0989898a080a0b8a098b8b8a01826262820282e28262e2e28062e2e282663fbebbb7bfbeabb7b7b6bbb1bbbebab7b7b6bbb1bbbebab63fbebbb7bfbeabb062e2e282626262820282e28262e2e28bbbebab63fbebbb7bfbeabb7b7b6bbb198b8b8a018b8b8a0989898a080a0b8a018b8b8a0989898a080a0b8a098b8b8a0ffffff77ffffff7fffffff7f7f3fff5ffdf5ddbdfdf55dbdbdb5dd8dddf5d5b10282e28262e2e28062e2e28262626282bfffffffbfbf9fffafffffffbbffffff080a0b8a098b8b8a018b8b8a0989898adbdb5dd8dddf5d5b1fdf5ddbdfdf55dbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd (128 * ([6351, 6463, 6527, 6591, 6759, 6911, 6939, 6975, 7015, 7039, 7163, 7279, 7359, 7487, 7551, 7583, 7615, 7783, 7935, 7963, 7999, 8039, 8063, 8187] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 50000 ≤ n → n % 8192 ∈ ([6351, 6463, 6527, 6591, 6759, 6911, 6939, 6975, 7015, 7039, 7163, 7279, 7359, 7487, 7551, 7583, 7615, 7783, 7935, 7963, 7999, 8039, 8063, 8187] : List ℕ) →
    Nat.testBit 0x82e28262e2e28062e2e2826262628202262820282e28262e2e28062e2e282626fffffffbbffffffbfffffffbfbf9fffa31717141313131410141714131717140fbfffffffbfbf9fffafffffffbbfffffffffffffffffffffdfffffffffffffff2e282626262820282e28262e2e28062efffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeecb8b8a0989898a080a0b8a098b8b8a01826262820282e28262e2e28062e2e282663fbebbb7bfbeabb7b7b6bbb1bbbebab7b7b6bbb1bbbebab63fbebbb7bfbeabb062e2e282626262820282e28262e2e28bbbebab63fbebbb7bfbeabb7b7b6bbb198b8b8a018b8b8a0989898a080a0b8a018b8b8a0989898a080a0b8a098b8b8a0ffffff77ffffff7fffffff7f7f3fff5ffdf5ddbdfdf55dbdbdb5dd8dddf5d5b10282e28262e2e28062e2e28262626282bfffffffbfbf9fffafffffffbbffffff080a0b8a098b8b8a018b8b8a0989898adbdb5dd8dddf5d5b1fdf5ddbdfdf55dbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd (128 * ([6351, 6463, 6527, 6591, 6759, 6911, 6939, 6975, 7015, 7039, 7163, 7279, 7359, 7487, 7551, 7583, 7615, 7783, 7935, 7963, 7999, 8039, 8063, 8187] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
