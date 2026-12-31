import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (M : ℕ), M % 2 = 0 ∧ 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ) →
      Nat.testBit 0xbb7b7b6bbb1bbbebab63fbebbb7bfbea2626262820282e28262e2e28062e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffefffffffefefe7ffebffffffeefffb8a0989898a080a0b8a098b8b8a018b85c5c504c4c4c5040505c504c5c5c500c05c504c5c5c500c5c5c504c4c4c50405e2e28062e2e282626262820282e2826240505c504c5c5c500c5c5c504c4c4c50504c4c4c5040505c504c5c5c500c5c5c2e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7bebab63fbebbb7bfbeabb7b7b6bbb1bbd7ffffffddffffffdfffffffdfdfcfff5c504c4c4c5040505c504c5c5c500c5c6f6f6d7763777d756c7f7d776f7f7d577bfbeabb7b7b6bbb1bbbebab63fbebbbb1bbbebab63fbebbb7bfbeabb7b7b6bb05c504c5c5c500c5c5c504c4c4c5040562e2e282626262820282e28262e2e2801bbbebab63fbebbb7bfbeabb7b7b6bbb6d7763777d756c7f7d776f7f7d576f6f (128 * ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

/-- Second half. -/
def H2 : Prop :=
  ∃ (M : ℕ), M % 2 ≠ 0 ∧ 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ) →
      Nat.testBit 0xbb7b7b6bbb1bbbebab63fbebbb7bfbea2626262820282e28262e2e28062e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffefffffffefefe7ffebffffffeefffb8a0989898a080a0b8a098b8b8a018b85c5c504c4c4c5040505c504c5c5c500c05c504c5c5c500c5c5c504c4c4c50405e2e28062e2e282626262820282e2826240505c504c5c5c500c5c5c504c4c4c50504c4c4c5040505c504c5c5c500c5c5c2e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7bebab63fbebbb7bfbeabb7b7b6bbb1bbd7ffffffddffffffdfffffffdfdfcfff5c504c4c4c5040505c504c5c5c500c5c6f6f6d7763777d756c7f7d776f7f7d577bfbeabb7b7b6bbb1bbbebab63fbebbbb1bbbebab63fbebbb7bfbeabb7b7b6bb05c504c5c5c500c5c5c504c4c4c5040562e2e282626262820282e28262e2e2801bbbebab63fbebbb7bfbeabb7b7b6bbb6d7763777d756c7f7d776f7f7d576f6f (128 * ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨M, _hc, hrest⟩
  exact ⟨M, hrest⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
