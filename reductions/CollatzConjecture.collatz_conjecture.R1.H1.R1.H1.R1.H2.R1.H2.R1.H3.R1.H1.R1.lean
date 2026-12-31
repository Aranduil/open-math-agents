import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 10000 ≤ n →
  n % 8192 ∈ ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ) →
  (0xbb7b7b6bbb1bbbebab63fbebbb7bfbea2626262820282e28262e2e28062e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffefffffffefefe7ffebffffffeefffb8a0989898a080a0b8a098b8b8a018b85c5c504c4c4c5040505c504c5c5c500c05c504c5c5c500c5c5c504c4c4c50405e2e28062e2e282626262820282e2826240505c504c5c5c500c5c5c504c4c4c50504c4c4c5040505c504c5c5c500c5c5c2e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7bebab63fbebbb7bfbeabb7b7b6bbb1bbd7ffffffddffffffdfffffffdfdfcfff5c504c4c4c5040505c504c5c5c500c5c6f6f6d7763777d756c7f7d776f7f7d577bfbeabb7b7b6bbb1bbbebab63fbebbbb1bbbebab63fbebbb7bfbeabb7b7b6bb05c504c5c5c500c5c5c504c4c4c5040562e2e282626262820282e28262e2e2801bbbebab63fbebbb7bfbeabb7b7b6bbb6d7763777d756c7f7d776f7f7d576f6f : ℕ).testBit (([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  (∀ t : ℕ, n ≤ collatzStep^[t] n) →
  (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
  (∀ k t : ℕ,
    ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
    2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
    3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
  (∀ t : ℕ, 0 < t →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
  False

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 10000 ≤ n →
  n % 8192 ∈ ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ) →
  (0xbb7b7b6bbb1bbbebab63fbebbb7bfbea2626262820282e28262e2e28062e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffefffffffefefe7ffebffffffeefffb8a0989898a080a0b8a098b8b8a018b85c5c504c4c4c5040505c504c5c5c500c05c504c5c5c500c5c5c504c4c4c50405e2e28062e2e282626262820282e2826240505c504c5c5c500c5c5c504c4c4c50504c4c4c5040505c504c5c5c500c5c5c2e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7bebab63fbebbb7bfbeabb7b7b6bbb1bbd7ffffffddffffffdfffffffdfdfcfff5c504c4c4c5040505c504c5c5c500c5c6f6f6d7763777d756c7f7d776f7f7d577bfbeabb7b7b6bbb1bbbebab63fbebbbb1bbbebab63fbebbb7bfbeabb7b7b6bb05c504c5c5c500c5c5c504c4c4c5040562e2e282626262820282e28262e2e2801bbbebab63fbebbb7bfbeabb7b7b6bbb6d7763777d756c7f7d776f7f7d576f6f : ℕ).testBit (([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  (∀ t : ℕ, n ≤ collatzStep^[t] n) →
  (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
  (∀ k t : ℕ,
    ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
    2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
    3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
  (∀ t : ℕ, 0 < t →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
  False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
