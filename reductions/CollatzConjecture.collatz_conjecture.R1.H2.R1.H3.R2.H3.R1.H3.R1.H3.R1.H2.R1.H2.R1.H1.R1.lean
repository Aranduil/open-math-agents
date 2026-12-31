import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 600000 ≤ n → n % 8192 ∈ ([63, 91, 111, 167, 327, 415, 447, 511, 763, 795, 859, 895, 1007, 1115, 1255, 1351, 1439, 1471, 1535, 1819, 1883, 1919, 2111, 2139] : List ℕ) →
    Nat.testBit 0xbb7b7b6bbb1bbbebab63fbebbb7bfbeadf5ddbdfdf55dbdbdb5dd8dddf5d5b1f777d756c7f7d776f7f7d576f6f6d7763c5c5c500c5c5c504c4c4c5040505c504ffffffffffffffffffffffff7fffffffdaeec6eefaead8fefaeedefefaaededeffffffffffbffffffffffffffffffffff6d7763777d756c7f7d776f7f7d576f6a0989898a080a0b8a098b8b8a018b8b814171413171714031717141313131410141014171413171714031717141313133171714031717141313131410141714100c5c5c504c4c4c5040505c504c5c5c5504c4c4c5040505c504c5c5c500c5c5c77d756c7f7d776f7f7d576f6f6d776370a0b8a098b8b8a018b8b8a0989898a08effffffefffffffefefe7ffebffffffe7bfbeabb7b7b6bbb1bbbebab63fbebbb282e28262e2e28062e2e282626262820576f6f6d7763777d756c7f7d776f7f7de7ffebffffffeeffffffefffffffefeffd7ffffffddffffffdfffffffdfdfcffaeec6eefaead8fefaeedefefaaededed14131717140317171413131314101417 (128 * ([63, 91, 111, 167, 327, 415, 447, 511, 763, 795, 859, 895, 1007, 1115, 1255, 1351, 1439, 1471, 1535, 1819, 1883, 1919, 2111, 2139] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → 600000 ≤ n → n % 8192 ∈ ([63, 91, 111, 167, 327, 415, 447, 511, 763, 795, 859, 895, 1007, 1115, 1255, 1351, 1439, 1471, 1535, 1819, 1883, 1919, 2111, 2139] : List ℕ) →
    Nat.testBit 0xbb7b7b6bbb1bbbebab63fbebbb7bfbeadf5ddbdfdf55dbdbdb5dd8dddf5d5b1f777d756c7f7d776f7f7d576f6f6d7763c5c5c500c5c5c504c4c4c5040505c504ffffffffffffffffffffffff7fffffffdaeec6eefaead8fefaeedefefaaededeffffffffffbffffffffffffffffffffff6d7763777d756c7f7d776f7f7d576f6a0989898a080a0b8a098b8b8a018b8b814171413171714031717141313131410141014171413171714031717141313133171714031717141313131410141714100c5c5c504c4c4c5040505c504c5c5c5504c4c4c5040505c504c5c5c500c5c5c77d756c7f7d776f7f7d576f6f6d776370a0b8a098b8b8a018b8b8a0989898a08effffffefffffffefefe7ffebffffffe7bfbeabb7b7b6bbb1bbbebab63fbebbb282e28262e2e28062e2e282626262820576f6f6d7763777d756c7f7d776f7f7de7ffebffffffeeffffffefffffffefeffd7ffffffddffffffdfffffffdfdfcffaeec6eefaead8fefaeedefefaaededed14131717140317171413131314101417 (128 * ([63, 91, 111, 167, 327, 415, 447, 511, 763, 795, 859, 895, 1007, 1115, 1255, 1351, 1439, 1471, 1535, 1819, 1883, 1919, 2111, 2139] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
