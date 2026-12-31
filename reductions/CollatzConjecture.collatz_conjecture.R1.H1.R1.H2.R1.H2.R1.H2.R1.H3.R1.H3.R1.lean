import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (M : ℕ), M % 2 = 0 ∧ 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999] : List ℕ) →
      Nat.testBit 0xf7f7d576f6f6d7763777d756c7f7d776c5c5c504c4c4c5040505c504c5c5c500d5b1fdf5ddbdfdf55dbdbdb5dd8dddf5b8a018b8b8a0989898a080a0b8a098b8daeec6eefaead8fefaeedefefaaedede98a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedd7763777d756c7f7d776f7f7d576f6f613171714031717141313131410141714b6bbb1bbbebab63fbebbb7bfbeabb7b7b8b8a018b8b8a0989898a080a0b8a098500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4cb7b6bbb1bbbebab63fbebbb7bfbeabb7aeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09ffd7ffffffddffffffdfffffffdfdfcf8b8b8a018b8b8a0989898a080a0b8a09fefefe7ffebffffffeeffffffeffffffffeeffffffefffffffefefe7ffebffff098b8b8a018b8b8a0989898a080a0b8a41714131717140317171413131314101 (128 * ([4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

/-- Second half. -/
def H2 : Prop :=
  ∃ (M : ℕ), M % 2 ≠ 0 ∧ 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999] : List ℕ) →
      Nat.testBit 0xf7f7d576f6f6d7763777d756c7f7d776c5c5c504c4c4c5040505c504c5c5c500d5b1fdf5ddbdfdf55dbdbdb5dd8dddf5b8a018b8b8a0989898a080a0b8a098b8daeec6eefaead8fefaeedefefaaedede98a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedd7763777d756c7f7d776f7f7d576f6f613171714031717141313131410141714b6bbb1bbbebab63fbebbb7bfbeabb7b7b8b8a018b8b8a0989898a080a0b8a098500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4cb7b6bbb1bbbebab63fbebbb7bfbeabb7aeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09ffd7ffffffddffffffdfffffffdfdfcf8b8b8a018b8b8a0989898a080a0b8a09fefefe7ffebffffffeeffffffeffffffffeeffffffefffffffefefe7ffebffff098b8b8a018b8b8a0989898a080a0b8a41714131717140317171413131314101 (128 * ([4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨M, _hc, hrest⟩
  exact ⟨M, hrest⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
