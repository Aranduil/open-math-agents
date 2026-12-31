import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (M : ℕ), M % 2 = 0 ∧ 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951] : List ℕ) →
      Nat.testBit 0xc5c500c5c5c504c4c4c5040505c504c5c4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377ffffffffffffffffffffffffffefffffc4c4c5040505c504c5c5c500c5c5c5046f6f6d7763777d756c7f7d776f7f7d57a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c5047bfbeabb7b7b6bbb1bbbebab63fbebbbfdfcfffd7ffffffddffffffdfffffffd6d7763777d756c7f7d776f7f7d576f6f7ffebffffffeeffffffefffffffefefeeefaead8fefaeedefefaaedededaeec64c4c4c5040505c504c5c5c500c5c5c506262820282e28262e2e28062e2e28262e2e28062e2e282626262820282e28262c6eefaead8fefaeedefefaaedededaee098b8b8a018b8b8a0989898a080a0b8ac504c5c5c500c5c5c504c4c4c50405050b8a098b8b8a018b8b8a0989898a080a2820282e28262e2e28062e2e28262626fdfcfffd7ffffffddffffffdfffffffd (128 * ([2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

/-- Second half. -/
def H2 : Prop :=
  ∃ (M : ℕ), M % 2 ≠ 0 ∧ 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951] : List ℕ) →
      Nat.testBit 0xc5c500c5c5c504c4c4c5040505c504c5c4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377ffffffffffffffffffffffffffefffffc4c4c5040505c504c5c5c500c5c5c5046f6f6d7763777d756c7f7d776f7f7d57a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c5047bfbeabb7b7b6bbb1bbbebab63fbebbbfdfcfffd7ffffffddffffffdfffffffd6d7763777d756c7f7d776f7f7d576f6f7ffebffffffeeffffffefffffffefefeeefaead8fefaeedefefaaedededaeec64c4c4c5040505c504c5c5c500c5c5c506262820282e28262e2e28062e2e28262e2e28062e2e282626262820282e28262c6eefaead8fefaeedefefaaedededaee098b8b8a018b8b8a0989898a080a0b8ac504c5c5c500c5c5c504c4c4c50405050b8a098b8b8a018b8b8a0989898a080a2820282e28262e2e28062e2e28262626fdfcfffd7ffffffddffffffdfffffffd (128 * ([2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨M, _hc, hrest⟩
  exact ⟨M, hrest⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
