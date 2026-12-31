import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (M : ℕ), M % 2 = 0 ∧ 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887] : List ℕ) →
      Nat.testBit 0xffffffdfffffffdfdfcfffd7ffffffddebffffffeeffffffefffffffefefe7fffefaaedededaeec6eefaead8fefaeede41014171413171714031717141313131eefaead8fefaeedefefaaedededaeec60989898a080a0b8a098b8b8a018b8b8afbeabb7b7b6bbb1bbbebab63fbebbb7b417141317171403171714131313141015dbdbdb5dd8dddf5d5b1fdf5ddbdfdf562e2e28062e2e282626262820282e282141014171413171714031717141313137d576f6f6d7763777d756c7f7d776f7f7d756c7f7d776f7f7d576f6f6d7763778262e2e28062e2e282626262820282e2eec6eefaead8fefaeedefefaaedededa76f6f6d7763777d756c7f7d776f7f7d5feffffffffffffffffffffffffffffff8a080a0b8a098b8b8a018b8b8a09898931314101417141317171403171714131282626262820282e28262e2e28062e2e71714031717141313131410141714131 (128 * ([6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

/-- Second half. -/
def H2 : Prop :=
  ∃ (M : ℕ), M % 2 ≠ 0 ∧ 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887] : List ℕ) →
      Nat.testBit 0xffffffdfffffffdfdfcfffd7ffffffddebffffffeeffffffefffffffefefe7fffefaaedededaeec6eefaead8fefaeede41014171413171714031717141313131eefaead8fefaeedefefaaedededaeec60989898a080a0b8a098b8b8a018b8b8afbeabb7b7b6bbb1bbbebab63fbebbb7b417141317171403171714131313141015dbdbdb5dd8dddf5d5b1fdf5ddbdfdf562e2e28062e2e282626262820282e282141014171413171714031717141313137d576f6f6d7763777d756c7f7d776f7f7d756c7f7d776f7f7d576f6f6d7763778262e2e28062e2e282626262820282e2eec6eefaead8fefaeedefefaaedededa76f6f6d7763777d756c7f7d776f7f7d5feffffffffffffffffffffffffffffff8a080a0b8a098b8b8a018b8b8a09898931314101417141317171403171714131282626262820282e28262e2e28062e2e71714031717141313131410141714131 (128 * ([6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨M, _hc, hrest⟩
  exact ⟨M, hrest⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
