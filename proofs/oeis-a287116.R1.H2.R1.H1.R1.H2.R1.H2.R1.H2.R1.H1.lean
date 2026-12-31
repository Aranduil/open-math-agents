import OMAReductions.R_oeis_a287116_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a287116.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a287116.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → n % 32 = 17 → ¬ IsSquare n →     (∀ a q : ℕ, 0 < a → a ≤ 100 → q ∣ n + a → ¬ 4 * a ∣ q + 1) →     (∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 100 → q ∣ n + 4 * a * a * k → ¬ 4 * a * k ∣ q + 1) →     Rep n

-- n = 625 + 32i の順に、第1の全称仮定に反する (a, q) を並べる。
-- i = 0 のときだけ n = 25² なので、表の先頭の組は使わない。
private def pair (i : Fin 18) : ℕ × ℕ :=
  [(0, 0), (1, 7), (1, 3), (1, 19), (2, 151), (1, 3),
   (2, 7), (2, 23), (1, 3), (2, 15), (1, 11), (1, 3),
   (3, 11), (2, 7), (1, 3), (1, 7), (3, 95), (1, 3)].getD i.val (0, 0)

private theorem checked (i : Fin 18) :
    625 + 32 * i.val = 25 * 25 ∨
    (0 < (pair i).1 ∧ (pair i).1 ≤ 100 ∧ (pair i).2 ∣ 625 + 32 * i.val + (pair i).1 ∧
      4 * (pair i).1 ∣ (pair i).2 + 1) := by
  revert i
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hns hdiv _
  let i : Fin 18 := ⟨n / 32 - 19, by omega⟩
  have hn : n = 625 + 32 * i.val := by
    dsimp [i]
    omega
  exfalso
  rcases checked i with hs | ⟨ha, hb, hq, hd⟩
  · exact hns ⟨25, hn.trans hs⟩
  · exact hdiv (pair i).1 (pair i).2 ha hb (by rw [hn]; exact hq) hd
