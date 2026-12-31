import OMAReductions.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a099143.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a099143.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ k : ℕ, 602 < k → k ≤ 1204 → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →     ¬ Squarefree k → ¬ Squarefree (k + 6) → 3 ∣ k →     kempner k = kempner (k + 6) →     ¬ (kempner k).Prime →     (∀ p e : ℕ, p.Prime → 2 ≤ e → kempner k ≠ p ^ e) →     False

-- Source: https://lefttosolve.com/r/16430#reductions/oeis-a099143.R1.H2.R1.lean (kempner_mem)
-- Credit: @josephabickel (kempner_mem)

open OMA.R_oeis_a099143_R1_H2_R1 (kempner_mem)

-- k = 603 + 6i のとき、kとk+6の一方だけが t! を割り切るようにtを選ぶ。
private def cutoff (i : Fin 101) : ℕ :=
  ([29, 29, 23, 19, 19, 71, 43, 31, 31, 17, 17, 10, 10, 227, 11, 11, 47, 47, 79, 239,
    15, 14, 14, 19, 83, 23, 17, 17, 37, 29, 29, 53, 53, 89, 269, 13, 11, 11, 31, 31,
    281, 19, 19, 34, 34, 97, 59, 11, 11, 23, 43, 61, 61, 103, 103, 311, 9, 9, 29, 29,
    19, 13, 13, 47, 47, 37, 37, 67, 113, 31, 21, 21, 23, 347, 13, 13, 71, 17, 17, 38,
    22, 22, 73, 41, 41, 53, 15, 15, 29, 127, 127, 11, 11, 43, 23, 23, 79, 79, 19, 19,
    31] : List ℕ).getD i.val 0

private theorem separates : ∀ i : Fin 101,
    let t := cutoff i
    let k := 603 + 6 * i.val
    ¬ ((1 ≤ t ∧ k ∣ t.factorial) ↔ (1 ≤ t ∧ k + 6 ∣ t.factorial)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hodd _ _ _ _ hthree heq _ _
  obtain ⟨j, hj⟩ := hodd
  have hm := Nat.mod_eq_zero_of_dvd hthree
  let i : Fin 101 := ⟨(k - 603) / 6, by omega⟩
  have hk : 603 + 6 * i.val = k := by dsimp [i]; omega
  have hs := separates i
  dsimp only at hs
  rw [hk] at hs
  apply hs
  rw [← kempner_mem (n := k) (by omega), ← kempner_mem (n := k + 6) (by omega), heq]
