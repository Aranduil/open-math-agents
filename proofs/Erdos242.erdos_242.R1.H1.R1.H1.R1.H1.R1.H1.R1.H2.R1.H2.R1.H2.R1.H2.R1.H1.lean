import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → p%24 = 1 →     (p%840 = 1 ∨ p%840 = 121 ∨ p%840 = 169 ∨ p%840 = 289 ∨ p%840 = 361 ∨ p%840 = 529) →     (p%11 = 1 ∨ p%11 = 2 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 6 ∨ p%11 = 9) →     (p%13 = 1 ∨ p%13 = 2 ∨ p%13 = 3 ∨ p%13 = 4 ∨ p%13 = 5 ∨       p%13 = 7 ∨ p%13 = 9 ∨ p%13 = 10 ∨ p%13 = 12) →     (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →     (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →     5 ∣ p + 4 → 5 ∣ 4 * p + 1 →     (∀ c d : ℕ, 0 < c → 0 < d → c ^ 2 * d ≤ 144 → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →       q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →     (p % 7 = 2 ∨ p % 7 = 4) →     ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x+1/y+1/z

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp _ h840
  -- 840で割った余りと範囲から、候補は4個だけとなる。
  have hc : p = 841 ∨ p = 961 ∨ p = 1009 ∨ p = 1129 := by
    rcases h840 with h | h | h | h | h | h <;> omega
  -- 前の2個は平方数、後の2個は4を加えても5の倍数にならない。
  rcases hc with rfl | rfl | rfl | rfl
  · exact absurd (hp.eq_one_or_self_of_dvd 29 (by decide)) (by decide)
  · exact absurd (hp.eq_one_or_self_of_dvd 31 (by decide)) (by decide)
  · intro _ _ _ _ h5
    exact absurd h5 (by decide)
  · intro _ _ _ _ h5
    exact absurd h5 (by decide)
