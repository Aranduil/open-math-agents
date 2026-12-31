import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: The prime-gap argument adapts our proof in #404928.

/-!
Here k is at least 25. Starting at 600, each prime in the chain is at
most 25 above the previous bound. The first one at or above n works.
-/
theorem OMA.solution : OMA.R_mse_3683851_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi _ hsq
  have hk : 25 ≤ k := by
    by_contra! small
    have := Nat.pow_le_pow_left (show k ≤ 24 by omega) 2
    omega
  by_contra missed
  have step {a : ℕ} (b : ℕ) (ha : a < n) (hd : b ≤ a + 25) (hp : b.Prime) : b < n := by
    by_contra! h
    exact missed ⟨b, hp, h, by omega⟩
  have h600 : 600 < n := hlo
  have h619 := step 619 h600 (by decide) (by norm_num)
  have h643 := step 643 h619 (by decide) (by norm_num)
  have h661 := step 661 h643 (by decide) (by norm_num)
  have h683 := step 683 h661 (by decide) (by norm_num)
  have h701 := step 701 h683 (by decide) (by norm_num)
  have h719 := step 719 h701 (by decide) (by norm_num)
  have h743 := step 743 h719 (by decide) (by norm_num)
  have h761 := step 761 h743 (by decide) (by norm_num)
  have h773 := step 773 h761 (by decide) (by norm_num)
  have h797 := step 797 h773 (by decide) (by norm_num)
  have h821 := step 821 h797 (by decide) (by norm_num)
  have h839 := step 839 h821 (by decide) (by norm_num)
  have h863 := step 863 h839 (by decide) (by norm_num)
  have h887 := step 887 h863 (by decide) (by norm_num)
  have h911 := step 911 h887 (by decide) (by norm_num)
  have h929 := step 929 h911 (by decide) (by norm_num)
  have h953 := step 953 h929 (by decide) (by norm_num)
  have h977 := step 977 h953 (by decide) (by norm_num)
  have h997 := step 997 h977 (by decide) (by norm_num)
  have h1021 := step 1021 h997 (by decide) (by norm_num)
  have h1039 := step 1039 h1021 (by decide) (by norm_num)
  have h1063 := step 1063 h1039 (by decide) (by norm_num)
  have h1087 := step 1087 h1063 (by decide) (by norm_num)
  have h1109 := step 1109 h1087 (by decide) (by norm_num)
  have h1129 := step 1129 h1109 (by decide) (by norm_num)
  have h1153 := step 1153 h1129 (by decide) (by norm_num)
  have h1171 := step 1171 h1153 (by decide) (by norm_num)
  have h1193 := step 1193 h1171 (by decide) (by norm_num)
  have h1217 := step 1217 h1193 (by decide) (by norm_num)
  exact (by decide : ¬ 1217 < 1200) (lt_of_lt_of_le h1217 hhi)
