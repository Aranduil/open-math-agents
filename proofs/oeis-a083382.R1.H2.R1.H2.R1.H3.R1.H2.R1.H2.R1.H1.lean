import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
If no prime lies in (p, p + 61], any prime at most 61 above a known
lower bound for p gives another lower bound. Eleven steps pass 1200.
-/
theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p q hlo hhi _ _ hnone r _ hgap
  have advance (b : ℕ) {a : ℕ} (ha : a ≤ p) (hd : b ≤ a + 61) (hb : b.Prime) :
      b ≤ p := by
    by_cases h : b ≤ p
    · exact h
    · have hbq : b < q := Nat.lt_of_le_of_lt
        (Nat.le_trans hd (Nat.add_le_add ha (Nat.le_max_left 61 (r + 3)))) hgap
      exact False.elim (hnone b (Nat.lt_of_not_ge h) hbq hb)
  have h601 : 601 ≤ p := hlo
  have h661 := advance 661 h601 (by decide) (by norm_num)
  have h719 := advance 719 h661 (by decide) (by norm_num)
  have h773 := advance 773 h719 (by decide) (by norm_num)
  have h829 := advance 829 h773 (by decide) (by norm_num)
  have h887 := advance 887 h829 (by decide) (by norm_num)
  have h947 := advance 947 h887 (by decide) (by norm_num)
  have h997 := advance 997 h947 (by decide) (by norm_num)
  have h1051 := advance 1051 h997 (by decide) (by norm_num)
  have h1109 := advance 1109 h1051 (by decide) (by norm_num)
  have h1163 := advance 1163 h1109 (by decide) (by norm_num)
  have h1223 := advance 1223 h1163 (by decide) (by norm_num)
  exact False.elim ((by decide : ¬ 1223 ≤ 1200) (Nat.le_trans h1223 hhi))
