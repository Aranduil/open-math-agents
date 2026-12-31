import OMAReductions.R_oeis_a083338_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a083338.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := 4 * i + 2
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

set_option maxHeartbeats 2000000 in
section
set_option maxRecDepth 4096 in
section
private theorem cases113 (i : ℕ) (lo : 113 ≤ i) (hi : i ≤ 127) : Row i := by
  interval_cases i
  exacts [⟨5, 449, by norm_num⟩, ⟨19, 439, by norm_num⟩, ⟨5, 457, by norm_num⟩, ⟨3, 463, by norm_num⟩, ⟨3, 467, by norm_num⟩, ⟨7, 467, by norm_num⟩, ⟨11, 467, by norm_num⟩, ⟨3, 479, by norm_num⟩, ⟨7, 479, by norm_num⟩, ⟨3, 487, by norm_num⟩, ⟨3, 491, by norm_num⟩, ⟨7, 491, by norm_num⟩, ⟨3, 499, by norm_num⟩, ⟨3, 503, by norm_num⟩, ⟨7, 503, by norm_num⟩]

private theorem cases128 (i : ℕ) (lo : 128 ≤ i) (hi : i ≤ 142) : Row i := by
  interval_cases i
  exacts [⟨5, 509, by norm_num⟩, ⟨19, 499, by norm_num⟩, ⟨13, 509, by norm_num⟩, ⟨3, 523, by norm_num⟩, ⟨7, 523, by norm_num⟩, ⟨11, 523, by norm_num⟩, ⟨17, 521, by norm_num⟩, ⟨19, 523, by norm_num⟩, ⟨5, 541, by norm_num⟩, ⟨3, 547, by norm_num⟩, ⟨7, 547, by norm_num⟩, ⟨11, 547, by norm_num⟩, ⟨5, 557, by norm_num⟩, ⟨3, 563, by norm_num⟩, ⟨7, 563, by norm_num⟩]

private theorem cases143 (i : ℕ) (lo : 143 ≤ i) (hi : i ≤ 157) : Row i := by
  interval_cases i
  exacts [⟨3, 571, by norm_num⟩, ⟨7, 571, by norm_num⟩, ⟨5, 577, by norm_num⟩, ⟨17, 569, by norm_num⟩, ⟨3, 587, by norm_num⟩, ⟨7, 587, by norm_num⟩, ⟨5, 593, by norm_num⟩, ⟨3, 599, by norm_num⟩, ⟨5, 601, by norm_num⟩, ⟨3, 607, by norm_num⟩, ⟨7, 607, by norm_num⟩, ⟨5, 613, by norm_num⟩, ⟨3, 619, by norm_num⟩, ⟨7, 619, by norm_num⟩, ⟨11, 619, by norm_num⟩]

private theorem cases158 (i : ℕ) (lo : 158 ≤ i) (hi : i ≤ 172) : Row i := by
  interval_cases i
  exacts [⟨3, 631, by norm_num⟩, ⟨7, 631, by norm_num⟩, ⟨11, 631, by norm_num⟩, ⟨3, 643, by norm_num⟩, ⟨3, 647, by norm_num⟩, ⟨7, 647, by norm_num⟩, ⟨5, 653, by norm_num⟩, ⟨3, 659, by norm_num⟩, ⟨5, 661, by norm_num⟩, ⟨11, 659, by norm_num⟩, ⟨13, 661, by norm_num⟩, ⟨5, 673, by norm_num⟩, ⟨5, 677, by norm_num⟩, ⟨3, 683, by norm_num⟩, ⟨7, 683, by norm_num⟩]

private theorem cases173 (i : ℕ) (lo : 173 ≤ i) (hi : i ≤ 187) : Row i := by
  interval_cases i
  exacts [⟨3, 691, by norm_num⟩, ⟨7, 691, by norm_num⟩, ⟨11, 691, by norm_num⟩, ⟨5, 701, by norm_num⟩, ⟨19, 691, by norm_num⟩, ⟨5, 709, by norm_num⟩, ⟨17, 701, by norm_num⟩, ⟨3, 719, by norm_num⟩, ⟨7, 719, by norm_num⟩, ⟨3, 727, by norm_num⟩, ⟨7, 727, by norm_num⟩, ⟨5, 733, by norm_num⟩, ⟨3, 739, by norm_num⟩, ⟨3, 743, by norm_num⟩, ⟨7, 743, by norm_num⟩]
end
end

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 113 ≤ i) (hi : i ≤ 187) : Row i := by
  by_cases hb113 : i ≤ 127
  · exact cases113 i (by omega) hb113
  by_cases hb128 : i ≤ 142
  · exact cases128 i (by omega) hb128
  by_cases hb143 : i ≤ 157
  · exact cases143 i (by omega) hb143
  by_cases hb158 : i ≤ 172
  · exact cases158 i (by omega) hb158
  exact cases173 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a083338_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  obtain ⟨u,huu⟩ := h0
  have h := allCases (n / 4) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 4 * (n / 4) + 2 by omega] at h
