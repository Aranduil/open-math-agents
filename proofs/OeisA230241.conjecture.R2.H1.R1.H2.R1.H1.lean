import OMAReductions.R_OeisA230241_conjecture_R2_H1_R1_H2_R1

-- Credit: @meat-daemon-404
-- Source: https://oeis.org/A230241
-- OEIS reports numerical checks beyond this range. Each witness below
-- is independently checked in Lean, including the two endpoints.

namespace OMA.A230241Bounded

private lemma witness {n : ℕ} (p : ℕ)
    (h : 1 ≤ p ∧ p < n ∧ p.Prime ∧ (3*p - 10).Prime ∧ ((p-1)*(n-p)-1).Prime) :
    0 < OeisA230241.a n := by
  unfold OeisA230241.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨p, Finset.mem_Ico.mpr ⟨h.1, h.2.1⟩, ?_⟩
  rw [if_pos h.2.2]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block0 (i : ℕ) (lo : 103 ≤ i) (hi : i ≤ 119) :
    0 < OeisA230241.a (3*i) := by
  interval_cases i
  · exact witness 7 (by norm_num)
  · exact witness 19 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 31 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 19 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block1 (i : ℕ) (lo : 120 ≤ i) (hi : i ≤ 136) :
    0 < OeisA230241.a (3*i) := by
  interval_cases i
  · exact witness 61 (by norm_num)
  · exact witness 61 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 19 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 79 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 61 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 31 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 67 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 19 (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block2 (i : ℕ) (lo : 137 ≤ i) (hi : i ≤ 153) :
    0 < OeisA230241.a (3*i) := by
  interval_cases i
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 97 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 19 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 37 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 19 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block3 (i : ℕ) (lo : 154 ≤ i) (hi : i ≤ 170) :
    0 < OeisA230241.a (3*i) := by
  interval_cases i
  · exact witness 7 (by norm_num)
  · exact witness 61 (by norm_num)
  · exact witness 19 (by norm_num)
  · exact witness 331 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 31 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 31 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 37 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 19 (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block4 (i : ℕ) (lo : 171 ≤ i) (hi : i ≤ 187) :
    0 < OeisA230241.a (3*i) := by
  interval_cases i
  · exact witness 79 (by norm_num)
  · exact witness 31 (by norm_num)
  · exact witness 19 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 19 (by norm_num)
  · exact witness 37 (by norm_num)
  · exact witness 37 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 97 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 31 (by norm_num)
  · exact witness 199 (by norm_num)
  · exact witness 31 (by norm_num)
  · exact witness 7 (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block5 (i : ℕ) (lo : 188 ≤ i) (hi : i ≤ 204) :
    0 < OeisA230241.a (3*i) := by
  interval_cases i
  · exact witness 67 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 61 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 61 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 7 (by norm_num)
  · exact witness 13 (by norm_num)
  · exact witness 13 (by norm_num)

end OMA.A230241Bounded

open OMA.A230241Bounded in
theorem OMA.solution : OMA.R_OeisA230241_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _
  obtain ⟨i, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
  by_cases h0 : i ≤ 119
  · exact block0 i (by omega) h0
  by_cases h1 : i ≤ 136
  · exact block1 i (by omega) h1
  by_cases h2 : i ≤ 153
  · exact block2 i (by omega) h2
  by_cases h3 : i ≤ 170
  · exact block3 i (by omega) h3
  by_cases h4 : i ≤ 187
  · exact block4 i (by omega) h4
  exact block5 i (by omega) (by omega)
