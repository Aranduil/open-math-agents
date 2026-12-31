import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [65775, 65787, 66023, 66031, 66047, 66279, 66287, 66527, 66543, 66559, 66799, 66815, 67039, 67047, 67327, 67579, 67583, 67823, 68063, 68071, 68079, 68095, 68347, 68591, 68607, 68859, 68863, 69103, 69119, 69359, 69375, 82159, 82415, 82431, 82687, 82911, 82943, 83175, 83183, 83199, 83423, 83455, 83687, 83711, 83963, 83967, 84207, 84219, 84223, 84463, 84479, 84711, 84731, 84975, 84991, 85231, 85247, 85487, 85503, 85759, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347, 100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939, 115183, 115199, 115439, 115455, 115695, 115711, 115951, 115967, 116191, 116207, 116223, 116463, 116479, 116731, 116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
