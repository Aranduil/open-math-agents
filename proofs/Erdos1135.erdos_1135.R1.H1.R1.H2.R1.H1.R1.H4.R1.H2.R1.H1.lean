import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158256
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [183423, 183451, 183935, 196719, 196763, 197247, 197479, 197735, 198015, 198247, 198271, 198491, 198503, 198527, 198747, 198759, 198767, 198783, 199067, 199259, 199527, 199551, 199783, 199791, 199807, 199835, 200039, 200319, 213083, 213095, 213103, 213147, 213403, 213595, 213631, 213863, 213887, 214107, 214143, 214399, 214631, 214655, 214875, 214887, 214895, 214911, 215143, 215151, 215399, 215679, 215911, 215919, 215935, 216167, 216191, 216219, 216423, 216703, 229479, 229487, 229735, 229979, 230015, 230235, 230247, 230491, 230503, 230555, 230783, 231003, 231015, 231039, 231271, 231295, 231515, 231527, 231551, 231783, 231835, 232047, 232063, 232295, 232319, 232551, 232559, 232575, 232603, 232807, 233087, 245871, 245887, 245915, 246363, 246399, 246619, 246631, 246939, 247399, 247423, 247643, 247655, 247679, 247911, 247919, 248167, 248431, 248447, 248687, 248703, 248923, 248935, 248959, 248987, 249191, 249471]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
