import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/158253
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [91, 103, 111, 155, 639, 871, 895, 1115, 1127, 1383, 1407, 1639, 1663, 1895, 1919, 2139, 2151, 2175, 2919, 2943, 3175, 3199, 3227, 3431, 3711, 16475, 16487, 16495, 16539, 16987, 17023, 17243, 17255, 17279, 17499, 17535, 17563, 17791, 18023, 18047, 18267, 18279, 18303, 18535, 18543, 18791, 18843, 19055, 19071, 19303, 19327, 19559, 19567, 19583, 19611, 19815, 20095, 32871, 32879, 33127, 33371, 33407, 33627, 33639, 33883, 33947, 34175, 34395, 34431, 34663, 34919, 35227, 35439, 35687, 35695, 35711, 35943, 35951, 35967, 35995, 36199, 36463, 36479, 49243, 49263, 49307, 49755, 49791, 50011, 50023, 50047, 50279, 50331, 50559, 50791, 50815, 51047, 51071, 51291, 51303, 51327, 51559, 51823, 51839, 52079, 52095, 52327, 52351, 52379, 52583, 52863, 65627, 65639, 65647, 66175, 66407]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (301 < x ∧ x ≤ 602 ∧ x % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ))) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi hsmall h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (301 < x ∧ x ≤ 602 ∧ x % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ))) :=
    List.mem_filter.mpr ⟨h, decide_eq_true ⟨lo, hi, hsmall⟩⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
