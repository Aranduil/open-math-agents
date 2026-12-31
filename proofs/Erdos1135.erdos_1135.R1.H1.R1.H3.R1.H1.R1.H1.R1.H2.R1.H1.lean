import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [159, 167, 223, 447, 667, 671, 703, 927, 959, 1439, 1471, 1487, 1695, 1743, 1951, 1959, 2207, 2215, 2255, 2463, 2511, 2715, 2751, 3007, 3231, 3279, 3519, 3739, 3751, 3791, 3999, 16551, 16607, 16799, 17051, 17087, 17343, 17823, 17855, 17871, 18075, 18127, 18335, 18591, 18599, 18847, 18879, 19103, 19391, 19615, 19647, 19903, 20123, 20135, 20159, 20175, 20415, 32927, 32935, 32991, 33215, 33435, 33439, 33471, 33727, 33951, 34207, 34239, 34459, 34463, 34511, 34719, 34727, 34975, 34983, 35263, 35483, 35519, 35775, 35999, 36007, 36031, 36047, 36255, 36287, 36303, 36507, 36559, 36767, 49319, 49375, 49819, 49823, 49855, 50079, 50111, 50335, 50591, 50623, 50639, 51111, 51359, 51367, 51615, 51647, 51879, 51919, 52135, 52159, 52383, 52639, 52671, 52891, 52895, 52903, 52943, 53151, 65703]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (301 < x ∧ x ≤ 602 ∧ x % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ))) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi hsmall h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (301 < x ∧ x ≤ 602 ∧ x % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ))) :=
    List.mem_filter.mpr ⟨h, decide_eq_true ⟨lo, hi, hsmall⟩⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
