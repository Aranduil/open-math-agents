import OMAReductions.R_oeis_a370394_R1_H1_R1

-- Local reduction of OMA.R_oeis_a370394_R1_H1_R1.H1. Based on Cameron-Lyons’ affine descent.
-- For each base residue, split the quotient modulo 9. The remaining
-- hypotheses contain only classes not discharged by the 15-step certificates.
namespace OMA.R_oeis_a370394_R1_H1_R1_H1_R1

open OMA.S_oeis_a370394

def H1 : Prop := ∀ n : ℕ, (n % 39366 = 5247 ∨ n % 39366 = 18369 ∨ n % 39366 = 31491) → ∃ k : ℕ, f^[k] n < n

def H2 : Prop := ∀ n : ℕ, (n % 39366 = 10107 ∨ n % 39366 = 23229 ∨ n % 39366 = 36351) → ∃ k : ℕ, f^[k] n < n

open OMA.R_oeis_a370394_R1 (st)

set_option maxHeartbeats 800000 in
lemma drop_873 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 873) < (39366 * t + 873) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 873) (196830 * t + 4366) (by omega)]
  rw [st (196830 * t + 4366) (65610 * t + 1455) (by omega)]
  rw [st (65610 * t + 1455) (328050 * t + 7276) (by omega)]
  rw [st (328050 * t + 7276) (109350 * t + 2425) (by omega)]
  rw [st (109350 * t + 2425) (546750 * t + 12126) (by omega)]
  rw [st (546750 * t + 12126) (182250 * t + 4042) (by omega)]
  rw [st (182250 * t + 4042) (60750 * t + 1347) (by omega)]
  rw [st (60750 * t + 1347) (303750 * t + 6736) (by omega)]
  rw [st (303750 * t + 6736) (101250 * t + 2245) (by omega)]
  rw [st (101250 * t + 2245) (506250 * t + 11226) (by omega)]
  rw [st (506250 * t + 11226) (168750 * t + 3742) (by omega)]
  rw [st (168750 * t + 3742) (56250 * t + 1247) (by omega)]
  rw [st (56250 * t + 1247) (281250 * t + 6236) (by omega)]
  rw [st (281250 * t + 6236) (93750 * t + 2078) (by omega)]
  rw [st (93750 * t + 2078) (31250 * t + 692) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9621 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 9621) < (39366 * t + 9621) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 9621) (196830 * t + 48106) (by omega)]
  rw [st (196830 * t + 48106) (65610 * t + 16035) (by omega)]
  rw [st (65610 * t + 16035) (328050 * t + 80176) (by omega)]
  rw [st (328050 * t + 80176) (109350 * t + 26725) (by omega)]
  rw [st (109350 * t + 26725) (546750 * t + 133626) (by omega)]
  rw [st (546750 * t + 133626) (182250 * t + 44542) (by omega)]
  rw [st (182250 * t + 44542) (60750 * t + 14847) (by omega)]
  rw [st (60750 * t + 14847) (303750 * t + 74236) (by omega)]
  rw [st (303750 * t + 74236) (101250 * t + 24745) (by omega)]
  rw [st (101250 * t + 24745) (506250 * t + 123726) (by omega)]
  rw [st (506250 * t + 123726) (168750 * t + 41242) (by omega)]
  rw [st (168750 * t + 41242) (56250 * t + 13747) (by omega)]
  rw [st (56250 * t + 13747) (281250 * t + 68736) (by omega)]
  rw [st (281250 * t + 68736) (93750 * t + 22912) (by omega)]
  rw [st (93750 * t + 22912) (31250 * t + 7637) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_13995 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 13995) < (39366 * t + 13995) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 13995) (196830 * t + 69976) (by omega)]
  rw [st (196830 * t + 69976) (65610 * t + 23325) (by omega)]
  rw [st (65610 * t + 23325) (328050 * t + 116626) (by omega)]
  rw [st (328050 * t + 116626) (109350 * t + 38875) (by omega)]
  rw [st (109350 * t + 38875) (546750 * t + 194376) (by omega)]
  rw [st (546750 * t + 194376) (182250 * t + 64792) (by omega)]
  rw [st (182250 * t + 64792) (60750 * t + 21597) (by omega)]
  rw [st (60750 * t + 21597) (303750 * t + 107986) (by omega)]
  rw [st (303750 * t + 107986) (101250 * t + 35995) (by omega)]
  rw [st (101250 * t + 35995) (506250 * t + 179976) (by omega)]
  rw [st (506250 * t + 179976) (168750 * t + 59992) (by omega)]
  rw [st (168750 * t + 59992) (56250 * t + 19997) (by omega)]
  rw [st (56250 * t + 19997) (281250 * t + 99986) (by omega)]
  rw [st (281250 * t + 99986) (93750 * t + 33328) (by omega)]
  rw [st (93750 * t + 33328) (31250 * t + 11109) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_22743 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 22743) < (39366 * t + 22743) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 22743) (196830 * t + 113716) (by omega)]
  rw [st (196830 * t + 113716) (65610 * t + 37905) (by omega)]
  rw [st (65610 * t + 37905) (328050 * t + 189526) (by omega)]
  rw [st (328050 * t + 189526) (109350 * t + 63175) (by omega)]
  rw [st (109350 * t + 63175) (546750 * t + 315876) (by omega)]
  rw [st (546750 * t + 315876) (182250 * t + 105292) (by omega)]
  rw [st (182250 * t + 105292) (60750 * t + 35097) (by omega)]
  rw [st (60750 * t + 35097) (303750 * t + 175486) (by omega)]
  rw [st (303750 * t + 175486) (101250 * t + 58495) (by omega)]
  rw [st (101250 * t + 58495) (506250 * t + 292476) (by omega)]
  rw [st (506250 * t + 292476) (168750 * t + 97492) (by omega)]
  rw [st (168750 * t + 97492) (56250 * t + 32497) (by omega)]
  rw [st (56250 * t + 32497) (281250 * t + 162486) (by omega)]
  rw [st (281250 * t + 162486) (93750 * t + 54162) (by omega)]
  rw [st (93750 * t + 54162) (31250 * t + 18054) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27117 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 27117) < (39366 * t + 27117) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 27117) (196830 * t + 135586) (by omega)]
  rw [st (196830 * t + 135586) (65610 * t + 45195) (by omega)]
  rw [st (65610 * t + 45195) (328050 * t + 225976) (by omega)]
  rw [st (328050 * t + 225976) (109350 * t + 75325) (by omega)]
  rw [st (109350 * t + 75325) (546750 * t + 376626) (by omega)]
  rw [st (546750 * t + 376626) (182250 * t + 125542) (by omega)]
  rw [st (182250 * t + 125542) (60750 * t + 41847) (by omega)]
  rw [st (60750 * t + 41847) (303750 * t + 209236) (by omega)]
  rw [st (303750 * t + 209236) (101250 * t + 69745) (by omega)]
  rw [st (101250 * t + 69745) (506250 * t + 348726) (by omega)]
  rw [st (506250 * t + 348726) (168750 * t + 116242) (by omega)]
  rw [st (168750 * t + 116242) (56250 * t + 38747) (by omega)]
  rw [st (56250 * t + 38747) (281250 * t + 193736) (by omega)]
  rw [st (281250 * t + 193736) (93750 * t + 64578) (by omega)]
  rw [st (93750 * t + 64578) (31250 * t + 21526) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_35865 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 35865) < (39366 * t + 35865) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 35865) (196830 * t + 179326) (by omega)]
  rw [st (196830 * t + 179326) (65610 * t + 59775) (by omega)]
  rw [st (65610 * t + 59775) (328050 * t + 298876) (by omega)]
  rw [st (328050 * t + 298876) (109350 * t + 99625) (by omega)]
  rw [st (109350 * t + 99625) (546750 * t + 498126) (by omega)]
  rw [st (546750 * t + 498126) (182250 * t + 166042) (by omega)]
  rw [st (182250 * t + 166042) (60750 * t + 55347) (by omega)]
  rw [st (60750 * t + 55347) (303750 * t + 276736) (by omega)]
  rw [st (303750 * t + 276736) (101250 * t + 92245) (by omega)]
  rw [st (101250 * t + 92245) (506250 * t + 461226) (by omega)]
  rw [st (506250 * t + 461226) (168750 * t + 153742) (by omega)]
  rw [st (168750 * t + 153742) (56250 * t + 51247) (by omega)]
  rw [st (56250 * t + 51247) (281250 * t + 256236) (by omega)]
  rw [st (281250 * t + 256236) (93750 * t + 85412) (by omega)]
  rw [st (93750 * t + 85412) (31250 * t + 28470) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_1359 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 1359) < (39366 * t + 1359) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 1359) (196830 * t + 6796) (by omega)]
  rw [st (196830 * t + 6796) (65610 * t + 2265) (by omega)]
  rw [st (65610 * t + 2265) (328050 * t + 11326) (by omega)]
  rw [st (328050 * t + 11326) (109350 * t + 3775) (by omega)]
  rw [st (109350 * t + 3775) (546750 * t + 18876) (by omega)]
  rw [st (546750 * t + 18876) (182250 * t + 6292) (by omega)]
  rw [st (182250 * t + 6292) (60750 * t + 2097) (by omega)]
  rw [st (60750 * t + 2097) (303750 * t + 10486) (by omega)]
  rw [st (303750 * t + 10486) (101250 * t + 3495) (by omega)]
  rw [st (101250 * t + 3495) (506250 * t + 17476) (by omega)]
  rw [st (506250 * t + 17476) (168750 * t + 5825) (by omega)]
  rw [st (168750 * t + 5825) (843750 * t + 29126) (by omega)]
  rw [st (843750 * t + 29126) (281250 * t + 9708) (by omega)]
  rw [st (281250 * t + 9708) (93750 * t + 3236) (by omega)]
  rw [st (93750 * t + 3236) (31250 * t + 1078) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_5733 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 5733) < (39366 * t + 5733) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 5733) (196830 * t + 28666) (by omega)]
  rw [st (196830 * t + 28666) (65610 * t + 9555) (by omega)]
  rw [st (65610 * t + 9555) (328050 * t + 47776) (by omega)]
  rw [st (328050 * t + 47776) (109350 * t + 15925) (by omega)]
  rw [st (109350 * t + 15925) (546750 * t + 79626) (by omega)]
  rw [st (546750 * t + 79626) (182250 * t + 26542) (by omega)]
  rw [st (182250 * t + 26542) (60750 * t + 8847) (by omega)]
  rw [st (60750 * t + 8847) (303750 * t + 44236) (by omega)]
  rw [st (303750 * t + 44236) (101250 * t + 14745) (by omega)]
  rw [st (101250 * t + 14745) (506250 * t + 73726) (by omega)]
  rw [st (506250 * t + 73726) (168750 * t + 24575) (by omega)]
  rw [st (168750 * t + 24575) (843750 * t + 122876) (by omega)]
  rw [st (843750 * t + 122876) (281250 * t + 40958) (by omega)]
  rw [st (281250 * t + 40958) (93750 * t + 13652) (by omega)]
  rw [st (93750 * t + 13652) (31250 * t + 4550) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_14481 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 14481) < (39366 * t + 14481) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 14481) (196830 * t + 72406) (by omega)]
  rw [st (196830 * t + 72406) (65610 * t + 24135) (by omega)]
  rw [st (65610 * t + 24135) (328050 * t + 120676) (by omega)]
  rw [st (328050 * t + 120676) (109350 * t + 40225) (by omega)]
  rw [st (109350 * t + 40225) (546750 * t + 201126) (by omega)]
  rw [st (546750 * t + 201126) (182250 * t + 67042) (by omega)]
  rw [st (182250 * t + 67042) (60750 * t + 22347) (by omega)]
  rw [st (60750 * t + 22347) (303750 * t + 111736) (by omega)]
  rw [st (303750 * t + 111736) (101250 * t + 37245) (by omega)]
  rw [st (101250 * t + 37245) (506250 * t + 186226) (by omega)]
  rw [st (506250 * t + 186226) (168750 * t + 62075) (by omega)]
  rw [st (168750 * t + 62075) (843750 * t + 310376) (by omega)]
  rw [st (843750 * t + 310376) (281250 * t + 103458) (by omega)]
  rw [st (281250 * t + 103458) (93750 * t + 34486) (by omega)]
  rw [st (93750 * t + 34486) (31250 * t + 11495) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_18855 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 18855) < (39366 * t + 18855) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 18855) (196830 * t + 94276) (by omega)]
  rw [st (196830 * t + 94276) (65610 * t + 31425) (by omega)]
  rw [st (65610 * t + 31425) (328050 * t + 157126) (by omega)]
  rw [st (328050 * t + 157126) (109350 * t + 52375) (by omega)]
  rw [st (109350 * t + 52375) (546750 * t + 261876) (by omega)]
  rw [st (546750 * t + 261876) (182250 * t + 87292) (by omega)]
  rw [st (182250 * t + 87292) (60750 * t + 29097) (by omega)]
  rw [st (60750 * t + 29097) (303750 * t + 145486) (by omega)]
  rw [st (303750 * t + 145486) (101250 * t + 48495) (by omega)]
  rw [st (101250 * t + 48495) (506250 * t + 242476) (by omega)]
  rw [st (506250 * t + 242476) (168750 * t + 80825) (by omega)]
  rw [st (168750 * t + 80825) (843750 * t + 404126) (by omega)]
  rw [st (843750 * t + 404126) (281250 * t + 134708) (by omega)]
  rw [st (281250 * t + 134708) (93750 * t + 44902) (by omega)]
  rw [st (93750 * t + 44902) (31250 * t + 14967) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27603 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 27603) < (39366 * t + 27603) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 27603) (196830 * t + 138016) (by omega)]
  rw [st (196830 * t + 138016) (65610 * t + 46005) (by omega)]
  rw [st (65610 * t + 46005) (328050 * t + 230026) (by omega)]
  rw [st (328050 * t + 230026) (109350 * t + 76675) (by omega)]
  rw [st (109350 * t + 76675) (546750 * t + 383376) (by omega)]
  rw [st (546750 * t + 383376) (182250 * t + 127792) (by omega)]
  rw [st (182250 * t + 127792) (60750 * t + 42597) (by omega)]
  rw [st (60750 * t + 42597) (303750 * t + 212986) (by omega)]
  rw [st (303750 * t + 212986) (101250 * t + 70995) (by omega)]
  rw [st (101250 * t + 70995) (506250 * t + 354976) (by omega)]
  rw [st (506250 * t + 354976) (168750 * t + 118325) (by omega)]
  rw [st (168750 * t + 118325) (843750 * t + 591626) (by omega)]
  rw [st (843750 * t + 591626) (281250 * t + 197208) (by omega)]
  rw [st (281250 * t + 197208) (93750 * t + 65736) (by omega)]
  rw [st (93750 * t + 65736) (31250 * t + 21912) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_31977 (t : ℕ) : ∃ k : ℕ, f^[k] (39366 * t + 31977) < (39366 * t + 31977) := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (39366 * t + 31977) (196830 * t + 159886) (by omega)]
  rw [st (196830 * t + 159886) (65610 * t + 53295) (by omega)]
  rw [st (65610 * t + 53295) (328050 * t + 266476) (by omega)]
  rw [st (328050 * t + 266476) (109350 * t + 88825) (by omega)]
  rw [st (109350 * t + 88825) (546750 * t + 444126) (by omega)]
  rw [st (546750 * t + 444126) (182250 * t + 148042) (by omega)]
  rw [st (182250 * t + 148042) (60750 * t + 49347) (by omega)]
  rw [st (60750 * t + 49347) (303750 * t + 246736) (by omega)]
  rw [st (303750 * t + 246736) (101250 * t + 82245) (by omega)]
  rw [st (101250 * t + 82245) (506250 * t + 411226) (by omega)]
  rw [st (506250 * t + 411226) (168750 * t + 137075) (by omega)]
  rw [st (168750 * t + 137075) (843750 * t + 685376) (by omega)]
  rw [st (843750 * t + 685376) (281250 * t + 228458) (by omega)]
  rw [st (281250 * t + 228458) (93750 * t + 76152) (by omega)]
  rw [st (93750 * t + 76152) (31250 * t + 25384) (by omega)]
  omega

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H1_R1.H1 := by
  intro h₁ h₂ n hn
  have eq := Nat.mod_add_div n 4374
  have eq2 := Nat.mod_add_div (n / 4374) 9
  have splitQ : n / 4374 % 9 = 0 ∨ n / 4374 % 9 = 1 ∨ n / 4374 % 9 = 2 ∨ n / 4374 % 9 = 3 ∨ n / 4374 % 9 = 4 ∨ n / 4374 % 9 = 5 ∨ n / 4374 % 9 = 6 ∨ n / 4374 % 9 = 7 ∨ n / 4374 % 9 = 8 := by omega
  rcases hn with h | h
  · rcases splitQ with hj | hj | hj | hj | hj | hj | hj | hj | hj
    · have hrep : n = 39366 * (n / 39366) + 873 := by omega
      exact hrep.symm ▸ drop_873 (n / 39366)
    · exact h₁ n (by omega)
    · have hrep : n = 39366 * (n / 39366) + 9621 := by omega
      exact hrep.symm ▸ drop_9621 (n / 39366)
    · have hrep : n = 39366 * (n / 39366) + 13995 := by omega
      exact hrep.symm ▸ drop_13995 (n / 39366)
    · exact h₁ n (by omega)
    · have hrep : n = 39366 * (n / 39366) + 22743 := by omega
      exact hrep.symm ▸ drop_22743 (n / 39366)
    · have hrep : n = 39366 * (n / 39366) + 27117 := by omega
      exact hrep.symm ▸ drop_27117 (n / 39366)
    · exact h₁ n (by omega)
    · have hrep : n = 39366 * (n / 39366) + 35865 := by omega
      exact hrep.symm ▸ drop_35865 (n / 39366)
  · rcases splitQ with hj | hj | hj | hj | hj | hj | hj | hj | hj
    · have hrep : n = 39366 * (n / 39366) + 1359 := by omega
      exact hrep.symm ▸ drop_1359 (n / 39366)
    · have hrep : n = 39366 * (n / 39366) + 5733 := by omega
      exact hrep.symm ▸ drop_5733 (n / 39366)
    · exact h₂ n (by omega)
    · have hrep : n = 39366 * (n / 39366) + 14481 := by omega
      exact hrep.symm ▸ drop_14481 (n / 39366)
    · have hrep : n = 39366 * (n / 39366) + 18855 := by omega
      exact hrep.symm ▸ drop_18855 (n / 39366)
    · exact h₂ n (by omega)
    · have hrep : n = 39366 * (n / 39366) + 27603 := by omega
      exact hrep.symm ▸ drop_27603 (n / 39366)
    · have hrep : n = 39366 * (n / 39366) + 31977 := by omega
      exact hrep.symm ▸ drop_31977 (n / 39366)
    · exact h₂ n (by omega)

end OMA.R_oeis_a370394_R1_H1_R1_H1_R1
