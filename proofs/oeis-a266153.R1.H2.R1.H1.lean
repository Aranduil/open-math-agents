import OMAReductions.R_oeis_a266153_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a266153_R1_H2_R1.H1 := by
  intro n hgt hle
  interval_cases n
  · exact ⟨10, 25, 68, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨3, 19, 76, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨5, 12, 10, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨7, 49, 338, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨13, 31, 15, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨1, 11, 18, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨6, 14, 21, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨10, 52, 360, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨11, 35, 165, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨39, 135, 382, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨4, 11, 8, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨12, 38, 182, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨5, 79, 701, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨7, 26, 119, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨8, 23, 84, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨6, 17, 51, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨12, 37, 170, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨20, 179, 2361, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨7, 16, 26, by omega, by omega, by omega, by norm_num⟩
  · exact ⟨4, 20, 82, by omega, by omega, by omega, by norm_num⟩
