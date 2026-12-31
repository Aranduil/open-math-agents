import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H1

private theorem bounded_digits_seventeen :
    ∀ m ∈ List.range 17, ∃ i ∈ List.range 13, (2 ^ (18 * m + 305) - 1) / 3 ^ i % 3 = 2 := by
  decide +kernel

private theorem bounded_digits_five :
    ∀ m ∈ List.range 17, ∃ i ∈ List.range 13, (2 ^ (18 * m + 311) - 1) / 3 ^ i % 3 = 2 := by
  decide +kernel

end OMA.P_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.R_OeisA259667_conjecture_1_R1_H2_R1 in
open OMA.P_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hgt hle hmod ha
  have hno := (odd_and_no_two ha (by omega)).2
  rcases hmod with h5 | h17
  · have hm : (k - 311) / 18 ∈ List.range 17 := List.mem_range.mpr (by omega)
    have hk : k = 18 * ((k - 311) / 18) + 311 := by omega
    obtain ⟨i, _, hi⟩ := bounded_digits_five ((k - 311) / 18) hm
    rw [← hk] at hi
    exact False.elim (hno (two_mem_digits i _ hi))
  · have hm : (k - 305) / 18 ∈ List.range 17 := List.mem_range.mpr (by omega)
    have hk : k = 18 * ((k - 305) / 18) + 305 := by omega
    obtain ⟨i, _, hi⟩ := bounded_digits_seventeen ((k - 305) / 18) hm
    rw [← hk] at hi
    exact False.elim (hno (two_mem_digits i _ hi))
