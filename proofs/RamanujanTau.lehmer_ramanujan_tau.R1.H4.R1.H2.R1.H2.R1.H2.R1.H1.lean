import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

set_option maxRecDepth 200000 in
theorem OMA.solution :
    OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hgt hle hmod _
  exfalso
  set m := p / 691
  have hp_eq : p = 691 * m + 690 := by omega
  have hm_lo : 361 ≤ m := by omega
  have hm_hi : m ≤ 406 := by omega
  rw [hp_eq] at hp
  interval_cases m <;> norm_num at hp
