import OMAReductions.R_mo_304687_R1

open OMA.S_mo_304687

theorem OMA.solution : OMA.R_mo_304687_R1.H2 := by
  intro X q hq
  unfold fractions at hq
  rw [Finset.mem_biUnion] at hq
  obtain ⟨p, hp, ha⟩ := hq
  rw [Finset.mem_image] at ha
  obtain ⟨a, ha_mem, rfl⟩ := ha
  simp only [Finset.mem_Ico] at ha_mem
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by omega
    exact_mod_cast this
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have : 0 < a := by omega
    exact_mod_cast this
  have ha_lt : (a : ℝ) < (p : ℝ) := by exact_mod_cast ha_mem.2
  push_cast
  exact ⟨div_pos ha_pos hp_pos, (div_lt_one hp_pos).mpr ha_lt⟩
