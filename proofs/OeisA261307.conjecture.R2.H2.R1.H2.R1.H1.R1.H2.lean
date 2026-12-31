import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H1_R1

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro m q S k hmlo hmhi _ ham
  exfalso
  have h113 : a 113 = 0 := early_zeros.1
  have h114 : a 114 = 797 := restart_value 113 (by omega) h113
  have hrun1 (r : ℕ) (hr : r ≤ 4) : a (114 + r) = 797 - r := by
    rw [← h114]
    apply unit_run 114 r (by omega) (by omega)
    rw [h114]
    intro x hlo hhi
    have hx : 794 ≤ x := by omega
    interval_cases x <;> rfl
  have h118 : a 118 = 793 := hrun1 4 (by omega)
  have h119 : a 119 = 780 := by
    rw [positive_step 118 (by omega) (by omega), h118]
    rfl
  have hprime6299 : Nat.Prime 6299 := by norm_num
  have hrun2 (r : ℕ) (hr : r ≤ 780) : a (119 + r) = 780 - r := by
    rw [← h119]
    exact prime_run 119 r (by omega) (h119.symm ▸ hr)
      (by simpa only [h119] using hprime6299)
  have he := hrun2 (m - 119) (by omega)
  rw [show 119 + (m - 119) = m by omega] at he
  omega
