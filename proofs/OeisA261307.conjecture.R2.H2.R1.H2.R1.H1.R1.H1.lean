import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H1_R1

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

private theorem no_zero_114_898 (m : ℕ) (h1 : 114 ≤ m) (h2 : m ≤ 898) : a m ≠ 0 := by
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
  by_cases hm : m ≤ 118
  · have he := hrun1 (m - 114) (by omega)
    rw [show 114 + (m - 114) = m by omega] at he
    omega
  · have he := hrun2 (m - 119) (by omega)
    rw [show 119 + (m - 119) = m by omega] at he
    omega

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro m q S k hmhi hmlo ham hq _ _ u b d hu0 hb0 hstep _ _ _ _ _ hex
  have hm : m = 113 := by
    by_contra hne
    exact no_zero_114_898 m (by omega) (by omega) ham
  subst hm
  have hq' : q = 797 := by omega
  subst hq'
  obtain ⟨j0, hj0, _⟩ := hex
  have hk0 : 0 < k := by omega
  obtain ⟨hd0, hle0, hb1eq, hgcd0, hfree0⟩ := hstep 0 hk0
  simp only [Nat.zero_add] at hle0 hb1eq hgcd0 hfree0
  rw [hu0] at hle0 hfree0
  rw [hb0] at hb1eq hgcd0 hfree0
  have hxge : 793 ≤ u 1 + d 0 := by
    by_contra hlt
    have h1 := hfree0 793 (by omega) (by omega)
    norm_num at h1
  have hxle : u 1 + d 0 ≤ 797 := hle0
  set x := u 1 + d 0 with hxdef
  have hx793 : x = 793 := by
    interval_cases x
    · rfl
    · norm_num at hgcd0; omega
    · norm_num at hgcd0; omega
    · norm_num at hgcd0; omega
    · norm_num at hgcd0; omega
  have hd0val : d 0 = 13 := by
    rw [hx793] at hgcd0
    norm_num at hgcd0
    exact hgcd0
  have hu1 : u 1 = 780 := by omega
  have hb1 : b 1 = 6299 := by omega
  have hprime6299 : Nat.Prime 6299 := by norm_num
  have hk1 : k = 1 := by
    by_contra hne
    obtain ⟨hd1, hle1, _, hgcd1, _⟩ := hstep 1 (by omega)
    rw [hu1] at hle1
    rw [hb1] at hgcd1
    have hdvd : d 1 ∣ 6299 := by
      rw [hgcd1]
      exact Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime hprime6299).mp hdvd with h1 | h2 <;> omega
  rw [hk1, hb1]
  exact hprime6299
