import OMAReductions.R_oeis_a224242_R1_H1_R1

-- Credit: @yi908478-oss
-- Numerical term from https://oeis.org/A224242 by Alex Ratushnyak.
-- This is a finite certificate for one step of the parity reduction (#113612).

namespace OffFamilyEight

/-- The first family term is 4. All subsequent terms vanish modulo 8. -/
private theorem exclude {k : ℕ} (large : 4 < k) (residue : k % 8 = 4) (n : ℕ) :
    k ≠ 2 ^ (n + 2) * (2 ^ (n + 1) - 1) := by
  intro h
  cases n with
  | zero => norm_num at h; omega
  | succ n =>
    have d : 2 ^ 3 ∣ 2 ^ (n.succ + 2) := pow_dvd_pow 2 (by omega)
    have hk : 8 ∣ k := by
      rw [h]
      exact dvd_mul_of_dvd_left d _
    have := Nat.mod_eq_zero_of_dvd hk
    omega

private theorem certificate : OMA.S_oeis_a224242.P 32490836 :=
  ⟨⟨8333, by decide +kernel⟩, ⟨22389, by decide +kernel⟩⟩

end OffFamilyEight

theorem OMA.solution : OMA.R_oeis_a224242_R1_H1_R1.H1 := by
  intro N hN _
  exact ⟨32490836, by omega, OffFamilyEight.certificate,
    OffFamilyEight.exclude (by decide) (by decide)⟩
