import OMAReductions.R_oeis_a224242_R1_H2_R1

-- Credit: @yi908478-oss
-- The numerical input is listed in Alex Ratushnyak's https://oeis.org/A224242.
-- The square obstruction below applies to the full excluded family of #113612.

namespace OffFamilySquare

private theorem exclude {k u : ℕ} (lo : u^2 < 2*k+1)
    (hi : 2*k+1 < (u+1)^2) (n : ℕ) :
    k ≠ 2 ^ (n + 2) * (2 ^ (n + 1) - 1) := by
  intro h
  have pos : 0 < 2^(n+1) := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 2^(n+1) = t+1 := ⟨2^(n+1)-1, by omega⟩
  have he : 2*k+1 = (2*t+1)^2 := by
    rw [h, pow_succ 2 (n+1), ht, Nat.add_sub_cancel]
    ring
  rw [he] at lo hi
  rcases le_or_gt (2*t+1) u with hu | hu
  · exact (not_lt_of_ge (Nat.pow_le_pow_left hu 2)) lo
  · exact (not_lt_of_ge (Nat.pow_le_pow_left (Nat.succ_le_of_lt hu) 2)) hi

private theorem certificate : OMA.S_oeis_a224242.P 25239472 :=
  ⟨⟨9167, by decide +kernel⟩, ⟨7121, by decide +kernel⟩⟩

end OffFamilySquare

theorem OMA.solution : OMA.R_oeis_a224242_R1_H2_R1.H1 := by
  intro N hN _
  exact ⟨25239472, by omega, OffFamilySquare.certificate,
    OffFamilySquare.exclude (u := 7104) (by decide) (by decide)⟩
