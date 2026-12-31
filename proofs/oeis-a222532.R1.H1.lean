import OMAReductions.R_oeis_a222532_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A222532 (Zhi-Wei Sun)
-- For the unique even prime both sequences already agree at their
-- first terms. No existence assumption on the next prime is needed.

theorem OMA.solution : OMA.R_oeis_a222532_R1.H1 := by
  intro p he hp
  have h : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.dvd_of_mod_eq_zero he) |>.symm
  subst p
  exact ⟨0, 0, Nat.prime_two, rfl⟩
