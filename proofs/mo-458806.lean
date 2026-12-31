import OMAStatements.S_mo_458806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    have h1 : z.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact h p hp (Int.natCast_dvd.mpr hpd)
    rcases Int.natAbs_eq z with h2 | h2 <;> rw [h1] at h2 <;> simp [h2]
  · rintro (rfl | rfl) p hp hd
    · exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)
    · have : (p : ℤ) ∣ 1 := by simpa using hd
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
