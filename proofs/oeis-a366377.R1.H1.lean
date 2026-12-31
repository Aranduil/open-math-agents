import OMAReductions.R_oeis_a366377_R1
import Mathlib

-- Credit: @jmillertasirio
/- The recurrence takes the same value at two and three, since
neither of these arguments has a proper divisor greater than one. -/

theorem OMA.solution : OMA.R_oeis_a366377_R1.H1 := by
  intro f inj h
  have hp (p : ℕ) (hp : p.Prime) : f p = 1 := by
    rw [h.2 p hp.one_lt]
    have hempty : p.divisors.filter (fun d => 1 < d ∧ d < p) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨hm, h₁, h₂⟩ := Finset.mem_filter.mp hd
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mem_divisors hm) with rfl | rfl <;> omega
    rw [hempty, Finset.sum_empty, add_zero]
  have he : f 2 = f 3 := (hp 2 Nat.prime_two).trans (hp 3 Nat.prime_three).symm
  exact (by decide : (2 : ℕ) ≠ 3) (inj he) |>.elim
