import OMAReductions.R_oeis_a354499_R1_H1_R1

open OMA.S_oeis_a354499 OMA.R_oeis_a354499_R1_H1_R1

/-- These nine small divisors suffice for this finite interval. -/
private def divisors : List ℕ := [3,5,7,11,13,17,19,29,41]

private def obstructed (n : ℕ) : Bool :=
  (List.range 19).any fun k => divisors.any fun d =>
    ((2*k+1)^2 + 2*n) % d == 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem checked : ((List.range 1600).all fun t => obstructed (401+t)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a354499_R1_H1_R1.H1 := by
  intro n lo hi
  have h := List.all_eq_true.mp checked (n-401) (List.mem_range.mpr (by omega))
  rw [show 401+(n-401)=n by omega] at h
  obtain ⟨k,hk,hit⟩ := List.any_eq_true.mp h
  obtain ⟨d,hd,hdiv⟩ := List.any_eq_true.mp hit
  have bounds : 2 ≤ d ∧ d ≤ 41 := by simp [divisors] at hd; omega
  exact bound_of_witness (by have := List.mem_range.mp hk; omega)
    (not_prime_of_dvd bounds.1 (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)))
