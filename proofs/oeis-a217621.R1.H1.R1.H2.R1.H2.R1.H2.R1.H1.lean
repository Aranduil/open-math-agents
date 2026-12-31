import OMAReductions.R_oeis_a217621_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a217621.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a217621.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 1470 < p → p ≤ 2940 → p.Prime → p % 3 = 1 →     (∃ y : ℕ, y ^ 2 = 2 * p + 1939) →     ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

set_option maxRecDepth 4096 in
private theorem a217621_unique (i : Fin 19) :
    let m := (i.val + 70) ^ 2
    let p := (m - 1939) / 2
    m = 2 * p + 1939 → p % 3 = 1 → p % 5 ≠ 0 → p % 19 ≠ 0 → p = 2311 := by
  revert i
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem a217621_recurrence :
    ((fun x : ℕ => (x ^ 2 + (2 ^ 2311 - 1) - 2) % (2 ^ 2311 - 1))^[2311 - 2]) 4 ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a217621_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro p hlo hhi hp hr ⟨y, hy⟩
  have lower : 70 ≤ y := by
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self (show y ≤ 69 by omega)
    rw [sq] at hy
    omega
  have upper : y ≤ 88 := by
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self (show 89 ≤ y by omega)
    rw [sq] at hy
    omega
  let i : Fin 19 := ⟨y - 70, by omega⟩
  have hi : i.val + 70 = y := Nat.sub_add_cancel lower
  have hdiv : (2 * p + 1939 - 1939) / 2 = p := by omega
  have hc := a217621_unique i
  dsimp only at hc
  rw [hi, hy, hdiv] at hc
  have h5 : p % 5 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have h19 : p % 19 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 19 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have heq := hc rfl hr h5 h19
  subst p
  exact a217621_recurrence
