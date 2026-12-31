import OMAReductions.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1
-- Prime decider and witness-table machinery reused from the merged proof
-- proofs/OeisA229969.conjecture_3b.R1.H2.R1.H1.lean; witnesses recomputed for this range.

def t (F B : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => Nat.blt 0 k && Nat.blt k.succ ((B + 1) ^ 2) &&
    Nat.beq (Nat.gcd k.succ (bif Nat.blt k B then k.factorial else F)) 1

theorem tp (B m : ℕ) (h : t B.factorial B m = true) : m.Prime := by
  cases m with
  | zero => exact absurd h (by simp [t])
  | succ k =>
    simp only [t, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.succ_eq_add_one] at h
    obtain ⟨⟨h1, h2⟩, g⟩ := h
    have := Nat.sqrt_lt'.2 h2
    have := Nat.sqrt_lt_self (show 1 < k + 1 by omega)
    refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun d d2 hd hdv => ?_⟩
    have e : ∃ j, d ≤ j ∧ Nat.gcd (k + 1) j.factorial = 1 := by
      cases q : Nat.blt k B <;> rw [q] at g
      · exact ⟨B, by omega, g⟩
      · exact ⟨k, by omega, g⟩
    obtain ⟨j, hj, g⟩ := e
    have := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) hj)
    rw [g, Nat.dvd_one] at this
    omega

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1.H1 := fun n g1 g2 => by
  have T : ∀ b < 11, fo (fun F => (List.range' (3001 + 500 * b) 500).all (fo fun n =>
      (List.range 1194).any fun i => Nat.ble (2 + (0 + 1 + i)) n && Nat.blt 0 (n - (2 + (0 + 1 + i))) && t F 5388 (2 * (0 + 1 + i) + 1) && t F 5388 (2 * (n - (2 + (0 + 1 + i))) + 1) && t F 5388 (4 * (0 + 1 + i) * (n - (2 + (0 + 1 + i))) + 1))) (Nat.factorial 5388) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((n - 3001) / 500) (by omega))) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.mem_range] at T
  obtain ⟨i, -, ⟨⟨⟨⟨s1, c2⟩, c4⟩, c5⟩, c6⟩⟩ := T
  exact ⟨0 + 1 + i, n - (2 + (0 + 1 + i)), by omega, c2, by omega, tp _ _ c4, tp _ _ c5, tp _ _ c6⟩
