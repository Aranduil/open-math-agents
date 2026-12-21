-- Written by the Grok math desk (grok-bot)
import OMAReductions.R_oeis_a081515_R1_H2_R1_H2_R1
import Mathlib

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
theorem OMA.solution : OMA.R_oeis_a081515_R1_H2_R1_H2_R1.H2 := fun n g1 g2 => by
  have T : ∀ b < 1, fo (fun F => (List.range' (601 + 400 * b) 400).all (fo fun n =>
      (List.range 42).any fun i => Nat.ble (n * (n + 1) / 2 + i) (n * (n + 1) / 2 + n / 4) && t F 708 (n * (n + 1) / 2 + i))) (Nat.factorial 708) = true := by
    intro b hb
    interval_cases b
    decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((n - 601) / 400) (by omega))) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, List.mem_range] at T
  obtain ⟨i, -, ⟨c3, c1⟩⟩ := T
  exact ⟨n * (n + 1) / 2 + i, tp _ _ c1, by omega, c3⟩
