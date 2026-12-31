import OMAReductions.R_oeis_a220272_R1
import Mathlib.Tactic
import Mathlib
-- Step oeis-a220272.R1.H1: hypothesis H1 of reduction oeis-a220272.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (x, y) packed 15 bits per n into one natural number, each checked by `decide`.

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩


theorem OMA.solution : OMA.R_oeis_a220272_R1.H1 := fun n h1 h2 =>
  let ⟨x, _, h0, h, a⟩ := (by decide +kernel : ∀ n ≤ 1000, 2 < n → ∃ x < 32, 0 < x ∧ x ^ 2 < n ∧
    pr (2 * x * (n - x ^ 2) - 1) = true) n h2 h1
  ⟨x, _, h0, by omega, by omega, pr_prime _ a⟩
