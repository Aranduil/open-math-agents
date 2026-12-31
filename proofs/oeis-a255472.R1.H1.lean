import OMAReductions.R_oeis_a255472_R1
import Mathlib
-- Step oeis-a255472.R1.H1: for 3 < n <= 300 the kernel finds p <= n with p and 2n - p prime and one of them a lesser sexy prime. Checked in 2 kernel chunks.

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩




theorem OMA.solution : OMA.R_oeis_a255472_R1.H1 := fun n h h1 => by
  obtain ⟨p, -, a, b, c, d⟩ := ((by decide +kernel : ∀ n ≤ 300, n ≤ 3 ∨ ∃ p < 104, p ≤ n ∧ pr p = true ∧
    pr (2 * n - p) = true ∧ (pr (p + 6) = true ∨ pr (2 * n - p + 6) = true)) n h).resolve_left (by omega)
  exact ⟨p, _, pr_prime _ b, pr_prime _ c, by omega, by omega,
    d.imp (fun h => ⟨pr_prime _ b, pr_prime _ h⟩) fun h => ⟨pr_prime _ c, pr_prime _ h⟩⟩
