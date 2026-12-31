import OMAReductions.R_oeis_a258140_R1_H1_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a258140_R1_H1_R1.H1 := fun n h h1 h2 => by
  obtain ⟨p, -, a, b, c⟩ := (((by decide +kernel : ∀ n ≤ 400, n ∈ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) ∨
    n ≤ 40 ∨ ∃ p < 42, pr p = true ∧ p ^ 2 ≤ 6 * n + 2 ∧
      pr (6 * n + 2 - p ^ 2) = true) n h2).resolve_left h).resolve_left (by omega)
  exact ⟨p, _, pr_prime _ a, pr_prime _ c, by omega⟩
