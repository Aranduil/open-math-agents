import OMAReductions.R_oeis_a196934_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a196934_R1.H1 := fun p h hp h1 => by
  obtain ⟨d, -, a, b, c⟩ | ⟨k, -, a, b, c⟩ := ((by decide +kernel : ∀ p ≤ 500, p ≤ 11 ∨
    (∃ d < 20, 1 < d ∧ d < p ∧ p % d = 0) ∨ ∃ k < 15, 0 < k ∧ pr (p - 6 * k) = true ∧
      pr (p + 6 * k) = true) p h).resolve_left (by omega)
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)
    omega
  · exact ⟨k, a, pr_prime _ b, pr_prime _ c⟩
