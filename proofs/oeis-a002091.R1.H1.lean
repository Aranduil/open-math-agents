import OMAReductions.R_oeis_a002091_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩

theorem OMA.solution : OMA.R_oeis_a002091_R1.H1 := fun k hk ho h5 =>
  let ⟨p, _, a, b, c⟩ := (by decide +kernel : ∀ k ≤ 300, k % 2 = 1 → 5 < k → ∃ p < k,
    2 * p ≤ k ∧ pr p = true ∧ pr (k - 2 * p) = true) k hk (Nat.odd_iff.1 ho) h5
  ⟨p, _, pr_prime _ b, pr_prime _ c, by omega⟩
