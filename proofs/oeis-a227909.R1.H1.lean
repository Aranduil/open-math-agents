import OMAReductions.R_oeis_a227909_R1
def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a227909_R1.H1 := λ n a b => ((by decide +kernel : ∀ n ≤ 1001, 1 < n → ∃ p ∈ [2, 3, 5, 7, 11, 17, 23, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 97, 101, 107, 109, 113, 127, 131, 151, 157, 163, 181, 211, 227, 229, 233, 257, 277, 317, 331, 347, 359, 449, 541, 557, 821], p ≤ 2 * n ∧ pr p = true ∧ pr (2 * n - p) = true ∧ pr ((p - 1) * (2 * n - p + 1) - 1) = true) n b a).elim λ p h => ⟨p, 2 * n - p, by omega, pr_prime _ h.2.2.1, pr_prime _ h.2.2.2.1, pr_prime _ h.2.2.2.2⟩
