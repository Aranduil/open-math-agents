import OMAStatements.S_oeis_a172294

open OMA.S_oeis_a172294 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172294.main := by
  have rad {n r : ℕ} (hr : 0 < r) : radius n = r ↔ shellStart r ≤ n ∧ n < shellStart (r + 1) := by
    simp only [radius, shellStart, ← Nat.le_sqrt', ← Nat.sqrt_lt']; omega
  have sw {r : ℕ} (hr : 0 < r) : shellStart (r + 1) = shellStart r + 8 * r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp only [shellStart, show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
  have sp {r t : ℕ} (hr : 0 < r) (ht : t < 8 * r) : spiralPosition (shellStart r + t) = shellPosition r t := by
    have hs : 0 < shellStart r := pow_pos (by omega : 0 < 2 * r - 1) _
    rw [spiralPosition, if_neg (by omega), (rad hr).2 ⟨by omega, by rw [sw hr]; omega⟩, Nat.add_sub_cancel_left]
  have adj (n : ℕ) : adjacent (spiralPosition n) (spiralPosition (n + 1)) := by
    by_cases hn : n = 0
    · subst n; unfold adjacent; decide
    generalize hrad : radius n = r
    have hr : 0 < r := by have := Nat.sqrt_pos.2 (Nat.pos_of_ne_zero hn); unfold radius at hrad; omega
    obtain ⟨hstart, hend⟩ := (rad hr).1 hrad
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hstart
    rw [sw hr] at hend
    rw [sp hr (by omega)]
    by_cases h : t + 1 < 8 * r
    · rw [Nat.add_assoc, sp hr h]; unfold adjacent shellPosition; split_ifs <;> omega
    · rw [show shellStart r + t + 1 = shellStart (r + 1) + 0 by rw [sw hr]; omega,
        sp (by omega) (by omega : 0 < 8 * (r + 1)), show t = 8 * r - 1 by omega]
      unfold adjacent shellPosition; split_ifs <;> omega
  intro hj
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨n, hn, hgt⟩ := hj.exists_gt (a + 1)
  have hp : adjacent (spiralPosition n) (spiralPosition (n - 1)) := by
    have h := adj (n - 1); rw [show n - 1 + 1 = n by omega] at h; unfold adjacent at h ⊢; grind
  exact ⟨n - 1, ⟨hn _ hp, hn _ (by rw [show n - 1 + 2 = n + 1 by omega]; exact adj n)⟩, by omega⟩
