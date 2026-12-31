import OMAReductions.R_oeis_a303998_R1

-- Step oeis-a303998.R1.H1: hypothesis H1 of reduction oeis-a303998.R1
-- Credit: @s618392

-- x coprime to m! with 0 < m < x < (m + 1) ^ 2 is prime. The kernel finds k ≤ 14, m ≤ 4 with
-- p = 2n + 1 - 2 ^ k - C(2m, m) coprime to (min p 142 - 1)!, in ten blocks of 1000.
abbrev OMA.A303998Q (n : ℕ) : Prop := ∃ k : Fin 15, ∃ m : Fin 5, 0 < k.1 ∧ k.1 ≤ n ∧ 0 < m.1 ∧
  m.1 ≤ n ∧ 2 ^ k.1 + (2 * m.1).choose m.1 + 2 ≤ 2 * n + 1 ∧
  (2 * n + 1 - 2 ^ k.1 - (2 * m.1).choose m.1).Coprime
    (min (2 * n + 1 - 2 ^ k.1 - (2 * m.1).choose m.1) 142 - 1).factorial

open OMA.S_oeis_a303998 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a303998_R1.H1 := by
  intro n a b
  have P : ∀ x m, x.Coprime m.factorial → 0 < m → m < x → x < (m + 1) ^ 2 → x.Prime :=
    fun x m h _ u v => by_contra fun g => by
      have := Nat.pow_le_pow_left ((Nat.coprime_factorial_iff (show x ≠ 1 by omega)).1 h) 2
      have := Nat.minFac_sq_le_self (by omega) g
      simp only [Nat.succ_eq_add_one] at *
      omega
  have H : ∀ j < 10, ∀ i : Fin 1000, OMA.A303998Q (1000 * j + i.1 + 3) := by
    intro j _; interval_cases j <;> decide +kernel
  obtain ⟨k, m, c, d, e, f, g, h⟩ := H ((n - 3) / 1000) (by omega) ⟨(n - 3) % 1000, by omega⟩
  simp only [show 1000 * ((n - 3) / 1000) + (n - 3) % 1000 + 3 = n by omega] at d f g h
  generalize hp : 2 * n + 1 - 2 ^ k.1 - (2 * m.1).choose m.1 = p at h
  generalize hA : 2 ^ k.1 = A at g hp
  have : 2 ≤ p := by omega
  have : p.Prime := by
    rcases Nat.lt_or_ge p 142 with q | q
    · rw [min_eq_left q.le] at h
      exact P p (p - 1) h (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; nlinarith)
    · rw [min_eq_right q] at h
      exact P p 141 h (by omega) (by omega) (by omega)
  refine Finset.card_pos.mpr ⟨(p, k, m), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hA]
  exact ⟨by omega, this, by omega⟩
