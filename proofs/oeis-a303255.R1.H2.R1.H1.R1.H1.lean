import OMAReductions.R_oeis_a303255_R1_H2_R1_H1_R1

open OMA.S_oeis_a303255

/-- The trajectory of `x` reaches 1 within `k` steps and avoids `m` after the start. -/
def good (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => Nat.beq x 1 || (!Nat.beq (collatz x) m && good m k (collatz x))

lemma cycle_mem : ∀ p x : ℕ, x = 1 ∨ x = 2 ∨ x = 4 →
    collatz^[p] x = 1 ∨ collatz^[p] x = 2 ∨ collatz^[p] x = 4 := by
  intro p
  induction p with
  | zero => intro x hx; simpa using hx
  | succ p ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    apply ih
    rcases hx with rfl | rfl | rfl <;> simp [collatz]

lemma good_spec (m : ℕ) (hm : m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4) : ∀ k x : ℕ, good m k x = true →
    ∀ p : ℕ, 1 ≤ p → collatz^[p] x ≠ m := by
  intro k
  induction k with
  | zero => intro x h; simp [good] at h
  | succ k ih =>
    intro x h p hp
    simp only [good, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have := cycle_mem p x (Or.inl h)
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact Nat.ne_of_beq_eq_false h1
      · exact ih _ h2 q hq

lemma good_all : ∀ j < 37, good (4 * j + 3) 130 (4 * j + 3) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a303255_R1_H2_R1_H1_R1.H1 := by
  intro m p hm h3 hp
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 3 := ⟨m / 4, by omega⟩
  exact good_spec _ (by omega) 130 _ (good_all j (by omega)) p hp
