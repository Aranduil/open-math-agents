import OMAStatements.S_oeis_a266249

open OMA.S_oeis_a266249 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266249.main := by
  have pat : ∀ s, 2 ≤ s → (∀ i, state (2 * s) i = decide (i = 2 * s - 4 ∨ i = 2 * s - 3 ∨ i = 2 * s - 2 ∨ i = 2 * s)) ∧
      ∀ i, state (2 * s + 1) i = !decide (i = 2 * s - 5 ∨ i = 2 * s - 3 ∨ i = 2 * s - 2 ∨ i = 2 * s - 1 ∨ i = 2 * s ∨ i = 2 * s + 1) := by
    have eo : ∀ s : ℕ, (∀ i, state (2 * s) i = decide (i = 2 * s - 4 ∨ i = 2 * s - 3 ∨ i = 2 * s - 2 ∨ i = 2 * s)) →
        ∀ i, state (2 * s + 1) i = !decide (i = 2 * s - 5 ∨ i = 2 * s - 3 ∨ i = 2 * s - 2 ∨ i = 2 * s - 1 ∨ i = 2 * s ∨ i = 2 * s + 1) := by
      intro s h i; show rule _ _ _ = _; simp only [h]
      rcases (by omega : i < 2 * s - 5 ∨ i = 2 * s - 5 ∨ i = 2 * s - 4 ∨ i = 2 * s - 3 ∨ i = 2 * s - 2 ∨ i = 2 * s - 1 ∨ i = 2 * s ∨ i = 2 * s + 1 ∨ 2 * s + 1 < i) with h|h|h|h|h|h|h|h|h <;>
        simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
    intro s hs; induction s, hs using Nat.le_induction with
    | base =>
      have : ∀ i, state (2 * 2) i = decide (i = 2 * (2:ℕ) - 4 ∨ i = 2 * (2:ℕ) - 3 ∨ i = 2 * (2:ℕ) - 2 ∨ i = 2 * (2:ℕ)) := fun i => by
        rcases (by omega : i < -6 ∨ (-6 ≤ i ∧ i ≤ 8) ∨ 8 < i) with h|⟨_, _⟩|h
        · simp (disch := omega) only [state, decide_eq_false]; decide
        · interval_cases i <;> decide
        · simp (disch := omega) only [state, decide_eq_false]; decide
      exact ⟨this, eo 2 this⟩
    | succ s _ ih =>
      have : ∀ i, state (2 * (s + 1)) i = decide (i = 2 * ↑(s + 1) - 4 ∨ i = 2 * ↑(s + 1) - 3 ∨ i = 2 * ↑(s + 1) - 2 ∨ i = 2 * ↑(s + 1)) := by
        intro i; show rule (state (2 * s + 1) (i - 1)) (state (2 * s + 1) i) (state (2 * s + 1) (i + 1)) = _; simp only [ih.2]; push_cast
        rcases (by omega : i < 2 * s - 6 ∨ i = 2 * s - 6 ∨ i = 2 * s - 5 ∨ i = 2 * s - 4 ∨ i = 2 * s - 3 ∨ i = 2 * s - 2 ∨ i = 2 * s - 1 ∨ i = 2 * s ∨ i = 2 * s + 1 ∨ i = 2 * s + 2 ∨ 2 * s + 2 < i) with h|h|h|h|h|h|h|h|h|h|h <;>
          simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
      exact ⟨this, eo _ this⟩
  have cf : ∀ n, 3 < n → (a n : ℚ) = (-2 * (-1) ^ n * n + 2 * n + 9 * (-1) ^ n - 1) / 2 := fun n hn => by
    obtain ⟨s, rfl | rfl⟩ : ∃ s, n = 2 * s ∨ n = 2 * s + 1 := ⟨n / 2, by omega⟩
    · rw [a, show (Finset.Icc _ _).filter _ = ({2 * (s:ℤ) - 4, 2 * (s:ℤ) - 3, 2 * (s:ℤ) - 2, 2 * (s:ℤ)} : Finset ℤ) by ext i; simp [(pat s (by omega)).1]; omega]
      simp [Finset.card_insert_of_notMem, pow_mul]; ring
    · have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc (-((2 * s + 1 : ℕ) : ℤ)) (2 * s + 1 : ℕ)) (fun i => state (2 * s + 1) i = true)
      rw [show (Finset.Icc _ _).filter (fun i => ¬ state (2 * s + 1) i) = ({2 * (s:ℤ) - 5, 2 * (s:ℤ) - 3, 2 * (s:ℤ) - 2, 2 * (s:ℤ) - 1, 2 * (s:ℤ), 2 * (s:ℤ) + 1} : Finset ℤ) by ext i; simp [(pat s (by omega)).2]; omega] at h
      rw [Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_singleton, Int.card_Icc] at h
      have : a (2 * s + 1) = 4 * s - 3 := by rw [a]; omega
      rw [this, Nat.cast_sub (by omega)]; simp [pow_succ, pow_mul]; ring
  have v : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 2 ∧ a 3 = 2 := by decide
  refine ⟨cf, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    qify
    simp (disch := omega) [cf]
    ring
  · rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    obtain ⟨u,w,x,y⟩ := v
    ring_nf
    ext (_|_|_|_|_|_|_|_|k) <;>
      simp (disch := omega) [←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc,u,w,x,y,cf] <;>
      norm_num <;> ring
