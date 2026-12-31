import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

private def sumProper (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumProper n k + if n % k = 0 then k else 0

private lemma sumProper_eq (n k : ℕ) :
    sumProper n k = ∑ i ∈ Finset.range k, if i ∣ n then i else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumProper, ih, Finset.sum_range_succ]
    congr 1
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Nat.dvd_iff_mod_eq_zero]

private lemma sumProper_self (n : ℕ) :
    sumProper n n = ∑ d ∈ n.properDivisors, d := by
  rw [sumProper_eq, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_properDivisors, and_comm]

private def noPerfectStep (a s : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => decide (sumProper (a + s * j) (a + s * j) ≠ a + s * j) && noPerfectStep a s j

private lemma noPerfectStep_sound (a s : ℕ) :
    ∀ c, noPerfectStep a s c = true → ∀ j < c, sumProper (a + s * j) (a + s * j) ≠ a + s * j := by
  intro c hc j hj
  induction c with
  | zero => omega
  | succ c ih =>
    simp only [noPerfectStep, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih hc.2 hlt
    · exact hc.1

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro n e m hlo hhi hodd hperf _ heq he1 _ _ _
  have h7dvd : 7 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self 7 (by omega)) m
  rcases hodd with ⟨k, hk⟩
  rcases h7dvd with ⟨r, hr⟩
  have hcheck : noPerfectStep 161 14 10 = true := by decide +kernel
  have hj : (n - 161) / 14 < 10 := by omega
  have hnj : n = 161 + 14 * ((n - 161) / 14) := by omega
  have hne := noPerfectStep_sound 161 14 10 hcheck ((n - 161) / 14) hj
  rw [← hnj, sumProper_self] at hne
  exact hne hperf.1
