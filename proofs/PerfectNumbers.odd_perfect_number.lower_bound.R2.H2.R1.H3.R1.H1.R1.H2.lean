import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1_H1_R1

private def divSumAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => divSumAux n k (if n % (k + 1) == 0 then acc + (k + 1) else acc)

private lemma divSumAux_eq (n k acc : ℕ) :
    divSumAux n k acc = acc + ∑ i ∈ Finset.Ico 1 (k + 1), if i ∣ n then i else 0 := by
  induction k generalizing acc with
  | zero => simp [divSumAux]
  | succ k ih =>
    simp only [divSumAux]
    rw [ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    by_cases h : k + 1 ∣ n
    · have hm : (n % (k + 1) == 0) = true := by simp [Nat.dvd_iff_mod_eq_zero.mp h]
      rw [hm, if_pos rfl, if_pos h]; omega
    · have hm : (n % (k + 1) == 0) = false := by simp [Nat.dvd_iff_mod_eq_zero.not.mp h]
      rw [hm, if_neg (by decide), if_neg h]; omega

private lemma sum_properDivisors_eq (n : ℕ) (hodd : Odd n) :
    ∑ i ∈ n.properDivisors, i = divSumAux n (n / 3) 0 := by
  rw [divSumAux_eq, zero_add, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hdvd, hlt⟩
    rcases hdvd with ⟨q, rfl⟩
    have hdpos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hlt
      · exact hpos
    have hqge3 : 3 ≤ q := by
      rcases hodd with ⟨m, hm⟩
      by_contra hq
      interval_cases q <;> omega
    have h3d : 3 * d ≤ d * q := by nlinarith
    exact ⟨⟨hdpos, by omega⟩, ⟨q, rfl⟩⟩
  · rintro ⟨⟨hdpos, hle⟩, hdvd⟩
    exact ⟨hdvd, by omega⟩

private lemma no_odd_perfect_150_300 :
    ∀ j : Fin 75, divSumAux (2 * (j.1 + 75) + 1) ((2 * (j.1 + 75) + 1) / 3) 0 ≠ 2 * (j.1 + 75) + 1 := by
  decide

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro n q k m hlo hhi hodd hperf
  exfalso
  rcases hodd with ⟨j, rfl⟩
  have hj : j - 75 < 75 := by omega
  have hjeq : j - 75 + 75 = j := by omega
  have h1 := sum_properDivisors_eq (2 * j + 1) ⟨j, rfl⟩
  have h2 := hperf.1
  have h3 := no_odd_perfect_150_300 ⟨j - 75, hj⟩
  dsimp only at h3
  rw [hjeq] at h3
  omega
