import OMAReductions.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Contradiction between p <= 300 and prime 100 < p via Nat.count Nat.Prime 300 <= 83 < 99.
-/

theorem OMA.solution : OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro p q _ hp_le _ hgt
  exfalso
  have hle : Nat.nth Nat.Prime 99 ≤ 300 := by
    change OMA.S_oeis_a114785.prime 100 ≤ 300
    omega
  have hc1 : 99 ≤ Nat.count Nat.Prime 300 := by
    have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime 99) = 99 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 99
    have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime 99) ≤ Nat.count Nat.Prime 300 :=
      Nat.count_monotone Nat.Prime hle
    omega
  have hc2 : Nat.count Nat.Prime 300 ≤ 83 := by
    rw [Nat.count_eq_card_filter_range]
    have hsub : (Finset.range 300).filter Nat.Prime ⊆
        (Finset.range 300).filter (fun n => n = 2 ∨ n = 3 ∨ n = 5 ∨ (n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0)) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_cases h2 : n = 2
      · left; exact h2
      · by_cases h3 : n = 3
        · right; left; exact h3
        · by_cases h5 : n = 5
          · right; right; left; exact h5
          · right; right; right
            have hp := hn.2
            have hd2 : ¬ 2 ∣ n := fun h => h2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by norm_num)).symm
            have hd3 : ¬ 3 ∣ n := fun h => h3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by norm_num)).symm
            have hd5 : ¬ 5 ∣ n := fun h => h5 ((hp.eq_one_or_self_of_dvd 5 h).resolve_left (by norm_num)).symm
            omega
    exact (Finset.card_le_card hsub).trans (by decide)
  omega
