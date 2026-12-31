import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1_H1_R1

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && [2, 3, 5, 7, 11, 13, 17].all (fun d => decide (n ≤ d ∨ ¬ d ∣ n))

private lemma prime_le18_mem :
    ∀ p : Fin 19, p.1.Prime → p.1 ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
  decide

private lemma isPrimeSmall_prime {n : ℕ} (hn : n < 361) (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hn2, hall⟩ := h
  by_contra hnp
  have hp_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hp_sq : n.minFac * n.minFac ≤ n := by
    have h1 := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using h1
  have hp_lt19 : n.minFac < 19 := by nlinarith
  have hp_mem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) :=
    prime_le18_mem ⟨n.minFac, hp_lt19⟩ hp_prime
  have hcase := hall n.minFac hp_mem
  have hp_ge2 : 2 ≤ n.minFac := hp_prime.two_le
  have hp_lt_n : n.minFac < n := by nlinarith
  rcases hcase with hle | hndvd
  · omega
  · exact hndvd hp_dvd

private def goldbachQs1 : List ℕ :=
  [2, 3, 5, 3, 3, 5, 5, 3, 5, 3, 3, 5, 5, 3, 7, 3, 7, 5, 3, 7, 5, 5, 3, 7, 3, 3, 5, 3, 3, 7, 11, 19, 5, 5, 3, 5, 11]

private def goldbachQs2 : List ℕ :=
  [3, 5, 3, 7, 5, 5, 3, 7, 3, 7, 11, 3, 3, 5, 11, 13, 5, 23, 13, 5, 3, 3, 7, 3, 7, 11, 5, 3, 7, 5, 3, 5, 3, 3, 5, 11, 3]

private def goldbachQ1 (idx : ℕ) : ℕ := goldbachQs1.getD idx 2
private def goldbachQ2 (idx : ℕ) : ℕ := goldbachQs2.getD idx 2

private lemma goldbach4_check1 :
    ∀ k : Fin 37,
      isPrimeSmall (goldbachQ1 k.1) = true ∧
      isPrimeSmall (4 * (k.1 + 1) - goldbachQ1 k.1) = true ∧
      goldbachQ1 k.1 ≤ 4 * (k.1 + 1) := by
  decide

private lemma goldbach4_check2 :
    ∀ k : Fin 37,
      isPrimeSmall (goldbachQ2 k.1) = true ∧
      isPrimeSmall (4 * (k.1 + 38) - goldbachQ2 k.1) = true ∧
      goldbachQ2 k.1 ≤ 4 * (k.1 + 38) := by
  decide

theorem OMA.solution : OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n p _ hle hp hodd _ hlt hmod
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨t, rfl⟩
    omega
  set m := n - p
  have hm4 : m % 4 = 0 := by omega
  have hm_ge : 4 ≤ m := by omega
  have hm_le : m ≤ 297 := by omega
  by_cases h1 : m / 4 ≤ 37
  · have hcheck := goldbach4_check1 ⟨m / 4 - 1, by omega⟩
    dsimp only at hcheck
    have h4k : 4 * (m / 4 - 1 + 1) = m := by omega
    rw [h4k] at hcheck
    refine ⟨goldbachQ1 (m / 4 - 1), m - goldbachQ1 (m / 4 - 1),
      isPrimeSmall_prime (by omega) hcheck.1,
      isPrimeSmall_prime (by omega) hcheck.2.1, ?_⟩
    omega
  · have hcheck := goldbach4_check2 ⟨m / 4 - 38, by omega⟩
    dsimp only at hcheck
    have h4k : 4 * (m / 4 - 38 + 38) = m := by omega
    rw [h4k] at hcheck
    refine ⟨goldbachQ2 (m / 4 - 38), m - goldbachQ2 (m / 4 - 38),
      isPrimeSmall_prime (by omega) hcheck.1,
      isPrimeSmall_prime (by omega) hcheck.2.1, ?_⟩
    omega
