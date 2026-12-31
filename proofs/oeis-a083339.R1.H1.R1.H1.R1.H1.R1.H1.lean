import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1_H1_R1

private def goldbachQs : List ℕ :=
  [2, 3, 5, 3, 3, 5, 5, 3, 5, 3, 3, 5, 5, 3, 7, 3, 7, 5, 3, 7, 5, 5, 3, 7, 3, 3, 5, 3, 3, 7, 11, 19, 5, 5, 3, 5]

private def goldbachQ (idx : ℕ) : ℕ :=
  goldbachQs.getD idx 2

private lemma goldbach4_check :
    ∀ k : Fin 36,
      (goldbachQ k.1).Prime ∧
      (4 * (k.1 + 1) - goldbachQ k.1).Prime ∧
      goldbachQ k.1 ≤ 4 * (k.1 + 1) := by
  decide

theorem OMA.solution : OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n p hle hp hodd _ hlt hmod
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨t, rfl⟩
    omega
  set m := n - p
  have hm4 : m % 4 = 0 := by omega
  have hm_ge : 4 ≤ m := by omega
  have hm_le : m ≤ 147 := by omega
  have hk_lt : m / 4 - 1 < 36 := by omega
  have hcheck := goldbach4_check ⟨m / 4 - 1, hk_lt⟩
  dsimp only at hcheck
  have h4k : 4 * (m / 4 - 1 + 1) = m := by omega
  rw [h4k] at hcheck
  refine ⟨goldbachQ (m / 4 - 1), m - goldbachQ (m / 4 - 1), hcheck.1, hcheck.2.1, ?_⟩
  omega
