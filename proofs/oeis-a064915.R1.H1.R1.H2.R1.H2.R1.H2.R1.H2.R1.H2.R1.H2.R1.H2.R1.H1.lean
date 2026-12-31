import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd
  -- The odd inputs are 2421 + 2*i. Store just the smaller prime for each index.
  let q : Fin 75 → ℕ := fun i =>
    ([7, 3, 2, 7, 3, 2, 11, 3, 5, 7, 13, 5, 2, 19, 2,
      7, 3, 2, 5, 3, 5, 13, 7, 2, 7, 3, 23, 2, 79, 3,
      2, 43, 2, 5, 3, 11, 5, 7, 5, 13, 7, 11, 7, 31, 17,
      2, 19, 3, 11, 13, 11, 5, 13, 17, 2, 7, 3, 17, 37, 2,
      5, 3, 17, 2, 7, 2, 19, 3, 2, 2, 3, 3, 2, 7, 3] : List ℕ)[i.val]?.getD 0
  let p : Fin 75 → ℕ := fun i => 2421 + 2 * i.val - q i * 2 ^ 2
  have cert : ∀ i : Fin 75,
      (p i).Prime ∧ (q i).Prime ∧ 2421 + 2 * i.val = p i + q i * 2 ^ 2 := by
    unfold p q
    simp only [Nat.prime_def_minFac]
    decide +kernel
  let i : Fin 75 := ⟨(n - 2421) / 2, by omega⟩
  have hn : n = 2421 + 2 * i.val := by
    change n = 2421 + 2 * ((n - 2421) / 2)
    omega
  rw [hn]
  exact ⟨p i, q i, cert i⟩
