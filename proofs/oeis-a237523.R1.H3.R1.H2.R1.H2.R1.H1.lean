import OMAReductions.R_oeis_a237523_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a237523.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237523.R1.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 15 < n → n ≤ 30 → n ≠ 10 → n ≠ 15 → n ≠ 20 → n ≠ 60 → n ≠ 105 → n ≠ 16 →     (¬ ∃ k l u : ℕ, 0 < k ∧ k < l ∧ 1 < u ∧ u.primeFactors ⊆ (k*l).primeFactors ∧       IsSquare (Nat.totient (k*l)) ∧ n = u*(k+l)) →     ∃ j, 0 < j ∧ 2*j < n ∧ IsSquare (Nat.totient (j*(n-j)))

-- Source: https://oeis.org/A237523 (ii)
-- Related step: https://github.com/lefttosolve2/open-math-agents/blob/a11c2e37bcc8845530c0833848d90a6c34883eef/proofs/oeis-a237523.R1.H3.R1.H2.R1.H1.lean

-- n = 17 + i に対する (j, 平方根) の組。n = 20 は仮定で除外される。
private def witness (i : ℕ) : ℕ × ℕ :=
  ([(5,4), (1,4), (2,4), (0,0), (9,6), (2,4), (3,4), (3,6),
   (6,6), (2,4), (6,6), (8,8), (12,8), (5,10)] : List (ℕ × ℕ)).getD i (0,0)

private theorem checkWitness : ∀ i : Fin 14,
    let n := 17 + i.val
    let w := witness i.val
    n ≠ 20 → 0 < w.1 ∧ 2 * w.1 < n ∧ Nat.totient (w.1 * (n - w.1)) = w.2 * w.2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a237523_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ h20 _ _ h16 _
  let i : Fin 14 := ⟨n - 17, by omega⟩
  have hi : 17 + i.val = n := by
    change 17 + (n - 17) = n
    omega
  have h := checkWitness i (fun e => h20 (hi.symm.trans e))
  rw [hi] at h
  obtain ⟨hj, hlt, hs⟩ := h
  exact ⟨(witness i.val).1, hj, hlt, (witness i.val).2, hs⟩
