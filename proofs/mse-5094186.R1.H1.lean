import OMAReductions.R_mse_5094186_R1

/-!
# Proof of `mse-5094186.R1.H1`

If `recordSize (n + 1) - recordSize n` is unbounded above for arbitrarily large `n`,
then `recordSize` cannot eventually grow linearly with step `2`: choosing `B = 2`
yields `n ≥ N` with `2 < recordSize (n + 1) - recordSize n`, contradicting
`recordSize (N + (n - N) + 1) - recordSize (N + (n - N)) = 2`.
-/

theorem OMA.solution : OMA.R_mse_5094186_R1.H1 := by
  intro hunb ⟨N, hlin⟩
  obtain ⟨n, hnN, hgap⟩ := hunb 2 N
  have h1 := hlin (n - N)
  have h2 := hlin (n - N + 1)
  have heq1 : N + (n - N) = n := by omega
  have heq2 : N + (n - N + 1) = n + 1 := by omega
  rw [heq1] at h1
  rw [heq2] at h2
  omega
