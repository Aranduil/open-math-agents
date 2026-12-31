import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (residual factorization, Lean proof and verification)
-- Credit: @qwe75983 with OpenAI Codex (residue spacing in the 301–600 proof)
-- Credit: @walterreade (interval split), @galkatz373 and @eruannaarte with Claude Code (preceding reductions)
-- Credit: The Formal Conjectures Authors (A056777), Choudhury and Wei (conjecture)
-- Source: https://arxiv.org/abs/2606.10331
-- Source: https://oeis.org/A056777
-- Source: https://lefttosolve.com/r/176377
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403355
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c19a13c01e4425ed88e168b968b6e1257ca35c8/proofs/OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c19a13c01e4425ed88e168b968b6e1257ca35c8/reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.lean

/-! Below the cutoff the only possible shift is 3 * 7^3. Its predecessor
    1017 = 3^2 * 113 has only two distinct prime divisors. -/
private theorem exclude_shift_by_support {n p q b : ℕ} (hi : n ≤ 1200)
    (hc : 3 ≤ n.primeFactors.card) (hpq : p < q)
    (hp : p % 4 = 3) (hq : q % 4 = 3) (hb : 3 ≤ b)
    (he : n + 12 = p * q ^ b) : False := by
  have h3 : 3 ≤ p := by omega
  have h7 : 7 ≤ q := by omega
  have hQ : q = 7 := by
    by_contra h
    have hbig : 3 * 8 ^ 3 ≤ n + 12 := by
      rw [he]
      exact Nat.mul_le_mul h3 ((Nat.pow_le_pow_left (by omega : 8 ≤ q) 3).trans
        (Nat.pow_le_pow_right (by omega) hb))
    omega
  subst q
  have hP : p = 3 := by omega
  subst p
  have hB : b = 3 := by
    by_contra h
    have hbig : 3 * 7 ^ 4 ≤ n + 12 := by
      rw [he]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ b))
    omega
  subst b
  norm_num at he
  have hn : n = 1017 := by omega
  rw [hn] at hc
  exact (by decide +kernel : ¬ 3 ≤ (1017 : ℕ).primeFactors.card) hc

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n p q b _ hi _ _ hc _ _ _ _ _ _ _ hpq hp hq hb he
  exact exclude_shift_by_support hi hc hpq hp hq hb he
