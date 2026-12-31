import OMAReductions.R_arxiv_2511_19744_R1_H1_R3_H1_R1

-- Step arxiv-2511.19744.R1.H1.R3.H1.R1.H1: m = 1265 = 5 * 11 * 23 works for every B <= 300 (p - 1 divides 4m for each p | m); the identity is checked on all residues by decide +kernel.

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1.H1 := by
  intro B hB
  refine ⟨1265, by omega, by decide, by decide, ?_⟩
  have key : ∀ a : ZMod 1265, (((a ^ 5) ^ 11) ^ 23) ^ 4 * a = a := by decide +kernel
  intro a
  rw [show 4 * 1265 + 1 = 5 * 11 * 23 * 4 + 1 by norm_num, pow_succ, pow_mul, pow_mul, pow_mul]
  exact key a
