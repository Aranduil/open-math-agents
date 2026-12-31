import OMAReductions.R_Erdos873_erdos_873_R5_H2_R1_H2_R1_H2_R1

/-
Erdős 873. Apache-2.0. Adapted for Lean 4.33.1 and split by proof dependencies.
Peilin Liu (with OpenAI Codex), jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851,
JSP724 and JSP737. Statement from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
OpenAI, openai/math, lean/OAI @ 0a7d702ba75db81ba09de7600adeefcd637588c1.
Shared arithmetic and tensor library adapted from the Lean 4.33.1 port in
lefttosolve2/open-math-agents, ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Source module names are retained in comments.
-/

open Real

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R5_H2_R1_H2_R1_H2_R1.H1 :=
  by
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
    have hp : 0 < (m : ℝ) * (δ - δ / 2) - 1 := by
      linarith [(div_lt_iff₀ hδ).mp hm]
    refine ⟨m, fun C => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (exp (C / (m * (δ - δ / 2) - 1)))
    refine ⟨N, fun n hn => ?_⟩
    rw [← div_lt_iff₀ hp, Real.lt_log_iff_exp_lt (lt_of_lt_of_le (exp_pos _) (hN.le.trans (Nat.cast_le.mpr hn)))]
    exact hN.trans_le (Nat.cast_le.mpr hn)
