import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1
-- Credit: @Falcury

open CollatzConjecture

-- Adapted to the next interval with a new common iterate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c17c7e84a1481c52f30793f4dc80e9f38ba3527/proofs/Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean#L9-L13 (via LTS Wiki)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
private theorem interval_descent : ∀ i : Fin 301,
    collatzStep^[122] (i.val + 302) < i.val + 302 := by
  decide +kernel

-- The two modular hypotheses are unnecessary throughout this interval.
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _
  refine ⟨122, ?_⟩
  have h := interval_descent ⟨n - 302, by omega⟩
  change collatzStep^[122] (n - 302 + 302) < n - 302 + 302 at h
  rwa [Nat.sub_add_cancel (by omega)] at h
