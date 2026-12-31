import OMAReductions.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a056777.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @Dugongue (statement with Claude Code, claude-opus-5-5)
-- Credit: Claude Code agent S2 (R1 reduction)
-- Credit: @romius (R1.H2.R1 reduction)
-- Credit: @deetilya (previous 302–602 interval), @ErwinTxp (squarefree filter)
-- Source: https://lefttosolve.com/r/182328
-- Source: https://oeis.org/A056777
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/154669
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387274
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/reductions/oeis-a056777.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/reductions/oeis-a056777.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/proofs/oeis-a056777.R1.H2.R1.H3.R1.H1.lean
-- Source: https://lefttosolve.com/r/177759
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/reductions/oeis-a056777.R1.H2.R1.H3.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/proofs/oeis-a056777.R1.H2.R1.H3.R1.H2.R1.H1.lean


-- There are eight odd pairs with neither endpoint squarefree, starting
-- at 625, 735, 825, 833, 855, 963, 1017 and 1071. Short circuit before
-- computing totients on the other 293 inputs.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem no_jump : ∀ i : Fin 301,
    let n := 603 + 2*i.val
    Squarefree n ∨ Squarefree (n+12) ∨ (n+12).totient ≠ n.totient + 12 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu ho hn hm _ _ _ _ _ ht _
  obtain ⟨k, hk⟩ := ho
  let i : Fin 301 := ⟨k-301, by omega⟩
  have he : 603 + 2*i.val = n := by dsimp [i]; omega
  have h := no_jump i
  dsimp only at h
  rw [he] at h
  exact h.elim hn fun h' => h'.elim hm fun h'' => h'' ht
