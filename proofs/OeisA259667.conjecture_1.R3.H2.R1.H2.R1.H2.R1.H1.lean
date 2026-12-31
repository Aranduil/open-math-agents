import OMAReductions.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Problem: OeisA259667.conjecture_1.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @julianibarz and @TeamB3 for the ternary reductions, @walterreade for the split.
-- Uses: @J3FaRR for the finite check idea on the preceding interval.
-- Source: https://oeis.org/A259667
-- Source: https://lefttosolve.com/r/161439
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/531ea99f639e268c5f6303278346cc9773c1d5a7/proofs/OeisA259667.conjecture_1.R3.H2.R1.H2.R1.H1.lean

-- The only survivor is 533. Position 14 suffices for its exponent 3 * 533.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem digits_ok :
    ∀ q : Fin 100, let w := 302 + 3 * q.val;
      (∀ t : Fin 9, ((2 * 4 ^ (3 * (w % 3 ^ 9)) - 1) / 3 ^ 2 % 3 ^ 9) / 3 ^ t.val % 3 ≠ 2) →
      (2 * 4 ^ (3 * w) - 1) / 3 ^ 14 % 3 = 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro w lo hi rem filtered
  have hd := Nat.mod_add_div w 3
  let q : Fin 100 := ⟨w / 3 - 100, by omega⟩
  have hq : 302 + 3 * q.val = w := by
    change 302 + 3 * (w / 3 - 100) = w
    omega
  have test := digits_ok q
  rw [hq] at test
  exact ⟨14, by decide, test (fun t => filtered t.val t.isLt)⟩
