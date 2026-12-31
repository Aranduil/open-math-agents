import OMAReductions.R_opg_p_vs_np_R8
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d37ccf09f065fa1af8999bd8c0fb8735907b0575/proofs/opg-p-vs-np.R2.H1.lean (via LTS Wiki)
-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at opg-p-vs-np.R10.H1.

theorem OMA.solution : OMA.R_opg_p_vs_np_R8.H1 := by
  intro L ⟨c⟩
  let boolNotEquiv : Bool ≃ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  refine ⟨{ c with
    outputAlphabet := c.outputAlphabet.trans boolNotEquiv
    outputsFun := ?_ }⟩
  intro x
  have h := c.outputsFun x
  simpa [boolNotEquiv, Computability.encodeBool, Equiv.trans_apply] using h
