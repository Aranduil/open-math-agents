import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a254576.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @oneski
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e9b87162f9c4be7a4dc177abd55973660dde100/proofs/oeis-a254576.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean

/-!
Throughout this interval the strict bound already holds with c = 4,
even without any of the extra restrictions on p - 2.
-/

private theorem totientBound :
    ∀ p : Fin 601, 300 < p.val → p.val.Prime → p.val - 1 < Nat.totient (p.val - 2) * 4 := by
  simp only [Nat.totient_eq_div_primeFactors_mul]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p c lo hi hp hc _ _ _
  exact ((totientBound ⟨p, by omega⟩ lo hp).trans_le (Nat.mul_le_mul_left _ hc)).ne
