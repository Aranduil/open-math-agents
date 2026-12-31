import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Proof of OeisA195441.conjecture.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1
-- Source: https://oeis.org/A195441

/-!
Write `q = 30k+1` with `10 ≤ k ≤ 19`; `norm_num` discards the composite cases.
We witness `p = 17` or `p = 7` for the remaining primes.
-/

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro q r i j _ _ hqp _ _ _ _ _ _
  obtain ⟨k, _, _, rfl⟩ : ∃ k, 10 ≤ k ∧ k ≤ 19 ∧ q = 30*k+1 := ⟨q/30, by omega⟩
  interval_cases k <;> norm_num at hqp <;> first | exact ⟨17, by decide⟩ | exact ⟨7, by decide⟩
