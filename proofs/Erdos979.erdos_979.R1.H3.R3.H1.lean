import OMAReductions.R_Erdos979_erdos_979_R1_H3_R3

-- Step Erdos979.erdos_979.R1.H3.R3.H1: hypothesis H1 of reduction Erdos979.erdos_979.R1.H3.R3
-- Credit: @op200
-- H1 := ∀ (j m : ℕ), 0 < j → ∀ (A : Finset ℕ) (R : Multiset ℕ → Prop), (∀ S : Finset ℕ, S.card ≤ A.card + (m - 1) * j → ∃ P : Multiset ℕ, P.card = j ∧ R P ∧ ∀ p ∈ P, p ∉ S) → ∃ T : Finset (Multiset ℕ), T.card = m ∧ (∀ P ∈ T, P.card = j ∧ R P ∧ ∀ p ∈ P, p ∉ A) ∧ ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → ∀ p ∈ P, p ∉ Q

/-- The greedy packing theorem already proved inside the reduction. -/
theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H3_R3.H1 :=
  OMA.R_Erdos979_erdos_979_R1_H3_R3.packing
