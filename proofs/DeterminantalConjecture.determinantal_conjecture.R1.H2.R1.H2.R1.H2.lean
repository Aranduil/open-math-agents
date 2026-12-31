import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H2_R1

/-!
# Proof of `DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H2.R1.H2`

If `n` is empty (`¬ Nonempty n`), then `Fintype.card n = 0`, contradicting `5 ≤ Fintype.card n`.
-/

theorem OMA.solution :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro n _ _ hne hcard
  have : IsEmpty n := not_nonempty_iff.mp hne
  have hzero : Fintype.card n = 0 := Fintype.card_eq_zero
  omega
