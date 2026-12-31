import OMAReductions.R_Erdos128_erdos_128_R2_H3_R2_H2_R1

/-!
# Proof of `Erdos128.erdos_128.R2.H3.R2.H2.R1.H2`

If `V` is empty (`¬ Nonempty V`), then `Fintype.card V = 0`, contradicting `12 ≤ Fintype.card V`.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R2_H2_R1.H2 := by
  intro V _ _ hne
  dsimp only
  intro h12
  have : IsEmpty V := not_nonempty_iff.mp hne
  have hzero : Fintype.card V = 0 := Fintype.card_eq_zero
  omega
