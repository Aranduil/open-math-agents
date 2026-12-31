import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H1_R1

private lemma a254576_bound_h2 :
    ∀ p ∈ Finset.Icc 151 300, 3 ∣ p - 2 → p.Prime → p - 1 < Nat.totient (p - 2) * 4 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro p c hlo hle hp hc _ h3 _
  have hlt := a254576_bound_h2 p (Finset.mem_Icc.mpr ⟨by omega, hle⟩) h3 hp
  have hmul : Nat.totient (p - 2) * 4 ≤ Nat.totient (p - 2) * c :=
    Nat.mul_le_mul_left _ hc
  omega
