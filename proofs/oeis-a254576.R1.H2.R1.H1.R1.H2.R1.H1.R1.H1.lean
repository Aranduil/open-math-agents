import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H1_R1

private lemma a254576_bound_h1 :
    ∀ p ∈ Finset.Icc 3 150, 3 ∣ p - 2 → p.Prime → p - 1 < Nat.totient (p - 2) * 4 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p c hle hp hc _ h3 _
  by_cases h2 : p ≤ 2
  · have hp2 : p = 2 := le_antisymm h2 hp.two_le
    subst hp2
    simp
  · have hlt := a254576_bound_h1 p (Finset.mem_Icc.mpr ⟨by omega, hle⟩) h3 hp
    have hmul : Nat.totient (p - 2) * 4 ≤ Nat.totient (p - 2) * c :=
      Nat.mul_le_mul_left _ hc
    omega
