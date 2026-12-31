import OMAReductions.R_oeis_a005843_R2_H2_R2_H2_R1_H1_R1

private lemma goldbach_h2 :
    ∀ n ∈ Finset.Icc 151 300, ∃ p' ∈ Finset.Icc 2 n, p'.Prime ∧ (2 * n - p').Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro n p hlo hle _ hpn _ hsemi _
  obtain ⟨p', hp', hp'p, h2np'⟩ := goldbach_h2 n (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
  have hp'le : p' ≤ n := (Finset.mem_Icc.mp hp').2
  have hnotp : ¬ (2 * n - p).Prime := fun hp2 => by
    have h1 := (Nat.isAlmostPrime_one_iff.mpr hp2).2
    have h2 := hsemi.2
    omega
  have hsq : (2 * n - p).minFac ^ 2 ≤ 2 * n - p :=
    Nat.minFac_sq_le_self (by omega) hnotp
  have hsub : 2 * n - p ≤ 2 * n := Nat.sub_le _ _
  have hlt : (2 * n - p).minFac < n := by nlinarith
  have hmf : (2 * n - p').minFac = 2 * n - p' := h2np'.minFac_eq
  exact ⟨p', hp'le, hp'p, by omega⟩
