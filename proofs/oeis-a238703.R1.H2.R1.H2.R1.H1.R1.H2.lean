import OMAReductions.R_oeis_a238703_R1_H2_R1_H2_R1_H1_R1

private lemma a238703_check_h2 :
    ∀ n ∈ Finset.Icc 151 300, ¬ n.Prime →
      ∀ m ∈ Finset.Icc 3 25, 11 < n / m → m.Coprime n → ¬ (n / m).Prime →
        ∃ k ∈ Finset.Icc 1 30, Nat.Prime (k * n / m) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a238703_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n m hlo hle hm3 _ hcop hnp hdiv hndp
  have hm12 : 12 * m ≤ n := by
    have h1 : 12 ≤ n / m := hdiv
    have h2 : 12 * m ≤ (n / m) * m := Nat.mul_le_mul_right m h1
    exact le_trans h2 (Nat.div_mul_le_self n m)
  obtain ⟨k, hk, hkp⟩ :=
    a238703_check_h2 n (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hnp
      m (Finset.mem_Icc.mpr ⟨hm3, by omega⟩) hdiv hcop hndp
  have hk' := Finset.mem_Icc.mp hk
  exact ⟨k, by omega, by omega, hkp⟩
