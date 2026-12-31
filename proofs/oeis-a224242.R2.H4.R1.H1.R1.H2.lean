import OMAReductions.R_oeis_a224242_R2_H4_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a224242_R2_H4_R1_H1_R1.H2 := by
  intro N _ hN
  refine ⟨480, by omega, ⟨⟨31, by decide⟩, ⟨33, by decide⟩⟩, ?_⟩
  intro B q ⟨s, hB⟩ h64 _ hk
  have hs : 6 ≤ s := by
    by_contra h
    have h1 : 2 ^ s ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd : 2 ^ 6 ∣ 480 := by
    rw [hk, hB]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hs) q
  exact absurd hd (by decide)
