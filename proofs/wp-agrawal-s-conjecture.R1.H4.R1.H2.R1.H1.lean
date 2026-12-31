import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1_H2_R1

set_option synthInstance.maxSize 1000 in
theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H2_R1.H1 :=
  by
  intro n p k hn _ hnp hodd hp _ hpk hdvd _ hm _ hf _ _ hpp
  have key : ∀ n < 301, n % 2 = 1 ∧ ¬ n.Prime → ∀ p < 13, p ^ (n - 1) ≡ 1 [MOD n] ∧ p.Prime →
      ∀ k < 8, 1 ≤ k ∧ p ^ k ∣ n ^ 2 - 1 ∧ (p ^ (k + 1) + 2) * n.minFac ≤ n →
      p ^ (k + 1) ∣ n ^ 2 - 1 ∨ n = 121 := by decide +kernel
  have hb : p ^ (k + 1) ≤ 148 := by
    have := (Nat.mul_le_mul_left _ (Nat.minFac_prime (n := n) (by omega)).two_le).trans (hm hodd)
    omega
  have h13 : p < 13 := by
    have := (Nat.pow_le_pow_right hp.pos (show 2 ≤ k + 1 by omega)).trans hb
    nlinarith
  have h8 : k + 1 ≤ 8 := (Nat.pow_le_pow_iff_right one_lt_two).mp
    (((Nat.pow_le_pow_left hp.two_le _).trans hb).trans (by norm_num))
  refine (key n (by omega) ⟨Nat.odd_iff.mp hodd, hnp⟩ p h13 ⟨hf, hp⟩ k h8
    ⟨by omega, hdvd, hm hodd⟩).resolve_right ?_
  rintro rfl
  exact hpp ⟨11, 2, Nat.prime_iff.mp (by norm_num), two_pos, rfl⟩
