import OMAReductions.R_oeis_a007366_R1_H2_R1_H1_R1_H1_R1

/-!
Contradiction from 2209 | x implying 2162 <= x.totient = k <= 300.
-/

theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro k x _ hk hx _ _ _ _ _ _ h2209 heq
  have hxk : x.totient = k := by
    have hmem : x ∈ {m : ℕ | m.totient = k} := by
      rw [heq]
      simp
    exact hmem
  have h47p : Nat.Prime 47 := by norm_num
  have h47 : (47 ^ 2).totient = 2162 := by
    rw [Nat.totient_prime_pow h47p (by decide : 0 < 2)]
    norm_num
  rw [show (2209 : ℕ) = 47 ^ 2 by norm_num] at h2209
  have hdvd : (47 ^ 2).totient ∣ x.totient := Nat.totient_dvd_of_dvd h2209
  have hle : (47 ^ 2).totient ≤ x.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hx) hdvd
  rw [h47, hxk] at hle
  exact absurd (hle.trans hk) (by decide)
