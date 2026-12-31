import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

def OMA_beal7_cbrtB : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ 3 ≤ n then OMA_beal7_cbrtB fuel n ((lo + hi) / 2) hi
    else OMA_beal7_cbrtB fuel n lo ((lo + hi) / 2)

theorem OMA_beal7_not_cube {Q t r : ℕ} (h1 : r ^ 3 < Q) (h2 : Q < (r + 1) ^ 3) : Q ≠ t ^ 3 := by
  intro h
  subst h
  have a : r < t := (Nat.pow_lt_pow_iff_left (by norm_num : (3:ℕ) ≠ 0)).mp h1
  have b : t < r + 1 := (Nat.pow_lt_pow_iff_left (by norm_num : (3:ℕ) ≠ 0)).mp h2
  omega

theorem OMA_beal7_check8 : ∀ u, u < 512 → 300 < u → u % 2 = 1 →
    (OMA_beal7_cbrtB 40 ((u ^ 7 + (512 - u) ^ 7) / 512) 0 2097152) ^ 3 < (u ^ 7 + (512 - u) ^ 7) / 512 ∧
    (u ^ 7 + (512 - u) ^ 7) / 512 < (OMA_beal7_cbrtB 40 ((u ^ 7 + (512 - u) ^ 7) / 512) 0 2097152 + 1) ^ 3 := by
  decide +kernel

theorem OMA_beal7_check10 : ∀ u, u < 601 → 500 < u → u % 2 = 1 → u % 5 ≠ 0 →
    (OMA_beal7_cbrtB 40 ((u ^ 7 + (1000 - u) ^ 7) / 1000) 0 2097152) ^ 3 < (u ^ 7 + (1000 - u) ^ 7) / 1000 ∧
    (u ^ 7 + (1000 - u) ^ 7) / 1000 < (OMA_beal7_cbrtB 40 ((u ^ 7 + (1000 - u) ^ 7) / 1000) 0 2097152 + 1) ^ 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u v s t hlo hhi hv hvu hcop hs4 ht1 htodd htm hst hus hvs h3s h7s h7t hpr htl hch hS hg he hQ
  have hs10 : s ≤ 10 := by
    by_contra h
    have : 11 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases s
  · norm_num at hS; omega
  · norm_num at hS; omega
  · norm_num at hS; omega
  · exact absurd (dvd_refl 7) h7s
  · norm_num at hS
    have hu2 : u % 2 = 1 := by
      by_contra hne
      have h2 : 2 ∣ Nat.gcd u 8 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (by norm_num)
      rw [hus.gcd_eq_one] at h2
      norm_num at h2
    have hc := OMA_beal7_check8 u (by omega) hlo hu2
    rw [hS] at hQ
    rw [show v = 512 - u by omega] at hQ
    exact OMA_beal7_not_cube hc.1 hc.2 hQ
  · exact absurd (by norm_num : 3 ∣ 9) h3s
  · norm_num at hS
    have hu2 : u % 2 = 1 := by
      by_contra hne
      have h2 : 2 ∣ Nat.gcd u 10 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (by norm_num)
      rw [hus.gcd_eq_one] at h2
      norm_num at h2
    have hu5 : u % 5 ≠ 0 := by
      intro h0
      have h5 : 5 ∣ Nat.gcd u 10 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
      rw [hus.gcd_eq_one] at h5
      norm_num at h5
    have hc := OMA_beal7_check10 u (by omega) (by omega) hu2 hu5
    rw [hS] at hQ
    rw [show v = 1000 - u by omega] at hQ
    exact OMA_beal7_not_cube hc.1 hc.2 hQ
