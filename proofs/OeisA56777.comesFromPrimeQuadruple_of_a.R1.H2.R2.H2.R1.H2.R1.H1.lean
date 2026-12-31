import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H2_R1

-- Credit: @chelindos-eng

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro u r s j d _ hhi _ _ _ _ _ hr7 hs11 _ hs8 hj hd4 heq _ _ hcard _
  have hd1 : 1 ≤ d := by omega
  have hle : r ^ (2 * j) * s ^ d ≤ 612 := by omega
  have hr2_le : r ^ 2 ≤ r ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)
  have hs1_le : s ≤ s ^ d := by
    calc
      s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hr_le : r ≤ 7 := by
    have hmul : r ^ 2 * 11 ≤ r ^ (2 * j) * s ^ d := Nat.mul_le_mul hr2_le (hs11.trans hs1_le)
    nlinarith
  have hr_eq : r = 7 := by omega
  subst hr_eq
  have hj_eq : j = 1 := by
    by_contra hne
    have hj2 : 2 ≤ j := by omega
    have hpow : 7 ^ 4 ≤ 7 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 7 ^ 4 * 11 ≤ 7 ^ (2 * j) * s ^ d := Nat.mul_le_mul hpow (hs11.trans hs1_le)
    omega
  subst hj_eq
  have hs_pow_le : s ^ d ≤ 12 := by omega
  have hs_eq : s = 11 := by
    have : s ≤ 12 := hs1_le.trans hs_pow_le
    omega
  subst hs_eq
  have hd_eq : d = 1 := by
    by_contra hne
    have hd2 : 2 ≤ d := by omega
    have hpow : 11 ^ 2 ≤ 11 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
    omega
  subst hd_eq
  have hu_eq : u = 527 := by omega
  subst hu_eq
  have hpf_le : (527 : ℕ).primeFactors.card ≤ 2 := by
    have h527 : (527 : ℕ) = 17 * 31 := by norm_num
    have hp17 : Nat.Prime 17 := by norm_num
    have hp31 : Nat.Prime 31 := by norm_num
    rw [h527, Nat.primeFactors_mul (by norm_num) (by norm_num), hp17.primeFactors, hp31.primeFactors]
    exact (Finset.card_union_le {17} {31}).trans (by norm_num)
  have hfilt_le : ((527 : ℕ).primeFactors.filter fun p => Odd ((527 : ℕ).factorization p)).card ≤
      (527 : ℕ).primeFactors.card :=
    Finset.card_filter_le _ _
  omega
