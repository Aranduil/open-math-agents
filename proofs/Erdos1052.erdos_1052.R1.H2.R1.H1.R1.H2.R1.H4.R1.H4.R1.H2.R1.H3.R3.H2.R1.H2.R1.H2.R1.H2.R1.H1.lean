import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def sqMod (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a % p
  | j + 1, a => sqMod p j ((a * a) % p)

private lemma sqMod_eq (p : ℕ) : ∀ j a, sqMod p j a = a ^ (2 ^ j) % p
  | 0, a => by simp [sqMod]
  | j + 1, a => by
    rw [sqMod, sqMod_eq p j, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod,
      ← pow_two, ← pow_mul, ← pow_succ']

private lemma dvd_one_add_pow_two_pow {z p j : ℕ} (h : (1 + sqMod p j z) % p = 0) :
    p ∣ 1 + z ^ (2 ^ j) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← sqMod_eq]
  rw [Nat.add_mod] at h
  have hm : sqMod p j z % p = sqMod p j z := by rw [sqMod_eq, Nat.mod_mod]
  rwa [hm] at h

private lemma pow_lift {z e k : ℕ} (h : e % (2 * k) = k) : 1 + z ^ k ∣ 1 + z ^ e := by
  have he : e = k * (2 * (e / (2 * k)) + 1) := by
    have := Nat.div_add_mod e (2 * k)
    rw [h] at this
    generalize e / (2 * k) = j at this ⊢
    rw [← this]; ring
  rw [he, pow_mul, add_comm 1 (z ^ k), add_comm 1 ((z ^ k) ^ _)]
  simpa using Odd.nat_add_dvd_pow_add_pow (z ^ k) 1 ⟨e / (2 * k), rfl⟩

private lemma exp_cases {e : ℕ} (h1 : e ≤ 300) (h2 : e % 32 = 0) (h3 : 2 ≤ e) :
    e % 64 = 32 ∨ e % 128 = 64 ∨ e = 128 ∨ e = 256 := by omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro e he300
  refine ⟨0, ?_⟩
  intro n perfect repeated he32 _ _ _ d5 _ _ _ _ _ _ _ _ _ _ he _ _
  exfalso
  have hn : n ≠ 0 := perfect.2.ne'
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn repeated
  have hz : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect hz (by decide) simple
  rw [he] at balance
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts primes (prime_dvd_prime_pow (by norm_num)) balance
  have g5 : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, d5, hn⟩⟩, by decide⟩
  have he2 : 2 ≤ e := by
    rw [← he]
    exact ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization hn).mp
      ((repeated 257).mpr rfl).2.2
  rcases exp_cases he300 (he ▸ he32) he2 with h32 | h64 | rfl | rfl
  · have hd : 65537 ∣ 1 + 257 ^ e :=
      (dvd_one_add_pow_two_pow (z := 257) (p := 65537) (j := 5) (by decide +kernel)).trans
        (pow_lift (k := 32) h32)
    have g0 := S7 65537 (by norm_num) (by norm_num) (by simp) hd
    exact S6 3 Nat.prime_three (by norm_num) (by simp) 65537 g0 (by norm_num)
  · have hd : 769 ∣ 1 + 257 ^ e :=
      (dvd_one_add_pow_two_pow (z := 257) (p := 769) (j := 6) (by decide +kernel)).trans
        (pow_lift (k := 64) h64)
    have g0 := S7 769 (by norm_num) (by norm_num) (by simp) hd
    have g1 := S1 11 (by norm_num) (by norm_num) (by simp) 769 g0 (by norm_num)
    exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 11 g1 5 g5
      (by norm_num) (by norm_num)) (by norm_num)
  · have hd : 7681 ∣ 1 + 257 ^ 128 :=
      dvd_one_add_pow_two_pow (z := 257) (p := 7681) (j := 7) (by decide +kernel)
    have g0 := S7 7681 (by norm_num) (by norm_num) (by simp) hd
    have g1 := S1 23 (by norm_num) (by norm_num) (by simp) 7681 g0 (by norm_num)
    exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 23 g1 5 g5
      (by norm_num) (by norm_num)) (by norm_num)
  · have hd : 25601 ∣ 1 + 257 ^ 256 :=
      dvd_one_add_pow_two_pow (z := 257) (p := 25601) (j := 8) (by decide +kernel)
    have g0 := S7 25601 (by norm_num) (by norm_num) (by simp) hd
    exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 25601 g0 5 g5
      (by norm_num) (by norm_num)) (by norm_num)
