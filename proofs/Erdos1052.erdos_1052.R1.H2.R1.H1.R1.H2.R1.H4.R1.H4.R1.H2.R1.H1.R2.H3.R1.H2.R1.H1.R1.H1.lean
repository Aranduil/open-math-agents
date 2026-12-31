import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1 (two_lift prime_of_cert)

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

set_option maxRecDepth 20000 in
private lemma prime_23258113 : Nat.Prime 23258113 := by
  refine prime_of_cert 23258113 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 67, 113] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro e he300
  refine ⟨0, ?_⟩
  intro n perfect repeated he he32 _ _ ha _ _ _ _
  exfalso
  have hn : n ≠ 0 := perfect.2.ne'
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn repeated
  have hz : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect hz (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at balance
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts primes (prime_dvd_prime_pow (by norm_num)) balance
  have g5 := S2 5 (by norm_num) (by norm_num) (by simp) (two_lift (k := 2) ha)
  have he2 : 2 ≤ e := by
    rw [← he]
    exact ((by norm_num : Nat.Prime 19).pow_dvd_iff_le_factorization hn).mp
      ((repeated 19).mpr rfl).2.2
  rcases exp_cases he300 he32 he2 with h32 | h64 | rfl | rfl
  · have hd : 151681 ∣ 1 + 19 ^ e :=
      (dvd_one_add_pow_two_pow (z := 19) (p := 151681) (j := 5) (by decide +kernel)).trans
        (pow_lift (k := 32) h32)
    have g0 := S7 151681 (by norm_num) (by norm_num) (by simp) hd
    have g1 := S1 149 (by norm_num) (by norm_num) (by simp) 151681 g0 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (by simp) 149 g1 (by norm_num)
  · have hd : 36097 ∣ 1 + 19 ^ e :=
      (dvd_one_add_pow_two_pow (z := 19) (p := 36097) (j := 6) (by decide +kernel)).trans
        (pow_lift (k := 64) h64)
    have g0 := S7 36097 (by norm_num) (by norm_num) (by simp) hd
    have g1 := S1 18049 (by norm_num) (by norm_num) (by simp) 36097 g0 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (by simp) 18049 g1 (by norm_num)
  · have hd : 257 ∣ 1 + 19 ^ 128 :=
      dvd_one_add_pow_two_pow (z := 19) (p := 257) (j := 7) (by decide +kernel)
    have g0 := S7 257 (by norm_num) (by norm_num) (by simp) hd
    exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 257 g0 5 g5
      (by norm_num) (by norm_num)) (by norm_num)
  · have hd : 23258113 ∣ 1 + 19 ^ 256 :=
      dvd_one_add_pow_two_pow (z := 19) (p := 23258113) (j := 8) (by decide +kernel)
    have g0 := S7 23258113 prime_23258113 (by norm_num) (by simp) hd
    have g1 := S1 11 (by norm_num) (by norm_num) (by simp) 23258113 g0 (by norm_num)
    exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 11 g1 5 g5
      (by norm_num) (by norm_num)) (by norm_num)
