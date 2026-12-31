import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R3
import Mathlib

/-! Proof that unitary perfect numbers with v_2(n) ≡ 2 (mod 4) are divisible by 5. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R3.H3 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R3.H3
  dsimp only
  repeat intro _
  refine ⟨0, fun n hn hobs => ?_⟩
  exfalso
  have ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne', hsum]
  have h2pos : 1 ≤ n.factorization 2 := by
    by_contra h0
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl | rfl | rfl
    · have : 1 ≤ (6 : ℕ).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by decide)).mp (by decide); omega
    · have : 1 ≤ (60 : ℕ).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by decide)).mp (by decide); omega
    · have : 1 ≤ (90 : ℕ).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by decide)).mp (by decide); omega
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mpr h2pos
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hseed_2n : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    hprod ▸ Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hodd_seed : Odd (1 + 2 ^ n.factorization 2) := by
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff]
    omega
  have hseed_n : 1 + 2 ^ n.factorization 2 ∣ n :=
    (Nat.coprime_two_right.mpr hodd_seed).dvd_of_dvd_mul_left hseed_2n
  rcases hobs with ⟨hmod_a, hndiv⟩
  have hd_seed : 5 ∣ 1 + 2 ^ n.factorization 2 := by
    have haeq : n.factorization 2 = 4 * (n.factorization 2 / 4) + 2 := by omega
    rw [haeq, pow_add, pow_mul, Nat.dvd_iff_mod_eq_zero]
    have hmod : (2 ^ 4) ^ (n.factorization 2 / 4) % 5 = 1 := by rw [Nat.pow_mod]; norm_num
    have hrem : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [hrem]
    omega
  exact hndiv (hd_seed.trans hseed_n)
