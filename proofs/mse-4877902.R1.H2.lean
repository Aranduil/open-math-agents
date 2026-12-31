import OMAReductions.R_mse_4877902_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4877902_R1_H2

end OMA.P_mse_4877902_R1_H2

theorem OMA.solution : OMA.R_mse_4877902_R1.H2 := by
  intro n hn1 hhc
  by_contra hne
  have h2ndvd : ¬ 2 ∣ n := by
    intro h2
    exact hne (even_iff_two_dvd.mpr h2)
  have hn0 : n ≠ 0 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac
  have hp2 : 2 < p := by
    have hp_ge : 2 ≤ p := hp.two_le
    have hp_ne : p ≠ 2 := by
      intro h
      rw [h] at hpdvd
      exact h2ndvd hpdvd
    omega
  set a := n.factorization p
  set k := n / p ^ a
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp hpdvd
  have hmul : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hk_pos : 0 < k := Nat.ordCompl_pos p hn0
  have hp_ndvd_k : ¬ p ∣ k := Nat.not_dvd_ordCompl hp hn0
  have h2_ndvd_k : ¬ 2 ∣ k := by
    intro h2k
    exact h2ndvd (hmul ▸ dvd_mul_of_dvd_right h2k (p ^ a))
  have hcop_p : (p ^ a).Coprime k := (hp.coprime_pow_of_not_dvd hp_ndvd_k).symm
  have hcop_2 : (2 ^ a).Coprime k := (Nat.prime_two.coprime_pow_of_not_dvd h2_ndvd_k).symm
  set m := 2 ^ a * k
  have hm_pos : 0 < m := Nat.mul_pos (by positivity) hk_pos
  have hpow_lt : 2 ^ a < p ^ a := Nat.pow_lt_pow_left hp2 (by omega)
  have hm_lt : m < n := by
    rw [← hmul]
    exact Nat.mul_lt_mul_of_pos_right hpow_lt hk_pos
  have hcard_eq : m.divisors.card = n.divisors.card := by
    rw [show m = 2 ^ a * k from rfl, ← hmul,
      hcop_2.card_divisors_mul, hcop_p.card_divisors_mul,
      Nat.divisors_prime_pow Nat.prime_two a, Nat.divisors_prime_pow hp a]
    simp
  have hlt := hhc.2 m hm_pos hm_lt
  omega
