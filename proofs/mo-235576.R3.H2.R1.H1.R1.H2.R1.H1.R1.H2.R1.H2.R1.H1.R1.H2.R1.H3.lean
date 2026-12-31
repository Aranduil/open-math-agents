import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3

open ArithmeticFunction Finset

private lemma dvd_geom_three_mul (t : ℕ) :
    67 ∣ ∑ i ∈ range (3 * t), 29 ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 3 * (t + 1) = 3 * t + 3 := by omega
    rw [h1, sum_range_succ, sum_range_succ, sum_range_succ]
    have hgrp :
        (∑ i ∈ range (3 * t), 29 ^ i) + 29 ^ (3 * t) + 29 ^ (3 * t + 1) + 29 ^ (3 * t + 2) =
        (∑ i ∈ range (3 * t), 29 ^ i) + 29 ^ (3 * t) * (1 + 29 + 29 ^ 2) := by ring
    rw [hgrp]
    exact dvd_add ih (dvd_mul_of_dvd_right ⟨13, by norm_num⟩ _)

private lemma sigma_prime_pow_eq (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  rw [sigma_apply, Nat.divisors_prime_pow hp, sum_map]
  simp

end OMA.P_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3

theorem OMA.solution :
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h67s _ _ _ _ _ hk4 hpack
  rcases hpack with ⟨hu29, _⟩
  set k := m.factorization 29
  set u := m / 29 ^ k
  have hp29 : Nat.Prime 29 := by decide
  have hm_eq : m = 29 ^ k * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd m 29)).symm
  have hm2_eq : m ^ 2 = 29 ^ (2 * k) * u ^ 2 := by
    rw [hm_eq, mul_pow, ← pow_mul, mul_comm k 2]
  have hcop : Nat.Coprime (29 ^ (2 * k)) (u ^ 2) :=
    (hp29.coprime_iff_not_dvd.mpr hu29).pow (2 * k) 2
  have hmult :
      ArithmeticFunction.sigma 1 (m ^ 2) =
        ArithmeticFunction.sigma 1 (29 ^ (2 * k)) * ArithmeticFunction.sigma 1 (u ^ 2) := by
    rw [hm2_eq]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have h67_pow : 67 ∣ ArithmeticFunction.sigma 1 (29 ^ (2 * k)) := by
    rw [OMA.P_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3.sigma_prime_pow_eq
      29 (2 * k) hp29]
    have h3 : 2 * k + 1 = 3 * ((2 * k + 1) / 3) := by omega
    rw [h3]
    exact OMA.P_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3.dvd_geom_three_mul _
  exact h67s (by rw [hmult]; exact dvd_mul_of_dvd_left h67_pow _)
