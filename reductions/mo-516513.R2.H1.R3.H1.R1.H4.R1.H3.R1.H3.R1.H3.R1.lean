import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy (ancestor reduction)
-- Source: Pace P. Nielsen, "Odd Perfect Numbers Have At Least Nine Distinct Prime Factors",
--   Mathematics of Computation 76 (2007), 2109–2126, arXiv:math/0602485.

/-!
Split the eight-distinct-prime odd-perfect-number branch
`v₃(m) = 4`, `v₅(m) = 1`, `11⁴ ∣ m`, `7 ∤ m` by whether `v₁₁(m) ≤ 24` or `26 ≤ v₁₁(m)`
(since `11 ≡ 3 (mod 4)` forces `v₁₁(m)` to be even by the Eulerian form), and further
split `26 ≤ v₁₁(m)` by divisibility by `97` and `73`.
-/

namespace OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1

open Finset ArithmeticFunction

private lemma geom_eq_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  simp [sigma_one_apply, Nat.sum_divisors_prime_pow hp]

private lemma sigma_prime_pow_dvd_two_mul {m p : ℕ} (hperf : Nat.Perfect m)
    (hp : p ∈ m.primeFactors) : sigma 1 (p ^ m.factorization p) ∣ 2 * m := by
  have hsig : sigma 1 m = 2 * m := by
    simpa [sigma_one_apply] using (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  rw [← hsig, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hperf.2.ne']
  have hmem := Finset.dvd_prod_of_mem
    (fun r => ∑ i ∈ range (m.factorization r + 1), r ^ i * 1) hp
  simpa [geom_eq_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)] using hmem

private lemma even_exp_of_mod_four_eq_three {m p : ℕ} (hperf : Nat.Perfect m) (hodd : Odd m)
    (hmod : p % 4 = 3) : Even (m.factorization p) := by
  by_contra hne
  rw [Nat.even_iff] at hne
  have hp : p ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h4sum : ∀ k : ℕ, 4 ∣ ∑ i ∈ range (2 * k), p ^ i := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, pow_succ, ← mul_one_add]
      exact dvd_add ih (Dvd.dvd.mul_left (by omega : 4 ∣ 1 + p) _)
  have h4 : 4 ∣ sigma 1 (p ^ m.factorization p) := by
    rw [geom_eq_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp),
      show m.factorization p + 1 = 2 * ((m.factorization p + 1) / 2) by omega]
    exact h4sum _
  have h4m : 4 ∣ 2 * m := h4.trans (sigma_prime_pow_dvd_two_mul hperf hp)
  have hm := Nat.odd_iff.mp hodd
  omega

/-- Subbranch `v₃(m) = 4`, `v₅(m) = 1`, `4 ≤ v₁₁(m) ≤ 24`, `7 ∤ m`, `ω(m) = 8`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.factorization 3 = 4 → m.factorization 5 = 1 →
    4 ≤ m.factorization 11 → m.factorization 11 ≤ 24 → ¬ 7 ∣ m →
    m.primeFactors.card = 8 → ¬ Nat.Perfect m

/-- Subbranch `v₃(m) = 4`, `v₅(m) = 1`, `26 ≤ v₁₁(m)`, `7, 73, 97 ∤ m`, `ω(m) = 8`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.factorization 3 = 4 → m.factorization 5 = 1 →
    26 ≤ m.factorization 11 → ¬ 7 ∣ m → ¬ 73 ∣ m → ¬ 97 ∣ m →
    m.primeFactors.card = 8 → ¬ Nat.Perfect m

/-- Subbranch `v₃(m) = 4`, `v₅(m) = 1`, `26 ≤ v₁₁(m)`, `7 ∤ m`, `97 ∣ m`, `ω(m) = 8`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.factorization 3 = 4 → m.factorization 5 = 1 →
    26 ≤ m.factorization 11 → ¬ 7 ∣ m → 97 ∣ m →
    m.primeFactors.card = 8 → ¬ Nat.Perfect m

/-- Subbranch `v₃(m) = 4`, `v₅(m) = 1`, `26 ≤ v₁₁(m)`, `7, 97 ∤ m`, `73 ∣ m`, `ω(m) = 8`. -/
def H4 : Prop :=
  ∀ m : ℕ, Odd m → m.factorization 3 = 4 → m.factorization 5 = 1 →
    26 ≤ m.factorization 11 → ¬ 7 ∣ m → 73 ∣ m → ¬ 97 ∣ m →
    m.primeFactors.card = 8 → ¬ Nat.Perfect m

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 m hodd hv3 hv5 h11_4 hno7 hcard hperf
  have hm0 : m ≠ 0 := hperf.2.ne'
  have h11ge4 : 4 ≤ m.factorization 11 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 11) hm0).mp h11_4
  have h11ev := Nat.even_iff.mp
    (even_exp_of_mod_four_eq_three hperf hodd (by norm_num : 11 % 4 = 3))
  by_cases hle : m.factorization 11 ≤ 24
  · exact h1 m hodd hv3 hv5 h11ge4 hle hno7 hcard hperf
  · have h26 : 26 ≤ m.factorization 11 := by omega
    by_cases h97 : 97 ∣ m
    · exact h3 m hodd hv3 hv5 h26 hno7 h97 hcard hperf
    · by_cases h73 : 73 ∣ m
      · exact h4 m hodd hv3 hv5 h26 hno7 h73 h97 hcard hperf
      · exact h2 m hodd hv3 hv5 h26 hno7 h73 h97 hcard hperf

end OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
