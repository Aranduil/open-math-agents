import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy (parent reduction)
-- Source: Pace P. Nielsen, "Odd Perfect Numbers Have At Least Nine Distinct Prime Factors",
--   Mathematics of Computation 76 (2007), 2109–2126, arXiv:math/0602485.

/-!
Split the eight-distinct-prime odd-perfect-number branch `9 ∣ m`, `¬ 105 ∣ m` by the
exact 3-adic valuation `v₃(m)` (necessarily even by the Eulerian form, since `3 ≡ 3 (mod 4)`)
and divisibility by `5`, while eliminating the forced contradictions:
* when `v₃(m) = 2`, `σ(3²) = 13` forces `13 ∣ m`;
* when `v₃(m) = 4`, `σ(3⁴) = 11²` forces `11 ∣ m`;
* when `v₃(m) = 4` and `5 ∣ m`, `¬ 105 ∣ m` excludes `7 ∣ m`, then `σ(11²) = 7 · 19`
  excludes `v₁₁(m) = 2` (so `11⁴ ∣ m`), and `σ(3⁴)/3⁴ · σ(5²)/5² · σ(11²)/11² > 2`
  excludes `v₅(m) ≥ 2` (so `v₅(m) = 1`).
-/

namespace OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H3_R1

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

private lemma force_odd_prime {m p q : ℕ} (hperf : Nat.Perfect m)
    (hp : p ∈ m.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ sigma 1 (p ^ m.factorization p)) : q ∣ m := by
  have h := hd.trans (sigma_prime_pow_dvd_two_mul hperf hp)
  exact (hq.dvd_mul.mp h).resolve_left fun d =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d)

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

private lemma abundancy_mono {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b) :
    (sigma 1 (p ^ a) : ℚ) / (p : ℚ) ^ a ≤ (sigma 1 (p ^ b) : ℚ) / (p : ℚ) ^ b := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hratio : ∀ e : ℕ,
      (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1) := by
    intro e
    have geo := geom_sum_mul (p : ℚ) (e + 1)
    rw [pow_succ] at geo
    rw [geom_eq_sigma_prime_pow hp]
    push_cast
    field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
    linear_combination geo
  rw [hratio a, hratio b]
  have hpow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (by linarith) hab
  have hinv : ((p : ℚ) ^ b)⁻¹ ≤ ((p : ℚ) ^ a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinv _) (by linarith)

private lemma abundancy_nonneg {p e : ℕ} : 0 ≤ (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e := by
  positivity

private lemma prod_abundancy_le_two {m : ℕ} (hperf : Nat.Perfect m)
    {S : Finset ℕ} (hS : S ⊆ m.primeFactors) :
    (∏ p ∈ S, (sigma 1 (p ^ m.factorization p) : ℚ) / (p : ℚ) ^ m.factorization p) ≤ 2 := by
  have hfull : (∏ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p) : ℚ) / (p : ℚ) ^ m.factorization p) = 2 := by
    rw [Finset.prod_div_distrib]
    have hnum : (∏ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p) : ℚ)) = (sigma 1 m : ℚ) := by
      have hnat := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hperf.2.ne'
      simp only [mul_one] at hnat
      have hnat' : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
        rw [hnat]
        exact Finset.prod_congr rfl fun p hp =>
          (geom_eq_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm
      have hcongr : ∏ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p) : ℚ) =
          (∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) : ℕ) := by push_cast; rfl
      rw [hcongr]
      exact_mod_cast hnat'.symm
    have hden : (∏ p ∈ m.primeFactors, (p : ℚ) ^ m.factorization p) = (m : ℚ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hperf.2.ne').symm
    rw [hnum, hden]
    have hsig : sigma 1 m = 2 * m := by
      simpa [sigma_one_apply] using (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    rw [hsig]; push_cast
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hperf.2.ne'
    field_simp
  rw [← hfull, ← Finset.prod_sdiff hS]
  have htail : 1 ≤ ∏ p ∈ m.primeFactors \ S, (sigma 1 (p ^ m.factorization p) : ℚ) / (p : ℚ) ^ m.factorization p := by
    refine Finset.one_le_prod fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have h0 := abundancy_mono hpp (Nat.zero_le (m.factorization p))
    simpa [sigma_one_apply] using h0
  have hS_nn : 0 ≤ ∏ p ∈ S, (sigma 1 (p ^ m.factorization p) : ℚ) / (p : ℚ) ^ m.factorization p :=
    Finset.prod_nonneg fun _ _ => abundancy_nonneg
  calc ∏ p ∈ S, (sigma 1 (p ^ m.factorization p) : ℚ) / (p : ℚ) ^ m.factorization p
      = 1 * ∏ p ∈ S, (sigma 1 (p ^ m.factorization p) : ℚ) / (p : ℚ) ^ m.factorization p := (one_mul _).symm
    _ ≤ (∏ p ∈ m.primeFactors \ S, (sigma 1 (p ^ m.factorization p) : ℚ) / (p : ℚ) ^ m.factorization p) *
        ∏ p ∈ S, (sigma 1 (p ^ m.factorization p) : ℚ) / (p : ℚ) ^ m.factorization p :=
        mul_le_mul_of_nonneg_right htail hS_nn

private lemma no_3_4_5_2_11_2 {m : ℕ} (hperf : Nat.Perfect m)
    (h3 : 4 ≤ m.factorization 3) (h5 : 2 ≤ m.factorization 5) (h11 : 2 ≤ m.factorization 11) :
    False := by
  have h3p : 3 ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h5p : 5 ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h11p : 11 ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hsub : ({3, 5, 11} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle := prod_abundancy_le_two hperf hsub
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hle
  have h3m := abundancy_mono (by norm_num : Nat.Prime 3) h3
  have h5m := abundancy_mono (by norm_num : Nat.Prime 5) h5
  have h11m := abundancy_mono (by norm_num : Nat.Prime 11) h11
  have hprod :
      ((sigma 1 (3 ^ 4) : ℚ) / 3 ^ 4) *
      (((sigma 1 (5 ^ 2) : ℚ) / 5 ^ 2) * ((sigma 1 (11 ^ 2) : ℚ) / 11 ^ 2)) ≤ 2 := by
    calc _ ≤ ((sigma 1 (3 ^ m.factorization 3) : ℚ) / 3 ^ m.factorization 3) *
            (((sigma 1 (5 ^ m.factorization 5) : ℚ) / 5 ^ m.factorization 5) *
             ((sigma 1 (11 ^ m.factorization 11) : ℚ) / 11 ^ m.factorization 11)) :=
          mul_le_mul h3m (mul_le_mul h5m h11m abundancy_nonneg abundancy_nonneg)
            (mul_nonneg abundancy_nonneg abundancy_nonneg) abundancy_nonneg
      _ ≤ 2 := hle
  have hs3 : sigma 1 (3 ^ 4) = 121 := by
    rw [geom_eq_sigma_prime_pow (by norm_num : Nat.Prime 3)]; decide +kernel
  have hs5 : sigma 1 (5 ^ 2) = 31 := by
    rw [geom_eq_sigma_prime_pow (by norm_num : Nat.Prime 5)]; decide +kernel
  have hs11 : sigma 1 (11 ^ 2) = 133 := by
    rw [geom_eq_sigma_prime_pow (by norm_num : Nat.Prime 11)]; decide +kernel
  rw [hs3, hs5, hs11] at hprod
  norm_num at hprod

/-- Eight distinct prime factors with `v₃(m) = 2`, `5 ∣ m`, `7 ∤ m`, and forced `13 ∣ m`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.factorization 3 = 2 → 5 ∣ m → ¬ 7 ∣ m → 13 ∣ m →
    m.primeFactors.card = 8 → ¬ Nat.Perfect m

/-- Eight distinct prime factors with `v₃(m) = 2`, `5 ∤ m`, and forced `13 ∣ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.factorization 3 = 2 → ¬ 5 ∣ m → 13 ∣ m →
    m.primeFactors.card = 8 → ¬ Nat.Perfect m

/-- Eight distinct prime factors with `v₃(m) = 4`, `v₅(m) = 1`, forced `11⁴ ∣ m`, and `7 ∤ m`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.factorization 3 = 4 → m.factorization 5 = 1 → 11 ^ 4 ∣ m → ¬ 7 ∣ m →
    m.primeFactors.card = 8 → ¬ Nat.Perfect m

/-- Eight distinct prime factors avoiding `105` with either (`v₃(m) = 4`, `5 ∤ m`, `11² ∣ m`) or `v₃(m) ≥ 6`. -/
def H4 : Prop :=
  ∀ m : ℕ, Odd m → ¬ 105 ∣ m →
    ((m.factorization 3 = 4 ∧ ¬ 5 ∣ m ∧ 11 ^ 2 ∣ m) ∨ 6 ≤ m.factorization 3) →
    m.primeFactors.card = 8 → ¬ Nat.Perfect m

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 m hodd h9 hno105 hcard hperf
  have hm0 : m ≠ 0 := hperf.2.ne'
  have h3dvd : 3 ∣ m := (by norm_num : 3 ∣ 9).trans h9
  have h3mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3dvd, hm0⟩
  have h3ge2 : 2 ≤ m.factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 3) hm0).mp
      (show 3 ^ 2 ∣ m from h9)
  have h3even := Nat.even_iff.mp (even_exp_of_mod_four_eq_three hperf hodd (by norm_num : 3 % 4 = 3))
  by_cases hv3_2 : m.factorization 3 = 2
  · have h13dvd : 13 ∣ m := by
      refine force_odd_prime hperf h3mem (by norm_num : Nat.Prime 13) (by norm_num) ?_
      rw [hv3_2, geom_eq_sigma_prime_pow (by norm_num : Nat.Prime 3)]
      decide +kernel
    by_cases h5dvd : 5 ∣ m
    · have hno7 : ¬ 7 ∣ m := by
        intro h7
        have h15 : 15 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3dvd h5dvd
        exact hno105 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h15 h7)
      exact h1 m hodd hv3_2 h5dvd hno7 h13dvd hcard hperf
    · exact h2 m hodd hv3_2 h5dvd h13dvd hcard hperf
  · by_cases hv3_4 : m.factorization 3 = 4
    · have h11dvd : 11 ∣ m := by
        refine force_odd_prime hperf h3mem (by norm_num : Nat.Prime 11) (by norm_num) ?_
        rw [hv3_4, geom_eq_sigma_prime_pow (by norm_num : Nat.Prime 3)]
        decide +kernel
      have h11ge2 : 2 ≤ m.factorization 11 := by
        have h11pos := (by norm_num : Nat.Prime 11).factorization_pos_of_dvd hm0 h11dvd
        have h11even := Nat.even_iff.mp
          (even_exp_of_mod_four_eq_three hperf hodd (by norm_num : 11 % 4 = 3))
        omega
      have h11_sq : 11 ^ 2 ∣ m :=
        (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 11) hm0).mpr h11ge2
      by_cases h5dvd : 5 ∣ m
      · have hno7 : ¬ 7 ∣ m := by
          intro h7
          have h15 : 15 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3dvd h5dvd
          exact hno105 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h15 h7)
        have hv5pos : 1 ≤ m.factorization 5 :=
          (by norm_num : Nat.Prime 5).factorization_pos_of_dvd hm0 h5dvd
        have hv5_1 : m.factorization 5 = 1 := by
          by_contra hne
          exact no_3_4_5_2_11_2 hperf (by omega) (by omega) h11ge2
        have h11ge4 : 4 ≤ m.factorization 11 := by
          have h11even := Nat.even_iff.mp
            (even_exp_of_mod_four_eq_three hperf hodd (by norm_num : 11 % 4 = 3))
          by_contra hlt
          have hv11_2 : m.factorization 11 = 2 := by omega
          have h11mem : 11 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h11dvd, hm0⟩
          have h7dvd : 7 ∣ m := by
            refine force_odd_prime hperf h11mem (by norm_num : Nat.Prime 7) (by norm_num) ?_
            rw [hv11_2, geom_eq_sigma_prime_pow (by norm_num : Nat.Prime 11)]
            decide +kernel
          exact hno7 h7dvd
        have h11_4 : 11 ^ 4 ∣ m :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 11) hm0).mpr h11ge4
        exact h3 m hodd hv3_4 hv5_1 h11_4 hno7 hcard hperf
      · exact h4 m hodd hno105 (Or.inl ⟨hv3_4, h5dvd, h11_sq⟩) hcard hperf
    · exact h4 m hodd hno105 (Or.inr (by omega)) hcard hperf

end OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H3_R1_H3_R1
