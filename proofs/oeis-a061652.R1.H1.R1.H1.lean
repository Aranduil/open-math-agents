import OMAReductions.R_oeis_a061652_R1_H1_R1

-- Proof oeis-a061652.R1.H1.R1.H1:
-- No odd multiple k ≤ 300 of 3 with odd σ(k) satisfies σ(σ(k)) = 2 * k.
-- Since k is odd and σ(k) is odd, k must be an odd square (only k ∈ {9, 25, ...}
-- divisible by 3, i.e., k ∈ {9, 81, 225}!). Check each explicitly with norm_num.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a061652_R1_H1_R1_H1

private lemma isSquare_of_odd_sigma {k : ℕ} (hk_odd : Odd k)
    (hs_odd : Odd (ArithmeticFunction.sigma 1 k)) : IsSquare k := by
  have hk_ne : k ≠ 0 := by rintro rfl; simp at hk_odd
  have hev_fac : ∀ p : ℕ, Even (k.factorization p) := by
    intro p
    by_cases hp : p ∈ k.primeFactors
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hp_odd : Odd p := hpp.odd_of_ne_two fun h2 => by
        subst h2; exact (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr hpdvd)
      have hs_eq : ArithmeticFunction.sigma 1 k =
          ∏ q ∈ k.primeFactors, ∑ i ∈ Finset.range (k.factorization q + 1), q ^ i := by
        have hmult : ArithmeticFunction.IsMultiplicative (ArithmeticFunction.sigma 1) :=
          ArithmeticFunction.isMultiplicative_sigma
        have hmap_prod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
            ArithmeticFunction.sigma 1 (∏ q ∈ s, q ^ k.factorization q) =
            ∏ q ∈ s, ArithmeticFunction.sigma 1 (q ^ k.factorization q) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [hmult.1]
          | @insert a s ha ih =>
            intro hs
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]
            refine hmult.2 (Nat.Coprime.prod_right fun q hq => ?_)
            have hne : a ≠ q := fun heq => ha (heq ▸ hq)
            exact ((Nat.coprime_primes (hs a (Finset.mem_insert_self a s))
              (hs q (Finset.mem_insert_of_mem hq))).mpr hne).pow _ _
        have hprod := hmap_prod k.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)
        have hself : (∏ q ∈ k.primeFactors, q ^ k.factorization q) = k := by
          rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self hk_ne
        rw [hself] at hprod
        rw [hprod]
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
      have hdvd_s : (∑ i ∈ Finset.range (k.factorization p + 1), p ^ i) ∣ ArithmeticFunction.sigma 1 k := by
        rw [hs_eq]
        exact Finset.dvd_prod_of_mem _ hp
      have hsum_odd : Odd (∑ i ∈ Finset.range (k.factorization p + 1), p ^ i) := by
        by_contra hne
        have hev : Even (∑ i ∈ Finset.range (k.factorization p + 1), p ^ i) :=
          Nat.not_odd_iff_even.mp hne
        exact (Nat.not_even_iff_odd.mpr hs_odd) (hev.trans_dvd hdvd_s)
      have hmod : (∑ i ∈ Finset.range (k.factorization p + 1), p ^ i) % 2 =
          (k.factorization p + 1) % 2 := by
        rw [Finset.sum_nat_mod]
        have : ∀ i ∈ Finset.range (k.factorization p + 1), p ^ i % 2 = 1 := fun i _ => by
          rw [Nat.pow_mod, Nat.odd_iff.mp hp_odd, one_pow, Nat.one_mod]
        rw [Finset.sum_congr rfl this]
        simp
      have hodd_val := Nat.odd_iff.mp hsum_odd
      rw [Nat.even_iff]
      omega
    · have h0 : k.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [h0]
  refine ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
  have hself : (∏ q ∈ k.primeFactors, q ^ k.factorization q) = k := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hk_ne
  conv_lhs => rw [← hself]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_add]
  obtain ⟨r, hr⟩ := hev_fac p
  congr 1; omega

private lemma sigma1_val (n : ℕ) :
    ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

end OMA.P_oeis_a061652_R1_H1_R1_H1

open OMA.P_oeis_a061652_R1_H1_R1_H1
theorem OMA.solution : OMA.R_oeis_a061652_R1_H1_R1.H1 := by
  intro k hk hodd hsodd h3
  obtain ⟨m, rfl⟩ := isSquare_of_odd_sigma hodd hsodd
  have hm_le : m ≤ 17 := by nlinarith
  have hm_odd : Odd m := by
    by_contra hne
    have hev : Even m := Nat.not_odd_iff_even.mp hne
    exact (Nat.not_even_iff_odd.mpr hodd) (hev.mul_right m)
  have hm3 : 3 ∣ m := Nat.prime_three.dvd_of_dvd_pow (by rw [pow_two]; exact h3)
  have hcases : m = 3 ∨ m = 9 ∨ m = 15 := by
    obtain ⟨t, ht⟩ := hm3
    have ht_le : t ≤ 5 := by omega
    have ht_odd : Odd t := by
      by_contra hne
      have hev : Even t := Nat.not_odd_iff_even.mp hne
      exact (Nat.not_even_iff_odd.mpr hm_odd) (ht ▸ hev.mul_left 3)
    have ht_pos : 1 ≤ t := by rcases ht_odd with ⟨u, hu⟩; omega
    interval_cases t
    · left; omega
    · exact absurd ht_odd (by decide)
    · right; left; omega
    · exact absurd ht_odd (by decide)
    · right; right; omega
  rcases hcases with rfl | rfl | rfl <;>
    simp only [sigma1_val] <;> decide
