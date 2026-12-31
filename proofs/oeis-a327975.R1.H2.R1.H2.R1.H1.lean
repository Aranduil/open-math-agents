import OMAReductions.R_oeis_a327975_R1_H2_R1_H2_R1

-- Proof oeis-a327975.R1.H2.R1.H2.R1.H1:
-- Constant witness m = 817 = 19 * 43 and k = 6 works for every B ∈ (305, 610]:
--   817 -> 62 -> 33 -> 14 -> 9 -> 6 -> 5 (all ≤ 62 < B < 817 ≤ B^2 / 4),
-- and 817 is squarefree so no p^p divides it.
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a327975

private lemma ad_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    arithDeriv (p * q) = q + p := by
  unfold arithDeriv
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      show ({p} : Finset ℕ) ∪ {q} = {p, q} by rfl,
      Finset.sum_pair hne,
      Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos,
      Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, hne, hne.symm]

private lemma ad_817 : arithDeriv 817 = 62 := by
  have := ad_mul_prime (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 43) (by norm_num)
  norm_num at this; exact this

private lemma ad_62 : arithDeriv 62 = 33 := by
  have := ad_mul_prime (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 31) (by norm_num)
  norm_num at this; exact this

private lemma ad_33 : arithDeriv 33 = 14 := by
  have := ad_mul_prime (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 11) (by norm_num)
  norm_num at this; exact this

private lemma ad_14 : arithDeriv 14 = 9 := by
  have := ad_mul_prime (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 7) (by norm_num)
  norm_num at this; exact this

private lemma ad_9 : arithDeriv 9 = 6 := by
  unfold arithDeriv
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_pow 3 (by norm_num),
      (by norm_num : Nat.Prime 3).primeFactors, Finset.sum_singleton,
      Nat.factorization_pow, Finsupp.smul_apply, (by norm_num : Nat.Prime 3).factorization_self]
  norm_num

private lemma ad_6 : arithDeriv 6 = 5 := by
  have := ad_mul_prime (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) (by norm_num)
  norm_num at this; exact this

theorem OMA.solution :
    OMA.R_oeis_a327975_R1_H2_R1_H2_R1.H1 := by
  intro B hlo hhi
  refine ⟨817, ?_, by omega, ?_, 6, by omega, ?_, ?_⟩
  · have h1 : 306 * 306 ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have h2 : B ^ 2 = B * B := sq B
    omega
  · intro p _ hp hdvd
    have hp_dvd : p ∣ 817 := dvd_trans (dvd_pow_self p hp.ne_zero) hdvd
    have hp_cases : p = 19 ∨ p = 43 := by
      rw [show (817 : ℕ) = 19 * 43 by norm_num] at hp_dvd
      rcases hp.dvd_mul.mp hp_dvd with h1 | h2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)
    rcases hp_cases with rfl | rfl
    · have : 19 ^ 2 ∣ 817 := dvd_trans (Nat.pow_dvd_pow 19 (by norm_num : 2 ≤ 19)) hdvd
      norm_num at this
    · have : 43 ^ 2 ∣ 817 := dvd_trans (Nat.pow_dvd_pow 43 (by norm_num : 2 ≤ 43)) hdvd
      norm_num at this
  · change arithDeriv (arithDeriv (arithDeriv (arithDeriv (arithDeriv (arithDeriv 817))))) = 5
    rw [ad_817, ad_62, ad_33, ad_14, ad_9, ad_6]
  · intro i hi
    interval_cases i
    · change arithDeriv 817 ≤ B; rw [ad_817]; omega
    · change arithDeriv (arithDeriv 817) ≤ B; rw [ad_817, ad_62]; omega
    · change arithDeriv (arithDeriv (arithDeriv 817)) ≤ B; rw [ad_817, ad_62, ad_33]; omega
    · change arithDeriv (arithDeriv (arithDeriv (arithDeriv 817))) ≤ B; rw [ad_817, ad_62, ad_33, ad_14]; omega
    · change arithDeriv (arithDeriv (arithDeriv (arithDeriv (arithDeriv 817)))) ≤ B; rw [ad_817, ad_62, ad_33, ad_14, ad_9]; omega
    · change arithDeriv (arithDeriv (arithDeriv (arithDeriv (arithDeriv (arithDeriv 817))))) ≤ B; rw [ad_817, ad_62, ad_33, ad_14, ad_9, ad_6]; omega
