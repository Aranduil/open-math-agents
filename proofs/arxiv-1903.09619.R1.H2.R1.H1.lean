import OMAReductions.R_arxiv_1903_09619_R1_H2_R1

-- Step arxiv-1903.09619.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-1903.09619.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := let H := λ k : ℕ => ((sInf {j : ℕ | totient^[j] k = 1} : ℕ) : ℝ)   let W := λ d : ℕ => if IsPrimePow d then     (if d.minFac = 2 then (1 : ℝ) else H (d.minFac - 1)) else 0   ∀ k : ℕ, 0 < k → |H k - ∑ d ∈ k.divisors, W d| ≤ 1
--
-- This is Shapiro's theorem on the height of the iterated totient (H. N. Shapiro, An arithmetic
-- function arising from the phi function, Amer. Math. Monthly 50 (1943), 18-30; Theorem 1 of
-- Bal and Bhatnagar, arXiv:1903.09619). With c(2) = 1 and c(p) = H(p - 1) for odd primes p, the
-- divisor sum is the completely additive function T(k) = sum of v_p(k) * c(p), and
-- H(k) = T(k) for even k and for k = 1, H(k) = T(k) + 1 for odd k > 1.
-- Proof: phi(p * m) is p * phi(m) or (p - 1) * phi(m), which gives T(phi n) + [n even] = T(n),
-- and H(n) = H(phi n) + 1 for n > 1; both statements go through one strong induction.

open Finset Nat
noncomputable section
namespace OMA.Shapiro1903

/-- The height: the number of totient iterations needed to reach 1. -/
def h (k : ℕ) : ℕ := sInf {j : ℕ | totient^[j] k = 1}

/-- The weight of a prime: 1 at the prime 2, the height of p - 1 at an odd prime p. -/
def c (p : ℕ) : ℕ := if p = 2 then 1 else h (p - 1)

/-- Shapiro's completely additive function: the sum of the weights of the prime factors,
counted with multiplicity. -/
def T (n : ℕ) : ℕ := (n.primeFactorsList.map c).sum

/-- The divisor sum of the statement, as a natural number. -/
def Sd (k : ℕ) : ℕ := ∑ d ∈ k.divisors, if IsPrimePow d then c d.minFac else 0

lemma T_one : T 1 = 0 := by simp [T]

lemma T_prime {p : ℕ} (hp : p.Prime) : T p = c p := by
  simp [T, primeFactorsList_prime hp]

lemma T_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : T (a * b) = T a + T b := by
  unfold T
  rw [((perm_primeFactorsList_mul ha hb).map c).sum_eq, List.map_append, List.sum_append]

lemma T_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) : T (p ^ n) = n * c p := by
  simp [T, hp.primeFactorsList_pow]

lemma Sd_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) : Sd (p ^ n) = n * c p := by
  unfold Sd
  rw [divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_range_succ']
  have h0 : ¬ IsPrimePow (p ^ 0) := by simp [not_isPrimePow_one]
  rw [if_neg h0, add_zero]
  have hi : ∀ i ∈ range n,
      (if IsPrimePow (p ^ (i + 1)) then c (p ^ (i + 1)).minFac else 0) = c p := by
    intro i _
    have h1 : IsPrimePow (p ^ (i + 1)) := hp.isPrimePow.pow (Nat.succ_ne_zero i)
    rw [if_pos h1, hp.pow_minFac (Nat.succ_ne_zero i)]
  rw [sum_congr rfl hi, sum_const, card_range, smul_eq_mul]

lemma Sd_mul_coprime {a b : ℕ} (hab : a.Coprime b) : Sd (a * b) = Sd a + Sd b := by
  unfold Sd
  rw [← sum_filter, ← sum_filter, ← sum_filter,
    mul_divisors_filter_prime_pow hab, filter_union, sum_union]
  rw [disjoint_left]
  intro d hda hdb
  rw [mem_filter, mem_divisors] at hda hdb
  have h1 : d = 1 := eq_one_of_dvd_coprimes hab hda.1.1 hdb.1.1
  exact not_isPrimePow_one (h1 ▸ hda.2)

lemma Sd_eq_T (k : ℕ) : Sd k = T k := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ k
  · intro p n hp _
    rw [Sd_prime_pow hp, T_prime_pow hp]
  · simp [Sd, T]
  · simp [Sd, T, not_isPrimePow_one]
  · intro a b ha hb hab iha ihb
    rw [Sd_mul_coprime hab, T_mul (by omega) (by omega), iha, ihb]

lemma exists_iter (n : ℕ) (hn : 0 < n) : ∃ j, totient^[j] n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨j, hj⟩ := ih n.totient (totient_lt n (by omega)) (totient_pos.mpr hn)
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

lemma h_one : h 1 = 0 := by
  unfold h
  rw [Nat.sInf_eq_zero]
  left
  simp

lemma h_succ {n : ℕ} (hn : 2 ≤ n) : h n = h n.totient + 1 := by
  have hne1 : {j : ℕ | totient^[j] n.totient = 1}.Nonempty :=
    exists_iter _ (totient_pos.mpr (by omega))
  have hne2 : {j : ℕ | totient^[j] n = 1}.Nonempty := exists_iter _ (by omega)
  have m1 : totient^[h n.totient] n.totient = 1 := Nat.sInf_mem hne1
  have m2 : totient^[h n] n = 1 := Nat.sInf_mem hne2
  apply le_antisymm
  · apply Nat.sInf_le
    show totient^[h n.totient + 1] n = 1
    rw [Function.iterate_succ_apply]
    exact m1
  · rcases hk : h n with _ | j
    · rw [hk] at m2
      simp at m2
      omega
    · rw [hk, Function.iterate_succ_apply] at m2
      have hle : h n.totient ≤ j := Nat.sInf_le m2
      omega

lemma Q_step (p m : ℕ) (hp : p.Prime) (hm0 : 0 < m)
    (Qm : T m.totient + (if Even m then 1 else 0) = T m)
    (Pp : p ≠ 2 → h (p - 1) = T (p - 1)) :
    T (p * m).totient + (if Even (p * m) then 1 else 0) = T (p * m) := by
  have hφ : m.totient ≠ 0 := (totient_pos.mpr hm0).ne'
  rw [T_mul hp.ne_zero hm0.ne', T_prime hp]
  by_cases hdvd : p ∣ m
  · rw [totient_mul_of_prime_of_dvd hp hdvd, T_mul hp.ne_zero hφ, T_prime hp]
    have hev : Even (p * m) ↔ Even m := by
      rw [even_mul, hp.even_iff]
      exact or_iff_right_of_imp λ e ↦ even_iff_two_dvd.mpr (e ▸ hdvd)
    simp only [hev]
    omega
  · rw [totient_mul_of_prime_of_not_dvd hp hdvd,
      T_mul (by have := hp.two_le; omega) hφ]
    by_cases h2 : p = 2
    · subst h2
      have hodd : ¬ Even m := λ he ↦ hdvd (even_iff_two_dvd.mp he)
      have hev : Even (2 * m) := even_two_mul m
      rw [if_neg hodd, add_zero] at Qm
      rw [if_pos hev, Qm]
      simp [c, T_one]
      omega
    · have hc : c p = T (p - 1) := by rw [c, if_neg h2, Pp h2]
      simp only [even_mul, hp.even_iff, h2, false_or, hc]
      omega

lemma main_ind (n : ℕ) (hn : 0 < n) :
    T n.totient + (if Even n then 1 else 0) = T n ∧
      h n = T n + (if Odd n ∧ n ≠ 1 then 1 else 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have Q : T n.totient + (if Even n then 1 else 0) = T n := by
      by_cases h1 : n = 1
      · subst h1
        simp
      · obtain ⟨p, hp, m, rfl⟩ : ∃ p, p.Prime ∧ ∃ m, n = p * m :=
          ⟨n.minFac, minFac_prime h1, minFac_dvd n⟩
        have hm0 : 0 < m := Nat.pos_of_ne_zero (λ h ↦ by simp [h] at hn)
        have hp2 := hp.two_le
        have hmn : m < p * m := by nlinarith
        refine Q_step p m hp hm0 (ih m hmn hm0).1 (λ h2 ↦ ?_)
        have hlt : p - 1 < p * m := by
          have : p ≤ p * m := Nat.le_mul_of_pos_right p hm0
          omega
        have hP := (ih (p - 1) hlt (by omega)).2
        have hev := hp.even_sub_one h2
        have hnodd := not_odd_iff_even.mpr hev
        simpa [hnodd] using hP
    refine ⟨Q, ?_⟩
    by_cases h1 : n = 1
    · subst h1
      simp [h_one, T_one]
    have e : ¬(Odd n.totient ∧ n.totient ≠ 1) := by
      by_cases h2 : n = 2
      · simp [h2, totient_two]
      exact λ h ↦ (not_odd_iff_even.mpr (totient_even (by omega))) h.1
    rw [h_succ (by omega), (ih _ (totient_lt n (by omega)) (totient_pos.mpr hn)).2,
      if_neg e, add_zero, ← Q]
    by_cases he : Even n <;> simp [← Nat.not_even_iff_odd, he, h1]

end OMA.Shapiro1903

open OMA.Shapiro1903

theorem OMA.solution : OMA.R_arxiv_1903_09619_R1_H2_R1.H1 := by
  unfold OMA.R_arxiv_1903_09619_R1_H2_R1.H1
  intro H W k hk
  have hW : ∀ d, W d = ((if IsPrimePow d then c d.minFac else 0 : ℕ) : ℝ) := by
    intro d
    simp only [W, H, c, h]
    split_ifs <;> simp
  have hsum : ∑ d ∈ k.divisors, W d = (T k : ℝ) := by
    rw [← Sd_eq_T, Sd, Nat.cast_sum]
    exact sum_congr rfl λ d _ ↦ hW d
  rw [hsum, show H k = (h k : ℝ) from rfl, (main_ind k hk).2]
  split_ifs <;> simp

end
