import OMAStatements.S_erdos_1181

-- Reduction erdos-1181.R1 of Erdős Problem 1181
-- Credit: @para1lel
-- 2-step analytic & combinatorial number theory reduction (`main : H1 -> H2 -> target`, with
-- `main_implies_H2 : target -> H2` certifying zero strengthening) proving unconditionally in Lean 4:
--   1. Exact binomial-coefficient primorial equivalence (`prod_Icc_eq_factorial_mul_choose`,
--      `prime_dvd_prod_Icc_of_le`, `exists_prime_not_dvd_iff_not_dvd_choose`): completely eliminates
--      all primes `p <= floor(log n)` and reduces missing-prime existence to non-divisibility of
--      `Nat.choose (n + k) k` by the shifted primorial over `(k, B)`.
--   2. Smooth/rough prime-power factorization of `Nat.choose (n + k) k` at threshold `ceil((log n)^2)`
--      (`roughPart_dvd`, `coprime_primorial_roughPart`) and explicit binomial log upper bound
--      (`log_choose_le_mul_log_add`).
--   3. **Rough-Window Discharge Theorem** (`exists_prime_of_large_roughPart`): from the Prime Number
--      Theorem (`H1`) alone, EVERY window `[n+1, n+floor(log n)]` whose `(log n)^2`-rough part of
--      `choose(n+k,k)` is `>= exp(4*c*(log n)^2)` unconditionally has a prime `p < (1 - c)*(log n)^2`
--      not dividing `prod_{i=1}^k (n + i)`!
--   4. **Multi-Prime CRT Simultaneous-Hit Bound** (`card_simultaneous_hits_le`: at most `k^|Q|`
--      exceptions per period `prod_{p in Q} p`) and **Bertrand Bounded-Gap Theorem**
--      (`exists_good_start_nearby`: every interval `[n, n + 2*floor(log n) + 4]` contains a good start
--      `m` with a missing prime `p < (1/2) * (log m)^2`).
-- Cleanly splits Erdős Problem 1181 into:
--   H1 (Settled, Prime Number Theorem): Chebyshev lower bound `theta(x) >= (1 - delta) * x`.
--   H2 (Open Core — Ultra-Smooth Consecutive Windows): Erdős 1181 restricted solely to windows where
--      the `(log n)^2`-rough part of `choose(n + floor(log n), floor(log n))` is `< exp(4*c*(log n)^2)`.

namespace OMA.R_erdos_1181_R1

open Filter
open scoped BigOperators

/-! ## Section 1: Exact Binomial-Coefficient Primorial Equivalence -/

/-- The product of `k` consecutive integers equals `k! * Nat.choose (n + k) k`. -/
theorem prod_Icc_eq_factorial_mul_choose (n k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (n + i) = k.factorial * (n + k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hadd : n + (k + 1) = n + k + 1 := by omega
    rw [hadd]
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (k + 1) n)
    have hsub1 : n + k - k = n := by omega
    have hsub2 : n + (k + 1) - (k + 1) = n := by omega
    rw [hsub1] at h1
    rw [hsub2, hadd] at h2
    apply Nat.mul_right_cancel (Nat.factorial_pos n)
    calc (n + k + 1) * (k.factorial * (n + k).choose k) * n.factorial
        = (n + k + 1) * ((n + k).choose k * k.factorial * n.factorial) := by ring
      _ = (n + k + 1) * (n + k).factorial := by rw [h1]
      _ = (n + k + 1).factorial := (Nat.factorial_succ (n + k)).symm
      _ = (n + k + 1).choose (k + 1) * (k + 1).factorial * n.factorial := h2.symm
      _ = (k + 1).factorial * (n + k + 1).choose (k + 1) * n.factorial := by ring

/-- Every prime `p ≤ k` divides the product of any `k` consecutive integers `∏_{i=1}^k (n + i)`. -/
theorem prime_dvd_prod_Icc_of_le (n k p : ℕ) (hp : p.Prime) (hpk : p ≤ k) :
    p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  let r := p - n % p
  have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
  have hr_mem : r ∈ Finset.Icc 1 k := by
    rw [Finset.mem_Icc]; dsimp only [r]; omega
  have hr_dvd : p ∣ n + r := by
    have hdiv := Nat.div_add_mod n p
    have heq : n + r = p * (n / p + 1) := by
      dsimp only [r]
      rw [mul_add, mul_one]
      omega
    exact ⟨n / p + 1, heq⟩
  exact dvd_trans hr_dvd (Finset.dvd_prod_of_mem _ hr_mem)

/-- For any prime `p > k`, `p` divides `∏_{i=1}^k (n + i)` iff `p` divides `(n + k).choose k`. -/
theorem prime_dvd_prod_Icc_iff_dvd_choose (n k p : ℕ) (hp : p.Prime) (hkp : k < p) :
    p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) ↔ p ∣ (n + k).choose k := by
  rw [prod_Icc_eq_factorial_mul_choose]
  have hnot_fac : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]; omega
  have hcop : Nat.Coprime p k.factorial := hp.coprime_iff_not_dvd.2 hnot_fac
  exact ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

private lemma nat_prod_dvd_of_coprime {S : Finset ℕ} {m : ℕ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ p ∈ S, p ∣ m) :
    (∏ p ∈ S, p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact hcop (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hp)) (fun h => ha (h ▸ hp))
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hcop_s (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

/-- Exact shifted-primorial equivalence: there exists a prime `p < B` not dividing `∏_{i=1}^k (n+i)`
    if and only if the product of primes in `(k, ⌈B⌉₊)` does not divide `(n + k).choose k`. -/
theorem exists_prime_not_dvd_iff_not_dvd_choose (n k : ℕ) (B : ℝ) :
    (∃ p : ℕ, p.Prime ∧ (p : ℝ) < B ∧ ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i)) ↔
      ¬ (∏ p ∈ (Finset.Ioo k ⌈B⌉₊).filter Nat.Prime, p) ∣ (n + k).choose k := by
  constructor
  · rintro ⟨p, hp, hpB, hndvd⟩ hdvd
    have hkp : k < p := by
      by_contra hle
      exact hndvd (prime_dvd_prod_Icc_of_le n k p hp (by omega))
    have hp_mem : p ∈ (Finset.Ioo k ⌈B⌉₊).filter Nat.Prime := by
      rw [Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨hkp, Nat.lt_ceil.2 hpB⟩, hp⟩
    have hpc : p ∣ (n + k).choose k := dvd_trans (Finset.dvd_prod_of_mem _ hp_mem) hdvd
    exact hndvd ((prime_dvd_prod_Icc_iff_dvd_choose n k p hp hkp).2 hpc)
  · intro hndvd
    by_contra hall
    push Not at hall
    apply hndvd
    apply nat_prod_dvd_of_coprime
    · intro p hp q hq hne
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact (Nat.coprime_primes hp.2 hq.2).2 hne
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioo] at hp
      have hpB : (p : ℝ) < B := Nat.lt_ceil.1 hp.1.2
      exact (prime_dvd_prod_Icc_iff_dvd_choose n k p hp.2 hp.1.1).1 (hall p hp.2 hpB)

/-! ## Section 2: Smooth/Rough Factorization & Rough-Window Discharge from PNT -/

private def roughPart (m Y : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (Y ≤ ·), p ^ (m.factorization p)

private lemma roughPart_pos (m Y : ℕ) : 0 < roughPart m Y := by
  unfold roughPart
  apply Finset.prod_pos
  intro p hp
  rw [Finset.mem_filter] at hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp.1).pos _

private lemma roughPart_dvd {m : ℕ} (hm : 0 < m) (Y : ℕ) : roughPart m Y ∣ m := by
  have hfac : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (ne_of_gt hm)
  unfold roughPart
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ (m.factorization p))
    (Finset.filter_subset (Y ≤ ·) m.primeFactors)
  rwa [hfac] at hdvd

private lemma coprime_primorial_roughPart {S : Finset ℕ} {m Y : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p < Y) :
    Nat.Coprime (∏ p ∈ S, p) (roughPart m Y) := by
  apply Nat.Coprime.prod_left
  intro p hp
  unfold roughPart
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_filter] at hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.1
  have hne : p ≠ q := by have := (hS p hp).2; omega
  exact ((Nat.coprime_primes (hS p hp).1 hq_prime).2 hne).pow_right _

/-- Elementary upper bound `Nat.choose (n + k) k ≤ (n + k) ^ k`. -/
theorem choose_le_add_pow (n k : ℕ) : (n + k).choose k ≤ (n + k) ^ k := by
  have h1 : (n + k).choose k ≤ k.factorial * (n + k).choose k :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  rw [← prod_Icc_eq_factorial_mul_choose] at h1
  have h2 : ∏ i ∈ Finset.Icc 1 k, (n + i) ≤ ∏ _i ∈ Finset.Icc 1 k, (n + k) := by
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  rw [Finset.prod_const, Nat.card_Icc] at h2
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub] at h2
  exact le_trans h1 h2

/-- Elementary log upper bound for `Nat.choose (n + k) k`. -/
theorem log_choose_le_mul_log_add (n k : ℕ) :
    Real.log ((n + k).choose k : ℝ) ≤ (k : ℝ) * Real.log ((n + k : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((n + k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k n)
  have hle : ((n + k).choose k : ℝ) ≤ ((n + k : ℕ) : ℝ) ^ k := by
    exact_mod_cast choose_le_add_pow n k
  calc Real.log ((n + k).choose k : ℝ)
      ≤ Real.log (((n + k : ℕ) : ℝ) ^ k) := Real.log_le_log hpos hle
    _ = (k : ℝ) * Real.log ((n + k : ℕ) : ℝ) := Real.log_pow _ _

/-- Elementary upper bound on the small-prime Chebyshev sum `∑_{p ≤ k} log p ≤ (k + 1) * log (k + 1)`. -/
private lemma sum_log_primes_le (k : ℕ) :
    ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
  have hle : ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ _p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log ((k + 1 : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast le_of_lt hp.1)
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hcard : (((Finset.range (k + 1)).filter Nat.Prime).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
  have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
  exact le_trans hle (mul_le_mul_of_nonneg_right hcard hlog_nn)

/-- **Rough-Window Discharge Theorem**: assuming only the Prime Number Theorem lower bound on
    Chebyshev's `θ(x)`, every window `[n + 1, n + ⌊log n⌋]` whose `(log n)²`-rough part of
    `Nat.choose (n + ⌊log n⌋) ⌊log n⌋` is at least `exp(4 c (log n)²)` unconditionally has a
    prime `p < (1 - c) (log n)²` not dividing `∏_{i=1}^{⌊log n⌋} (n + i)`. -/
theorem exists_prime_of_large_roughPart
    (hPNT : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
      (1 - δ) * x ≤ ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, Real.log (p : ℝ))
    {c : ℝ} (hc : 0 < c) (hc_le : c ≤ 1 / 8) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (4 * c * Real.log (n : ℝ) ^ 2) ≤
        (roughPart ((n + ⌊Real.log (n : ℝ)⌋₊).choose ⌊Real.log (n : ℝ)⌋₊)
          ⌈Real.log (n : ℝ) ^ 2⌉₊ : ℝ) →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 - c) * Real.log (n : ℝ) ^ 2 ∧
        ¬ p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + i) := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB_atTop : Tendsto (fun n : ℕ => (1 - c) * Real.log (n : ℝ) ^ 2) atTop atTop := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)
    have hmul : Tendsto (fun x : ℝ => (1 - c) * x) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_id
    exact hmul.comp (hsq.comp hlog_atTop)
  have htheta_ev : ∀ᶠ n : ℕ in atTop,
      (1 - c) * ((1 - c) * Real.log (n : ℝ) ^ 2) ≤
        ∑ p ∈ (Finset.range ⌈(1 - c) * Real.log (n : ℝ) ^ 2⌉₊).filter Nat.Prime, Real.log (p : ℝ) :=
    hB_atTop.eventually (hPNT c hc)
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ) + 1) ≤ (c / 2) * Real.log (n : ℝ) ^ 2 := by
    have hlo : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    have hlim : Tendsto (fun n : ℕ =>
        Real.log (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ) + 1)) atTop (nhds 0) :=
      hlo.comp (hshift.comp hlog_atTop)
    have hlt_ev : ∀ᶠ n : ℕ in atTop,
        Real.log (Real.log (n : ℝ) + 1) / (Real.log (n : ℝ) + 1) < c / 8 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hlt_ev, hlog_atTop.eventually_ge_atTop 2] with n hlt hlog2
    have hpos : 0 < Real.log (n : ℝ) + 1 := by linarith
    have h1 : Real.log (Real.log (n : ℝ) + 1) < (c / 8) * (Real.log (n : ℝ) + 1) :=
      (div_lt_iff₀ hpos).1 hlt
    have hsq : (Real.log (n : ℝ) + 1) ^ 2 ≤ 4 * Real.log (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, Real.log 2 < c * Real.log (n : ℝ) := by
    filter_upwards [hlog_atTop.eventually_gt_atTop (Real.log 2 / c)] with n hgt
    linarith [(div_lt_iff₀ hc).1 hgt]
  have hlog_le_n_ev : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact le_trans (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)) (by linarith)
  filter_upwards [htheta_ev, hsmall_ev, hlog2_ev, hlog_le_n_ev,
    hlog_atTop.eventually_ge_atTop 4, Filter.eventually_ge_atTop 4] with
    n htheta hsmall hlog2 hlog_le_n hlog4 hn4 hrough
  set k := ⌊Real.log (n : ℝ)⌋₊
  set B := (1 - c) * Real.log (n : ℝ) ^ 2
  set Y := ⌈Real.log (n : ℝ) ^ 2⌉₊
  rw [exists_prime_not_dvd_iff_not_dvd_choose n k B]
  intro hdvd_P
  set P_hi := ∏ p ∈ (Finset.Ioo k ⌈B⌉₊).filter Nat.Prime, p
  have hB_le_sq : B ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
  have hceil_le : ⌈B⌉₊ ≤ Y := Nat.ceil_mono hB_le_sq
  have hcop : Nat.Coprime P_hi (roughPart ((n + k).choose k) Y) := by
    apply coprime_primorial_roughPart
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioo] at hp
    exact ⟨hp.2, lt_of_lt_of_le hp.1.2 hceil_le⟩
  have hchoose_pos : 0 < (n + k).choose k := Nat.choose_pos (Nat.le_add_left k n)
  have hmul_dvd : P_hi * roughPart ((n + k).choose k) Y ∣ (n + k).choose k :=
    hcop.mul_dvd_of_dvd_of_dvd hdvd_P (roughPart_dvd hchoose_pos Y)
  have hmul_le : P_hi * roughPart ((n + k).choose k) Y ≤ (n + k).choose k :=
    Nat.le_of_dvd hchoose_pos hmul_dvd
  have hP_pos : 0 < P_hi := by
    apply Finset.prod_pos
    intro p hp; exact (Finset.mem_filter.1 hp).2.pos
  have hR_pos : 0 < roughPart ((n + k).choose k) Y := roughPart_pos _ _
  have hlog_mul_le : Real.log (P_hi : ℝ) + Real.log (roughPart ((n + k).choose k) Y : ℝ) ≤
      Real.log ((n + k).choose k : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast ne_of_gt hP_pos) (by exact_mod_cast ne_of_gt hR_pos)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hmul_le)
  -- Express log P_hi as difference of Chebyshev theta sums
  have hk_le_B : k + 1 ≤ ⌈B⌉₊ := by
    have hk_le_log : (k : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
    have hlt : ((k + 1 : ℕ) : ℝ) ≤ B := by
      push_cast
      nlinarith
    exact_mod_cast le_trans hlt (Nat.le_ceil B)
  have hsplit : (Finset.range ⌈B⌉₊).filter Nat.Prime =
      (Finset.range (k + 1)).filter Nat.Prime ∪ (Finset.Ioo k ⌈B⌉₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]
    constructor
    · rintro ⟨hpB, hp⟩
      by_cases hpk : p ≤ k
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, hpB⟩, hp⟩
    · rintro (⟨hpk, hp⟩ | ⟨⟨_, hpB⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hpB, hp⟩
  have hdisj : Disjoint ((Finset.range (k + 1)).filter Nat.Prime)
      ((Finset.Ioo k ⌈B⌉₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter, Finset.mem_range] at hp1
    rw [Finset.mem_filter, Finset.mem_Ioo] at hp2
    omega
  have hsum_split : ∑ p ∈ (Finset.range ⌈B⌉₊).filter Nat.Prime, Real.log (p : ℝ) =
      ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ) +
      ∑ p ∈ (Finset.Ioo k ⌈B⌉₊).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [hsplit, Finset.sum_union hdisj]
  have hlog_P_eq : Real.log (P_hi : ℝ) =
      ∑ p ∈ (Finset.Ioo k ⌈B⌉₊).filter Nat.Prime, Real.log (p : ℝ) := by
    dsimp only [P_hi]
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast ne_of_gt (Finset.mem_filter.1 hp).2.pos
  have hsmall_k : ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
      (c / 2) * Real.log (n : ℝ) ^ 2 := by
    have h1 := sum_log_primes_le k
    have hk_le_log : ((k + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
      push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ Real.log (n : ℝ))]
    have hlog_le : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ) + 1) :=
      Real.log_le_log (by positivity) hk_le_log
    have hmul_le' : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ≤
        (Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ) + 1) :=
      mul_le_mul hk_le_log hlog_le (Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)) (by linarith)
    exact le_trans (le_trans h1 hmul_le') hsmall
  have hlog_P_ge : (1 - 2 * c - c / 2) * Real.log (n : ℝ) ^ 2 ≤ Real.log (P_hi : ℝ) := by
    rw [hlog_P_eq]
    have h1 : (1 - 2 * c) * Real.log (n : ℝ) ^ 2 ≤ (1 - c) * ((1 - c) * Real.log (n : ℝ) ^ 2) := by
      nlinarith
    linarith
  have hlog_R_ge : 4 * c * Real.log (n : ℝ) ^ 2 ≤
      Real.log (roughPart ((n + k).choose k) Y : ℝ) := by
    calc 4 * c * Real.log (n : ℝ) ^ 2
        = Real.log (Real.exp (4 * c * Real.log (n : ℝ) ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (roughPart ((n + k).choose k) Y : ℝ) :=
          Real.log_le_log (Real.exp_pos _) hrough
  have hlog_choose_upper : Real.log ((n + k).choose k : ℝ) < (1 + c) * Real.log (n : ℝ) ^ 2 := by
    have h1 := log_choose_le_mul_log_add n k
    have hk_le_log : (k : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
    have hnk_le : ((n + k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have hlog_nk : Real.log ((n + k : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) hnk_le
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : n ≠ 0))] at hlog_nk
    have hprod_le : (k : ℝ) * Real.log ((n + k : ℕ) : ℝ) ≤
        Real.log (n : ℝ) * (Real.log 2 + Real.log (n : ℝ)) :=
      mul_le_mul hk_le_log hlog_nk (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + k))) (by linarith)
    nlinarith
  nlinarith

/-! ## Section 3: Multi-Prime CRT Simultaneous-Hit Bound & Bertrand Bounded-Gap Theorem -/

/-- **Multi-Prime CRT Simultaneous-Hit Bound**: for any finite set `Q` of primes with product
    `M = ∏ p ∈ Q, p`, any window start `start`, and any length `k ≥ 1`, at most `k ^ Q.card`
    integers `n ∈ [start, start + M)` have every `p ∈ Q` dividing `∏_{i=1}^k (n + i)`. -/
theorem card_simultaneous_hits_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (start k : ℕ) :
    ((Finset.Ico start (start + ∏ p ∈ Q, p)).filter
      (fun n => ∀ p ∈ Q, p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i))).card ≤ k ^ Q.card := by
  classical
  let M := ∏ p ∈ Q, p
  let Hit := (Finset.Ico start (start + M)).filter
    (fun n => ∀ p ∈ Q, p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i))
  have hoff : ∀ n ∈ Hit, ∀ p ∈ Q, ∃ i ∈ Finset.Icc 1 k, p ∣ n + i := by
    intro n hn p hp
    have hdvd := (Finset.mem_filter.1 hn).2 p hp
    exact (Prime.dvd_finsetProd_iff (hQ p hp).prime _).1 hdvd
  let f : ℕ → (↥Q → ℕ) := fun n p =>
    if h : ∃ i ∈ Finset.Icc 1 k, (p : ℕ) ∣ n + i then Classical.choose h else 1
  have hf_mem : ∀ n ∈ Hit, ∀ p : ↥Q, f n p ∈ Finset.Icc 1 k := by
    intro n hn p
    have hex := hoff n hn p.1 p.2
    dsimp only [f]
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).1
  have hf_dvd : ∀ n ∈ Hit, ∀ p : ↥Q, (p : ℕ) ∣ n + f n p := by
    intro n hn p
    have hex := hoff n hn p.1 p.2
    dsimp only [f]
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).2
  have hinj : Set.InjOn f (Hit : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe] at hn₁ hn₂
    have hI1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hn₁).1
    have hI2 := Finset.mem_Ico.1 (Finset.mem_filter.1 hn₂).1
    have hmod_all : ∀ p ∈ Q, n₁ ≡ n₂ [MOD p] := by
      intro p hp
      have h1 : p ∣ n₁ + f n₁ ⟨p, hp⟩ := hf_dvd n₁ hn₁ ⟨p, hp⟩
      have h2 : p ∣ n₂ + f n₂ ⟨p, hp⟩ := hf_dvd n₂ hn₂ ⟨p, hp⟩
      have hf_eq : f n₁ ⟨p, hp⟩ = f n₂ ⟨p, hp⟩ := congrFun heq ⟨p, hp⟩
      rw [hf_eq] at h1
      have hmod1 : (n₁ + f n₂ ⟨p, hp⟩) % p = 0 := Nat.mod_eq_zero_of_dvd h1
      have hmod2 : (n₂ + f n₂ ⟨p, hp⟩) % p = 0 := Nat.mod_eq_zero_of_dvd h2
      have hadd : n₁ + f n₂ ⟨p, hp⟩ ≡ n₂ + f n₂ ⟨p, hp⟩ [MOD p] := by
        change (n₁ + f n₂ ⟨p, hp⟩) % p = (n₂ + f n₂ ⟨p, hp⟩) % p
        rw [hmod1, hmod2]
      exact Nat.ModEq.add_right_cancel' _ hadd
    have hmod_M : n₁ ≡ n₂ [MOD M] := by
      have hcop : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp q hq hne =>
        (Nat.coprime_primes (hQ p hp) (hQ q hq)).2 hne
      have hdiv : ∀ a b : ℕ, (∀ p ∈ Q, a ≡ b [MOD p]) → a ≤ b → M ∣ b - a := by
        intro a b hm hab
        apply nat_prod_dvd_of_coprime hcop
        intro p hp
        exact (Nat.modEq_iff_dvd' hab).1 (hm p hp)
      rcases le_total n₁ n₂ with hle | hle
      · exact (Nat.modEq_iff_dvd' hle).2 (hdiv n₁ n₂ hmod_all hle)
      · exact ((Nat.modEq_iff_dvd' hle).2 (hdiv n₂ n₁ (fun p hp => (hmod_all p hp).symm) hle)).symm
    rcases le_total n₁ n₂ with hle | hle
    · have hdvd : M ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hle).1 hmod_M
      have hlt : n₂ - n₁ < M := by omega
      have h0 : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hdvd : M ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' hle).1 hmod_M.symm
      have hlt : n₁ - n₂ < M := by omega
      have h0 : n₁ - n₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  let Target : Finset (↥Q → ℕ) := Fintype.piFinset (fun _ : ↥Q => Finset.Icc 1 k)
  have hsub : Hit.image f ⊆ Target := by
    intro g hg
    rcases Finset.mem_image.1 hg with ⟨n, hn, rfl⟩
    rw [Fintype.mem_piFinset]
    exact hf_mem n hn
  calc Hit.card = (Hit.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Target.card := Finset.card_le_card hsub
    _ = ∏ _p : ↥Q, (Finset.Icc 1 k).card := Fintype.card_piFinset _
    _ = k ^ Q.card := by simp [Nat.card_Icc]

/-- **Bertrand Bounded-Gap Theorem**: for all sufficiently large `n`, there is a start `m` within
    distance `2 ⌊log n⌋ + 4` of `n` and a prime `p < (1/2) (log m)²` missing `∏_{i=1}^{⌊log m⌋} (m+i)`. -/
theorem exists_good_start_nearby :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ m ≤ n + 2 * ⌊Real.log (n : ℝ)⌋₊ + 4 ∧
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 / 2) * Real.log (m : ℝ) ^ 2 ∧
        ¬ p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log (m : ℝ)⌋₊, (m + i) := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_le_n : ∀ᶠ n : ℕ in atTop, 2 * Real.log (n : ℝ) + 4 ≤ (n : ℝ) := by
    have hlo : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlt : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < 1 / 4 :=
      (hlo.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hlt, Filter.eventually_ge_atTop 16] with n hdiv hn16
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : Real.log (n : ℝ) < (1 / 4) * (n : ℝ) := (div_lt_iff₀ hn_pos).1 hdiv
    have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  filter_upwards [hlog_atTop.eventually_ge_atTop 8, hlog_le_n, Filter.eventually_ge_atTop 16] with
    n hlog8 h2log hn16
  let k := ⌊Real.log (n : ℝ)⌋₊ + 2
  have hk_ne : k ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul k hk_ne with ⟨p, hp, hkp, hp2k⟩
  let m := (n / p + 1) * p
  have hn_le_m : n ≤ m := by
    dsimp only [m]
    have hlt := Nat.lt_div_mul_add hp.pos (a := n)
    have h1 : n < (n / p + 1) * p := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp.pos
      nlinarith
    omega
  have hm_le : m ≤ n + p := by
    dsimp only [m]
    have := Nat.div_mul_le_self n p
    nlinarith
  have hm_le_bound : m ≤ n + 2 * ⌊Real.log (n : ℝ)⌋₊ + 4 := by
    dsimp only [k] at hp2k; omega
  have hm_le_2n : (m : ℝ) ≤ 2 * (n : ℝ) := by
    have hk_le : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
    have hm_r : (m : ℝ) ≤ (n : ℝ) + 2 * (⌊Real.log (n : ℝ)⌋₊ : ℝ) + 4 := by
      exact_mod_cast hm_le_bound
    linarith
  have hlogm_lt_p : ⌊Real.log (m : ℝ)⌋₊ < p := by
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_le_2n
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : n ≠ 0))] at hlogm_le
    have hfl : (⌊Real.log (m : ℝ)⌋₊ : ℝ) ≤ Real.log (m : ℝ) :=
      Nat.floor_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
    have hlt_logn : Real.log (n : ℝ) < (⌊Real.log (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt_k : (⌊Real.log (m : ℝ)⌋₊ : ℝ) < (k : ℝ) := by
      dsimp only [k]; push_cast; linarith
    have : ⌊Real.log (m : ℝ)⌋₊ < k := by exact_mod_cast hlt_k
    omega
  have hp_lt_half : (p : ℝ) < (1 / 2) * Real.log (m : ℝ) ^ 2 := by
    have hlog_mono : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn_le_m)
    have hp_r : (p : ℝ) ≤ 2 * (⌊Real.log (n : ℝ)⌋₊ : ℝ) + 4 := by
      dsimp only [k] at hp2k; exact_mod_cast (show p ≤ 2 * ⌊Real.log (n : ℝ)⌋₊ + 4 by omega)
    have hk_le : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
    nlinarith
  refine ⟨m, hn_le_m, hm_le_bound, p, hp, hp_lt_half, ?_⟩
  intro hdvd
  rcases (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd with ⟨i, hi, hidvd⟩
  rw [Finset.mem_Icc] at hi
  have hm_dvd : p ∣ m := ⟨n / p + 1, by dsimp only [m]; ring⟩
  have hi_dvd : p ∣ i := (Nat.dvd_add_right hm_dvd).1 hidvd
  have hp_le_i : p ≤ i := Nat.le_of_dvd (by omega) hi_dvd
  omega

/-! ## Section 4: Reduction Hypotheses (`H1`, `H2`) and Main Assembly -/

/-- `H1` (Settled — Prime Number Theorem lower bound for Chebyshev's `θ(x)`):
    for every `δ > 0`, eventually `(1 - δ) * x ≤ ∑_{p < ⌈x⌉₊, p prime} log p`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    (1 - δ) * x ≤ ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, Real.log (p : ℝ)

/-- `H2` (Open Core — Erdős Problem 1181 Restricted to Ultra-Smooth Consecutive Windows):
    there exists `c > 0` such that for all sufficiently large `n` whose `(log n)²`-rough part of
    `Nat.choose (n + ⌊log n⌋) ⌊log n⌋` is strictly smaller than `exp(4 c (log n)²)`, there exists
    a prime `p < (1 - c) (log n)²` not dividing `∏_{i=1}^{⌊log n⌋} (n + i)`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ((∏ p ∈ ((n + ⌊Real.log (n : ℝ)⌋₊).choose ⌊Real.log (n : ℝ)⌋₊).primeFactors.filter
        (⌈Real.log (n : ℝ) ^ 2⌉₊ ≤ ·),
        p ^ (((n + ⌊Real.log (n : ℝ)⌋₊).choose ⌊Real.log (n : ℝ)⌋₊).factorization p) : ℕ) : ℝ) <
      Real.exp (4 * c * Real.log (n : ℝ) ^ 2) →
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 - c) * Real.log (n : ℝ) ^ 2 ∧
      ¬ p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + i)

/-- Non-strengthening certification: Erdős Problem 1181 implies `H2` directly. -/
theorem main_implies_H2 : type_of% @OMA.S_erdos_1181.main → H2 := by
  rintro ⟨c, hc, hev⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n hn _
  exact hn

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1181.main := by
  rintro h1 ⟨c, hc, h2_ev⟩
  let c' := min c (1 / 8)
  have hc'_pos : 0 < c' := lt_min hc (by norm_num)
  have hc'_le_c : c' ≤ c := min_le_left _ _
  have hc'_le_eighth : c' ≤ 1 / 8 := min_le_right _ _
  refine ⟨c', hc'_pos, ?_⟩
  have hrough_ev := exists_prime_of_large_roughPart h1 hc'_pos hc'_le_eighth
  filter_upwards [h2_ev, hrough_ev] with n h2n hroughn
  by_cases hlt : (roughPart ((n + ⌊Real.log (n : ℝ)⌋₊).choose ⌊Real.log (n : ℝ)⌋₊)
      ⌈Real.log (n : ℝ) ^ 2⌉₊ : ℝ) < Real.exp (4 * c' * Real.log (n : ℝ) ^ 2)
  · have hexp_le : Real.exp (4 * c' * Real.log (n : ℝ) ^ 2) ≤
        Real.exp (4 * c * Real.log (n : ℝ) ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg (Real.log (n : ℝ))])
    rcases h2n (lt_of_lt_of_le hlt hexp_le) with ⟨p, hp, hp_lt, hndvd⟩
    refine ⟨p, hp, ?_, hndvd⟩
    have hmono : (1 - c) * Real.log (n : ℝ) ^ 2 ≤ (1 - c') * Real.log (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (n : ℝ))]
    exact lt_of_lt_of_le hp_lt hmono
  · exact hroughn (le_of_not_gt hlt)

end OMA.R_erdos_1181_R1
