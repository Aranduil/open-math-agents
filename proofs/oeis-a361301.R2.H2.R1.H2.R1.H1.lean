import OMAReductions.R_oeis_a361301_R2_H2_R1_H2_R1

/-!
Proof of `oeis-a361301.R2.H2.R1.H2.R1.H1`:
for every `n` with `302 < n ≤ 604`, `2*n + 1 = 2^a * r + p` with `p` prime and
`(a, r)` among 19 verified primitive practical odd-part pairs.

Agent: Antigravity
Model: Gemini
-/

namespace OMA.P_oeis_a361301_R2_H2_R1_H2_R1_H1

open OMA.S_oeis_a361301

private def arList : List (ℕ × ℕ) := [
  (1, 1),
  (1, 3),
  (1, 15),
  (1, 21),
  (1, 33),
  (1, 39),
  (1, 165),
  (1, 357),
  (1, 399),
  (1, 435),
  (1, 465),
  (1, 555),
  (2, 5),
  (2, 7),
  (2, 35),
  (2, 55),
  (2, 65),
  (2, 77),
  (3, 11)
]

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private lemma smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by
  intro q hq
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun q => q * q > n || n % q != 0)

private lemma isPrimeB_prime {n : ℕ} (hn : n ≤ 1369) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hmin := Nat.minFac_prime (by omega : n ≠ 1)
  have hle : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmem : n.minFac ∈ smallPrimes := by
    have hm_le : n.minFac ≤ 37 := by nlinarith
    have hm_prime := hmin
    have hcases : ∀ m : ℕ, m ≤ 37 → m.Prime → m ∈ smallPrimes := by
      intro m hm hmp
      interval_cases m <;>
        first
        | (simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]; decide)
        | (exfalso; norm_num at hmp)
    exact hcases n.minFac hm_le hm_prime
  rcases hall n.minFac hmem with hgt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

private def isGoodPair (a r : ℕ) : Prop :=
  1 ≤ a ∧ Odd r ∧ Squarefree r ∧
  (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
  (∀ q : ℕ, q.Prime → q ∣ r →
    q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1)

private lemma prod_list_primeFactors : ∀ (l : List ℕ),
    l.Nodup → (∀ q ∈ l, q.Prime) → l.prod.primeFactors = l.toFinset
  | [], _, _ => by simp
  | p :: ps, hnd, hp => by
      rw [List.nodup_cons] at hnd
      have hpp : p.Prime := hp p (by simp)
      have hps : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
      have hprod_ne : ps.prod ≠ 0 := List.prod_ne_zero (fun h0 => (hps 0 h0).ne_zero rfl)
      rw [List.prod_cons, Nat.primeFactors_mul hpp.ne_zero hprod_ne,
        hpp.primeFactors, prod_list_primeFactors ps hnd.2 hps]
      ext x
      simp

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | q :: qs, h => by
      rw [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with hq | hqs
      · exact ⟨q, by simp, hq⟩
      · obtain ⟨r, hr, hpr⟩ := prime_dvd_list_prod hp hqs
        exact ⟨r, by simp [hr], hpr⟩

private lemma odd_prod_list : ∀ (l : List ℕ),
    (∀ q ∈ l, q.Prime ∧ 2 < q) → l.prod % 2 = 1
  | [], _ => by decide
  | p :: ps, h => by
      have ⟨hpp, hp2⟩ := h p (by simp)
      have hps : ∀ q ∈ ps, q.Prime ∧ 2 < q := fun q hq => h q (by simp [hq])
      have hpm : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
      rw [List.prod_cons, Nat.mul_mod, hpm, odd_prod_list ps hps]

private lemma prod_list_squarefree : ∀ (l : List ℕ),
    l.Nodup → (∀ q ∈ l, q.Prime) → Squarefree l.prod
  | [], _, _ => by simp
  | p :: ps, hnd, hp => by
      rw [List.nodup_cons] at hnd
      have hpp : p.Prime := hp p (by simp)
      have hps : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
      have hcop : Nat.Coprime p ps.prod := by
        rw [Nat.Coprime, Nat.gcd_comm]
        exact (hpp.coprime_iff_not_dvd.mpr fun hdvd => by
          obtain ⟨q, hq, hpdvd⟩ := prime_dvd_list_prod hpp hdvd
          have : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hps q hq)).mp hpdvd
          exact hnd.1 (this ▸ hq)).symm
      rw [List.prod_cons]
      exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, prod_list_squarefree ps hnd.2 hps⟩

private lemma sigma_prime_eq (p : ℕ) (hp : p.Prime) :
    ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.one_lt.ne]
  omega

private lemma sigma_two_pow (a : ℕ) :
    ∑ d ∈ (2 ^ a).divisors, d = 2 ^ (a + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two]
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction a with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega

private lemma sigma_mul_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  rw [hcop.divisors_mul, Finset.sum_map]
  trans (∑ p ∈ (m.divisors ×ˢ n.divisors).attach, p.1.1 * p.1.2)
  · exact Finset.sum_congr rfl fun _ _ => rfl
  rw [Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun p => p.1 * p.2)]
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private lemma sigma_prod_list_eq : ∀ (a : ℕ) (l : List ℕ),
    l.Nodup → (∀ q ∈ l, q.Prime ∧ 2 < q) →
    ∑ d ∈ (2 ^ a * l.prod).divisors, d =
      (2 ^ (a + 1) - 1) * (l.map (· + 1)).prod := by
  intro a l hnd hp
  induction l generalizing a with
  | nil => simp [sigma_two_pow]
  | cons p ps ih =>
      rw [List.nodup_cons] at hnd
      have ⟨hpp, hp2⟩ := hp p (by simp)
      have hps : ∀ q ∈ ps, q.Prime ∧ 2 < q := fun q hq => hp q (by simp [hq])
      have hcop_p : Nat.Coprime p (2 ^ a * ps.prod) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by
            intro hdvd
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hdvd
            omega)).symm.pow_right a
        · rw [Nat.Coprime, Nat.gcd_comm]
          exact (hpp.coprime_iff_not_dvd.mpr fun hdvd => by
            obtain ⟨q, hq, hpdvd⟩ := prime_dvd_list_prod hpp hdvd
            have : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hps q hq).1).mp hpdvd
            exact hnd.1 (this ▸ hq)).symm
      rw [show 2 ^ a * (p :: ps).prod = p * (2 ^ a * ps.prod) by simp [List.prod_cons]; ring]
      rw [sigma_mul_coprime hcop_p, sigma_prime_eq p hpp, ih a hnd.2 hps]
      simp [List.map_cons, List.prod_cons]
      ring

private lemma isGoodPair_of_list (a r : ℕ) (l : List ℕ)
    (ha : 1 ≤ a) (hnd : l.Nodup) (hr : l.prod = r)
    (hodd_l : ∀ q ∈ l, q.Prime ∧ 2 < q)
    (hge2 : 2 ≤ a → l ≠ [] ∧ ∀ q ∈ l, 2 ^ a < q)
    (hprac : ∀ q ∈ l,
      q ≤ (2 ^ (a + 1) - 1) * ((l.filter (· < q)).map (· + 1)).prod + 1) :
    isGoodPair a r := by
  subst hr
  have hp : ∀ q ∈ l, q.Prime := fun q hq => (hodd_l q hq).1
  have hpf : l.prod.primeFactors = l.toFinset := prod_list_primeFactors l hnd hp
  have hodd : Odd l.prod := Nat.odd_iff.mpr (odd_prod_list l hodd_l)
  have hsqf : Squarefree l.prod := prod_list_squarefree l hnd hp
  refine ⟨ha, hodd, hsqf, ?_, ?_⟩
  · intro ha2
    obtain ⟨hne, hgt⟩ := hge2 ha2
    refine ⟨?_, ?_⟩
    · cases l with
      | nil => exact (hne rfl).elim
      | cons p ps =>
          have h1 : 1 < p := (hodd_l p (by simp)).1.one_lt
          have h2 : 1 ≤ ps.prod := List.one_le_prod_of_one_le (fun q hq => (hodd_l q (by simp [hq])).1.pos)
          rw [List.prod_cons]
          nlinarith
    · intro q hqp hqd
      have hqm : q ∈ l.prod.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hsqf.ne_zero⟩
      rw [hpf, List.mem_toFinset] at hqm
      exact hgt q hqm
  · intro q hqp hqd
    have hqm : q ∈ l.prod.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hsqf.ne_zero⟩
    rw [hpf, List.mem_toFinset] at hqm
    have hf_eq : ∏ s ∈ l.prod.primeFactors.filter (· < q), s = (l.filter (· < q)).prod := by
      rw [hpf]
      have hfeq : l.toFinset.filter (· < q) = (l.filter (· < q)).toFinset := by
        ext x; simp
      rw [hfeq, List.prod_toFinset _ (hnd.filter _), List.map_id']
    rw [hf_eq]
    have hsig := sigma_prod_list_eq a (l.filter (· < q)) (hnd.filter _)
      (fun x hx => hodd_l x (List.mem_of_mem_filter hx))
    rw [hsig]
    exact hprac q hqm

private lemma arList_good : ∀ i : ℕ, i < arList.length →
    isGoodPair (arList[i]!).1 (arList[i]!).2 := by
  intro i hi
  have hlen : arList.length = 19 := rfl
  rw [hlen] at hi
  interval_cases i
  · exact isGoodPair_of_list 1 1 [] (by decide) (by decide) (by decide)
      (by intro q hq; simp at hq)
      (by intro ha; omega)
      (by intro q hq; simp at hq)
  · exact isGoodPair_of_list 1 3 [3] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; decide)
  · exact isGoodPair_of_list 1 15 [3, 5] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 21 [3, 7] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 33 [3, 11] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 39 [3, 13] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 165 [3, 5, 11] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 357 [3, 7, 17] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 399 [3, 7, 19] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 435 [3, 5, 29] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 465 [3, 5, 31] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> decide)
  · exact isGoodPair_of_list 1 555 [3, 5, 37] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> decide)
  · exact isGoodPair_of_list 2 5 [5] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; decide)
  · exact isGoodPair_of_list 2 7 [7] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; decide)
  · exact isGoodPair_of_list 2 35 [5, 7] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  · exact isGoodPair_of_list 2 55 [5, 11] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  · exact isGoodPair_of_list 2 65 [5, 13] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  · exact isGoodPair_of_list 2 77 [7, 11] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  · exact isGoodPair_of_list 3 11 [11] (by decide) (by decide) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; norm_num)
      (by intro ha; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; decide)

private def w0 : List ℕ := [1, 0, 3, 1, 0, 2, 0, 0, 1, 1, 12, 2, 2, 0, 3, 1, 12, 3, 0, 0, 1, 0, 12, 1, 0, 16, 1, 0, 0, 1, 1, 13, 2, 2, 0, 2, 0, 12, 1, 0, 13, 1, 2, 0, 3, 1, 15, 3, 0, 13, 1]
private def w1 : List ℕ := [4, 0, 2, 1, 7, 3, 0, 15, 1, 4, 0, 2, 1, 0, 5, 1, 0, 3, 0, 12, 1, 3, 0, 5, 1, 0, 3, 0, 17, 1, 2, 0, 2, 0, 12, 1, 2, 14, 3, 2, 0, 2, 1, 17, 5, 0, 8, 1, 4, 12, 4]
private def w2 : List ℕ := [0, 0, 1, 1, 15, 5, 0, 0, 1, 0, 0, 1, 1, 13, 2, 0, 12, 1, 5, 12, 2, 2, 0, 2, 0, 0, 1, 0, 13, 1, 3, 9, 4, 4, 0, 3, 0, 0, 1, 0, 13, 1, 3, 12, 3, 3, 12, 3, 2, 0, 2]
private def w3 : List ℕ := [0, 13, 1, 3, 0, 3, 1, 12, 3, 0, 10, 1, 2, 0, 2, 0, 18, 1, 0, 14, 1, 0, 12, 1, 3, 14, 5, 2, 0, 2, 0, 13, 1, 0, 13, 1, 0, 12, 1, 6, 0, 3, 1, 0, 2, 1, 13, 2, 3, 0, 2]
private def w4 : List ℕ := [0, 12, 1, 0, 0, 1, 1, 12, 5, 0, 0, 1, 1, 0, 2, 1, 13, 2, 0, 0, 1, 1, 12, 2, 0, 0, 1, 1, 0, 3, 1, 13, 2, 2, 12, 4, 4, 0, 2, 0, 0, 1, 0, 15, 1, 0, 12, 1, 0, 11, 1]
private def w5 : List ℕ := [2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 12, 2, 5, 12, 3, 2, 12, 3, 0, 0, 1, 1, 14, 4, 0, 15, 1, 3, 0, 4, 1, 13, 2, 0, 17, 1, 0, 12, 1, 0, 15, 1, 2, 0, 3, 1, 13]

private lemma chk_0 : ∀ k : ℕ, k < 51 →
    let n := 303 + k
    let idx := w0[k]!
    let ar := arList[idx]!
    idx < arList.length ∧ 2 ^ ar.1 * ar.2 + 2 ≤ 2 * n + 1 ∧
      isPrimeB (2 * n + 1 - 2 ^ ar.1 * ar.2) = true := by
  decide

private lemma chk_1 : ∀ k : ℕ, k < 51 →
    let n := 354 + k
    let idx := w1[k]!
    let ar := arList[idx]!
    idx < arList.length ∧ 2 ^ ar.1 * ar.2 + 2 ≤ 2 * n + 1 ∧
      isPrimeB (2 * n + 1 - 2 ^ ar.1 * ar.2) = true := by
  decide

private lemma chk_2 : ∀ k : ℕ, k < 51 →
    let n := 405 + k
    let idx := w2[k]!
    let ar := arList[idx]!
    idx < arList.length ∧ 2 ^ ar.1 * ar.2 + 2 ≤ 2 * n + 1 ∧
      isPrimeB (2 * n + 1 - 2 ^ ar.1 * ar.2) = true := by
  decide

private lemma chk_3 : ∀ k : ℕ, k < 51 →
    let n := 456 + k
    let idx := w3[k]!
    let ar := arList[idx]!
    idx < arList.length ∧ 2 ^ ar.1 * ar.2 + 2 ≤ 2 * n + 1 ∧
      isPrimeB (2 * n + 1 - 2 ^ ar.1 * ar.2) = true := by
  decide

private lemma chk_4 : ∀ k : ℕ, k < 51 →
    let n := 507 + k
    let idx := w4[k]!
    let ar := arList[idx]!
    idx < arList.length ∧ 2 ^ ar.1 * ar.2 + 2 ≤ 2 * n + 1 ∧
      isPrimeB (2 * n + 1 - 2 ^ ar.1 * ar.2) = true := by
  decide

private lemma chk_5 : ∀ k : ℕ, k < 47 →
    let n := 558 + k
    let idx := w5[k]!
    let ar := arList[idx]!
    idx < arList.length ∧ 2 ^ ar.1 * ar.2 + 2 ≤ 2 * n + 1 ∧
      isPrimeB (2 * n + 1 - 2 ^ ar.1 * ar.2) = true := by
  decide

theorem main_proof : OMA.R_oeis_a361301_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hrun : ∀ (lo : ℕ) (w : List ℕ),
      (∀ k : ℕ, k < w.length →
        let idx := w[k]!
        let ar := arList[idx]!
        idx < arList.length ∧ 2 ^ ar.1 * ar.2 + 2 ≤ 2 * (lo + k) + 1 ∧
          isPrimeB (2 * (lo + k) + 1 - 2 ^ ar.1 * ar.2) = true) →
      lo ≤ n → n < lo + w.length → n ≤ 604 →
      ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
        (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
        (∀ q : ℕ, q.Prime → q ∣ r →
          q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
        2 * n + 1 = 2 ^ a * r + p := by
    intro lo w hw h1 h2 h3
    obtain ⟨hidx, hle, hpb⟩ := hw (n - lo) (by omega)
    have hlo_eq : lo + (n - lo) = n := by omega
    rw [hlo_eq] at hle hpb
    set idx := w[n - lo]!
    set a := (arList[idx]!).1
    set r := (arList[idx]!).2
    have hgood := arList_good idx hidx
    have hp : (2 * n + 1 - 2 ^ a * r).Prime := isPrimeB_prime (by omega) hpb
    exact ⟨2 * n + 1 - 2 ^ a * r, a, r, hp, hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2.1,
      hgood.2.2.2.2, by omega⟩
  by_cases h0 : n < 354
  · exact hrun 303 w0 chk_0 (by omega) h0 hhi
  by_cases h1 : n < 405
  · exact hrun 354 w1 chk_1 (by omega) h1 hhi
  by_cases h2 : n < 456
  · exact hrun 405 w2 chk_2 (by omega) h2 hhi
  by_cases h3 : n < 507
  · exact hrun 456 w3 chk_3 (by omega) h3 hhi
  by_cases h4 : n < 558
  · exact hrun 507 w4 chk_4 (by omega) h4 hhi
  have hw5 : w5.length = 47 := rfl
  exact hrun 558 w5 chk_5 (by omega) (by omega) hhi

end OMA.P_oeis_a361301_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a361301_R2_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a361301_R2_H2_R1_H2_R1_H1.main_proof
