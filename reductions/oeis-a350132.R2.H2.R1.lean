import OMAReductions.R_oeis_a350132_R2

-- Reduction oeis-a350132.R2.H2.R1 of step oeis-a350132.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a350132_R2_H2_R1

open OMA.S_oeis_a350132 (tau)
open ArithmeticFunction
open Finset

-- Count the prime factors of the divisor count with multiplicity.
-- For a prime power q^e in a neighbor, write w for the number of prime factors
-- of e+1. The w factors q, q^2, q^4, ... have product dividing q^e.
-- The two neighbors share at most one such factor. Together they give at
-- least 4n-1 distinct integers, each either prime or a square greater than one.
--
-- Bounding their ordered product leaves room for 8n^4 positions in a CRT
-- progression. At position t put r = u + Bt, s = v + 4At. The center
-- p = 8Ar + 1 = 2Bs - 1 works if p, r and s are prime and the products
-- are coprime as indicated. The two estimates below count prime centers
-- after sieving and bound losses to factors in (x^(3/7), sqrt(x)].
-- Separate Lucas certificates handle n = 15, 17 and 19.

-- Adapted from @AlAntonov, reductions/oeis-a350132.R2.lean, lines 86-146.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268434 (via LTS Wiki)
private lemma square_of_odd_tau {m : ℕ} (hm : m ≠ 0) (ho : Odd (tau m)) :
    ∃ r : ℕ, r ^ 2 = m := by
  have hf (p : ℕ) (hp : p ∈ m.primeFactors) : Even (m.factorization p) := by
    by_contra h
    have he : Even (m.factorization p + 1) := by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
      exact ⟨k + 1, by omega⟩
    have hd : m.factorization p + 1 ∣ tau m := by
      rw [show tau m = m.primeFactors.prod (m.factorization · + 1) from Nat.card_divisors hm]
      exact Finset.dvd_prod_of_mem _ hp
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he.two_dvd.trans hd))
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  calc
    (∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)) ^ 2 =
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨k, hk⟩ := hf p hp
      rw [← pow_mul]
      congr 1
      omega
    _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm

private lemma even_tau_of_witness {n m : ℕ} (hm : 1 < m)
    (hl : tau (m - 1) = tau m ^ n) (hr : tau (m + 1) = tau m ^ n) : Even (tau m) := by
  by_contra hh
  have hOdd := (Nat.not_even_iff_odd.mp hh).pow (n := n)
  obtain ⟨a, ha⟩ := square_of_odd_tau (m := m - 1) (by omega) (hl ▸ hOdd)
  obtain ⟨b, hb⟩ := square_of_odd_tau (m := m + 1) (by omega) (hr ▸ hOdd)
  have hlt : a < b := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc 2
    omega
  have hap : 1 ≤ a := by
    by_contra! hc
    have : a = 0 := by omega
    simp [this] at ha
    omega
  have hlower := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2
  change (a + 1) ^ 2 ≤ b ^ 2 at hlower
  have hdiff : a ^ 2 + 2 = b ^ 2 := by omega
  nlinarith only [hlower, hdiff, hap]

private lemma tau_ge_four {m : ℕ} (hm : 1 < m) (hp : ¬ m.Prime)
    (he : Even (tau m)) : 4 ≤ tau m := by
  obtain ⟨q, hd, hq₂, hqm⟩ := (Nat.not_prime_iff_exists_dvd_lt (show 2 ≤ m by omega)).mp hp
  have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hcard : ({1, q, m} : Finset ℕ).card = 3 := by
    simp [show 1 ≠ q by omega, show 1 ≠ m by omega, show q ≠ m by omega]
  have hl := Finset.card_le_card hsub
  change _ ≤ tau m at hl
  obtain ⟨r, hr⟩ := he
  omega

private lemma neighbor_weight {n m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (hl : tau (m - 1) = tau m ^ n) (hr : tau (m + 1) = tau m ^ n) :
    2 * n ≤ cardFactors (tau m ^ n) := by
  have he := even_tau_of_witness hm hl hr
  have ht := tau_ge_four hm hc he
  have hn : ¬ (tau m).Prime := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp he.two_dvd
    omega
  have hp := cardFactors_pos_iff_one_lt.mpr (show 1 < tau m by omega)
  rw [← cardFactors_eq_one_iff_prime] at hn
  rw [cardFactors_pow, Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

private lemma weight_lower {x : ℕ} (hx : x ≠ 0) : 2 ^ cardFactors x ≤ x := by
  rw [cardFactors_apply]
  calc
    _ ≤ x.primeFactorsList.prod := List.pow_card_le_prod _ 2 (by
      intro p hp
      exact (Nat.prime_of_mem_primeFactorsList hp).two_le)
    _ = x := Nat.prod_primeFactorsList hx

private lemma weight_prod {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    cardFactors (∏ i ∈ s, f i) = ∑ i ∈ s, cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, cardFactors_mul (hf a (mem_insert_self ..))
        (prod_ne_zero_iff.mpr hs), ih hs]

private lemma block_sum (k : ℕ) : (∑ i ∈ range k, 2 ^ i) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

private lemma block_inj {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ^ (2 ^ i) = q ^ (2 ^ j)) : p = q ∧ i = j := by
  have hd : p ∣ q ^ (2 ^ j) := h ▸ dvd_pow_self p (by positivity : 2 ^ i ≠ 0)
  have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  subst q
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) (Nat.pow_right_injective hp.two_le h)⟩

-- Select w distinct factors from each prime power. Their combined product divides x.
private lemma blocks {x : ℕ} (hx : x ≠ 0) :
    ∃ s : Finset ℕ, s.card = cardFactors x.divisors.card ∧
      (∀ a ∈ s, 1 < a ∧ a ∣ x ∧ (a.Prime ∨ ∃ b : ℕ, 2 ≤ b ∧ a = b ^ 2)) ∧ ∏ a ∈ s, a ≤ x := by
  let b (p : ℕ) := range (cardFactors (x.factorization p + 1))
  let S := x.primeFactors.sigma (α := fun _ => ℕ) b
  let f (z : Σ _ : ℕ, ℕ) := z.1 ^ (2 ^ z.2)
  have hinj : Set.InjOn f ↑S := by
    rintro ⟨p,i⟩ hpi ⟨q,j⟩ hqj hij
    have hp := Nat.prime_of_mem_primeFactors (mem_sigma.mp hpi).1
    have hq := Nat.prime_of_mem_primeFactors (mem_sigma.mp hqj).1
    obtain ⟨rfl, rfl⟩ := block_inj (i := i) (j := j) hp hq hij
    rfl
  have hprod : (∏ a ∈ S.image f, a) ∣ x := by
    unfold S
    rw [prod_image hinj, prod_sigma]
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hx]
    apply Finset.prod_dvd_prod_of_dvd
    intro p _
    change (∏ i ∈ b p, p ^ (2 ^ i)) ∣ p ^ x.factorization p
    rw [prod_pow_eq_pow_sum]
    apply pow_dvd_pow
    have hw := weight_lower (x := x.factorization p + 1) (by omega)
    unfold b
    have hh := block_sum (cardFactors (x.factorization p + 1))
    omega
  refine ⟨S.image f, ?_, ?_, Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hprod⟩
  · rw [card_image_of_injOn hinj, Nat.card_divisors hx, weight_prod _ _ (by intros; omega)]
    simp [S, b, card_sigma]
  · intro a ha
    have hd := (dvd_prod_of_mem (fun y => y) ha).trans hprod
    obtain ⟨⟨p,i⟩, hp, rfl⟩ := mem_image.mp ha
    have hpr := Nat.prime_of_mem_primeFactors (mem_sigma.mp hp).1
    refine ⟨one_lt_pow₀ hpr.one_lt (by positivity : 2 ^ i ≠ 0), hd, ?_⟩
    change (p ^ (2 ^ i)).Prime ∨ ∃ b : ℕ, 2 ≤ b ∧ p ^ (2 ^ i) = b ^ 2
    cases i with
    | zero => left; simpa using hpr
    | succ i =>
      right
      exact ⟨p ^ (2 ^ i), one_lt_pow₀ hpr.one_lt (by positivity), by rw [pow_succ, pow_mul]⟩

private lemma growth (y : ℕ) (hy : 18 ≤ y) : y ^ 4 ≤ 2 ^ (y - 1) := by
  induction y, hy using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h := Nat.pow_le_pow_left (show 16 * (k + 1) ≤ 17 * k by omega) 4
    rw [mul_pow, mul_pow] at h
    rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ 2 (k - 1)]
    norm_num at h
    omega

-- Each prime power in the central binomial coefficient is at most 2k.
private lemma binom_bound {k : ℕ} (hk : 4 ≤ k) :
    2 ^ k < (2 * k) ^ (2 * k).primeCounting := by
  have h := Nat.four_pow_lt_mul_centralBinom k hk
  have hl : 2 ^ k < k.centralBinom := by
    by_contra! he
    have hh := Nat.mul_le_mul (Nat.lt_two_pow_self (n := k)).le he
    rw [← mul_pow, show (2 : ℕ) * 2 = 4 from rfl] at hh
    exact h.not_ge hh
  have hsub : k.centralBinom.primeFactors ⊆ (2 * k).primesLE := by
    intro p hp
    have hf : k.centralBinom.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_two_mul_of_factorization_centralBinom_pos
      (Nat.pos_of_ne_zero hf), Nat.prime_of_mem_primeFactors hp⟩
  apply hl.trans_le
  calc
    k.centralBinom = ∏ p ∈ k.centralBinom.primeFactors, p ^ k.centralBinom.factorization p :=
      Nat.prod_primeFactors_pow_factorization k.centralBinom_ne_zero
    _ ≤ ∏ _ ∈ k.centralBinom.primeFactors, 2 * k := by
      refine Finset.prod_le_prod' fun p _ => ?_
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.pow_factorization_choose_le (by omega)
    _ ≤ (2 * k) ^ (2 * k).primeCounting := by
      rw [prod_const, ← Nat.primesLE_card_eq_primeCounting]
      exact Nat.pow_le_pow_right (by omega) (card_le_card hsub)

-- In particular, at most π(x) - 2 nontrivial squares lie below or at x when x ≥ 9.
private lemma prime_square_count (y : ℕ) (hy0 : 3 ≤ y) : y + 1 ≤ (y ^ 2).primeCounting := by
  by_cases hy : 18 ≤ y
  · let k := y^2 / 2
    have hys : 324 ≤ y^2 := Nat.pow_le_pow_left hy 2
    have hk : 4 ≤ k := by unfold k; omega
    have hky : 2 * k ≤ y^2 := by unfold k; omega
    by_contra! h
    have hh := binom_bound hk
    have hup := (Nat.monotone_primeCounting hky).trans (show (y^2).primeCounting ≤ y by omega)
    have he : 2 ^ k < (y ^ 2) ^ y :=
      hh.trans_le ((Nat.pow_le_pow_left hky _).trans (Nat.pow_le_pow_right (by positivity) hup))
    have hlt := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm y 2, pow_mul (y ^ 2), ← pow_mul y 2 2] at hlt
    have hu := Nat.pow_le_pow_left (growth y hy) y
    have hh' := hlt.trans_le hu
    rw [← pow_mul] at hh'
    have hmul : (y - 1) * y ≤ k * 2 := by
      rw [Nat.sub_mul, Nat.one_mul, ← sq]
      unfold k
      omega
    exact hh'.not_ge (Nat.pow_le_pow_right (by decide) hmul)
  · interval_cases y <;> decide +kernel

private lemma shape_count {s : Finset ℕ} {a : ℕ} (h9 : 9 ≤ a)
    (ha : ∀ x ∈ s, x ≤ a)
    (hs : ∀ x ∈ s, x.Prime ∨ ∃ b : ℕ, 2 ≤ b ∧ x = b ^ 2) :
    s.card + 2 ≤ 2 * a.primeCounting := by
  have hsub : s ⊆ a.primesLE ∪ (Icc 2 a.sqrt).image (fun b => b ^ 2) := by
    intro x hx
    have h := ha x hx
    rcases hs x hx with hp | ⟨b,hb,rfl⟩
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h, hp⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨b,mem_Icc.mpr ⟨hb,
        Nat.le_sqrt.mpr (by rwa [← sq])⟩, rfl⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have hc := h.trans (Nat.add_le_add_left (card_image_le (s := Icc 2 a.sqrt)
    (f := fun b => b ^ 2)) _)
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at hc
  have hh := Nat.sqrt_le a
  rw [← sq] at hh
  have hsqrt : 3 ≤ a.sqrt := Nat.le_sqrt.mpr h9
  have h := (prime_square_count a.sqrt hsqrt).trans (Nat.monotone_primeCounting hh)
  omega

-- The i-th entry (starting at zero) is at least i+2. From index 8 on, the prime and
-- square count gives a second bound in terms of the prime of index i/2 + 1.
private lemma rank_product (s : Finset ℕ)
    (hs : ∀ x ∈ s, x.Prime ∨ ∃ b : ℕ, 2 ≤ b ∧ x = b ^ 2) :
    (∏ i ∈ range s.card, max (i + 2) (if i < 8 then 1 else Nat.nth Nat.Prime (i / 2 + 1))) ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hno : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hl (x) (hx : x ∈ insert a s) : 2 ≤ x := by
      rcases hs x hx with h | ⟨b,hb,rfl⟩
      · exact h.two_le
      · nlinarith
    have hsub : s ⊆ Icc 2 (a - 1) := by
      intro b hb
      exact mem_Icc.mpr ⟨hl b (mem_insert_of_mem hb), by have := ha b hb; omega⟩
    have hslo := card_le_card hsub
    rw [Nat.card_Icc] at hslo
    have ha2 := hl a (mem_insert_self ..)
    have ha3 : s.card + 2 ≤ a := by omega
    rw [card_insert_of_notMem hno, prod_range_succ, prod_insert hno, Nat.mul_comm a]
    refine Nat.mul_le_mul (ih fun x hx => hs x (mem_insert_of_mem hx)) (max_le ha3 ?_)
    split
    · omega
    · have hc := shape_count (s := insert a s) (a := a) (by omega) (by
        intro x hx
        rcases mem_insert.mp hx with rfl | h
        · exact le_rfl
        · exact (ha x h).le) hs
      rw [card_insert_of_notMem hno] at hc
      have hk : s.card / 2 + 1 < a.primeCounting := by omega
      exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hk)

-- Compare the first 2k entries with the first k+1 primes counted twice.
-- The factor 16 absorbs the eight initial entries.
private lemma doubled_primes (k : ℕ) (hk : 4 ≤ k)
    (f : ℕ → ℕ) (hf : ∀ i, i + 2 ≤ f i)
    (hf' : ∀ i, 8 ≤ i → Nat.nth Nat.Prime (i / 2 + 1) ≤ f i) :
    (∏ i ∈ range (k + 1), Nat.nth Nat.Prime i) ^ 2 ≤ 16 * ∏ i ∈ range (2 * k), f i := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply le_trans _ (Nat.mul_le_mul_left 16
      (Finset.prod_le_prod' (s := range 8) (f := fun i => i + 2) (g := f) (fun i _ => hf i)))
    change (∏ i ∈ range 5, Nat.nth Nat.Prime i) ^ 2 ≤ _
    simp only [prod_range_succ, prod_range_zero, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
    decide
  | succ k hk ih =>
    rw [prod_range_succ, Nat.mul_succ, prod_range_succ f, prod_range_succ f, mul_pow,
      ← mul_assoc 16, ← mul_assoc 16, mul_assoc (16 * _), sq (Nat.nth Nat.Prime (k + 1))]
    apply Nat.mul_le_mul ih
    have h := hf' (2*k) (by omega)
    have h' := hf' (2*k+1) (by omega)
    rw [show 2*k/2 = k by omega] at h
    rw [show (2*k+1)/2 = k by omega] at h'
    exact Nat.mul_le_mul h h'

private lemma margin {n : ℕ} (hn : 15 ≤ n) :
    16 * (4 * (8 * n ^ 4)) ^ 2 ≤ (4 * n - 8) ^ 9 := by
  calc
    _ = 16384 * n ^ 8 := by ring
    _ ≤ 19683 * n ^ 9 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
    _ = (3 * n) ^ 9 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega) 9

-- The last nine ranks suffice for the entire progression length.
private lemma large_product {n : ℕ} (hn : 15 ≤ n) (s : Finset ℕ) (hc : 4 * n - 1 ≤ s.card)
    (hs : ∀ x ∈ s, x.Prime ∨ ∃ b : ℕ, 2 ≤ b ∧ x = b ^ 2) :
    ((∏ i ∈ range (2 * n - 4), Nat.nth Nat.Prime i) * (4 * (8 * n ^ 4))) ^ 2
      ≤ ∏ x ∈ s, x := by
  let k := 2 * n - 5
  let f (i : ℕ) := max (i + 2) (if i < 8 then 1 else Nat.nth Nat.Prime (i / 2 + 1))
  have hf (i : ℕ) : i + 2 ≤ f i := le_max_left ..
  have hh (i : ℕ) (h : 8 ≤ i) : Nat.nth Nat.Prime (i / 2 + 1) ≤ f i := by
    unfold f
    rw [if_neg (not_lt.mpr h)]
    exact le_max_right ..
  have h1 := doubled_primes k (by unfold k; omega) f hf hh
  have h2 : (4 * n - 8) ^ 9 ≤ ∏ i ∈ range 9, f (2 * k + i) := by
    have h := Finset.pow_card_le_prod (range 9) (fun i => f (2 * k + i)) (4 * n - 8)
      (fun i _ => le_trans (by unfold k; omega) (hf _))
    simpa only [card_range] using h
  rw [mul_pow, show 2 * n - 4 = k + 1 by unfold k; omega]
  refine (Nat.mul_le_mul_right ((4 * (8 * n ^ 4)) ^ 2) h1).trans ?_
  rw [mul_comm 16, mul_assoc]
  refine (Nat.mul_le_mul_left _ ((margin hn).trans h2)).trans ?_
  rw [← prod_range_add f]
  apply le_trans _ (rank_product s hs)
  exact Finset.prod_le_prod_of_subset_of_one_le' (range_mono (by unfold k; omega))
    (fun i _ _ => le_trans (by omega : 1 ≤ i + 2) (hf _))

-- Only 2 can occur on both sides. Count the union and bound its product by m² - 1.
private lemma simultaneous_bound {m n : ℕ} (hn : 15 ≤ n) (hm : 1 < m)
    (hl : 2 * n ≤ cardFactors (m - 1).divisors.card)
    (hr : 2 * n ≤ cardFactors (m + 1).divisors.card) :
    (∏ i ∈ range (2 * n - 4), Nat.nth Nat.Prime i) * (4 * (8 * n ^ 4)) < m := by
  obtain ⟨s, hs, hs', hsp⟩ := blocks (x := m - 1) (by omega)
  obtain ⟨t, ht, ht', htp⟩ := blocks (x := m + 1) (by omega)
  have hi : s ∩ t ⊆ {2} := by
    intro a ha
    obtain ⟨has, hat⟩ := mem_inter.mp ha
    have hd := Nat.dvd_sub (ht' a hat).2.1 (hs' a has).2.1
    rw [show m + 1 - (m - 1) = 2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := (hs' a has).1
    exact mem_singleton.mpr (by omega)
  have hic := card_le_card hi
  rw [card_singleton] at hic
  have hu (a : ℕ) (ha : a ∈ s ∪ t) : a.Prime ∨ ∃ b : ℕ, 2 ≤ b ∧ a = b ^ 2 := by
    rcases mem_union.mp ha with h | h
    · exact (hs' a h).2.2
    · exact (ht' a h).2.2
  have hp : 1 ≤ ∏ a ∈ s ∩ t, a :=
    Finset.one_le_prod' (fun a ha => (hs' a (mem_inter.mp ha).1).1.le)
  have hc : 4 * n - 1 ≤ (s ∪ t).card := by
    have := card_union_add_card_inter s t
    omega
  by_contra! h
  apply lt_irrefl (m ^ 2)
  refine (Nat.pow_le_pow_left h 2).trans_lt ((large_product hn _ hc hu).trans_lt ?_)
  calc
    (∏ a ∈ s ∪ t, a) ≤ (∏ a ∈ s ∪ t, a) * ∏ a ∈ s ∩ t, a := Nat.le_mul_of_pos_right _ hp
    _ = (∏ a ∈ s, a) * ∏ a ∈ t, a := prod_union_inter
    _ ≤ (m - 1) * (m + 1) := Nat.mul_le_mul hsp htp
    _ < m ^ 2 := by
      have h : m - 1 + 1 = m := by omega
      nlinarith only [congrArg (fun z => z * (m + 1)) h]

private lemma distinct_primes {i j : ℕ} (h : i ≠ j) :
    (Nat.nth Nat.Prime i).Coprime (Nat.nth Nat.Prime j) :=
  (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).mpr
    (fun he => h ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he))

private lemma prime_segment_tau {k d : ℕ} :
    ((∏ i ∈ range k, Nat.nth Nat.Prime (d + i + 1))).divisors.card = 2 ^ k ∧
    Nat.Coprime 2 (∏ i ∈ range k, Nat.nth Nat.Prime (d + i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    have hc : Nat.Coprime (∏ i ∈ range k, Nat.nth Nat.Prime (d + i + 1))
        (Nat.nth Nat.Prime (d + k + 1)) := by
      apply Nat.Coprime.prod_left
      intro i hi
      exact distinct_primes (by have := mem_range.mp hi; omega)
    have hp := Nat.prime_nth_prime (d + k + 1)
    have he : (Nat.nth Nat.Prime (d + k + 1)).divisors.card = 2 := by
      rw [hp.divisors]
      simp [hp.ne_one.symm]
    refine ⟨by rw [hc.card_divisors_mul, ih.1, he, pow_succ], ih.2.mul_right ?_⟩
    rw [← Nat.nth_prime_zero_eq_two]
    exact distinct_primes (by omega)

private lemma progression {A B : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : (4 * A).Coprime B) :
    ∃ u v : ℕ, u < B ∧ 4 * A * u + 1 = B * v := by
  let y := Nat.chineseRemainder hc 1 0
  have hlt : y.val < 4 * A * B := Nat.chineseRemainder_lt_mul hc 1 0 (by omega) hb.ne'
  have hy := y.property.1
  obtain ⟨v, hv⟩ := Nat.modEq_zero_iff_dvd.mp y.property.2
  have h1 : 1 ≤ y.val := by
    have h : y.val % (4 * A) = 1 := Eq.trans hy (Nat.mod_eq_of_lt (by omega : 1 < 4 * A))
    have := Nat.mod_le y.val (4 * A)
    omega
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' h1).mp hy.symm
  refine ⟨u, v, ?_, by omega⟩
  by_contra! h
  have := Nat.mul_le_mul_left (4 * A) h
  omega

-- A and B partition the first 2n-5 odd primes into segments of lengths n-3 and n-2.
private lemma choose_progression {n : ℕ} (hn : 15 ≤ n) :
    let A := ∏ i ∈ range (n - 3), Nat.nth Nat.Prime (i + 1)
    let B := ∏ i ∈ range (n - 2), Nat.nth Nat.Prime (n - 3 + i + 1)
    (8 * A).divisors.card = 2 ^ (n - 1) ∧
    (2 * B).divisors.card = 2 ^ (n - 1) ∧
    (∏ i ∈ range (2 * n - 4), Nat.nth Nat.Prime i) = A * B * 2 ∧
    ∃ u v : ℕ, u < B ∧ 4 * A * u + 1 = B * v := by
  intro A B
  have hA : A.divisors.card = 2 ^ (n - 3) ∧ Nat.Coprime 2 A := by
    simpa only [zero_add] using prime_segment_tau (k := n - 3) (d := 0)
  have hB : B.divisors.card = 2 ^ (n - 2) ∧ Nat.Coprime 2 B :=
    prime_segment_tau (k := n - 2) (d := n - 3)
  have hAB : A.Coprime B := by
    apply Nat.Coprime.prod_left
    intro i hi
    apply Nat.Coprime.prod_right
    intro j _
    exact distinct_primes (by have := mem_range.mp hi; omega)
  have ha : 0 < A := prod_pos fun _ _ => (Nat.prime_nth_prime _).pos
  have hb : 0 < B := prod_pos fun _ _ => (Nat.prime_nth_prime _).pos
  have h4 : Nat.Coprime 4 B := hB.2.pow_left 2
  refine ⟨?_, ?_, ?_, progression ha hb (h4.mul_left hAB)⟩
  · have h8 : Nat.Coprime 8 A := hA.2.pow_left 3
    rw [h8.card_divisors_mul, hA.1, show (8 : ℕ).divisors.card = 2 ^ 2 by decide,
      ← pow_add, show 2 + (n - 3) = n - 1 by omega]
  · rw [hB.2.card_divisors_mul, hB.1, show (2 : ℕ).divisors.card = 2 ^ 1 by decide,
      ← pow_add, show 1 + (n - 2) = n - 1 by omega]
  · rw [show 2 * n - 4 = (n - 3) + (n - 2) + 1 by omega, prod_range_succ',
        prod_range_add, Nat.nth_prime_zero_eq_two]

-- Verify each finite segment by the index of each prime in its list.
private lemma segment_value (l : List ℕ) (d : ℕ)
    (hl : ∀ i : Fin l.length, (l.get i).Prime ∧ Nat.count Nat.Prime (l.get i) = d + i.val + 1) :
    (∏ i ∈ range l.length, Nat.nth Nat.Prime (d + i + 1)) = l.prod := by
  rw [← Fin.prod_univ_eq_prod_range]
  have ht : (∏ i : Fin l.length, l.get i) = l.prod := by
    rw [← List.prod_ofFn, List.ofFn_get]
  refine Eq.trans (Finset.prod_congr rfl ?_) ht
  intro i _
  rw [← (hl i).2]
  exact Nat.nth_count (hl i).1

private lemma tau_certificate {n p r s A B : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (ha : (8 * A).divisors.card = 2 ^ (n - 1))
    (hb : (2 * B).divisors.card = 2 ^ (n - 1))
    (hl : p - 1 = 8 * A * r) (hu : p + 1 = 2 * B * s)
    (hcr : (8 * A).Coprime r) (hcs : (2 * B).Coprime s) :
    1 < p ∧ (p - 1).divisors.card = p.divisors.card ^ n ∧
      (p + 1).divisors.card = p.divisors.card ^ n := by
  have tau2 {z : ℕ} (h : z.Prime) : z.divisors.card = 2 := by
    rw [h.divisors]
    simp [h.ne_one.symm]
  refine ⟨hp.one_lt, ?_, ?_⟩
  · rw [hl, hcr.card_divisors_mul, ha, tau2 hr, tau2 hp, ← pow_succ, Nat.sub_add_cancel hn]
  · rw [hu, hcs.card_divisors_mul, hb, tau2 hs, tau2 hp, ← pow_succ, Nat.sub_add_cancel hn]
-- Lucas certificates adapted from @AlAntonov, reductions/oeis-a350132.R2.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268434 (via LTS Wiki)
private lemma list_primeFactors (l : List ℕ) (hp : ∀ a ∈ l, Nat.Prime a) :
    l.prod.primeFactors = l.toFinset := by
  classical
  induction l with
  | nil => simp
  | cons p t ih =>
    have hprime := hp p (List.mem_cons_self ..)
    have ht (a) (ha : a ∈ t) := hp a (List.mem_cons_of_mem _ ha)
    have hn : t.prod ≠ 0 := by
      exact List.prod_ne_zero (fun hq => (ht 0 hq).ne_zero rfl)
    rw [List.prod_cons, Nat.primeFactors_mul hprime.ne_zero hn, hprime.primeFactors, ih ht]
    simp

private lemma certify_prime {p a fuel : ℕ} (factors : List ℕ)
    (hp : 1 < p) (hlimit : p - 1 < 2 ^ fuel) (hprod : factors.prod = p - 1)
    (hq : ∀ q ∈ factors, Nat.Prime q) :
    let F := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ g n => let r := g (n / 2)
                    if n % 2 = 0 then r * r % p else a * (r * r) % p)
    F fuel (p - 1) = 1 → (∀ q ∈ factors, F fuel ((p - 1) / q) ≠ 1) → p.Prime := by
  intro F ha hd
  have good (fuel n : ℕ) (h : n < 2 ^ fuel) : F fuel n = a ^ n % p := by
    induction fuel generalizing n with
    | zero =>
      have hn : n = 0 := by norm_num at h; omega
      rw [hn, pow_zero]
      rfl
    | succ f ih =>
      rw [pow_succ] at h
      have hlt : n / 2 < 2 ^ f := by omega
      change (if n % 2 = 0 then (F f (n / 2) * F f (n / 2)) % p
          else (a * (F f (n / 2) * F f (n / 2))) % p) = _
      rw [ih (n / 2) hlt]
      by_cases he : n % 2 = 0
      · rw [if_pos he, ← Nat.mul_mod, ← pow_add]
        congr 2
        omega
      · rw [if_neg he]
        calc
          (a * ((a ^ (n / 2) % p) * (a ^ (n / 2) % p))) % p =
              (a % p * (((a ^ (n / 2) % p) * (a ^ (n / 2) % p)) % p)) % p :=
            Nat.mul_mod _ _ _
          _ = (a % p * ((a ^ (n / 2) * a ^ (n / 2)) % p)) % p := by rw [← Nat.mul_mod (a ^ (n / 2)) (a ^ (n / 2)) p]
          _ = (a * (a ^ (n / 2) * a ^ (n / 2))) % p := (Nat.mul_mod _ _ _).symm
          _ = a ^ n % p := by
            rw [← pow_add, ← pow_succ']
            congr 2
            omega
  have : NeZero p := ⟨by omega⟩
  have val_pow (k : ℕ) (hk : k < 2 ^ fuel) : (((a : ZMod p) ^ k).val) = F fuel k := by
    rw [← Nat.cast_pow, ZMod.val_natCast, good _ _ hk]
  have val_one : (1 : ZMod p).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hp
  refine lucas_primality p (a : ZMod p) (ZMod.val_injective p ?_) ?_
  · rwa [val_pow _ hlimit, val_one]
  · intro q hq' hdvd hval
    have hm : q ∈ (p - 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq', hdvd, by omega⟩
    rw [← hprod, list_primeFactors factors hq, List.mem_toFinset] at hm
    have hqL := (Nat.div_le_self (p - 1) q).trans_lt hlimit
    exact hd q hm (by rw [← val_pow _ hqL, hval, val_one])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_11924625311 : Nat.Prime 11924625311 := by
  refine certify_prime (a := 7) (fuel := 34) [2, 5, 13, 23, 173, 23053]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_29931882746887991 : Nat.Prime 29931882746887991 := by
  refine certify_prime (a := 11) (fuel := 55) [2, 5, 11, 19, 1201, 11924625311]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_11924625311 | norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_87079781720394716553181627817 : Nat.Prime 87079781720394716553181627817 := by
  refine certify_prime (a := 3) (fuel := 97) [2, 2, 2, 7, 109, 401, 443, 2683, 29931882746887991]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_29931882746887991 | norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_706460701 : Nat.Prime 706460701 := by
  refine certify_prime (a := 2) (fuel := 30) [2, 2, 3, 5, 5, 11, 97, 2207]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_69232489868292382823 : Nat.Prime 69232489868292382823 := by
  refine certify_prime (a := 5) (fuel := 66) [2, 523, 2207, 42451, 706460701]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_706460701 | norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_105976186145288066783701049056373007489602281 : Nat.Prime 105976186145288066783701049056373007489602281 := by
  refine certify_prime (a := 47) (fuel := 147) [2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 87079781720394716553181627817]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_87079781720394716553181627817 | norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma witness_15 :
    ∃ p : ℕ,
      p ≤ (∏ i ∈ range (2 * 15 - 4), Nat.nth Nat.Prime i) * (4 * (8 * 15 ^ 4)) ∧
      1 < p ∧ (p - 1).divisors.card = p.divisors.card ^ 15 ∧
        (p + 1).divisors.card = p.divisors.card ^ 15 := by
  have hA : (∏ i ∈ range (15 - 3), Nat.nth Nat.Prime (i + 1)) = 152125131763605 := by
    have h := segment_value [3,5,7,11,13,17,19,23,29,31,37,41] 0 (by decide +kernel)
    simp only [Nat.zero_add] at h
    exact h
  have hB : (∏ i ∈ range (15 - 2), Nat.nth Nat.Prime (15 - 3 + i + 1)) =
      765364544499964883824067 :=
    segment_value [43,47,53,59,61,67,71,73,79,83,89,97,101] 12 (by decide +kernel)
  obtain ⟨ha,hb,hc,_⟩ := choose_progression (n := 15) le_rfl
  rw [hA] at ha hc
  rw [hB] at hb hc
  refine ⟨105976186145288066783701049056373007489602281, ?_, ?_⟩
  · rw [hc]
    decide +kernel
  · exact tau_certificate (n := 15) (by decide)
      prime_105976186145288066783701049056373007489602281
      prime_87079781720394716553181627817 prime_69232489868292382823
      ha hb (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_5377347067 : Nat.Prime 5377347067 := by
  refine certify_prime (a := 2) (fuel := 33) [2, 3, 7, 13, 197, 49993]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_15787171956858225350563178671 : Nat.Prime 15787171956858225350563178671 := by
  refine certify_prime (a := 3) (fuel := 94) [2, 3, 5, 29, 37, 18143, 43481, 115613, 5377347067]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_5377347067 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12622033425571633466479468105608553 : Nat.Prime 12622033425571633466479468105608553 := by
  refine certify_prime (a := 5) (fuel := 114) [2, 2, 2, 3, 7, 4759, 15787171956858225350563178671]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_15787171956858225350563178671 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_282861743 : Nat.Prime 282861743 := by
  refine certify_prime (a := 5) (fuel := 29) [2, 17, 53, 156971]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_348485667377 : Nat.Prime 348485667377 := by
  refine certify_prime (a := 3) (fuel := 39) [2, 2, 2, 2, 7, 11, 282861743]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_282861743 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_67606219471139 : Nat.Prime 67606219471139 := by
  refine certify_prime (a := 2) (fuel := 46) [2, 97, 348485667377]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_348485667377 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_301945546348892319968299 : Nat.Prime 301945546348892319968299 := by
  refine certify_prime (a := 3) (fuel := 78) [2, 3, 3, 3, 137, 569, 1061, 67606219471139]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_67606219471139 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_31044637555497652701076980342501144212100209052118921 : Nat.Prime 31044637555497652701076980342501144212100209052118921 := by
  refine certify_prime (a := 59) (fuel := 175) [2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 12622033425571633466479468105608553]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_12622033425571633466479468105608553 | norm_num
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma witness_17 :
    ∃ p : ℕ,
      p ≤ (∏ i ∈ range (2 * 17 - 4), Nat.nth Nat.Prime i) * (4 * (8 * 17 ^ 4)) ∧
      1 < p ∧ (p - 1).divisors.card = p.divisors.card ^ 17 ∧
        (p + 1).divisors.card = p.divisors.card ^ 17 := by
  have hA : (∏ i ∈ range (17 - 3), Nat.nth Nat.Prime (i + 1)) = 307444891294245705 := by
    have h := segment_value [3,5,7,11,13,17,19,23,29,31,37,41,43,47] 0 (by decide +kernel)
    simp only [Nat.zero_add] at h
    exact h
  have hB : (∏ i ∈ range (17 - 2), Nat.nth Nat.Prime (17 - 3 + i + 1)) =
      51407675872168960728167564239 :=
    segment_value [53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] 14 (by decide +kernel)
  obtain ⟨ha,hb,hc,_⟩ := choose_progression (n := 17) (by decide)
  rw [hA] at ha hc
  rw [hB] at hb hc
  refine ⟨31044637555497652701076980342501144212100209052118921, ?_, ?_⟩
  · rw [hc]
    decide +kernel
  · exact tau_certificate (n := 17) (by decide)
      prime_31044637555497652701076980342501144212100209052118921
      prime_12622033425571633466479468105608553
      prime_301945546348892319968299
      ha hb (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1469855251 : Nat.Prime 1469855251 := by
  refine certify_prime (a := 3) (fuel := 31) [2, 3, 3, 5, 5, 5, 23, 28403]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_525241179726630113 : Nat.Prime 525241179726630113 := by
  refine certify_prime (a := 3) (fuel := 59) [2, 2, 2, 2, 2, 53, 109, 1933, 1469855251]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1469855251 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_82917724078724189418859 : Nat.Prime 82917724078724189418859 := by
  refine certify_prime (a := 3) (fuel := 77) [2, 3, 83, 317, 525241179726630113]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_525241179726630113 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_519407550858478313108311150914457 : Nat.Prime 519407550858478313108311150914457 := by
  refine certify_prime (a := 5) (fuel := 109) [2, 2, 2, 3, 5857, 44563, 82917724078724189418859]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_82917724078724189418859 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8310520813735653009732978414631313 : Nat.Prime 8310520813735653009732978414631313 := by
  refine certify_prime (a := 3) (fuel := 113) [2, 2, 2, 2, 519407550858478313108311150914457]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_519407550858478313108311150914457 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3159344213591373319486108540063069212707 : Nat.Prime 3159344213591373319486108540063069212707 := by
  refine certify_prime (a := 2) (fuel := 132) [2, 131, 1451, 8310520813735653009732978414631313]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_8310520813735653009732978414631313 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_305020081 : Nat.Prime 305020081 := by
  refine certify_prime (a := 23) (fuel := 29) [2, 2, 2, 2, 3, 3, 3, 3, 5, 103, 457]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3870402858009811 : Nat.Prime 3870402858009811 := by
  refine certify_prime (a := 3) (fuel := 52) [2, 3, 3, 5, 140989, 305020081]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_305020081 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6298794241599474676487 : Nat.Prime 6298794241599474676487 := by
  refine certify_prime (a := 5) (fuel := 73) [2, 19, 113, 379, 3870402858009811]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_3870402858009811 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2332607276314567059044724763 : Nat.Prime 2332607276314567059044724763 := by
  refine certify_prime (a := 2) (fuel := 91) [2, 3, 11, 31, 181, 6298794241599474676487]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_6298794241599474676487 | norm_num
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma prime_24298647145530538118656925275252780142665305979942454594649961 : Nat.Prime 24298647145530538118656925275252780142665305979942454594649961 := by
  refine certify_prime (a := 83) (fuel := 204) [2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 3159344213591373319486108540063069212707]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_3159344213591373319486108540063069212707 | norm_num
  · decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma witness_19 :
    ∃ p : ℕ,
      p ≤ (∏ i ∈ range (2 * 19 - 4), Nat.nth Nat.Prime i) * (4 * (8 * 19 ^ 4)) ∧
      1 < p ∧ (p - 1).divisors.card = p.divisors.card ^ 19 ∧
        (p + 1).divisors.card = p.divisors.card ^ 19 := by
  have hA : (∏ i ∈ range (19 - 3), Nat.nth Nat.Prime (i + 1)) = 961380175077106319535 := by
    have h := segment_value [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59] 0 (by decide +kernel)
    simp only [Nat.zero_add] at h
    exact h
  have hB : (∏ i ∈ range (19 - 2), Nat.nth Nat.Prime (19 - 3 + i + 1)) =
      5208473666411925749293327815986287 :=
    segment_value [61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139] 16 (by decide +kernel)
  obtain ⟨ha,hb,hc,_⟩ := choose_progression (n := 19) (by decide)
  rw [hA] at ha hc
  rw [hB] at hb hc
  refine ⟨24298647145530538118656925275252780142665305979942454594649961, ?_, ?_⟩
  · rw [hc]
    decide +kernel
  · exact tau_certificate (n := 19) (by decide)
      prime_24298647145530538118656925275252780142665305979942454594649961
      prime_3159344213591373319486108540063069212707
      prime_2332607276314567059044724763
      ha hb (by decide) (by decide) (by decide) (by decide)

-- Remove all survivors that have a composite cofactor. The strict count comparison
-- guarantees a remaining position, which supplies all three primes.
private lemma sifted_point {n A B u v : ℕ} (hu : u < B) (hv : 4 * A * u + 1 = B * v)
    (hA : (8 * A).divisors.card = 2 ^ (n - 1))
    (hB : (2 * B).divisors.card = 2 ^ (n - 1)) (hn : 15 ≤ n) :
    let S := (range (8 * n ^ 4)).filter fun t =>
      let r := u + B * t
      let s := v + 4 * A * t
      (8 * A * r + 1).Prime ∧ (8 * A).Coprime r ∧ (2 * B).Coprime s ∧
      1 < r ∧ 1 < s ∧ r ^ 3 < r.minFac ^ 7 ∧ s ^ 3 < s.minFac ^ 7
    let D := S.filter fun t =>
      let r := u + B * t
      let s := v + 4 * A * t
      r.minFac ^ 2 ≤ r ∨ s.minFac ^ 2 ≤ s
    100 * n ≤ S.card * Nat.log 2 (n ^ 4) →
    D.card * Nat.log 2 (n ^ 4) < 100 * n →
    ∃ p : ℕ, p ≤ 8 * A * B * (8 * n ^ 4) ∧
      1 < p ∧ (p - 1).divisors.card = p.divisors.card ^ n ∧
        (p + 1).divisors.card = p.divisors.card ^ n := by
  intro S D hlo hhi
  have hlt : D.card < S.card := by
    by_contra! h
    exact hhi.not_ge (hlo.trans (Nat.mul_le_mul_right _ h))
  obtain ⟨t, ht, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨ht',hp,ha,hb,hr',hs',_⟩ := mem_filter.mp ht
  have small {x : ℕ} (hx : 1 < x) (hc : ¬ x.Prime) : x.minFac ^ 2 ≤ x := by
    rw [sq]
    exact (Nat.le_div_iff_mul_le (Nat.minFac_pos _)).mp (Nat.minFac_le_div (by omega) hc)
  have hr : (u + B * t).Prime := by
    by_contra h
    exact hnot (mem_filter.mpr ⟨ht, Or.inl (small hr' h)⟩)
  have hs : (v + 4 * A * t).Prime := by
    by_contra h
    exact hnot (mem_filter.mpr ⟨ht, Or.inr (small hs' h)⟩)
  have htmax := mem_range.mp ht'
  have hright : 8 * A * (u + B * t) + 1 + 1 = 2 * B * (v + 4 * A * t) := by
    linear_combination 2 * hv
  have hapos : 0 < A := by
    by_contra! h
    rw [show A = 0 by omega, mul_zero, zero_mul] at hp
    exact Nat.not_prime_one hp
  refine ⟨_, ?_, tau_certificate (by omega) hp hr hs hA hB (Nat.add_sub_cancel _ _) hright ha hb⟩
  have hbound : u + B * t < B * (8 * n ^ 4) := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left B htmax)
    rw [Nat.mul_succ]
    omega
  rw [Nat.mul_assoc (8 * A)]
  exact Nat.mul_lt_mul_of_pos_left hbound (by positivity)

/-- Lower estimate for prime centers with two rough cofactors. -/
def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n % 2 = 1 →
    let A := ∏ i ∈ range (n - 3), Nat.nth Nat.Prime (i + 1)
    let B := ∏ i ∈ range (n - 2), Nat.nth Nat.Prime (n - 3 + i + 1)
    ∀ u v : ℕ, u < B → 4 * A * u + 1 = B * v →
    let S := (range (8 * n ^ 4)).filter fun t =>
      let r := u + B * t
      let s := v + 4 * A * t
      (8 * A * r + 1).Prime ∧ (8 * A).Coprime r ∧ (2 * B).Coprime s ∧
      1 < r ∧ 1 < s ∧ r ^ 3 < r.minFac ^ 7 ∧ s ^ 3 < s.minFac ^ 7
    100 * n ≤ S.card * Nat.log 2 (n ^ 4)

/-- Upper estimate for survivors with a factor in either remaining divisor interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n % 2 = 1 →
    let A := ∏ i ∈ range (n - 3), Nat.nth Nat.Prime (i + 1)
    let B := ∏ i ∈ range (n - 2), Nat.nth Nat.Prime (n - 3 + i + 1)
    ∀ u v : ℕ, u < B → 4 * A * u + 1 = B * v →
    let S := (range (8 * n ^ 4)).filter fun t =>
      let r := u + B * t
      let s := v + 4 * A * t
      (8 * A * r + 1).Prime ∧ (8 * A).Coprime r ∧ (2 * B).Coprime s ∧
      1 < r ∧ 1 < s ∧ r ^ 3 < r.minFac ^ 7 ∧ s ^ 3 < s.minFac ^ 7
    let D := S.filter fun t =>
      let r := u + B * t
      let s := v + 4 * A * t
      r.minFac ^ 2 ≤ r ∨ s.minFac ^ 2 ≤ s
    D.card * Nat.log 2 (n ^ 4) < 100 * n

theorem main : H1 → H2 → OMA.R_oeis_a350132_R2.H2 := by
  intro lower upper n m hn ho hc _ hm
  obtain ⟨hm, hl, hr⟩ := hm
  have hw := neighbor_weight hm hc hl hr
  have hml : 2 * n ≤ cardFactors (tau (m - 1)) := by rw [hl]; exact hw
  have hmr : 2 * n ≤ cardFactors (tau (m + 1)) := by rw [hr]; exact hw
  have hbound := simultaneous_bound hn hm hml hmr
  by_cases h15 : n = 15
  · subst n
    obtain ⟨p,hp,h⟩ := witness_15
    exact ⟨p,hp.trans_lt hbound,h⟩
  by_cases h17 : n = 17
  · subst n
    obtain ⟨p,hp,h⟩ := witness_17
    exact ⟨p,hp.trans_lt hbound,h⟩
  by_cases h19 : n = 19
  · subst n
    obtain ⟨p,hp,h⟩ := witness_19
    exact ⟨p,hp.trans_lt hbound,h⟩
  have hn' : 21 ≤ n := by omega
  obtain ⟨ha,hb,hc',u,v,hu,hv⟩ := choose_progression hn
  obtain ⟨p,hp,h⟩ := sifted_point hu hv ha hb hn
    (lower n hn' ho u v hu hv) (upper n hn' ho u v hu hv)
  refine ⟨p, hp.trans_lt ?_, h⟩
  rw [hc'] at hbound
  have he (A B T : ℕ) : 8 * A * B * T = A * B * 2 * (4 * T) := by ring
  rw [he]
  exact hbound

end OMA.R_oeis_a350132_R2_H2_R1
