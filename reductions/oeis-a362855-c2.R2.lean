import OMAStatements.S_oeis_a362855_c2

-- Reduction oeis-a362855-c2.R2 of A362855: a(n) = n for n <= 3; for n > 3, a(n) is the least novel multiple of k, the product of all distinct prime factors of a(n-2) that do
-- Credit: @doncan-orozco
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `k n` for `kOf (a n) (a (n + 1))`, the number that `a (n + 2)` has to be a multiple of.
Proved here with no hypothesis:
* `a` is injective on `n ≥ 1` (`a_inj`);
* `v ≥ 1` occurs as soon as `k n ∣ v` for infinitely many `n` (`occurs`);
* the least value that `k` takes infinitely often, if there is one, is not even (`even_not_least`);
* the sequence is onto exactly when `k n = 1` for infinitely many `n` (`one_recurs` and `occurs`).
What is left: H1, some value of `k` recurs for ever; H2, a recurring odd value above 1 can be brought
down. Both follow from the target, so nothing is lost.
-/

namespace OMA.R_oeis_a362855_c2_R2

open OMA.S_oeis_a362855_c2

/-- `k` stays bounded along infinitely many indices. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    OMA.S_oeis_a362855_c2.kOf (OMA.S_oeis_a362855_c2.a n) (OMA.S_oeis_a362855_c2.a (n + 1)) ≤ B

/-- Descent for odd values: if an odd `D > 1` is the value of `k` for infinitely many indices, then
so is some smaller divisor of `D`. -/
def H2 : Prop :=
  ∀ D : ℕ, 1 < D → ¬ 2 ∣ D →
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      OMA.S_oeis_a362855_c2.kOf (OMA.S_oeis_a362855_c2.a n) (OMA.S_oeis_a362855_c2.a (n + 1)) = D) →
    ∃ E : ℕ, E ∣ D ∧ E < D ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      OMA.S_oeis_a362855_c2.kOf (OMA.S_oeis_a362855_c2.a n) (OMA.S_oeis_a362855_c2.a (n + 1)) = E

lemma kOf_pos (x y : ℕ) : 0 < kOf x y := by
  unfold kOf
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos

lemma cand_nonempty (L : List ℕ) (k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, 0 < m ∧ m ∉ L ∧ k ∣ m := by
  refine ⟨k * (L.sum + 1), by positivity, ?_, dvd_mul_right _ _⟩
  intro h
  have h1 := List.single_le_sum (fun x _ => Nat.zero_le x) _ h
  have h2 := Nat.le_mul_of_pos_left (L.sum + 1) hk
  omega

lemma next_spec (L : List ℕ) : 0 < next L ∧ next L ∉ L ∧
    kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ next L :=
  Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧
    kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ m})
    (cand_nonempty L _ (kOf_pos _ _))

lemma next_le (L : List ℕ) (m : ℕ) (h0 : 0 < m) (h1 : m ∉ L)
    (h2 : kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ m) : next L ≤ m :=
  Nat.sInf_le ⟨h0, h1, h2⟩

lemma len_tab (N : ℕ) : (tab N).length = N + 3 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [tab, ih]

lemma tab_stable (N d i : ℕ) (hi : i < N + 3) :
    (tab (N + d)).getD i 0 = (tab N).getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih, ← Nat.add_assoc, tab]
    exact List.getD_append _ _ _ _ (by rw [len_tab]; omega)

lemma a_eq (N i : ℕ) (hi : i < N + 3) : a (i + 1) = (tab N).getD i 0 := by
  unfold a
  rw [Nat.add_sub_cancel]
  rcases le_total N (i + 1) with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]; exact tab_stable N d i hi
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]; exact (tab_stable (i + 1) d i (by omega)).symm

lemma a_next (N : ℕ) : a (N + 4) = next (tab N) := by
  rw [a_eq (N + 1) (N + 3) (by omega), tab]
  rw [List.getD_append_right _ _ _ _ (by rw [len_tab])]
  simp [len_tab]

lemma mem_tab (N x : ℕ) : x ∈ tab N ↔ ∃ i, i < N + 3 ∧ a (i + 1) = x := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i < N + 3 := by rwa [len_tab] at hi
    exact ⟨i, hi', by rw [a_eq N i hi', List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (tab N).length := by rwa [len_tab]
    rw [a_eq N i hi, List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'

lemma k_tab (N : ℕ) : kOf ((tab N).getD ((tab N).length - 2) 0)
    ((tab N).getD ((tab N).length - 1) 0) = kOf (a (N + 2)) (a (N + 3)) := by
  rw [len_tab, a_eq N (N + 1) (by omega), a_eq N (N + 2) (by omega)]
  rfl

/-- A term is never repeated later. -/
lemma a_ne_of_lt (i j : ℕ) (h : i < j) : a (i + 1) ≠ a (j + 1) := by
  rcases Nat.lt_or_ge j 3 with hj | hj
  · rw [a_eq 0 i (by omega), a_eq 0 j (by omega)]
    interval_cases j <;> interval_cases i <;> simp [tab]
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hj
    intro he
    apply (next_spec (tab N)).2.1
    rw [mem_tab]
    exact ⟨i, h, by rw [he, ← a_next N]⟩

/-- Injectivity, with no hypothesis. -/
lemma a_inj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (a_ne_of_lt i j h1)
  · rw [h1]
  · exact absurd h.symm (a_ne_of_lt j i h1)

/-- If `k` divides `v` infinitely often, then `v` occurs. -/
lemma occurs (v : ℕ) (hv : 1 ≤ v)
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ kOf (a n) (a (n + 1)) ∣ v) : ∃ n : ℕ, 1 ≤ n ∧ a n = v := by
  by_contra hc
  push Not at hc
  have key : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (1 ≤ n ∧ a n ≤ v) := by
    intro N
    obtain ⟨n, hn, hk⟩ := h (N + 2)
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    refine ⟨M + 4, by omega, by omega, ?_⟩
    rw [a_next]
    refine next_le _ _ hv ?_ (by rw [k_tab]; exact hk)
    rw [mem_tab]
    rintro ⟨i, _, hi⟩
    exact hc (i + 1) (by omega) hi
  have hinf : {n : ℕ | 1 ≤ n ∧ a n ≤ v}.Infinite :=
    Set.infinite_of_not_bddAbove (by
      rintro ⟨b, hb⟩
      obtain ⟨n, hn, hn'⟩ := key b
      exact absurd (hb hn') (by omega))
  refine hinf (Set.Finite.of_finite_image ((Set.finite_Iic v).subset ?_) (f := a) ?_)
  · rintro _ ⟨n, hn, rfl⟩
    exact hn.2
  · intro i hi j hj hij
    exact a_inj i j hi.1 hj.1 hij

/-- A value of `k` below a bound met infinitely often recurs. -/
lemma recurs (B : ℕ) (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ kOf (a n) (a (n + 1)) ≤ B) :
    ∃ D : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ kOf (a n) (a (n + 1)) = D := by
  by_contra hc
  push Not at hc
  choose f hf using hc
  obtain ⟨n, hn, hk⟩ := h ((Finset.range (B + 1)).sup f)
  exact hf _ n (le_trans (Finset.le_sup (f := f) (Finset.mem_range.2 (by omega))) hn) rfl

lemma prime_dvd_kOf {x y p : ℕ} (hp : p.Prime) (h : p ∣ kOf x y) : p ∣ x ∧ ¬ p ∣ y := by
  unfold kOf at h
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  have hq' := Finset.mem_filter.1 hq
  have hqp := Nat.prime_of_mem_primeFactors hq'.1
  have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).1 hpq
  subst this
  exact ⟨Nat.dvd_of_mem_primeFactors hq'.1, hq'.2⟩

lemma kOf_dvd {x y m : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ x → ¬ p ∣ y → p ∣ m) : kOf x y ∣ m := by
  unfold kOf
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).prime
  · intro p hp
    have hp' := Finset.mem_filter.1 hp
    exact h p (Nat.prime_of_mem_primeFactors hp'.1) (Nat.dvd_of_mem_primeFactors hp'.1) hp'.2

lemma dvd_kOf {x y p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (h1 : p ∣ x) (h2 : ¬ p ∣ y) :
    p ∣ kOf x y :=
  Finset.dvd_prod_of_mem id (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, h1, hx⟩, h2⟩)

lemma term_dvd (n : ℕ) : kOf (a (n + 2)) (a (n + 3)) ∣ a (n + 4) := by
  rw [a_next, ← k_tab]
  exact (next_spec (tab n)).2.2

lemma term_le (n m : ℕ) (hm : 0 < m) (hk : kOf (a (n + 2)) (a (n + 3)) ∣ m)
    (hnew : ∀ i, 1 ≤ i → i < n + 4 → a i ≠ m) : a (n + 4) ≤ m := by
  rw [a_next]
  refine next_le _ _ hm ?_ (by rw [k_tab]; exact hk)
  rw [mem_tab]
  rintro ⟨i, hi, he⟩
  exact hnew (i + 1) (by omega) (by omega) he

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [a_eq 0 i (by omega)]
    have : i < 3 := by omega
    interval_cases i <;> simp [tab]
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [a_next]; exact (next_spec _).1

/-- A prime that divides a term divides one of any two consecutive later terms. -/
lemma prime_stays (p : ℕ) (hp : p.Prime) (i d : ℕ) (h : p ∣ a (i + 2)) :
    p ∣ a (i + 2 + d) ∨ p ∣ a (i + 2 + d + 1) := by
  induction d with
  | zero => exact Or.inl h
  | succ d ih =>
    rcases ih with h1 | h1
    · by_cases h2 : p ∣ a (i + 2 + d + 1)
      · exact Or.inl h2
      · right
        have h3 := term_dvd (i + d)
        have e1 : i + d + 2 = i + 2 + d := by omega
        have e2 : i + d + 3 = i + 2 + d + 1 := by omega
        have e3 : i + d + 4 = i + 2 + (d + 1) + 1 := by omega
        rw [e1, e2, e3] at h3
        exact (dvd_kOf (a_pos _ (by omega)).ne' hp h1 h2).trans h3
    · exact Or.inl h1

/-- Terms leave every bounded range. -/
lemma a_large (B : ℕ) : ∃ T : ℕ, ∀ n, T ≤ n → B < a n := by
  have hf : {n : ℕ | 1 ≤ n ∧ a n ≤ B}.Finite := by
    refine Set.Finite.of_finite_image ((Set.finite_Iic B).subset ?_) (f := a) ?_
    · rintro _ ⟨n, hn, rfl⟩
      exact hn.2
    · intro i hi j hj hij
      exact a_inj i j hi.1 hj.1 hij
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra hc
  have := hb (show n ∈ {n : ℕ | 1 ≤ n ∧ a n ≤ B} from ⟨by omega, by omega⟩)
  omega

/-- The even case of the descent, with no hypothesis: an even number is never the least value that
`k` takes infinitely often. -/
lemma even_not_least (D : ℕ) (h2 : 2 ∣ D)
    (hD : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ kOf (a n) (a (n + 1)) = D)
    (hmin : ∀ E, E < D → ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ kOf (a n) (a (n + 1)) = E) : False := by
  have hD0 : 0 < D := by
    obtain ⟨n, _, hn⟩ := hD 0
    rw [← hn]; exact kOf_pos _ _
  -- from some index on, `k ∣ D` forces `k = D`
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ∀ n, N0 ≤ n → kOf (a n) (a (n + 1)) ∣ D →
      kOf (a n) (a (n + 1)) = D := by
    push Not at hmin
    choose f hf using hmin
    refine ⟨(Finset.range D).attach.sup fun e => f e.1 (Finset.mem_range.1 e.2), ?_⟩
    intro n hn hd
    by_contra hne
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd hD0 hd) hne
    refine hf _ hlt n (le_trans ?_ hn) rfl
    exact Finset.le_sup (f := fun e : {x // x ∈ Finset.range D} => f e.1 (Finset.mem_range.1 e.2))
      (Finset.mem_attach _ ⟨_, Finset.mem_range.2 hlt⟩)
  -- a bound for the first terms
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ s, s ≤ N0 + 2 → a s ≤ M :=
    ⟨(Finset.range (N0 + 3)).sup a, fun s hs => Finset.le_sup (Finset.mem_range.2 (by omega))⟩
  obtain ⟨T, hT⟩ := a_large (2 ^ M * M)
  -- a late term with exactly the primes of `D`
  obtain ⟨t, htT, htD⟩ : ∃ t, T + N0 + 5 ≤ t ∧ ∀ p : ℕ, p.Prime → (p ∣ a t ↔ p ∣ D) := by
    obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ s, s ≤ T + N0 + 5 → a s ≤ b :=
      ⟨(Finset.range (T + N0 + 6)).sup a,
        fun s hs => Finset.le_sup (Finset.mem_range.2 (by omega))⟩
    obtain ⟨t, ht1, ht⟩ := occurs (D * 2 ^ b) (Nat.mul_pos hD0 (by positivity)) (fun N => by
      obtain ⟨n, hn, hk⟩ := hD N
      exact ⟨n, hn, hk ▸ dvd_mul_right _ _⟩)
    refine ⟨t, ?_, fun p hp => ?_⟩
    · by_contra hc
      have h3 := hb t (by omega)
      have h4 : b < 2 ^ b := Nat.lt_two_pow_self
      have h5 := Nat.le_mul_of_pos_left (2 ^ b) hD0
      omega
    · rw [ht]
      constructor
      · intro h
        rcases hp.dvd_mul.1 h with h | h
        · exact h
        · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)]; exact h2
      · exact fun h => dvd_mul_of_dvd_left h _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ t by omega)
  -- the value of `k` that led to that term is `D`, so the term before it is coprime to `D`
  have hkD : kOf (a (n + 3)) (a (n + 4)) = D := by
    refine hN0 (n + 3) (by omega) (kOf_dvd fun p hp h1 h3 => ?_)
    exact (htD p hp).1 ((dvd_kOf (a_pos _ (by omega)).ne' hp h1 h3).trans (term_dvd (n + 1)))
  have hcop : ∀ p : ℕ, p.Prime → p ∣ D → ¬ p ∣ a (n + 4) := by
    intro p hp h
    rw [← hkD] at h
    exact (prime_dvd_kOf hp h).2
  -- `K` is the product of the primes of the term before
  set K := kOf (a (n + 4)) (a (n + 5)) with hK
  have hKpos : 0 < K := kOf_pos _ _
  have hKp : ∀ p : ℕ, p.Prime → p ∣ a (n + 4) → p ∣ K := by
    intro p hp h
    exact dvd_kOf (a_pos _ (by omega)).ne' hp h fun h' => hcop p hp ((htD p hp).1 h') h
  have hKa : K ∣ a (n + 4) := kOf_dvd fun p _ h _ => h
  have hKodd : ¬ 2 ∣ a (n + 4) := hcop 2 Nat.prime_two h2
  -- no late term up to `n + 6` is `2 ^ h * K` with `h ≥ 1`
  have hno : ∀ s h, N0 + 2 < s → s ≤ n + 6 → 1 ≤ h → a s ≠ 2 ^ h * K := by
    intro s h hs hs' hh he
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ s by omega)
    have h2s : 2 ∣ a (r + 3) := by
      rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have hd : kOf (a (r + 2)) (a (r + 3)) ∣ D := by
      refine kOf_dvd fun p hp h1 h3 => ?_
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show r + 2 ≤ n + 5 by omega)
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        rw [← (show n + 5 = r + 2 from hd)] at h1
        exact (htD p hp).1 h1
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h0
        rcases prime_stays p hp r d h1 with h4 | h4
        · rw [show r + 2 + d = n + 4 by omega] at h4
          exact absurd (he ▸ dvd_mul_of_dvd_right (hKp p hp h4) _) h3
        · rw [show r + 2 + d + 1 = n + 5 by omega] at h4
          exact (htD p hp).1 h4
    have h5 := hN0 (r + 2) (by omega) hd
    rw [← h5] at h2
    exact (prime_dvd_kOf Nat.prime_two h2).2 h2s
  have hprev : kOf (a (n + 2)) (a (n + 3)) ∣ K := by
    refine kOf_dvd fun p hp h1 h3 => hKp p hp ?_
    exact (dvd_kOf (a_pos _ (by omega)).ne' hp h1 h3).trans (term_dvd n)
  have hbig : 2 ^ M * M < a (n + 4) := hT _ (by omega)
  have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
  -- first, `K` itself is large
  have hKM : M < K := by
    by_contra hc
    have h1 : a (n + 4) ≤ 2 ^ (M + 1) * K := by
      refine term_le n _ (by positivity) (dvd_mul_of_dvd_right hprev _) ?_
      intro i hi hi' he
      rcases Nat.lt_or_ge (N0 + 2) i with h | h
      · exact hno i (M + 1) h (by omega) (by omega) he
      · have h3 := hM i h
        have h4 := Nat.le_mul_of_pos_right (2 ^ (M + 1)) hKpos
        rw [pow_succ] at he h4
        omega
    -- the term is an odd multiple of `K`, so it is not above `2 ^ M * K` by much
    have h6 : 2 ^ M * K ≤ 2 ^ M * M := Nat.mul_le_mul_left _ (by omega)
    have h7 : a (n + 4) ≤ 2 ^ M * K := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; omega
      · refine term_le n _ (by positivity) (dvd_mul_of_dvd_right hprev _) ?_
        intro i hi hi' he
        rcases Nat.lt_or_ge (N0 + 2) i with h | h
        · exact hno i M h (by omega) h0 he
        · have h3 := hM i h
          have h4 := Nat.le_mul_of_pos_right (2 ^ M) hKpos
          omega
    omega
  have hnew : ∀ i, 1 ≤ i → i < n + 6 → a i ≠ 2 * K := by
    intro i hi hi' he
    rcases Nat.lt_or_ge (N0 + 2) i with h | h
    · exact hno i 1 h (by omega) le_rfl (by rw [he, pow_one])
    · have := hM i h
      omega
  -- so both neighbours of the late term equal `K`
  have e1 : a (n + 4) = K := by
    have h1 := term_le n (2 * K) (by omega) (dvd_mul_of_dvd_right hprev _)
      (fun i hi hi' => hnew i hi (by omega))
    obtain ⟨c, hc⟩ := hKa
    have h3 : c ≤ 2 := by
      by_contra h4
      have : K * 3 ≤ K * c := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases c
    · omega
    · omega
    · exact absurd (hc ▸ dvd_mul_left 2 K) hKodd
  have e2 : a (n + 6) = K := by
    have h1 := term_le (n + 2) (2 * K) (by omega) (dvd_mul_of_dvd_right dvd_rfl _) hnew
    have h0 := a_pos (n + 6) (by omega)
    obtain ⟨c, hc⟩ : K ∣ a (n + 6) := term_dvd (n + 2)
    have h1' : a (n + 6) ≤ 2 * K := h1
    have h3 : c ≤ 2 := by
      by_contra h4
      have : K * 3 ≤ K * c := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases c
    · omega
    · omega
    · exact absurd (by rw [hc, pow_one, mul_comm]) (hno (n + 6) 1 (by omega) le_rfl le_rfl)
  have := a_inj (n + 4) (n + 6) (by omega) (by omega) (e1.trans e2.symm)
  omega

/-- If every positive integer occurs, then `k` divides `p` infinitely often for every prime `p`. -/
lemma prime_inf (hs : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) (p : ℕ) (hp : p.Prime) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ kOf (a n) (a (n + 1)) ∣ p := by
  intro N
  by_contra hc
  push Not at hc
  have hb : ∀ e : ℕ, ∃ n, n < N + 4 ∧ a n = p ^ (e + 1) := by
    intro e
    obtain ⟨n, hn, hne⟩ := hs (p ^ (e + 1)) (Nat.one_le_pow _ _ hp.pos)
    refine ⟨n, ?_, hne⟩
    by_contra hlt
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
    apply hc (M + 2) (by omega)
    have h1 := (next_spec (tab M)).2.2
    rw [k_tab, ← a_next, hne] at h1
    unfold kOf at h1 ⊢
    set F := (Nat.primeFactors (a (M + 2))).filter fun q => ¬ q ∣ a (M + 2 + 1)
    have hF : F ⊆ {p} := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
      have : q ∣ p ^ (e + 1) := (Finset.dvd_prod_of_mem id hq).trans h1
      exact Finset.mem_singleton.2 ((Nat.prime_dvd_prime_iff_eq hqp hp).1 (hqp.dvd_of_dvd_pow this))
    simpa using Finset.prod_dvd_prod_of_subset F {p} id hF
  choose g hg hg' using hb
  have hinj : Function.Injective g := by
    intro x y hxy
    have h1 := hg' x
    rw [hxy, hg' y] at h1
    have := Nat.pow_right_injective hp.two_le h1
    omega
  exact Set.infinite_range_of_injective hinj
    ((Set.finite_Iio (N + 4)).subset (by rintro _ ⟨e, rfl⟩; exact hg e))

/-- If every positive integer occurs, then `k = 1` infinitely often. So the target is equivalent to
`k = 1` infinitely often, and it implies both H1 and H2: nothing is lost in the split. -/
lemma one_recurs (hs : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ kOf (a n) (a (n + 1)) = 1 := by
  by_contra hone
  have h12 : ∀ n, kOf (a n) (a (n + 1)) ∣ 2 →
      kOf (a n) (a (n + 1)) = 1 ∨ kOf (a n) (a (n + 1)) = 2 := fun n h =>
    (Nat.dvd_prime Nat.prime_two).1 h
  have h2 := prime_inf hs 2 Nat.prime_two
  refine even_not_least 2 dvd_rfl ?_ ?_
  · intro N
    push Not at hone
    obtain ⟨N1, hN1⟩ := hone
    obtain ⟨n, hn, hk⟩ := h2 (N + N1)
    exact ⟨n, by omega, (h12 n hk).resolve_left (hN1 n (by omega))⟩
  · intro E hE hr
    have : E = 0 ∨ E = 1 := by omega
    rcases this with rfl | rfl
    · obtain ⟨n, _, hn⟩ := hr 0
      exact absurd hn (kOf_pos _ _).ne'
    · exact hone hr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362855_c2.main := by
  classical
  rintro ⟨B, hB⟩ h2
  refine ⟨?_, a_inj⟩
  have hex := recurs B hB
  have h1 : Nat.find hex = 1 := by
    have hr := Nat.find_spec hex
    have hlt := fun E (h : E < Nat.find hex) => Nat.find_min hex h
    by_contra hne
    have hpos : 0 < Nat.find hex := by
      obtain ⟨n, _, hn⟩ := hr 0
      rw [← hn]; exact kOf_pos _ _
    by_cases h : 2 ∣ Nat.find hex
    · exact even_not_least _ h hr hlt
    · obtain ⟨E, _, hE, hEr⟩ := h2 _ (by omega) h hr
      exact hlt E hE hEr
  have hr := Nat.find_spec hex
  rw [h1] at hr
  intro m hm
  refine occurs m hm fun N => ?_
  obtain ⟨n, hn, hk⟩ := hr N
  exact ⟨n, hn, by rw [hk]; exact one_dvd _⟩

end OMA.R_oeis_a362855_c2_R2
