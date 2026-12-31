import OMAStatements.S_oeis_a319248

-- Reduction oeis-a319248.R1 of A319248: Lesser of the pairs of twin primes in A001122.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a319248_R1

-- Count the twins p, p + 2 with p below N and p congruent to 11 modulo 24.
-- For r = p or p + 2 a failed order test gives a prime q dividing r - 1
-- for which 2 raised to n = (r - 1) / q is 1 modulo r.
-- The quadratic test rules out q = 2. Only the upper prime can fail at q = 3.
-- For q > 17 we handle n² ≤ |s| here by bounding prime factors of 2^(n/2) + 1.
-- The two estimates below only concern one member of a pair at a time.
-- The finite sieve_bound lemma combines them without assuming independence.

-- Ordinary twin primes in the necessary progression, without any order test.
def H1 : Prop :=
  {p : ℕ | p % 24 = 11 ∧ p.Prime ∧ (p + 2).Prime}.Infinite

-- Upper bounds for each of the six fixed odd primes through 17, on each side.
def H2 : Prop :=
  ∃ M : ℕ, ∀ N : ℕ,
    let s := ((Finset.range N).filter fun p => p % 24 = 11 ∧ p.Prime ∧ (p + 2).Prime)
    M ≤ s.card → ∀ a : ℕ, a = 0 ∨ a = 2 → ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 17 →
      4 * q * (q - 2) * (s.filter fun p => q ∣ p + a - 1 ∧
        (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1).card ≤ 5 * s.card

-- One-sided upper bounds for the other primes, restricted to long exponents.
def H3 : Prop :=
  ∃ M : ℕ, ∀ N : ℕ,
    let s := ((Finset.range N).filter fun p => p % 24 = 11 ∧ p.Prime ∧ (p + 2).Prime)
    M ≤ s.card → ∀ a : ℕ, a = 0 ∨ a = 2 →
      12 * (s.filter fun p => ∃ q ∈ (p + a - 1).primeFactors, 17 < q ∧
        s.card < ((p + a - 1) / q) ^ 2 ∧ (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1).card ≤ s.card

lemma two_ne {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have h := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  simpa using h

lemma half_ne {p : ℕ} (hp : p.Prime) (hm : p % 8 = 3 ∨ p % 8 = 5) :
    (2 : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := legendreSym.eq_pow p 2
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (by omega), if_neg (by omega), show p / 2 = (p - 1) / 2 by omega] at h
  push_cast at h
  intro he
  rw [he] at h
  apply two_ne (p := p) (by omega)
  linear_combination -h

lemma obstruction {p : ℕ} (hp : p.Prime) (hm : p % 8 = 3 ∨ p % 8 = 5)
    (h : ¬ IsPrimitiveRoot (2 : ZMod p) (p - 1)) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / q) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! hno
  apply h
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (ZMod.pow_card_sub_one_eq_one (two_ne (by omega)))
  intro q hq hdiv
  rcases eq_or_ne q 2 with rfl | hne
  · exact half_ne hp hm
  · exact hno q hq (by have := hq.two_le; omega) hdiv

open Finset

-- A large obstructing q forces an even exponent 2m. Its half-power is -1,
-- since raising +1 to q would contradict the quadratic character.
lemma half_witness {r q : ℕ} (hp : r.Prime) (hm : r % 8 = 3 ∨ r % 8 = 5)
    (hq : q.Prime) (h17 : 17 < q) (hd : q ∣ r - 1)
    (he : (2 : ZMod r) ^ ((r - 1) / q) = 1) :
    ∃ m : ℕ, (r - 1) / q = 2 * m ∧ 7 ≤ m ∧ 256 ≤ r ∧ r ∣ 2 ^ m + 1 := by
  let : Fact r.Prime := ⟨hp⟩
  have hmul := Nat.mul_div_cancel' hd
  have hodd := hq.odd_of_ne_two (by omega)
  have h19 : 19 ≤ q := by have := hq.eq_two_or_odd; omega
  obtain ⟨m, heven⟩ : Even ((r - 1) / q) := by
    rcases Nat.even_or_odd ((r - 1) / q) with h | h
    · exact h
    · have hx := hodd.mul h
      rw [hmul] at hx
      obtain ⟨j, hj⟩ := hx
      omega
  rw [← two_mul] at heven
  rw [heven] at he hmul
  have hhalf : (r - 1) / 2 = m * q := by
    have h : r - 1 = m * q * 2 := by rw [← hmul]; ring
    omega
  have hneg : (2 : ZMod r) ^ m = -1 := by
    rw [mul_comm 2 m, pow_mul] at he
    apply (sq_eq_one_iff.mp he).resolve_left
    intro h
    apply half_ne hp hm
    rw [hhalf, pow_mul, h, one_pow]
  have hdiv : r ∣ 2 ^ m + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hneg, neg_add_cancel]
  have hmin : 19 * (2 * m) ≤ r - 1 := hmul ▸ Nat.mul_le_mul_right _ h19
  have hi := Nat.le_of_dvd (by positivity) hdiv
  have hmpos := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd) hq.pos
  have h7 : 7 ≤ m := by
    by_contra! h
    have h6 := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 6 by omega)
    have hm1 : m ≤ 1 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm1
    omega
  exact ⟨m, heven, h7, by omega, hdiv⟩

-- The product of the large prime divisors divides 2^m+1, hence
-- there are at most m/8 of them.
lemma plus_factors (m : ℕ) :
    8 * ((2 ^ m + 1 : ℕ).primeFactors.filter fun p => 256 ≤ p).card ≤ m := by
  by_cases hm : m = 0
  · subst m
    have hnil : ((2 ^ 0 + 1 : ℕ).primeFactors.filter fun p => 256 ≤ p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hp, hbig⟩ := mem_filter.mp h
      have := Nat.le_of_dvd (by decide) (Nat.mem_primeFactors.mp hp).2.1
      omega
    rw [hnil, card_empty, mul_zero]
  let f := (2 ^ m + 1 : ℕ).primeFactors
  let s := f.filter fun p => 256 ≤ p
  have ht : 1 < (2 : ℕ) ^ m := one_lt_pow₀ (by decide) hm
  apply Nat.lt_succ_iff.mp
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ s, (2 : ℕ) ^ 8 := by rw [pow_mul, prod_const]
    _ ≤ ∏ p ∈ s, p := prod_le_prod' fun p hp => (mem_filter.mp hp).2
    _ ≤ ∏ p ∈ f, p := by
      apply Nat.le_of_dvd
      · exact prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
      · exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    _ ≤ 2 ^ m + 1 := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
    _ < 2 ^ (m + 1) := by rw [pow_succ]; omega

lemma plus_union (k : ℕ) (hk : 3 ≤ k) :
    48 * ((range (k + 1)).biUnion fun m =>
      (2 ^ m + 1 : ℕ).primeFactors.filter fun p => 256 ≤ p).card ≤ (2 * k) ^ 2 := by
  have h : 8 * ((range (k + 1)).biUnion fun m =>
      (2 ^ m + 1 : ℕ).primeFactors.filter fun p => 256 ≤ p).card ≤ ∑ m ∈ range (k + 1), m := by
    refine (Nat.mul_le_mul_left 8 Finset.card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    exact sum_le_sum fun m _ => plus_factors m
  rw [Finset.sum_range_id, Nat.add_sub_cancel] at h
  have hle := Nat.mul_div_le ((k + 1) * k) 2
  nlinarith [Nat.mul_le_mul_right k hk]

lemma short_bound (s : Finset ℕ) (a T : ℕ) (hp : ∀ p ∈ s, (p + a).Prime)
    (he : ∀ p ∈ s, ∃ m : ℕ, (2 * m) ^ 2 ≤ T ∧ 7 ≤ m ∧ 256 ≤ p + a ∧ p + a ∣ 2 ^ m + 1) :
    48 * s.card ≤ T := by
  let k := T.sqrt / 2
  have hmax : ∀ m : ℕ, (2 * m) ^ 2 ≤ T → m ≤ k := by
    intro m h
    rw [sq, ← Nat.le_sqrt] at h
    dsimp [k]
    omega
  rcases s.eq_empty_or_nonempty with h0 | ⟨p, hps⟩
  · simp [h0]
  have hk : 3 ≤ k := by
    obtain ⟨m, h, hm, _⟩ := he p hps
    exact le_trans (by omega) (hmax m h)
  have hT : (2 * k) ^ 2 ≤ T := by
    rw [sq, ← Nat.le_sqrt]
    exact Nat.mul_div_le _ _
  apply le_trans _ hT
  apply le_trans _ (plus_union k hk)
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn (fun r => r + a) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
  intro r hr
  obtain ⟨m, ht, _, hbig, hd⟩ := he r hr
  exact mem_biUnion.mpr ⟨m, mem_range.mpr (Nat.lt_succ_of_le (hmax m ht)),
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp r hr, hd, by positivity⟩, hbig⟩⟩

-- Increase the odd cutoff from t to t+2.  The weight comes from
-- 1 / (t (t+2)) = (1/t - 1/(t+2)) / 2.
lemma telescope_step {t u v w T : ℕ} (ht : 0 < t)
    (hu : 24 * t * u + 15 * T ≤ 5 * t * T) (hv : 4 * (t + 2) * t * v ≤ 5 * T)
    (hw : w ≤ u + v) : 24 * (t + 2) * w + 15 * T ≤ 5 * (t + 2) * T := by
  apply Nat.le_of_mul_le_mul_left _ ht
  have h₁ := Nat.mul_le_mul_left (t + 2) hu
  have h₂ := Nat.mul_le_mul_left 6 hv
  have h₃ := Nat.mul_le_mul_left (24 * t * (t + 2)) hw
  linarith only [h₁, h₂, h₃]

lemma small_factors (f : ℕ → Finset ℕ) (T k : ℕ)
    (h : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 2 * k + 3 → 4 * q * (q - 2) * (f q).card ≤ 5 * T) :
    24 * (2 * k + 3) * (((Icc 5 (2 * k + 3)).filter Nat.Prime).biUnion f).card + 15 * T ≤
      5 * (2 * k + 3) * T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = 2 * k + 3 + 2 by omega] at h ⊢
    let last := if (2 * k + 3 + 2).Prime then f (2 * k + 3 + 2) else ∅
    have hu := ih (fun q hq h5 hm => h q hq h5 (by omega))
    have hv : 4 * (2 * k + 3 + 2) * (2 * k + 3) * last.card ≤ 5 * T := by
      dsimp [last]
      split
      · rename_i hp
        simpa using h _ hp (by omega) le_rfl
      · simp
    refine telescope_step (by omega) hu hv ?_
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p hp
    obtain ⟨q, hq, hf⟩ := mem_biUnion.mp hp
    obtain ⟨hq, hprime⟩ := mem_filter.mp hq
    obtain ⟨h5, htop⟩ := mem_Icc.mp hq
    by_cases hlow : q ≤ 2 * k + 3
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨h5, hlow⟩, hprime⟩, hf⟩)
    · have hj := hprime.eq_two_or_odd
      have he : q = 2 * k + 3 + 2 := by omega
      subst he
      exact mem_union_right _ (by simpa [last, hprime] using hf)

-- In units of |s| / 816, the bounds for q from 5 to 17, the long tail
-- and the short tail are respectively 140, 68 and 17. The cubic test
-- contributes 68c with c = 0 on the lower side and c = 5 on the upper.
lemma side_bound (s b : Finset ℕ) (a c : ℕ)
    (hs : b ⊆ s)
    (hf : ∀ p ∈ b, ¬ IsPrimitiveRoot (2 : ZMod (p + a)) (p + a - 1))
    (hp : ∀ p ∈ s, (p + a).Prime)
    (hm : ∀ p ∈ s, (p + a) % 8 = 3 ∨ (p + a) % 8 = 5)
    (hc : 12 * (s.filter fun p => 3 ∣ p + a - 1 ∧
      (2 : ZMod (p + a)) ^ ((p + a - 1) / 3) = 1).card ≤ c * s.card)
    (hl : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 17 →
      4 * q * (q - 2) * (s.filter fun p => q ∣ p + a - 1 ∧
        (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1).card ≤ 5 * s.card)
    (ht : 12 * (s.filter fun p => ∃ q ∈ (p + a - 1).primeFactors, 17 < q ∧
      s.card < ((p + a - 1) / q) ^ 2 ∧ (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1).card ≤ s.card) :
    816 * b.card ≤ (225 + 68 * c) * s.card := by
  let f : ℕ → Finset ℕ := fun q =>
    (s.filter fun p => q ∣ p + a - 1 ∧ (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1)
  let small := ((Icc 5 17).filter Nat.Prime).biUnion f
  let tail := (s.filter fun p => ∃ q ∈ (p + a - 1).primeFactors, 17 < q ∧
      s.card < ((p + a - 1) / q) ^ 2 ∧ (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1)
  let short := s.filter fun p => ∃ q ∈ (p + a - 1).primeFactors, 17 < q ∧
    ((p + a - 1) / q) ^ 2 ≤ s.card ∧ (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1
  have hsmall : 408 * small.card + 15 * s.card ≤ 85 * s.card := small_factors f s.card 7 hl
  change 12 * (f 3).card ≤ c * s.card at hc
  change 12 * tail.card ≤ s.card at ht
  have hshort : 48 * short.card ≤ s.card := by
    refine short_bound short a s.card (fun p h => hp p (mem_filter.mp h).1) ?_
    intro p h
    obtain ⟨hs', q, hmem, h17, hle, he⟩ := mem_filter.mp h
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    obtain ⟨m, heq, h7, hbig, hd'⟩ := half_witness (hp p hs') (hm p hs') hq h17 hd he
    rw [heq] at hle
    exact ⟨m, hle, h7, hbig, hd'⟩
  have cover : b ⊆ f 3 ∪ (small ∪ (tail ∪ short)) := by
    intro p hpb
    have hps := hs hpb
    obtain ⟨q, hq, h3, hd, he⟩ := obstruction (hp p hps) (hm p hps) (hf p hpb)
    have hpf : p ∈ f q := mem_filter.mpr ⟨hps, hd, he⟩
    rcases eq_or_ne q 3 with h | h
    · subst q
      exact mem_union_left _ hpf
    apply mem_union_right
    by_cases h17 : q ≤ 17
    · have h5 : 5 ≤ q := by have := hq.eq_two_or_odd; omega
      exact mem_union_left _ (mem_biUnion.mpr
        ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨h5, h17⟩, hq⟩, hpf⟩)
    apply mem_union_right
    have hpos : 0 < p + a - 1 := Nat.sub_pos_of_lt (hp p hps).one_lt
    by_cases hlong : s.card < ((p + a - 1) / q) ^ 2
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hps, q, Nat.mem_primeFactors.mpr ⟨hq, hd, hpos.ne'⟩, by omega, hlong, he⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨hps, q, Nat.mem_primeFactors.mpr ⟨hq, hd, hpos.ne'⟩, by omega, le_of_not_gt hlong, he⟩)
  have hu := (card_le_card cover).trans (card_union_le _ _)
  have hv := card_union_le small (tail ∪ short)
  have hw := card_union_le tail short
  linarith only [hu, hv, hw, hc, hsmall, ht, hshort]

lemma many {P : ℕ → Prop} [DecidablePred P] (hi : {p | P p}.Infinite) (m : ℕ) :
    ∃ N, m ≤ ((range N).filter P).card := by
  obtain ⟨u, hu, hcard⟩ := hi.exists_subset_card_eq m
  obtain ⟨N, hN⟩ := exists_nat_subset_range u
  refine ⟨N, hcard ▸ ?_⟩
  exact card_le_card fun p hp => mem_filter.mpr ⟨hN hp, hu hp⟩

-- If the two marginal estimates hold on a finite set of eligible twins,
-- there are at least (13/408) * |s| survivors.
lemma sieve_bound (s g : Finset ℕ)
    (he : ∀ p ∈ s, p % 24 = 11 ∧ p.Prime ∧ (p + 2).Prime)
    (hl : ∀ a : ℕ, a = 0 ∨ a = 2 → ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 17 →
      4 * q * (q - 2) * (s.filter fun p => q ∣ p + a - 1 ∧
        (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1).card ≤ 5 * s.card)
    (ht : ∀ a : ℕ, a = 0 ∨ a = 2 →
      12 * (s.filter fun p => ∃ q ∈ (p + a - 1).primeFactors, 17 < q ∧
        s.card < ((p + a - 1) / q) ^ 2 ∧ (2 : ZMod (p + a)) ^ ((p + a - 1) / q) = 1).card ≤ s.card)
    (hg : ∀ p ∈ s, IsPrimitiveRoot (2 : ZMod p) (p - 1) →
      IsPrimitiveRoot (2 : ZMod (p + 2)) (p + 2 - 1) → p ∈ g) :
    26 * s.card ≤ 816 * g.card := by
  classical
  let L := s.filter fun p => ¬ IsPrimitiveRoot (2 : ZMod p) (p - 1)
  let R := s.filter fun p => ¬ IsPrimitiveRoot (2 : ZMod (p + 2)) (p + 2 - 1)
  have hL : 816 * L.card ≤ (225 + 68 * 0) * s.card := by
    refine side_bound s L 0 0 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
      (fun p h => (he p h).2.1) ?_ ?_ ?_ (ht 0 (Or.inl rfl))
    · intro p h
      have := (he p h).1
      omega
    · have hnil : (s.filter fun p => 3 ∣ p + 0 - 1 ∧
          (2 : ZMod (p + 0)) ^ ((p + 0 - 1) / 3) = 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p h
        obtain ⟨hs, hd, _⟩ := mem_filter.mp h
        have := (he p hs).1
        omega
      rw [hnil, card_empty, mul_zero, zero_mul]
    · exact fun q hq h5 h17 => hl 0 (Or.inl rfl) q hq (by omega) h17
  have hR : 816 * R.card ≤ (225 + 68 * 5) * s.card := by
    refine side_bound s R 2 5 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
      (fun p h => (he p h).2.2) ?_ ?_ ?_ (ht 2 (Or.inr rfl))
    · intro p h
      have := (he p h).1
      omega
    · exact hl 2 (Or.inr rfl) 3 Nat.prime_three le_rfl (by decide)
    · exact fun q hq h5 h17 => hl 2 (Or.inr rfl) q hq (by omega) h17
  have hsub : s ⊆ g ∪ (L ∪ R) := by
    intro p hp
    by_cases h₁ : IsPrimitiveRoot (2 : ZMod p) (p - 1)
    · by_cases h₂ : IsPrimitiveRoot (2 : ZMod (p + 2)) (p + 2 - 1)
      · exact mem_union_left _ (hg p hp h₁ h₂)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, h₂⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, h₁⟩))
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hunion := card_union_le L R
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a319248.main := by
  intro hi hl ht
  obtain ⟨A, hl⟩ := hl
  obtain ⟨B, ht⟩ := ht
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨N, hN⟩ := many (P := fun p => p % 24 = 11 ∧ p.Prime ∧ (p + 2).Prime) hi
    (A + B + 816 * (m + 1) + 1)
  let s := ((Finset.range N).filter fun p => p % 24 = 11 ∧ p.Prime ∧ (p + 2).Prime)
  change A + B + 816 * (m + 1) + 1 ≤ s.card at hN
  have he : ∀ p ∈ s, p % 24 = 11 ∧ p.Prime ∧ (p + 2).Prime := fun _ h => (mem_filter.mp h).2
  by_contra hnone
  have hb := sieve_bound s (range (m + 1)) he
    (hl N (show A ≤ s.card by omega)) (ht N (show B ≤ s.card by omega)) (by
      intro p hp h₁ h₂
      apply mem_range.mpr
      by_contra! hpm
      exact hnone ⟨p, ⟨⟨(he p hp).2.1, h₁⟩, ⟨(he p hp).2.2, h₂⟩⟩, by omega⟩)
  rw [card_range] at hb
  omega

end OMA.R_oeis_a319248_R1
