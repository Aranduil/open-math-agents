import OMAStatements.S_oeis_a220813

-- Reduction oeis-a220813.R1 of A220813: The elements of the set P3 in ascending order.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a220813_R1

open OMA.S_oeis_a220813

-- Use candidates n equal to 5 mod 6 with every prime factor of n-1 in P3.
-- R(k,X) counts candidates up to X whose least prime factor exceeds n^(1/k).
-- A separate cofinal sequence of cutoffs is allowed at each doubling of k.
-- The additive error can grow proportionally to k.
def H1 : Prop :=
  ∃ C : ℕ, ∀ i Y : ℕ, ∃ X : ℕ, Y ≤ X ∧ ∀ s : Finset ℕ,
    (∀ n : ℕ, n ∈ s ↔ n ≤ X ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q) →
      (s.filter fun n => n < n.minFac ^ (5 * 2 ^ (i+1))).card ≤
        3 * (s.filter fun n => n < n.minFac ^ (5 * 2 ^ i)).card + C * 2 ^ i

-- At most half the fifth-root survivors are lost at the cube-root cutoff,
-- up to a bounded error. Neither sieve requires primality.
def H2 : Prop :=
  ∃ C : ℕ, ∀ (X : ℕ) (s : Finset ℕ),
    (∀ n : ℕ, n ∈ s ↔ n ≤ X ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q) →
    (s.filter fun n => n < n.minFac ^ 5).card ≤
      2 * (s.filter fun n => n < n.minFac ^ 3).card + C

-- At arbitrarily large cutoffs, bound the mean number of prime divisors
-- equal to 1 mod 3 in the middle third of the logarithmic scale.
-- Any fixed saving below one half suffices, with bounded total error.
def H3 : Prop :=
  ∃ D C : ℕ, ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧ ∀ s : Finset ℕ,
    (∀ n : ℕ, n ∈ s ↔ n ≤ X ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q) →
    (2 * D + 1) * (∑ n ∈ s.filter (fun n => n < n.minFac ^ 5),
      (n.primeFactors.filter fun p => p % 3 = 1 ∧ n < p ^ 3 ∧ p ^ 3 < n ^ 2).card) ≤
      D * (s.filter fun n => n < n.minFac ^ 5).card + C

lemma p3_prod {a b : ℕ}
    (ha : ∀ q : ℕ, q.Prime → q ∣ a → InP3 q)
    (hb : ∀ q : ℕ, q.Prime → q ∣ b → InP3 q)
    (hlt : 3 < a * b + 1) (hp : (a * b + 1).Prime) : InP3 (a * b + 1) := by
  refine InP3.prime hp (by omega) ?_
  intro q hq hd
  rw [Nat.add_sub_cancel] at hd
  exact (hq.dvd_mul.mp hd).elim (ha q hq) (hb q hq)

lemma p3_five : InP3 5 := by
  have ha : ∀ q : ℕ, q.Prime → q ∣ 2 → InP3 q := by
    intro q hq hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    exact InP3.two
  exact p3_prod ha ha (by decide) (by norm_num)

-- A composite that passes the cube-root test is a balanced semiprime.
lemma rough_factor {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (h : n < n.minFac ^ 3) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a * b = n ∧ b < a ^ 2 := by
  obtain ⟨b, hb⟩ := Nat.minFac_dvd n
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have h2 := hp.two_le
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hle : n.minFac ≤ b := by
    rw [pow_two] at hsq
    exact Nat.le_of_mul_le_mul_left (hsq.trans hb.le) hp.pos
  have hlt : b < n.minFac ^ 2 := by
    suffices n.minFac * b < n.minFac * n.minFac ^ 2 from Nat.lt_of_mul_lt_mul_left this
    calc n.minFac * b = n := hb.symm
         _ < n.minFac ^ 3 := h
         _ = n.minFac * n.minFac ^ 2 := by ring
  refine ⟨n.minFac, b, hp, ?_, hle, hb.symm, hlt⟩
  by_contra hnb
  have hmin : n.minFac ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show b ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd b).trans (by exact ⟨n.minFac, hb.trans (Nat.mul_comm _ _)⟩))
  have : n.minFac ^ 2 ≤ b :=
    (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hnb)
  exact (not_lt.mpr this) hlt

-- The two exponents provide a square grid of distinct predecessors.
lemma grid_injective : Function.Injective (fun r : ℕ × ℕ => 4 ^ (r.1+1) * 25 ^ r.2 + 1) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change 4 ^ (a+1) * 25 ^ b + 1 = 4 ^ (c+1) * 25 ^ d + 1 at h
  have he := Nat.add_right_cancel h
  have hcop : ∀ i j : ℕ, (4 ^ i).Coprime (25 ^ j) :=
    fun i j => ((by decide : Nat.Coprime 4 25).pow_left i).pow_right j
  have hl : 4 ^ (a+1) ≤ 4 ^ (c+1) :=
    Nat.le_of_dvd (by positivity) ((hcop _ d).dvd_of_dvd_mul_right ⟨25 ^ b, he.symm⟩)
  have hr : 4 ^ (c+1) ≤ 4 ^ (a+1) :=
    Nat.le_of_dvd (by positivity) ((hcop _ b).dvd_of_dvd_mul_right ⟨25 ^ d, he⟩)
  have hpow := Nat.le_antisymm hl hr
  have hac : a = c := Nat.add_right_cancel (Nat.pow_right_injective (by decide : 2 ≤ 4) hpow)
  subst c
  have hbd : b = d := Nat.pow_right_injective (by decide : 2 ≤ 25)
    (Nat.eq_of_mul_eq_mul_left (by positivity) he)
  subst d
  rfl

lemma grid_residue (a b : ℕ) : (4 ^ (a+1) * 25 ^ b + 1) % 6 = 5 := by
  have h4 : 4 ^ (a+1) ≡ 4 [MOD 6] := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [pow_succ]
      exact (ih.mul_right 4).trans (by decide)
  have h5 : 25 ^ b ≡ 1 [MOD 6] := by
    simpa only [one_pow] using (show 25 ≡ 1 [MOD 6] by decide).pow b
  exact (h4.mul h5).add_right 1

lemma grid_smooth (a b : ℕ) :
    ∀ q : ℕ, q.Prime → q ∣ 4 ^ (a+1) * 25 ^ b → InP3 q := by
  intro q hq hd
  rcases hq.dvd_mul.mp hd with h | h
  · have h4 : q ∣ 2 ^ 2 := hq.dvd_of_dvd_pow h
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h4)]
    exact InP3.two
  · have h25 : q ∣ 5 ^ 2 := hq.dvd_of_dvd_pow h
    rw [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h25)]
    exact p3_five

lemma grid_bound {t a b : ℕ} (ha : a < t) (hb : b < t) :
    4 ^ (a+1) * 25 ^ b + 1 ≤ 100 ^ t := by
  have hle : 4 ^ (a+1) * 25 ^ (b+1) ≤ 100 ^ t := by
    calc
      _ ≤ 4 ^ t * 25 ^ t := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)
      _ = _ := by rw [← mul_pow, show (4 : ℕ) * 25 = 100 by decide]
  rw [pow_succ 25, ← mul_assoc] at hle
  have : 0 < 4 ^ (a+1) * 25 ^ b := by positivity
  omega

-- At the initial cutoff every grid point survives.
lemma grid_count (t : ℕ) (s : Finset ℕ)
    (hs : ∀ n : ℕ, n ∈ s ↔ n ≤ 100 ^ t ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q) :
    t * t ≤ (s.filter fun n => n < n.minFac ^ (5 * t)).card := by
  have hf : ((Finset.range t) ×ˢ (Finset.range t)).card = t * t := by simp
  rw [← hf]
  apply Finset.card_le_card_of_injOn (fun r : ℕ × ℕ => 4 ^ (r.1+1) * 25 ^ r.2 + 1)
    _ grid_injective.injOn
  rintro ⟨a,b⟩ hr
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hr
  let n := 4 ^ (a+1) * 25 ^ b + 1
  have hm : n % 6 = 5 := grid_residue a b
  have hu : n ≤ 100 ^ t := grid_bound (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have ho : n.minFac ≠ 2 := fun h => by
    have := (Nat.minFac_eq_two_iff n).mp h
    omega
  have ht : 0 < t := Nat.zero_lt_of_lt (Finset.mem_range.mp ha)
  refine Finset.mem_filter.mpr ⟨(hs n).mpr ⟨hu, hm, ?_⟩, ?_⟩
  · simpa only [n, Nat.add_sub_cancel] using grid_smooth a b
  · calc
      n ≤ 100 ^ t := hu
      _ < (3 ^ 5) ^ t := Nat.pow_lt_pow_left (by decide) ht.ne'
      _ = 3 ^ (5*t) := (Nat.pow_mul _ _ _).symm
      _ ≤ n.minFac ^ (5*t) := Nat.pow_le_pow_left (by omega) _

-- One of the two primes is 1 mod 3. It may be the larger one.
lemma middle_witness {n : ℕ} (hm : n % 6 = 5) (hc : ¬ n.Prime)
    (h : n < n.minFac ^ 3) :
    ∃ p ∈ n.primeFactors, p % 3 = 1 ∧ n < p ^ 3 ∧ p ^ 3 < n ^ 2 := by
  obtain ⟨a,b,ha,hb,hab,he,hb2⟩ := rough_factor (by omega : 2 ≤ n) hc h
  have hor : a % 3 = 1 ∨ b % 3 = 1 := by
    have hm3 : a * b % 3 = 2 := by rw [he]; omega
    rw [Nat.mul_mod] at hm3
    have table : ∀ u v : Fin 3, u.val * v.val % 3 = 2 → u.val = 1 ∨ v.val = 1 := by decide
    exact table ⟨a % 3, Nat.mod_lt _ (by decide)⟩ ⟨b % 3, Nat.mod_lt _ (by decide)⟩ hm3
  have hla : n < a ^ 3 := calc
    n = a * b := he.symm
    _ < a * a ^ 2 := Nat.mul_lt_mul_of_pos_left hb2 ha.pos
    _ = a ^ 3 := by ring
  have hub : b ^ 3 < n ^ 2 := calc
    b ^ 3 = b * b ^ 2 := by ring
    _ < a ^ 2 * b ^ 2 := Nat.mul_lt_mul_of_pos_right hb2 (pow_pos hb.pos _)
    _ = n ^ 2 := by rw [← mul_pow, he]
  rcases hor with h1 | h1
  · exact ⟨a, Nat.mem_primeFactors.mpr ⟨ha, ⟨b, he.symm⟩, by omega⟩, h1,
      hla, lt_of_le_of_lt (Nat.pow_le_pow_left hab 3) hub⟩
  · exact ⟨b, Nat.mem_primeFactors.mpr ⟨hb, ⟨a, he.symm.trans (Nat.mul_comm a b)⟩,
      by omega⟩, h1, lt_of_lt_of_le hla (Nat.pow_le_pow_left hab 3), hub⟩

-- Count incidences over the larger fifth-root sifted set. For example,
-- 665 = 5 * 7 * 19 contributes 19 but fails the cube-root test.
lemma middle_count (s : Finset ℕ) (hs : ∀ n ∈ s, n % 6 = 5) :
    ((s.filter fun n => n < n.minFac ^ 3).filter fun n => ¬ n.Prime).card ≤
    ∑ n ∈ s.filter (fun n => n < n.minFac ^ 5),
      (n.primeFactors.filter fun p => p % 3 = 1 ∧ n < p ^ 3 ∧ p ^ 3 < n ^ 2).card := by
  let c := ((s.filter fun n => n < n.minFac ^ 3).filter fun n => ¬ n.Prime)
  let f := fun n : ℕ =>
    (n.primeFactors.filter fun p => p % 3 = 1 ∧ n < p ^ 3 ∧ p ^ 3 < n ^ 2).card
  have hsub : c ⊆ s.filter (fun n => n < n.minFac ^ 5) := by
    intro n hn
    obtain ⟨hn', _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hns, h3⟩ := Finset.mem_filter.mp hn'
    have hm := hs n hns
    have hpos := (Nat.minFac_prime (show n ≠ 1 by omega)).pos
    exact Finset.mem_filter.mpr ⟨hns, h3.trans_le (Nat.pow_le_pow_right hpos (by decide))⟩
  calc
    c.card = ∑ _n ∈ c, 1 := by simp
    _ ≤ ∑ n ∈ c, f n := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn', hnp⟩ := Finset.mem_filter.mp hn
      obtain ⟨hns, h3⟩ := Finset.mem_filter.mp hn'
      obtain ⟨p, hp, hd⟩ := middle_witness (hs n hns) hnp h3
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hd⟩⟩
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

lemma grid_beats_loss (B : ℕ) :
    ∃ j : ℕ, 3 ^ j * B < 2 ^ j * 2 ^ j := by
  refine ⟨3 * B, ?_⟩
  calc
    _ < 3 ^ (3*B) * 2 ^ B := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
    _ = (3 ^ 3 * 2) ^ B := by rw [mul_pow, Nat.pow_mul]
    _ ≤ (2 ^ 3 * 2 ^ 3) ^ B := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow, Nat.pow_mul]

-- Writing r = R(5,X), z = R(3,X) and m for the incidence count,
-- a bound b on the prime count gives z <= b + m. Eliminate z and m.
lemma compare_counts (r z m b d c e : ℕ)
    (hs : r ≤ 2 * z + c) (hz : z ≤ b + m)
    (hm : (2 * d + 1) * m ≤ d * r + e) :
    r ≤ (2 * d + 1) * (2 * b + c) + 2 * e := by
  have h : r ≤ (2 * b + c) + 2 * m := by omega
  have ht := Nat.mul_le_mul_left (2 * d + 1) h
  nlinarith only [ht, hm]

lemma prefixes (X : ℕ) :
    ∃ s : Finset ℕ, ∀ n : ℕ, n ∈ s ↔ n ≤ X ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q := by
  classical
  refine ⟨(Finset.range (X + 1)).filter fun n =>
    n % 6 = 5 ∧ ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q, ?_⟩
  intro n
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

-- A comparison at a later cutoff also bounds all earlier counts.
lemma prefix_le {X Y k : ℕ} {s t : Finset ℕ} (hle : X ≤ Y)
    (hs : ∀ n : ℕ, n ∈ s ↔ n ≤ X ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q)
    (ht : ∀ n : ℕ, n ∈ t ↔ n ≤ Y ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q) :
    (s.filter fun n => n < n.minFac ^ k).card ≤
      (t.filter fun n => n < n.minFac ^ k).card := by
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hmem, hr⟩ := Finset.mem_filter.mp hn
  obtain ⟨hu,hm⟩ := (hs n).mp hmem
  exact Finset.mem_filter.mpr ⟨(ht n).mpr ⟨hu.trans hle, hm⟩, hr⟩

-- If R(5,X) were bounded by B, monotonicity and the cofinal comparisons
-- would bound R(5*2^j,X) by 3^j*(B+C) uniformly in X. At X=100^(2^j)
-- the grid already contributes 4^j candidates, contradicting that bound.
lemma rough_mass (h1 : H1) (B : ℕ) :
    ∃ (X : ℕ) (s : Finset ℕ), (∀ n : ℕ, n ∈ s ↔ n ≤ X ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q) ∧
      B < (s.filter fun n => n < n.minFac ^ 5).card := by
  obtain ⟨C, hC⟩ := h1
  by_contra! hbound
  have hiter : ∀ (j X : ℕ) (s : Finset ℕ),
      (∀ n : ℕ, n ∈ s ↔ n ≤ X ∧ n % 6 = 5 ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → InP3 q) →
      (s.filter fun n => n < n.minFac ^ (5 * 2 ^ j)).card + C * 2 ^ j ≤ 3 ^ j * (B + C) := by
    intro j
    induction j with
    | zero =>
      intro X s hs
      simpa using Nat.add_le_add_right (hbound X s hs) C
    | succ j ih =>
      intro X s hs
      obtain ⟨Y, hXY, hY⟩ := hC j X
      obtain ⟨t, ht⟩ := prefixes Y
      calc
        _ ≤ (t.filter fun n => n < n.minFac ^ (5 * 2 ^ (j+1))).card + C * 2 ^ (j+1) :=
          Nat.add_le_add_right (prefix_le hXY hs ht) _
        _ ≤ 3 * (t.filter fun n => n < n.minFac ^ (5 * 2 ^ j)).card +
            C * 2 ^ j + C * 2 ^ (j+1) := Nat.add_le_add_right (hY t ht) _
        _ = 3 * ((t.filter fun n => n < n.minFac ^ (5 * 2 ^ j)).card +
            C * 2 ^ j) := by rw [pow_succ 2 j]; ring
        _ ≤ 3 * (3 ^ j * (B + C)) := Nat.mul_le_mul_left _ (ih Y t ht)
        _ = _ := by rw [pow_succ 3 j]; ring
  obtain ⟨j, hj⟩ := grid_beats_loss (B + C)
  obtain ⟨s, hs⟩ := prefixes (100 ^ (2 ^ j))
  have hg := grid_count (2 ^ j) s hs
  exact (not_le_of_gt hj) (hg.trans ((Nat.le_add_right _ _).trans (hiter j _ s hs)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a220813.main := by
  rintro h1 ⟨C, hC⟩ ⟨D, E, hE⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨Y, t, ht, hlarge⟩ := rough_mass h1 ((2 * D + 1) * (2 * (B + 1) + C) + 2 * E)
  obtain ⟨X, hle, hM⟩ := hE Y
  obtain ⟨s, hs⟩ := prefixes X
  have hbig := hlarge.trans_le (prefix_le hle ht hs)
  by_contra! hno
  have hcount : ((s.filter fun n => n < n.minFac ^ 3).filter Nat.Prime).card ≤ B+1 := by
    have hsub : ((s.filter fun n => n < n.minFac ^ 3).filter Nat.Prime) ⊆
        Finset.range (B+1) := by
      intro n hn
      obtain ⟨hn',hp⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hm, hpred⟩ := (hs n).mp (Finset.mem_filter.mp hn').1
      have hn3 : n ≠ 3 := by omega
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hno n (InP3.prime hp hn3 hpred)))
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hmiddle := middle_count s (fun n hn => ((hs n).mp hn).2.1)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := s.filter fun n => n < n.minFac ^ 3) Nat.Prime
  exact (not_le_of_gt hbig) (compare_counts _ _ _ (B+1) D C E (hC X s hs)
    (hsplit.symm.le.trans (Nat.add_le_add hcount hmiddle)) (hM s hs))

end OMA.R_oeis_a220813_R1
