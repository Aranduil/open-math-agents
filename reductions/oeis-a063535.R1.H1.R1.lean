import OMAReductions.R_oeis_a063535_R1

-- Reduction oeis-a063535.R1.H1.R1 of step oeis-a063535.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a063535_R1_H1_R1

/-
A short interval split by least prime factor.

For the initial range we certify a chain of 4398 prime witnesses. One gcd
with a factorial per block certifies all primality claims in that block.
The chain covers every integer from 1000000 through 16779252.

Above 2^24 take the interval (p,x] of length h = floor(sqrt(2p-1)).
Put z = floor(x^(1/4)), y = floor(x^(1/8)), M = primorial y.
The normalizing count V = h * phi(M) / M is the exact mean over a period.
The strict lower estimate of 95 percent of V for the count coprime to M
is proved here when h spans at least 20 periods. H1 is needed only otherwise.

Each surviving composite has a least factor r above y. For r at most z
the cofactor has no prime factor below r. For r above z only products of
two or three primes are possible. Order factors with repetitions. A pair
with first factor above sqrt p must be a square and there is at most one.
We bound the three losses separately by 55, 33 and 7 percent of V.
These estimates are hypotheses. Their sum leaves a prime by strictness.
All counts use integer arithmetic, including at the two root cutoffs.
-/

/-- Lower sieve estimate for numbers free of prime divisors through the eighth root.
    Complete periods settle the complementary case. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 ^ 24 ≤ p →
    let h := Nat.sqrt (2*p - 1)
    let x := p + h
    let z := x.sqrt.sqrt
    let M := primorial z.sqrt
    h < 20 * M →
    95 * (h * M.totient) < 100 * M * ((Finset.Ioc p x).filter M.Coprime).card

/-- Upper sieve estimate for the quotient intervals indexed by medium least factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 ^ 24 ≤ p →
    let h := Nat.sqrt (2*p - 1)
    let x := p + h
    let z := x.sqrt.sqrt
    let M := primorial z.sqrt
    100 * M * (∑ r ∈ (Finset.Ioc z.sqrt z).filter Nat.Prime,
      ((Finset.Ioc (p/r) (x/r)).filter fun m => r ≤ m.minFac).card) ≤
    55 * (h * M.totient)

/-- A sum of prime-counting increments over primes between the fourth root and sqrt p.
    The extra unit covers the only possible prime square. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2 ^ 24 ≤ p →
    let h := Nat.sqrt (2*p - 1)
    let x := p + h
    let z := x.sqrt.sqrt
    let M := primorial z.sqrt
    100 * M * ((∑ r ∈ (Finset.Ioc z p.sqrt).filter Nat.Prime,
      (Nat.primeCounting (x/r) - Nat.primeCounting (p/r))) + 1) ≤
    33 * (h * M.totient)

/-- Upper estimate for ordered triple products above the fourth-root cutoff.
    The inner two factors may coincide, as may the first two. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 2 ^ 24 ≤ p →
    let h := Nat.sqrt (2*p - 1)
    let x := p + h
    let z := x.sqrt.sqrt
    let M := primorial z.sqrt
    100 * M * (∑ r ∈ (Finset.Ioc z x.sqrt).filter Nat.Prime,
      ∑ t ∈ (Finset.Icc r (x/r).sqrt).filter Nat.Prime,
        ((Finset.Ioc (p/r/t) (x/r/t)).filter fun u => t ≤ u ∧ u.Prime).card) ≤
    7 * (h * M.totient)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/proofs/oeis-a063535.R1.H2.lean#L77-L86 (via LTS Wiki)
lemma nth_succ_le {k c : ℕ} (hc : c.Prime) (h : Nat.nth Nat.Prime k < c) :
    Nat.nth Nat.Prime (k + 1) ≤ c := by
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime c) = c := Nat.nth_count hc
  have hsm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hk : k < Nat.count Nat.Prime c := by
    rw [← hsm.lt_iff_lt, h1]
    exact h
  calc Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime c) :=
        hsm.monotone (by omega)
    _ = c := h1

lemma of_witness {k c : ℕ} (hc : c.Prime) (h : Nat.nth Nat.Prime k < c)
    (hu : c ≤ Nat.nth Nat.Prime k + Nat.sqrt (2 * Nat.nth Nat.Prime k - 1)) :
    (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k := by
  have hle := nth_succ_le hc h
  have hp := (Nat.prime_nth_prime k).pos
  have hgap : Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k ≤
      Nat.sqrt (2 * Nat.nth Nat.Prime k - 1) := by omega
  have hsq := Nat.le_sqrt.mp hgap
  rw [sq]
  omega

lemma small_factor {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    ∃ r m : ℕ, r.Prime ∧ r = n.minFac ∧ n = r * m ∧ r ≤ m ∧ r ≤ m.minFac := by
  let r := n.minFac
  let m := n / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have he : r * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hle : r ≤ m := Nat.minFac_le_div (by omega) hc
  have hp : m.minFac.Prime := Nat.minFac_prime (by have := hr.two_le; omega)
  exact ⟨r, m, hr, rfl, he.symm, hle, Nat.minFac_le_of_dvd hp.two_le
    ((Nat.minFac_dvd m).trans (he ▸ dvd_mul_left m r : m ∣ n))⟩

lemma quarter (n z : ℕ) (hz : n ≤ z) (hr : z.sqrt.sqrt < n.minFac)
    (hn : 1 < n) (hc : ¬n.Prime) :
    ∃ r m : ℕ, r.Prime ∧ z.sqrt.sqrt < r ∧ n = r*m ∧ r ≤ m ∧
      (m.Prime ∨ ∃ t u : ℕ, t.Prime ∧ u.Prime ∧ r ≤ t ∧ t ≤ u ∧ m = t*u) := by
  obtain ⟨r,m,hp,rfl,he,hm,hs⟩ := small_factor hn hc
  refine ⟨_, m, hp, hr, he, hm, ?_⟩
  by_cases hm' : m.Prime
  · exact Or.inl hm'
  obtain ⟨t,u,ht,rfl,heu,htu,hmu⟩ := small_factor (by have := hp.two_le; omega) hm'
  right
  refine ⟨_, u, ht, ?_, hs, htu, heu⟩
  by_contra hu
  have hu2 := Nat.minFac_sq_le_self (by have := ht.two_le; omega) hu
  have hpart : n.minFac * n.minFac ≤ u := by
    rw [sq] at hu2
    exact (Nat.mul_le_mul (hs.trans hmu) (hs.trans hmu)).trans hu2
  have hbad : n.minFac ≤ z.sqrt.sqrt := by
    rw [Nat.le_sqrt, Nat.le_sqrt]
    calc
      _ ≤ (n.minFac * m.minFac) * u :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hpart
      _ = n := by rw [Nat.mul_assoc, ← heu, ← he]
      _ ≤ z := hz
  omega

lemma pair_count (A : Finset ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ)
    (cover : ∀ n ∈ S, ∃ r ∈ A, ∃ m ∈ B r, r*m = n) :
    S.card ≤ ∑ r ∈ A, (B r).card := by
  calc
    _ ≤ (A.biUnion fun r => (B r).image (r * ·)).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨r,hr,m,hm,he⟩ := cover n hn
      exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨m,hm,he⟩⟩
    _ ≤ _ := (Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

lemma in_factors {p x r m : ℕ} (hr : 0 < r) (h : r ≤ m)
    (hp : p < r*m) (hx : r*m ≤ x) :
    r ≤ x.sqrt ∧ m ∈ Finset.Ioc (p/r) (x/r) := by
  refine ⟨Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ h).trans hx), Finset.mem_Ioc.mpr ⟨?_,?_⟩⟩
  · exact (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [mul_comm])
  · exact (Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm])

lemma avoid {n y : ℕ} (hn : 1 < n) (h : (primorial y).Coprime n) : y < n.minFac := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  by_contra! hy
  have hd := Nat.dvd_gcd (hp.dvd_primorial_iff.mpr hy) (Nat.minFac_dvd n)
  rw [h.gcd_eq_one] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

lemma coprime_split (m a b c : ℕ) (h : a ≤ b) (h' : b ≤ c) :
    ((Finset.Ico a c).filter m.Coprime).card =
      ((Finset.Ico a b).filter m.Coprime).card + ((Finset.Ico b c).filter m.Coprime).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h h', Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.Ico_disjoint_Ico_consecutive a b c))]

lemma one_period (m a : ℕ) :
    ((Finset.Ico a (a+m)).filter m.Coprime).card = m.totient := by
  induction a with
  | zero => rw [zero_add, Nat.Ico_zero_eq_range, Nat.totient_eq_card_coprime]
  | succ a ih =>
    have hl := coprime_split m a (a+1) (a+m+1) (by omega) (by omega)
    have hr := coprime_split m a (a+m) (a+m+1) (by omega) (by omega)
    rw [Nat.Ico_succ_singleton] at hl
    rw [Nat.Ico_succ_singleton, ih] at hr
    have he : (({a+m} : Finset ℕ).filter m.Coprime).card =
        (({a} : Finset ℕ).filter m.Coprime).card := by
      rw [Finset.filter_singleton, Finset.filter_singleton]
      by_cases h : m.Coprime a
      · rw [if_pos (Nat.coprime_add_self_right.mpr h), if_pos h,
          Finset.card_singleton, Finset.card_singleton]
      · rw [if_neg (mt Nat.coprime_add_self_right.mp h), if_neg h]
    rw [he] at hr
    rw [show a.succ + m = a + m + 1 by omega]
    omega

lemma full_periods (m a k : ℕ) :
    ((Finset.Ico a (a+k*m)).filter m.Coprime).card = k * m.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
      coprime_split m a (a+k*m) _ (by omega) (by omega), ih, one_period, Nat.succ_mul]

lemma many_periods (m p h : ℕ) (hm : 0 < m) (hh : 20*m ≤ h) :
    95 * (h * m.totient) <
      100 * m * ((Finset.Ioc p (p+h)).filter m.Coprime).card := by
  have hs : Finset.Ico (p+1) (p+1+h/m*m) ⊆ Finset.Ioc p (p+h) := by
    rw [← Finset.Ico_succ_succ_eq_Ioc]
    intro i hi
    simp only [Finset.mem_Ico, Order.succ_eq_add_one] at hi ⊢
    have := Nat.div_mul_le_self h m
    omega
  have hl := Finset.card_le_card (Finset.filter_subset_filter m.Coprime hs)
  rw [full_periods] at hl
  have he : 95*h < 100 * (h/m*m) := by
    have := Nat.lt_div_mul_add (a := h) hm
    omega
  calc
    _ = (95*h) * m.totient := by ring
    _ < (100 * (h/m*m)) * m.totient := Nat.mul_lt_mul_of_pos_right he (Nat.totient_pos.mpr hm)
    _ = 100*m*(h/m*m.totient) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hl

lemma medium_bound (p x y z : ℕ) (hp : 1 ≤ p) (S : Finset ℕ)
    (hS : ∀ n ∈ S, p < n ∧ n ≤ x ∧ (primorial y).Coprime n ∧ ¬n.Prime ∧ n.minFac ≤ z) :
    S.card ≤ ∑ r ∈ (Finset.Ioc y z).filter Nat.Prime,
      ((Finset.Ioc (p/r) (x/r)).filter fun m => r ≤ m.minFac).card := by
  apply pair_count _ (fun r => (Finset.Ioc (p/r) (x/r)).filter fun m => r ≤ m.minFac)
  intro n hn
  obtain ⟨hnp,hnx,hco,hnc,hrz⟩ := hS n hn
  have h1 := hp.trans_lt hnp
  obtain ⟨r,m,hr,rfl,he,hm,hs⟩ := small_factor h1 hnc
  refine ⟨n.minFac, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨avoid h1 hco, hrz⟩, hr⟩,
    m, Finset.mem_filter.mpr ⟨?_,hs⟩, he.symm⟩
  exact (in_factors hr.pos hm (p := p) (x := x) (by rwa [← he]) (by rwa [← he])).2

lemma large_bound (p x : ℕ) (hp : 1 ≤ p) (S : Finset ℕ)
    (hS : ∀ n ∈ S, p < n ∧ n ≤ x ∧ ¬n.Prime ∧ x.sqrt.sqrt < n.minFac) :
    let A := (Finset.Ioc x.sqrt.sqrt x.sqrt).filter Nat.Prime
    S.card ≤ (∑ r ∈ A,
      ((Finset.Ioc (p/r) (x/r)).filter fun t => r ≤ t ∧ t.Prime).card) +
      ∑ r ∈ A, ∑ t ∈ (Finset.Icc r (x/r).sqrt).filter Nat.Prime,
        ((Finset.Ioc (p/r/t) (x/r/t)).filter fun u => t ≤ u ∧ u.Prime).card := by
  intro A
  let B := fun r => (Finset.Ioc (p/r) (x/r)).filter fun t => r ≤ t ∧ t.Prime
  let T := fun r => (Finset.Icc r (x/r).sqrt).filter Nat.Prime
  let U := fun r t => (Finset.Ioc (p/r/t) (x/r/t)).filter fun u => t ≤ u ∧ u.Prime
  let C := fun r => (T r).biUnion fun t => (U r t).image (t * ·)
  have hl : S.card ≤ ∑ r ∈ A, (B r ∪ C r).card := by
    apply pair_count A (fun r => B r ∪ C r)
    intro n hn
    obtain ⟨hpn,hnx,hnc,hnr⟩ := hS n hn
    obtain ⟨r,m,hr,hzr,he,hm,hs⟩ := quarter n x hnx hnr (hp.trans_lt hpn) hnc
    rw [he] at hpn hnx
    obtain ⟨hrx,hi⟩ := in_factors hr.pos hm hpn hnx
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzr,hrx⟩, hr⟩, m, ?_, he.symm⟩
    apply Finset.mem_union.mpr
    rcases hs with hq | ⟨t,u,ht,hu,hrt,htu,eq⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi,hm,hq⟩)
    · right
      rw [eq] at hi
      obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hi
      obtain ⟨htx,hiu⟩ := in_factors ht.pos htu lo up
      exact Finset.mem_biUnion.mpr ⟨t,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrt,htx⟩, ht⟩,
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hiu,htu,hu⟩, eq.symm⟩⟩
  rw [← Finset.sum_add_distrib]
  refine hl.trans (Finset.sum_le_sum fun r _ => (Finset.card_union_le (B r) (C r)).trans ?_)
  apply Nat.add_le_add_left
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

lemma card_primes (a b : ℕ) (h : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hsplit : ((Finset.Ico 0 (b+1)).filter Nat.Prime).card =
      ((Finset.Ico 0 (a+1)).filter Nat.Prime).card +
        ((Finset.Ico (a+1) (b+1)).filter Nat.Prime).card := by
    rw [← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a+1)) (Nat.succ_le_succ h),
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hsplit
  rw [← Finset.Ico_succ_succ_eq_Ioc]
  simp only [Order.succ_eq_add_one, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  exact (Nat.sub_eq_of_eq_add (hsplit.trans (Nat.add_comm _ _))).symm

lemma diagonal (p x r t : ℕ) (hp : 4 ≤ p) (hx : x = p + Nat.sqrt (2*p - 1))
    (hr : r.Prime) (ht : t.Prime) (hpos : p.sqrt < r)
    (hle : r ≤ t) (hrt : r*t ≤ x) : r = x.sqrt ∧ t = r := by
  have hr2 := Nat.sqrt_lt.mp hpos
  have h3 : 2 < r := by nlinarith
  have hlen : Nat.sqrt (2*p - 1) < 2*r := by
    rw [Nat.sqrt_lt]
    nlinarith [Nat.sub_le (2*p) 1]
  have hstep : t < r+2 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left r h]
  have heq : t = r := by
    rcases hr.eq_two_or_odd with h|h <;> rcases ht.eq_two_or_odd with g|g <;> omega
  have hlo := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hle).trans hrt)
  have hhi : x.sqrt < r+1 := by rw [Nat.sqrt_lt]; nlinarith
  exact ⟨by omega, heq⟩

lemma semis (p x z : ℕ) (hp : 4 ≤ p) (hx : x = p + Nat.sqrt (2*p - 1)) :
    (∑ r ∈ (Finset.Ioc z x.sqrt).filter Nat.Prime,
      ((Finset.Ioc (p/r) (x/r)).filter fun t => r ≤ t ∧ t.Prime).card) ≤
    (∑ r ∈ (Finset.Ioc z p.sqrt).filter Nat.Prime,
      (Nat.primeCounting (x/r) - Nat.primeCounting (p/r))) + 1 := by
  let A := (Finset.Ioc z x.sqrt).filter Nat.Prime
  let F := fun r => Nat.primeCounting (x/r) - Nat.primeCounting (p/r)
  have hpx : p ≤ x := by omega
  have hs : p.sqrt ≤ x.sqrt := Nat.sqrt_le_sqrt hpx
  have he : A.filter (fun r => r ≤ p.sqrt) = (Finset.Ioc z p.sqrt).filter Nat.Prime := by
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_Ioc]
    grind
  calc
    _ ≤ ∑ r ∈ A, ((if r ≤ p.sqrt then F r else 0) + if r = x.sqrt then 1 else 0) := by
      apply Finset.sum_le_sum
      intro r hr
      by_cases h : r ≤ p.sqrt
      · rw [if_pos h]
        apply le_add_right
        dsimp [F]
        rw [← card_primes _ _ (Nat.div_le_div_right hpx)]
        apply Finset.card_le_card
        intro t ht
        obtain ⟨hi,_,ht⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨hi,ht⟩
      · rw [if_neg h, zero_add]
        have hpr := (Finset.mem_filter.mp hr).2
        have hb : ((Finset.Ioc (p/r) (x/r)).filter fun t => r ≤ t ∧ t.Prime) ⊆
            (if r = x.sqrt then {r} else ∅ : Finset ℕ) := by
          intro t ht
          obtain ⟨hi,hle,ht⟩ := Finset.mem_filter.mp ht
          have hup := (Nat.le_div_iff_mul_le hpr.pos).mp (Finset.mem_Ioc.mp hi).2
          obtain ⟨hR,hT⟩ := diagonal p x r t hp hx hpr ht (by omega) hle (by rwa [mul_comm])
          rw [if_pos hR, Finset.mem_singleton]
          exact hT
        refine (Finset.card_le_card hb).trans ?_
        split <;> simp
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, he, Finset.sum_ite_eq']
      exact Nat.add_le_add_left (by split <;> simp) _

lemma sieve_witness (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (p : ℕ) (hpr : p.Prime) (hp : 2 ^ 24 ≤ p) :
    ∃ c : ℕ, c.Prime ∧ p < c ∧ c ≤ p + Nat.sqrt (2*p - 1) := by
  let h := Nat.sqrt (2*p - 1)
  let x := p + h
  let z := x.sqrt.sqrt
  let M := primorial z.sqrt
  let S := (Finset.Ioc p x).filter M.Coprime
  let B := S.filter (fun n => n.minFac ≤ z)
  let C := S.filter (fun n => ¬n.minFac ≤ z)
  have hpos : 4 ≤ p := by omega
  have hs : 95 * (h * M.totient) < 100 * M * S.card := by
    rcases lt_or_ge h (20*M) with hl | hl
    · exact h1 p hpr hp hl
    · exact many_periods M p h (primorial_pos _) hl
  by_contra hn
  have hS (n : ℕ) (hmem : n ∈ S) : p < n ∧ n ≤ x ∧ M.Coprime n ∧ ¬n.Prime := by
    obtain ⟨hi,hco⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
    exact ⟨hl,hu,hco,fun hnp => hn ⟨n, hnp, hl, hu⟩⟩
  have hB : 100 * M * B.card ≤ 55 * (h * M.totient) := by
    apply le_trans _ (h2 p hpr hp)
    apply Nat.mul_le_mul_left
    apply medium_bound p x z.sqrt z (by omega)
    intro n hmem
    obtain ⟨hnS,hr⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hl,hu,hco,hc⟩ := hS n hnS
    exact ⟨hl,hu,hco,hc,hr⟩
  have hC : 100 * M * C.card ≤ 33 * (h * M.totient) + 7 * (h * M.totient) := by
    have hb := large_bound p x (by omega) C (by
      intro n hmem
      obtain ⟨hnS,hr⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hl,hu,_,hc⟩ := hS n hnS
      exact ⟨hl,hu,hc,lt_of_not_ge hr⟩)
    have hm := hb.trans (Nat.add_le_add (semis p x z hpos rfl) le_rfl)
    apply le_trans (Nat.mul_le_mul_left (100*M) hm)
    rw [Nat.mul_add]
    exact Nat.add_le_add (h3 p hpr hp) (h4 p hpr hp)
  have hbc : B.card + C.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun n : ℕ => n.minFac ≤ z)
  rw [← hbc, Nat.mul_add] at hs
  omega

lemma certificate (l : List ℕ) (a z b : ℕ)
    (hg : Nat.gcd l.prod (Nat.factorial b) = 1)
    (hc : l.foldr (fun c f x =>
          decide (x < c ∧ c ≤ b^2 ∧ (c-x)^2 < 2*x) && f c)
          (fun x => decide (z ≤ x)) a = true) :
    ∀ x : ℕ, a ≤ x → x < z → ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  induction l generalizing a with
  | nil =>
    simp only [List.foldr_nil, decide_eq_true_eq] at hc
    intro x hx hxz
    omega
  | cons c l ih =>
    rw [List.prod_cons] at hg
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hac,hb,hd⟩,ht⟩ := hc
    intro x hx hxz
    have common (d : ℕ) (h₁ : d ∣ c * l.prod) (h₂ : d ∣ Nat.factorial b) : d = 1 :=
      Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd h₁ h₂)
    by_cases hcx : c ≤ x
    · apply ih c ?_ ht x hcx hxz
      exact common _ (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) c) (Nat.gcd_dvd_right _ _)
    · refine ⟨c, ?_, by omega, ?_⟩
      · apply Nat.prime_def_le_sqrt.mpr
        refine ⟨by omega, ?_⟩
        intro d hd2 hdle hdvd
        have hdb : d ≤ b := by
          have hdd := Nat.le_sqrt.mp hdle
          nlinarith
        have := common d (dvd_mul_of_dvd_left hdvd _) (Nat.dvd_factorial (by omega) hdb)
        omega
      · have he : c - x ≤ c - a := by omega
        exact lt_of_le_of_lt (Nat.pow_le_pow_left he 2) (by omega)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run0 : ∀ x : ℕ, 1000000 ≤ x → x < 1712639 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      1001411, 1002821, 1004233, 1005647, 1007059, 1008467, 1009873, 1011289, 1012703, 1014121,
      1015541, 1016959, 1018357, 1019783, 1021199, 1022611, 1024031, 1025459, 1026887, 1028317,
      1029751, 1031161, 1032583, 1034009, 1035427, 1036853, 1038269, 1039681, 1041121, 1042529,
      1043969, 1045411, 1046849, 1048291, 1049717, 1051157, 1052573, 1054013, 1055437, 1056871,
      1058303, 1059757, 1061189, 1062643, 1064087, 1065529, 1066987, 1068439, 1069867, 1071313,
      1072763, 1074223, 1075681, 1077143, 1078589, 1080049, 1081513, 1082971, 1084429, 1085891,
      1087357, 1088831, 1090303, 1091777, 1093249, 1094711, 1096189, 1097669, 1099139, 1100611,
      1102069, 1103549, 1105033, 1106509, 1107989, 1109477, 1110959, 1112413, 1113899, 1115381,
      1116859, 1118339, 1119823, 1121317, 1122811, 1124303, 1125797, 1127297, 1128781, 1130281,
      1131769, 1133263, 1134719, 1136221, 1137707, 1139197, 1140697, 1142201, 1143697, 1145203,
      1146713, 1148219, 1149689, 1151203, 1152707, 1154221, 1155733, 1157251, 1158769, 1160287,
      1161791, 1163311, 1164829, 1166329, 1167853, 1169381, 1170899, 1172429, 1173959, 1175483,
      1177009, 1178537, 1180057, 1181581, 1183103, 1184609, 1186147, 1187687, 1189219, 1190753,
      1192271, 1193783, 1195291, 1196837, 1198363, 1199909, 1201439, 1202987, 1204529, 1206071,
      1207603, 1209151, 1210639, 1212191, 1213747, 1215301, 1216849, 1218401, 1219961, 1221523,
      1223083, 1224637, 1226191, 1227719, 1229279, 1230829, 1232393, 1233949, 1235503, 1237063,
      1238621, 1240193, 1241761, 1243309, 1244879, 1246451, 1248019, 1249559, 1251121, 1252681,
      1254257, 1255831, 1257409, 1258993, 1260577, 1262147, 1263701, 1265281, 1266869, 1268453,
      1270033, 1271609, 1273199, 1274773, 1276361, 1277957, 1279549, 1281131, 1282717, 1284317,
      1285913, 1287511, 1289111, 1290683, 1292281, 1293869, 1295473, 1297063, 1298653, 1300253,
      1301863, 1303469, 1305061, 1306667, 1308247, 1309849, 1311449, 1313057, 1314673, 1316279,
      1317887, 1319509, 1321109, 1322731, 1324327, 1325941, 1327561, 1329161, 1330789, 1332389,
      1333999, 1335619, 1337227, 1338851, 1340477, 1342111, 1343747, 1345361, 1347001, 1348637,
      1350277, 1351919, 1353551, 1355191, 1356829, 1358471, 1360103, 1361743, 1363393, 1365043,
      1366693, 1368343, 1369981, 1371619, 1373233, 1374887, 1376539, 1378189, 1379821, 1381459,
      1383121, 1384781, 1386443, 1388081, 1389727, 1391393, 1393043, 1394711, 1396331, 1397999,
      1399663, 1401319, 1402957, 1404617, 1406281, 1407937, 1409587, 1411247, 1412911, 1414577,
      1416223, 1417901, 1419563, 1421243, 1422923, 1424603, 1426289, 1427969, 1429651, 1431337,
      1433021, 1434707, 1436387, 1438069, 1439759, 1441439, 1443131, 1444823, 1446509, 1448207,
      1449907, 1451609, 1453307, 1455011, 1456709, 1458409, 1460111, 1461809, 1463509, 1465193,
      1466897, 1468603, 1470307, 1472021, 1473677, 1475387, 1477103, 1478809, 1480519, 1482233,
      1483927, 1485619, 1487303, 1489021, 1490743, 1492459, 1494161, 1495877, 1497593, 1499321,
      1501043, 1502771, 1504501, 1506229, 1507921, 1509643, 1511371, 1513093, 1514831, 1516547,
      1518281, 1520011, 1521739, 1523453, 1525171, 1526909, 1528643, 1530349, 1532093, 1533841,
      1535587, 1537337, 1539073, 1540823, 1542571, 1544317, 1546073, 1547827, 1549577, 1551289,
      1553023, 1554781, 1556519, 1558283, 1560047, 1561801, 1563539, 1565293, 1567057, 1568771,
      1570531, 1572287, 1574059, 1575829, 1577599, 1579367, 1581131, 1582901, 1584643, 1586419,
      1588193, 1589969, 1591729, 1593499, 1595273, 1597039, 1598819, 1600607, 1602389, 1604179,
      1605941, 1607713, 1609501, 1611293, 1613069, 1614863, 1616651, 1618433, 1620217, 1622009,
      1623799, 1625587, 1627361, 1629163, 1630943, 1632749, 1634531, 1636339, 1638139, 1639949,
      1641751, 1643539, 1645349, 1647161, 1648963, 1650769, 1652569, 1654369, 1656169, 1657987,
      1659797, 1661599, 1663397, 1665211, 1667033, 1668847, 1670659, 1672471, 1674289, 1676111,
      1677941, 1679723, 1681541, 1683373, 1685207, 1687039, 1688861, 1690693, 1692511, 1694327,
      1696157, 1697989, 1699829, 1701653, 1703479, 1705309, 1707137, 1708981, 1710799, 1712639]
    1000000 1712639 1309 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run1 : ∀ x : ℕ, 1712639 ≤ x → x < 2617633 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      1714483, 1716317, 1718159, 1720003, 1721857, 1723669, 1725509, 1727339, 1729193, 1731013,
      1732873, 1734727, 1736563, 1738423, 1740283, 1742101, 1743941, 1745803, 1747661, 1749529,
      1751377, 1753243, 1755113, 1756969, 1758839, 1760701, 1762571, 1764437, 1766309, 1768181,
      1770061, 1771937, 1773803, 1775671, 1777553, 1779409, 1781293, 1783163, 1785041, 1786913,
      1788769, 1790651, 1792543, 1794431, 1796321, 1798211, 1800103, 1801997, 1803889, 1805773,
      1807643, 1809539, 1811431, 1813327, 1815223, 1817099, 1818991, 1820891, 1822787, 1824689,
      1826567, 1828471, 1830379, 1832291, 1834199, 1836091, 1837981, 1839857, 1841759, 1843649,
      1845563, 1847477, 1849399, 1851319, 1853239, 1855153, 1857049, 1858973, 1860893, 1862797,
      1864711, 1866637, 1868569, 1870499, 1872427, 1874351, 1876267, 1878199, 1880129, 1882063,
      1883993, 1885913, 1887811, 1889753, 1891679, 1893607, 1895539, 1897481, 1899421, 1901369,
      1903313, 1905257, 1907209, 1909153, 1911103, 1913047, 1914971, 1916921, 1918879, 1920817,
      1922773, 1924721, 1926667, 1928629, 1930583, 1932533, 1934489, 1936433, 1938383, 1940339,
      1942307, 1944223, 1946183, 1948147, 1950107, 1952053, 1954003, 1955977, 1957939, 1959889,
      1961863, 1963813, 1965781, 1967759, 1969741, 1971709, 1973689, 1975669, 1977637, 1979617,
      1981597, 1983587, 1985573, 1987549, 1989517, 1991503, 1993493, 1995481, 1997473, 1999471,
      2001469, 2003459, 2005459, 2007451, 2009437, 2011441, 2013439, 2015443, 2017447, 2019419,
      2021381, 2023369, 2025377, 2027383, 2029387, 2031397, 2033401, 2035417, 2037419, 2039437,
      2041451, 2043467, 2045441, 2047439, 2049451, 2051461, 2053459, 2055481, 2057483, 2059511,
      2061533, 2063563, 2065579, 2067587, 2069603, 2071631, 2073661, 2075677, 2077711, 2079739,
      2081777, 2083813, 2085841, 2087879, 2089897, 2091931, 2093953, 2095997, 2098027, 2100071,
      2102117, 2104163, 2106199, 2108251, 2110291, 2112337, 2114381, 2116427, 2118449, 2120473,
      2122531, 2124589, 2126639, 2128697, 2130757, 2132797, 2134861, 2136919, 2138971, 2141033,
      2143093, 2145163, 2147231, 2149289, 2151353, 2153419, 2155487, 2157563, 2159639, 2161699,
      2163767, 2165843, 2167903, 2169967, 2172047, 2174131, 2176211, 2178283, 2180357, 2182441,
      2184509, 2186579, 2188663, 2190751, 2192837, 2194931, 2197021, 2199077, 2201161, 2203249,
      2205323, 2207423, 2209523, 2211623, 2213711, 2215793, 2217881, 2219977, 2222071, 2224171,
      2226251, 2228351, 2230457, 2232569, 2234681, 2236781, 2238823, 2240891, 2242993, 2245063,
      2247173, 2249281, 2251397, 2253499, 2255621, 2257733, 2259853, 2261933, 2264057, 2266183,
      2268289, 2270413, 2272537, 2274667, 2276783, 2278891, 2281003, 2283137, 2285273, 2287409,
      2289503, 2291629, 2293757, 2295869, 2298011, 2300153, 2302291, 2304403, 2306531, 2308673,
      2310797, 2312939, 2315081, 2317229, 2319379, 2321531, 2323669, 2325823, 2327959, 2330101,
      2332259, 2334407, 2336561, 2338717, 2340869, 2343031, 2345179, 2347339, 2349499, 2351653,
      2353817, 2355973, 2358143, 2360311, 2362483, 2364647, 2366809, 2368979, 2371147, 2373323,
      2375501, 2377673, 2379851, 2382001, 2384183, 2386313, 2388479, 2390653, 2392811, 2394961,
      2397139, 2399323, 2401513, 2403701, 2405881, 2408069, 2410249, 2412439, 2414611, 2416807,
      2418967, 2421163, 2423359, 2425541, 2427731, 2429923, 2432119, 2434319, 2436517, 2438717,
      2440883, 2443069, 2445277, 2447483, 2449693, 2451887, 2454079, 2456261, 2458459, 2460673,
      2462891, 2465081, 2467301, 2469497, 2471717, 2473937, 2476141, 2478361, 2480587, 2482813,
      2485037, 2487259, 2489483, 2491711, 2493943, 2496173, 2498407, 2500639, 2502833, 2505067,
      2507303, 2509541, 2511779, 2514019, 2516257, 2518493, 2520697, 2522941, 2525179, 2527423,
      2529671, 2531917, 2534153, 2536403, 2538623, 2540869, 2543117, 2545369, 2547619, 2549873,
      2552119, 2554339, 2556577, 2558837, 2561099, 2563357, 2565611, 2567849, 2570083, 2572327,
      2574589, 2576857, 2579119, 2581373, 2583631, 2585899, 2588141, 2590411, 2592677, 2594953,
      2597207, 2599451, 2601713, 2603981, 2606251, 2608519, 2610791, 2613073, 2615359, 2617633]
    1712639 2617633 1618 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run2 : ∀ x : ℕ, 2617633 ≤ x → x < 3714527 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      2619919, 2622203, 2624483, 2626763, 2629051, 2631337, 2633629, 2635909, 2638201, 2640497,
      2642791, 2645087, 2647373, 2649613, 2651911, 2654213, 2656501, 2658797, 2661097, 2663393,
      2665687, 2667989, 2670223, 2672533, 2674843, 2677153, 2679463, 2681729, 2684041, 2686337,
      2688629, 2690923, 2693239, 2695523, 2697823, 2700143, 2702449, 2704771, 2707091, 2709397,
      2711717, 2714039, 2716349, 2718679, 2721007, 2723339, 2725669, 2727997, 2730271, 2732603,
      2734891, 2737219, 2739557, 2741891, 2744197, 2746529, 2748859, 2751193, 2753533, 2755877,
      2758213, 2760559, 2762869, 2765219, 2767561, 2769911, 2772257, 2774599, 2776927, 2779277,
      2781629, 2783959, 2786281, 2788633, 2790979, 2793341, 2795693, 2798023, 2800379, 2802743,
      2805107, 2807473, 2809837, 2812207, 2814569, 2816941, 2819309, 2821681, 2824043, 2826413,
      2828779, 2831141, 2833517, 2835887, 2838247, 2840627, 2843003, 2845387, 2847769, 2850097,
      2852471, 2854843, 2857223, 2859607, 2861977, 2864363, 2866753, 2869127, 2871509, 2873891,
      2876287, 2878679, 2881061, 2883457, 2885837, 2888233, 2890627, 2893031, 2895421, 2897827,
      2900207, 2902609, 2904989, 2907389, 2909789, 2912197, 2914607, 2917003, 2919383, 2921777,
      2924191, 2926603, 2929009, 2931427, 2933807, 2936207, 2938627, 2941049, 2943467, 2945869,
      2948279, 2950697, 2953123, 2955541, 2957963, 2960393, 2962823, 2965253, 2967649, 2970049,
      2972483, 2974891, 2977313, 2979749, 2982181, 2984623, 2987057, 2989487, 2991929, 2994367,
      2996809, 2999251, 3001697, 3004123, 3006551, 3008981, 3011429, 3013873, 3016301, 3018733,
      3021173, 3023623, 3026081, 3028541, 3031001, 3033449, 3035873, 3038317, 3040781, 3043247,
      3045701, 3048163, 3050603, 3053059, 3055519, 3057983, 3060451, 3062921, 3065393, 3067861,
      3070337, 3072791, 3075263, 3077717, 3080167, 3082649, 3085129, 3087599, 3090079, 3092563,
      3094991, 3097469, 3099953, 3102439, 3104903, 3107383, 3109867, 3112357, 3114847, 3117299,
      3119783, 3122279, 3124747, 3127237, 3129733, 3132187, 3134683, 3137179, 3139681, 3142177,
      3144619, 3147121, 3149609, 3152117, 3154607, 3157117, 3159623, 3162101, 3164591, 3167081,
      3169583, 3172097, 3174607, 3177121, 3179621, 3182131, 3184651, 3187169, 3189689, 3192187,
      3194687, 3197203, 3199709, 3202237, 3204767, 3207289, 3209813, 3212329, 3214837, 3217367,
      3219901, 3222413, 3224929, 3227459, 3229987, 3232517, 3235039, 3237557, 3240101, 3242633,
      3245171, 3247703, 3250243, 3252787, 3255319, 3257869, 3260417, 3262957, 3265477, 3268021,
      3270571, 3273119, 3275669, 3278227, 3280759, 3283307, 3285857, 3288419, 3290983, 3293527,
      3296093, 3298657, 3301217, 3303749, 3306293, 3308819, 3311359, 3313913, 3316487, 3319051,
      3321623, 3324199, 3326773, 3329341, 3331921, 3334493, 3337073, 3339653, 3342223, 3344791,
      3347369, 3349939, 3352511, 3355087, 3357677, 3360257, 3362831, 3365423, 3368017, 3370597,
      3373177, 3375767, 3378343, 3380941, 3383537, 3386093, 3388687, 3391237, 3393839, 3396439,
      3399041, 3401621, 3404221, 3406811, 3409409, 3412009, 3414589, 3417199, 3419813, 3422411,
      3425027, 3427607, 3430171, 3432763, 3435379, 3437963, 3440581, 3443179, 3445801, 3448397,
      3451009, 3453629, 3456241, 3458869, 3461459, 3464057, 3466681, 3469313, 3471947, 3474551,
      3477161, 3479789, 3482411, 3485047, 3487661, 3490271, 3492893, 3495497, 3498119, 3500747,
      3503393, 3506039, 3508679, 3511327, 3513977, 3516599, 3519251, 3521867, 3524503, 3527137,
      3529789, 3532439, 3535087, 3537733, 3540377, 3543037, 3545693, 3548339, 3550999, 3553601,
      3556261, 3558917, 3561581, 3564221, 3566869, 3569539, 3572203, 3574871, 3577543, 3580211,
      3582883, 3585557, 3588229, 3590897, 3593563, 3596239, 3598891, 3601571, 3604247, 3606917,
      3609583, 3612263, 3614939, 3617623, 3620311, 3622991, 3625681, 3628363, 3631039, 3633719,
      3636403, 3639079, 3641773, 3644437, 3647101, 3649777, 3652477, 3655159, 3657859, 3660563,
      3663263, 3665941, 3668647, 3671347, 3674029, 3676733, 3679427, 3682123, 3684833, 3687469,
      3690151, 3692849, 3695551, 3698257, 3700969, 3703673, 3706393, 3709109, 3711817, 3714527]
    2617633 3714527 1928 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run3 : ∀ x : ℕ, 3714527 ≤ x → x < 5004451 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      3717247, 3719959, 3722683, 3725411, 3728113, 3730841, 3733549, 3736279, 3739009, 3741743,
      3744467, 3747197, 3749891, 3752591, 3755299, 3758033, 3760769, 3763483, 3766223, 3768967,
      3771707, 3774451, 3777197, 3779929, 3782677, 3785417, 3788159, 3790889, 3793633, 3796379,
      3799129, 3801883, 3804629, 3807379, 3810137, 3812843, 3815597, 3818359, 3821119, 3823879,
      3826639, 3829391, 3832133, 3834899, 3837661, 3840409, 3843179, 3845939, 3848707, 3851459,
      3854231, 3857003, 3859771, 3862549, 3865321, 3868097, 3870869, 3873647, 3876413, 3879193,
      3881959, 3884731, 3887503, 3890267, 3893053, 3895813, 3898597, 3901369, 3904141, 3906919,
      3909709, 3912497, 3915293, 3918071, 3920867, 3923653, 3926441, 3929221, 3932021, 3934823,
      3937621, 3940427, 3943211, 3945983, 3948781, 3951587, 3954397, 3957179, 3959983, 3962789,
      3965587, 3968387, 3971167, 3973973, 3976783, 3979603, 3982417, 3985237, 3988027, 3990851,
      3993659, 3996467, 3999283, 4002109, 4004933, 4007747, 4010569, 4013369, 4016171, 4019003,
      4021777, 4024589, 4027421, 4030219, 4033039, 4035869, 4038709, 4041539, 4044379, 4047157,
      4049989, 4052821, 4055657, 4058501, 4061347, 4064197, 4067039, 4069867, 4072709, 4075559,
      4078411, 4081261, 4084109, 4086967, 4089823, 4092679, 4095529, 4098389, 4101247, 4104103,
      4106959, 4109783, 4112629, 4115471, 4118339, 4121203, 4124069, 4126939, 4129799, 4132643,
      4135507, 4138373, 4141243, 4144099, 4146977, 4149839, 4152679, 4155551, 4158409, 4161271,
      4164131, 4166999, 4169849, 4172731, 4175597, 4178483, 4181357, 4184239, 4187129, 4190009,
      4192873, 4195759, 4198637, 4201531, 4204429, 4207319, 4210211, 4213103, 4216001, 4218901,
      4221799, 4224679, 4227571, 4230463, 4233367, 4236269, 4239173, 4242059, 4244971, 4247863,
      4250777, 4253671, 4256573, 4259483, 4262399, 4265311, 4268219, 4271129, 4274051, 4276973,
      4279897, 4282801, 4285693, 4288619, 4291537, 4294457, 4297387, 4300297, 4303217, 4306147,
      4309079, 4312013, 4314949, 4317869, 4320793, 4323731, 4326671, 4329601, 4332539, 4335481,
      4338407, 4341299, 4344239, 4347169, 4350103, 4353047, 4355987, 4358927, 4361837, 4364783,
      4367681, 4370633, 4373587, 4376539, 4379491, 4382437, 4385393, 4388333, 4391263, 4394209,
      4397171, 4400131, 4403093, 4406023, 4408991, 4411877, 4414843, 4417813, 4420777, 4423733,
      4426699, 4429669, 4432627, 4435577, 4438541, 4441499, 4444471, 4447439, 4450409, 4453387,
      4456369, 4459339, 4462319, 4465301, 4468273, 4471237, 4474219, 4477199, 4480187, 4483163,
      4486151, 4489129, 4492123, 4495111, 4498099, 4501097, 4504091, 4507079, 4510067, 4513063,
      4516051, 4519049, 4522033, 4525033, 4528021, 4531003, 4534009, 4537007, 4540013, 4543013,
      4546027, 4549021, 4552033, 4555049, 4558049, 4561057, 4564073, 4567061, 4570079, 4573081,
      4576097, 4579117, 4582139, 4585129, 4588153, 4591163, 4594189, 4597193, 4600199, 4603229,
      4606249, 4609277, 4612313, 4615349, 4618381, 4621381, 4624393, 4627423, 4630453, 4633487,
      4636531, 4639561, 4642607, 4645651, 4648681, 4651729, 4654747, 4657789, 4660807, 4663859,
      4666903, 4669949, 4673003, 4676059, 4679117, 4682173, 4685231, 4688287, 4691329, 4694381,
      4697417, 4700473, 4703533, 4706599, 4709659, 4712717, 4715771, 4718837, 4721897, 4724953,
      4728019, 4731091, 4734167, 4737233, 4740299, 4743337, 4746407, 4749467, 4752521, 4755599,
      4758679, 4761763, 4764821, 4767899, 4770977, 4774051, 4777139, 4780201, 4783291, 4786343,
      4789409, 4792481, 4795561, 4798657, 4801729, 4804823, 4807921, 4810987, 4814053, 4817149,
      4820251, 4823347, 4826447, 4829551, 4832651, 4835749, 4838857, 4841951, 4845041, 4848139,
      4851241, 4854337, 4857451, 4860553, 4863653, 4866761, 4869877, 4872961, 4876073, 4879177,
      4882289, 4885411, 4888531, 4891643, 4894753, 4897861, 4900979, 4904101, 4907219, 4910351,
      4913479, 4916603, 4919737, 4922873, 4926007, 4929109, 4932247, 4935379, 4938509, 4941649,
      4944787, 4947871, 4951013, 4954139, 4957283, 4960393, 4963523, 4966673, 4969823, 4972969,
      4976113, 4979267, 4982401, 4985557, 4988713, 4991867, 4995017, 4998137, 5001289, 5004451]
    3714527 5004451 2238 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run4 : ∀ x : ℕ, 5004451 ≤ x → x < 6487003 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      5007601, 5010763, 5013919, 5017079, 5020231, 5023399, 5026531, 5029697, 5032847, 5035999,
      5039171, 5042341, 5045483, 5048647, 5051821, 5054999, 5058173, 5061349, 5064517, 5067653,
      5070829, 5074009, 5077157, 5080333, 5083517, 5086691, 5089879, 5093069, 5096251, 5099443,
      5102623, 5105809, 5108989, 5112181, 5115371, 5118569, 5121763, 5124961, 5128153, 5131351,
      5134517, 5137721, 5140921, 5144119, 5147323, 5150513, 5153711, 5156917, 5160101, 5163289,
      5166481, 5169679, 5172889, 5176097, 5179303, 5182477, 5185681, 5188901, 5192113, 5195327,
      5198519, 5201741, 5204959, 5208179, 5211391, 5214613, 5217841, 5221049, 5224279, 5227507,
      5230733, 5233961, 5237191, 5240423, 5243647, 5246873, 5250109, 5253349, 5256583, 5259823,
      5263061, 5266301, 5269543, 5272783, 5276027, 5279257, 5282503, 5285741, 5288963, 5292211,
      5295463, 5298707, 5301953, 5305193, 5308447, 5311703, 5314961, 5318213, 5321473, 5324687,
      5327947, 5331211, 5334467, 5337733, 5340989, 5344253, 5347501, 5350757, 5354023, 5357249,
      5360521, 5363773, 5367031, 5370301, 5373527, 5376793, 5380057, 5383321, 5386573, 5389849,
      5393123, 5396393, 5399677, 5402933, 5406217, 5409493, 5412773, 5416057, 5419307, 5422583,
      5425853, 5429147, 5432431, 5435723, 5439013, 5442301, 5445589, 5448889, 5452171, 5455469,
      5458771, 5462071, 5465359, 5468627, 5471933, 5475227, 5478527, 5481829, 5485121, 5488429,
      5491729, 5495033, 5498341, 5501653, 5504959, 5508277, 5511581, 5514893, 5518171, 5521489,
      5524811, 5528101, 5531371, 5534677, 5537981, 5541299, 5544619, 5547931, 5551241, 5554567,
      5557889, 5561221, 5564539, 5567873, 5571187, 5574523, 5577851, 5581181, 5584511, 5587847,
      5591137, 5594471, 5597803, 5601139, 5604481, 5607827, 5611169, 5614463, 5617813, 5621159,
      5624483, 5627813, 5631121, 5634449, 5637767, 5641123, 5644477, 5647823, 5651183, 5654531,
      5657887, 5661247, 5664611, 5667973, 5671279, 5674631, 5677993, 5681327, 5684671, 5688041,
      5691409, 5694769, 5698097, 5701469, 5704841, 5708203, 5711557, 5714893, 5718263, 5721631,
      5725009, 5728391, 5731757, 5735129, 5738501, 5741887, 5745263, 5748619, 5751997, 5755381,
      5758771, 5762161, 5765521, 5768911, 5772307, 5775701, 5779093, 5782489, 5785889, 5789263,
      5792651, 5796053, 5799439, 5802829, 5806217, 5809619, 5813023, 5816407, 5819813, 5823221,
      5826599, 5830007, 5833411, 5836823, 5840213, 5843609, 5847019, 5850437, 5853839, 5857259,
      5860681, 5864101, 5867509, 5870927, 5874347, 5877769, 5881189, 5884589, 5888009, 5891429,
      5894849, 5898259, 5901677, 5905099, 5908519, 5911951, 5915359, 5918789, 5922229, 5925659,
      5929067, 5932499, 5935933, 5939371, 5942777, 5946223, 5949653, 5953097, 5956543, 5959973,
      5963423, 5966861, 5970301, 5973719, 5977159, 5980607, 5984059, 5987503, 5990917, 5994371,
      5997791, 6001253, 6004699, 6008153, 6011617, 6015083, 6018541, 6021997, 6025457, 6028907,
      6032363, 6035831, 6039289, 6042763, 6046231, 6049679, 6053147, 6056581, 6060053, 6063511,
      6066989, 6070469, 6073943, 6077411, 6080897, 6084383, 6087871, 6091357, 6094807, 6098269,
      6101749, 6105223, 6108691, 6112159, 6115643, 6119137, 6122621, 6126091, 6129587, 6133069,
      6136549, 6140051, 6143537, 6147041, 6150541, 6154033, 6157513, 6161017, 6164519, 6168023,
      6171509, 6175021, 6178493, 6181993, 6185503, 6189019, 6192523, 6196037, 6199553, 6203059,
      6206579, 6210101, 6213617, 6217103, 6220579, 6224093, 6227603, 6231131, 6234661, 6238171,
      6241693, 6245203, 6248731, 6252247, 6255761, 6259291, 6262829, 6266363, 6269899, 6273433,
      6276931, 6280457, 6283987, 6287509, 6291041, 6294577, 6298121, 6301667, 6305203, 6308737,
      6312283, 6315791, 6319337, 6322891, 6326443, 6329993, 6333529, 6337069, 6340597, 6344147,
      6347707, 6351253, 6354811, 6358361, 6361919, 6365483, 6369049, 6372617, 6376177, 6379699,
      6383261, 6386819, 6390379, 6393953, 6397529, 6401093, 6404669, 6408223, 6411799, 6415373,
      6418949, 6422531, 6426113, 6429697, 6433253, 6436817, 6440393, 6443981, 6447569, 6451147,
      6454729, 6458321, 6461899, 6465493, 6469087, 6472679, 6476257, 6479831, 6483419, 6487003]
    5004451 6487003 2547 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run5 : ∀ x : ℕ, 6487003 ≤ x → x < 8162017 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      6490597, 6494197, 6497779, 6501379, 6504983, 6508589, 6512189, 6515791, 6519397, 6523003,
      6526607, 6530203, 6533809, 6537407, 6541021, 6544631, 6548239, 6551843, 6555457, 6559067,
      6562687, 6566309, 6569929, 6573551, 6577163, 6580757, 6584377, 6587989, 6591617, 6595243,
      6598853, 6602467, 6606097, 6609689, 6613319, 6616931, 6620519, 6624143, 6627767, 6631379,
      6635011, 6638647, 6642289, 6645923, 6649547, 6653183, 6656807, 6660427, 6664069, 6667711,
      6671341, 6674971, 6678593, 6682231, 6685867, 6689503, 6693143, 6696799, 6700417, 6704051,
      6707689, 6711343, 6715001, 6718589, 6722239, 6725899, 6729533, 6733193, 6736859, 6740519,
      6744181, 6747847, 6751513, 6755167, 6758839, 6762491, 6766141, 6769817, 6773491, 6777151,
      6780827, 6784499, 6788179, 6791861, 6795539, 6799223, 6802909, 6806573, 6810247, 6813901,
      6817589, 6821281, 6824959, 6828641, 6832321, 6836017, 6839713, 6843379, 6847033, 6850709,
      6854401, 6858097, 6861791, 6865483, 6869183, 6872869, 6876539, 6880241, 6883931, 6887627,
      6891337, 6895039, 6898751, 6902447, 6906157, 6909841, 6913541, 6917243, 6920951, 6924667,
      6928349, 6932053, 6935749, 6939473, 6943193, 6946909, 6950617, 6954341, 6958067, 6961777,
      6965507, 6969229, 6972961, 6976693, 6980423, 6984151, 6987863, 6991597, 6995333, 6999073,
      7002803, 7006541, 7010281, 7013971, 7017701, 7021439, 7025177, 7028921, 7032667, 7036409,
      7040129, 7043863, 7047589, 7051333, 7055071, 7058827, 7062581, 7066337, 7070093, 7073851,
      7077611, 7081351, 7085101, 7088849, 7092601, 7096363, 7100113, 7103881, 7107647, 7111417,
      7115183, 7118921, 7122691, 7126453, 7130213, 7133983, 7137743, 7141489, 7145251, 7149019,
      7152791, 7156573, 7160347, 7164127, 7167911, 7171691, 7175461, 7179247, 7182997, 7186771,
      7190537, 7194323, 7198109, 7201871, 7205657, 7209451, 7213243, 7217033, 7220821, 7224611,
      7228411, 7232209, 7236011, 7239751, 7243549, 7247351, 7251157, 7254893, 7258673, 7262483,
      7266289, 7270099, 7273901, 7277687, 7281487, 7285283, 7289099, 7292917, 7296701, 7300487,
      7304291, 7308073, 7311893, 7315687, 7319509, 7323331, 7327139, 7330943, 7334771, 7338557,
      7342369, 7346201, 7350023, 7353839, 7357673, 7361507, 7365343, 7369171, 7372997, 7376833,
      7380673, 7384501, 7388341, 7392181, 7396021, 7399867, 7403707, 7407551, 7411399, 7415227,
      7419077, 7422913, 7426747, 7430569, 7434419, 7438271, 7442119, 7445959, 7449811, 7453657,
      7457503, 7461353, 7465189, 7469039, 7472903, 7476767, 7480619, 7484483, 7488323, 7492157,
      7496011, 7499867, 7503739, 7507597, 7511461, 7515331, 7519189, 7523053, 7526899, 7530769,
      7534649, 7538527, 7542389, 7546271, 7550149, 7554017, 7557887, 7561751, 7565633, 7569511,
      7573387, 7577263, 7581149, 7585021, 7588897, 7592789, 7596653, 7600543, 7604437, 7608323,
      7612223, 7616123, 7620023, 7623919, 7627819, 7631693, 7635583, 7639487, 7643393, 7647259,
      7651159, 7655057, 7658969, 7662877, 7666787, 7670701, 7674587, 7678477, 7682393, 7686277,
      7690181, 7694051, 7697971, 7701893, 7705799, 7709719, 7713613, 7717519, 7721437, 7725349,
      7729277, 7733197, 7737101, 7741009, 7744939, 7748863, 7752763, 7756687, 7760617, 7764527,
      7768459, 7772399, 7776331, 7780261, 7784177, 7788113, 7792051, 7795993, 7799929, 7803853,
      7807783, 7811693, 7815641, 7819579, 7823527, 7827437, 7831391, 7835339, 7839289, 7843247,
      7847179, 7851121, 7855079, 7859041, 7863001, 7866959, 7870909, 7874861, 7878823, 7882789,
      7886731, 7890691, 7894661, 7898621, 7902589, 7906559, 7910521, 7914497, 7918457, 7922413,
      7926389, 7930339, 7934293, 7938251, 7942223, 7946189, 7950143, 7954127, 7958099, 7962047,
      7966031, 7970021, 7973971, 7977961, 7981949, 7985927, 7989907, 7993897, 7997867, 8001863,
      8005853, 8009843, 8013809, 8017811, 8021801, 8025803, 8029793, 8033797, 8037793, 8041801,
      8045809, 8049803, 8053807, 8057809, 8061787, 8065793, 8069797, 8073811, 8077799, 8081813,
      8085821, 8089819, 8093809, 8097823, 8101831, 8105813, 8109797, 8113789, 8117783, 8121811,
      8125837, 8129839, 8133869, 8137897, 8141911, 8145937, 8149951, 8153969, 8157979, 8162017]
    6487003 8162017 2857 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run6 : ∀ x : ℕ, 8162017 ≤ x → x < 10029451 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      8166049, 8170039, 8174063, 8178101, 8182123, 8186153, 8190187, 8194229, 8198269, 8202277,
      8206279, 8210317, 8214359, 8218391, 8222437, 8226451, 8230483, 8234531, 8238563, 8242609,
      8246663, 8250713, 8254747, 8258797, 8262857, 8266897, 8270963, 8275027, 8279093, 8283161,
      8287229, 8291299, 8295349, 8299411, 8303479, 8307547, 8311613, 8315689, 8319757, 8323831,
      8327887, 8331943, 8336017, 8340091, 8344169, 8348243, 8352307, 8356393, 8360479, 8364563,
      8368643, 8372723, 8376811, 8380903, 8384993, 8389081, 8393171, 8397227, 8401321, 8405417,
      8409497, 8413597, 8417699, 8421799, 8425891, 8429963, 8434037, 8438141, 8442229, 8446303,
      8450399, 8454503, 8458603, 8462639, 8466719, 8470829, 8474929, 8479043, 8483141, 8487239,
      8491337, 8495449, 8499571, 8503681, 8507797, 8511913, 8516029, 8520139, 8524253, 8528357,
      8532473, 8536579, 8540689, 8544803, 8548933, 8553043, 8557169, 8561299, 8565419, 8569553,
      8573689, 8577817, 8581943, 8586077, 8590217, 8594359, 8598437, 8602567, 8606693, 8610829,
      8614973, 8619101, 8623249, 8627371, 8631517, 8635667, 8639819, 8643959, 8648113, 8652263,
      8656411, 8660569, 8664701, 8668837, 8672969, 8677127, 8681291, 8685409, 8689573, 8693693,
      8697859, 8702009, 8706169, 8710337, 8714507, 8718673, 8722841, 8726989, 8731153, 8735299,
      8739463, 8743639, 8747819, 8751973, 8756149, 8760331, 8764507, 8768693, 8772859, 8777047,
      8781233, 8785423, 8789597, 8793779, 8797967, 8802161, 8806351, 8810491, 8814679, 8818819,
      8823013, 8827151, 8831351, 8835553, 8839739, 8843917, 8848121, 8852323, 8856503, 8860703,
      8864903, 8869109, 8873317, 8877527, 8881711, 8885923, 8890129, 8894339, 8898553, 8902769,
      8906969, 8911169, 8915377, 8919593, 8923813, 8928001, 8932213, 8936429, 8940649, 8944853,
      8949077, 8953303, 8957513, 8961731, 8965961, 8970163, 8974391, 8978617, 8982847, 8987047,
      8991253, 8995453, 8999687, 9003901, 9008141, 9012383, 9016607, 9020831, 9025073, 9029309,
      9033547, 9037793, 9042037, 9046283, 9050527, 9054781, 9059027, 9063281, 9067529, 9071779,
      9076033, 9080293, 9084539, 9088801, 9093061, 9097307, 9101539, 9105793, 9110051, 9114317,
      9118573, 9122833, 9127103, 9131359, 9135631, 9139883, 9144131, 9148387, 9152641, 9156887,
      9161161, 9165439, 9169717, 9173959, 9178231, 9182507, 9186781, 9191051, 9195311, 9199579,
      9203839, 9208123, 9212389, 9216661, 9220951, 9225221, 9229513, 9233773, 9238069, 9242357,
      9246647, 9250937, 9255227, 9259513, 9263809, 9268109, 9272413, 9276689, 9280979, 9285277,
      9289573, 9293881, 9298189, 9302483, 9306779, 9311069, 9315367, 9319657, 9323953, 9328261,
      9332579, 9336883, 9341201, 9345503, 9349801, 9354083, 9358399, 9362693, 9367013, 9371311,
      9375637, 9379943, 9384269, 9388601, 9392927, 9397259, 9401569, 9405887, 9410221, 9414551,
      9418883, 9423217, 9427549, 9431887, 9436211, 9440551, 9444893, 9449221, 9453559, 9457907,
      9462239, 9466577, 9470863, 9475201, 9479539, 9483893, 9488233, 9492563, 9496873, 9501229,
      9505583, 9509911, 9514259, 9518617, 9522977, 9527339, 9531701, 9536029, 9540361, 9544729,
      9548999, 9553367, 9557711, 9562057, 9566429, 9570797, 9575147, 9579511, 9583877, 9588247,
      9592619, 9596981, 9601313, 9605671, 9610033, 9614411, 9618767, 9623149, 9627533, 9631913,
      9636299, 9640667, 9645017, 9649403, 9653789, 9658153, 9662537, 9666929, 9671303, 9675697,
      9680087, 9684469, 9688867, 9693263, 9697603, 9701999, 9706399, 9710803, 9715187, 9719587,
      9723979, 9728377, 9732757, 9737159, 9741541, 9745949, 9750361, 9754763, 9759143, 9763553,
      9767969, 9772361, 9776779, 9781193, 9785599, 9790013, 9794429, 9798853, 9803279, 9807689,
      9812087, 9816481, 9820907, 9825311, 9829739, 9834113, 9838547, 9842981, 9847417, 9851837,
      9856261, 9860687, 9865127, 9869567, 9874003, 9878419, 9882863, 9887299, 9891737, 9896171,
      9900601, 9905017, 9909461, 9913901, 9918353, 9922777, 9927221, 9931639, 9936083, 9940537,
      9944953, 9949393, 9953837, 9958283, 9962737, 9967189, 9971653, 9976103, 9980539, 9984991,
      9989437, 9993901, 9998333, 10002803, 10007273, 10011713, 10016137, 10020559, 10025011, 10029451]
    8162017 10029451 3167 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run7 : ∀ x : ℕ, 10029451 ≤ x → x < 12090503 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      10033901, 10038377, 10042847, 10047319, 10051801, 10056283, 10060751, 10065217, 10069687, 10074173,
      10078643, 10083109, 10087591, 10092079, 10096549, 10101023, 10105507, 10109993, 10114483, 10118971,
      10123457, 10127941, 10132439, 10136933, 10141403, 10145887, 10150379, 10154869, 10159363, 10163851,
      10168349, 10172843, 10177309, 10181803, 10186307, 10190819, 10195333, 10199831, 10204343, 10208851,
      10213363, 10217873, 10222393, 10226903, 10231421, 10235933, 10240423, 10244921, 10249429, 10253927,
      10258447, 10262929, 10267457, 10271957, 10276477, 10280987, 10285487, 10290019, 10294549, 10299067,
      10303603, 10308121, 10312657, 10317193, 10321721, 10326247, 10330783, 10335323, 10339867, 10344403,
      10348951, 10353481, 10358011, 10362559, 10367107, 10371659, 10376209, 10380763, 10385303, 10389853,
      10394381, 10398937, 10403483, 10408037, 10412587, 10417117, 10421669, 10426223, 10430789, 10435303,
      10439857, 10444403, 10448951, 10453507, 10458079, 10462643, 10467199, 10471763, 10476331, 10480901,
      10485479, 10490041, 10494619, 10499171, 10503743, 10508321, 10512883, 10517461, 10522027, 10526599,
      10531181, 10535743, 10540333, 10544909, 10549501, 10554091, 10558663, 10563257, 10567849, 10572431,
      10577003, 10581581, 10586153, 10590739, 10595327, 10599917, 10604519, 10609117, 10613693, 10618259,
      10622861, 10627469, 10632071, 10636669, 10641271, 10645879, 10650473, 10655087, 10659673, 10664273,
      10668887, 10673491, 10678103, 10682713, 10687333, 10691953, 10696571, 10701181, 10705789, 10710409,
      10715021, 10719649, 10724251, 10728877, 10733483, 10738093, 10742723, 10747351, 10751987, 10756607,
      10761203, 10765841, 10770479, 10775119, 10779757, 10784399, 10789039, 10793683, 10798321, 10802951,
      10807591, 10812239, 10816889, 10821529, 10826177, 10830829, 10835471, 10840117, 10844773, 10849429,
      10854071, 10858717, 10863373, 10868027, 10872671, 10877327, 10881991, 10886653, 10891303, 10895953,
      10900619, 10905263, 10909909, 10914577, 10919239, 10923859, 10928531, 10933201, 10937869, 10942513,
      10947191, 10951861, 10956541, 10961219, 10965887, 10970569, 10975247, 10979911, 10984579, 10989257,
      10993943, 10998607, 11003287, 11007977, 11012669, 11017339, 11022023, 11026711, 11031401, 11036083,
      11040779, 11045477, 11050177, 11054867, 11059567, 11064259, 11068951, 11073653, 11078359, 11083063,
      11087761, 11092441, 11097131, 11101837, 11106547, 11111209, 11115917, 11120597, 11125277, 11129981,
      11134661, 11139371, 11144083, 11148793, 11153507, 11158183, 11162891, 11167601, 11172313, 11177027,
      11181707, 11186429, 11191157, 11195887, 11200589, 11205289, 11210011, 11214739, 11219471, 11224163,
      11228897, 11233627, 11238347, 11243087, 11247809, 11252533, 11257243, 11261981, 11266709, 11271439,
      11276183, 11280883, 11285609, 11290343, 11295091, 11299843, 11304547, 11309293, 11314033, 11318789,
      11323519, 11328277, 11333017, 11337773, 11342503, 11347261, 11351999, 11356753, 11361509, 11366263,
      11371027, 11375783, 11380547, 11385271, 11390039, 11394809, 11399551, 11404321, 11409077, 11413823,
      11418599, 11423359, 11428127, 11432903, 11437661, 11442419, 11447147, 11451929, 11456707, 11461493,
      11466271, 11471059, 11475817, 11480603, 11485393, 11490169, 11494961, 11499751, 11504543, 11509301,
      11514079, 11518867, 11523653, 11528449, 11533241, 11538041, 11542829, 11547631, 11552413, 11557207,
      11562011, 11566811, 11571619, 11576407, 11581177, 11585969, 11590769, 11595569, 11600359, 11605157,
      11609953, 11614753, 11619571, 11624387, 11629187, 11633971, 11638789, 11643607, 11648423, 11653231,
      11658043, 11662853, 11667679, 11672491, 11677319, 11682149, 11686979, 11691793, 11696621, 11701429,
      11706209, 11711033, 11715857, 11720693, 11725517, 11730343, 11735183, 11740019, 11744861, 11749697,
      11754539, 11759383, 11764231, 11769073, 11773921, 11778763, 11783609, 11788423, 11793277, 11798131,
      11802977, 11807833, 11812687, 11817521, 11822359, 11827219, 11832077, 11836919, 11841779, 11846621,
      11851481, 11856343, 11861197, 11866061, 11870897, 11875769, 11880619, 11885459, 11890309, 11895179,
      11900041, 11904917, 11909783, 11914657, 11919521, 11924389, 11929271, 11934149, 11939029, 11943907,
      11948791, 11953657, 11958523, 11963401, 11968217, 11973079, 11977967, 11982851, 11987743, 11992627,
      11997523, 12002413, 12007291, 12012173, 12017069, 12021959, 12026857, 12031729, 12036631, 12041527,
      12046403, 12051293, 12056201, 12061111, 12065993, 12070897, 12075793, 12080707, 12085609, 12090503]
    10029451 12090503 3478 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run8 : ∀ x : ℕ, 12090503 ≤ x → x < 14343929 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      12095417, 12100327, 12105211, 12110123, 12115039, 12119959, 12124867, 12129781, 12134693, 12139619,
      12144523, 12149447, 12154367, 12159281, 12164179, 12169111, 12174013, 12178921, 12183797, 12188723,
      12193619, 12198553, 12203489, 12208429, 12213353, 12218243, 12223139, 12228079, 12233009, 12237949,
      12242891, 12247817, 12252763, 12257711, 12262631, 12267581, 12272483, 12277427, 12282377, 12287333,
      12292279, 12297227, 12302183, 12307109, 12312067, 12317003, 12321949, 12326891, 12331853, 12336817,
      12341783, 12346723, 12351659, 12356551, 12361513, 12366467, 12371423, 12376381, 12381349, 12386321,
      12391297, 12396269, 12401189, 12406151, 12411131, 12416099, 12421061, 12426041, 12430963, 12435949,
      12440921, 12445907, 12450883, 12455843, 12460793, 12465779, 12470753, 12475747, 12480733, 12485699,
      12490663, 12495661, 12500647, 12505643, 12510613, 12515603, 12520603, 12525587, 12530569, 12535559,
      12540529, 12545527, 12550529, 12555511, 12560521, 12565519, 12570529, 12575527, 12580507, 12585523,
      12590537, 12595553, 12600563, 12605557, 12610573, 12615571, 12620593, 12625609, 12630623, 12635639,
      12640657, 12645667, 12650657, 12655651, 12660671, 12665689, 12670717, 12675749, 12680779, 12685763,
      12690791, 12695803, 12700837, 12705863, 12710897, 12715939, 12720977, 12726019, 12731063, 12736093,
      12741107, 12746143, 12751171, 12756203, 12761219, 12766261, 12771307, 12776353, 12781367, 12786391,
      12791423, 12796477, 12801533, 12806587, 12811607, 12816667, 12821729, 12826763, 12831827, 12836869,
      12841921, 12846979, 12852041, 12857107, 12862169, 12867229, 12872287, 12877331, 12882349, 12887417,
      12892493, 12897569, 12902647, 12907723, 12912773, 12917833, 12922901, 12927983, 12933047, 12938131,
      12943207, 12948293, 12953377, 12958459, 12963499, 12968581, 12973661, 12978737, 12983819, 12988891,
      12993979, 12999061, 13004143, 13009223, 13014319, 13019417, 13024513, 13029581, 13034683, 13039777,
      13044883, 13049987, 13055093, 13060193, 13065301, 13070411, 13075511, 13080593, 13085707, 13090793,
      13095881, 13100981, 13106059, 13111177, 13116293, 13121411, 13126517, 13131623, 13136741, 13141859,
      13146979, 13152089, 13157191, 13162319, 13167439, 13172563, 13177691, 13182817, 13187939, 13193069,
      13198147, 13203283, 13208413, 13213547, 13218671, 13223801, 13228913, 13234043, 13239137, 13244281,
      13249421, 13254551, 13259693, 13264841, 13269983, 13275131, 13280257, 13285397, 13290547, 13295677,
      13300813, 13305961, 13311113, 13316243, 13321403, 13326557, 13331707, 13336831, 13341973, 13347133,
      13352299, 13357441, 13362607, 13367749, 13372901, 13378067, 13383221, 13388393, 13393561, 13398733,
      13403893, 13409051, 13414213, 13419391, 13424569, 13429739, 13434887, 13440059, 13445239, 13450397,
      13455577, 13460749, 13465913, 13471097, 13476283, 13481443, 13486621, 13491811, 13496953, 13502147,
      13507343, 13512539, 13517731, 13522921, 13528093, 13533287, 13538471, 13543669, 13548869, 13554071,
      13559267, 13564471, 13569671, 13574863, 13580071, 13585279, 13590487, 13595683, 13600871, 13606081,
      13611287, 13616503, 13621697, 13626913, 13632133, 13637341, 13642561, 13647779, 13652993, 13658213,
      13663423, 13668637, 13673843, 13679063, 13684291, 13689517, 13694749, 13699981, 13705187, 13710413,
      13715629, 13720859, 13726081, 13731317, 13736551, 13741771, 13747007, 13752227, 13757461, 13762703,
      13767947, 13773187, 13778423, 13783663, 13788911, 13794149, 13799399, 13804631, 13809883, 13815079,
      13820299, 13825549, 13830787, 13836037, 13841287, 13846537, 13851797, 13857047, 13862281, 13867541,
      13872797, 13878047, 13883299, 13888561, 13893829, 13899079, 13904347, 13909601, 13914853, 13920113,
      13925377, 13930649, 13935881, 13941143, 13946411, 13951591, 13956857, 13962119, 13967383, 13972597,
      13977877, 13983161, 13988441, 13993723, 13999009, 14004271, 14009561, 14014853, 14020141, 14025433,
      14030711, 14035979, 14041273, 14046563, 14051839, 14057081, 14062357, 14067643, 14072921, 14078219,
      14083513, 14088817, 14094103, 14099401, 14104711, 14110021, 14115317, 14120627, 14125939, 14131237,
      14136547, 14141863, 14147167, 14152441, 14157749, 14163059, 14168369, 14173673, 14178953, 14184259,
      14189573, 14194871, 14200141, 14205463, 14210773, 14216077, 14221393, 14226721, 14232047, 14237371,
      14242667, 14248001, 14253329, 14258659, 14263993, 14269291, 14274613, 14279953, 14285291, 14290561,
      14295907, 14301253, 14306587, 14311901, 14317229, 14322577, 14327927, 14333251, 14338601, 14343929]
    12090503 14343929 3788 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
lemma run9 : ∀ x : ℕ, 14343929 ≤ x → x < 16779253 →
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  exact certificate [
      14349281, 14354603, 14359897, 14365249, 14370581, 14375939, 14381293, 14386651, 14392009, 14397373,
      14402699, 14408057, 14413423, 14418791, 14424139, 14429497, 14434867, 14440229, 14445601, 14450971,
      14456311, 14461673, 14467021, 14472383, 14477759, 14483129, 14488499, 14493847, 14499203, 14504579,
      14509951, 14515309, 14520691, 14526077, 14531459, 14536831, 14542219, 14547583, 14552959, 14558347,
      14563741, 14569111, 14574503, 14579893, 14585287, 14590687, 14596079, 14601473, 14606873, 14612251,
      14617649, 14623051, 14628457, 14633851, 14639213, 14644579, 14649961, 14655373, 14660771, 14666167,
      14671577, 14676989, 14682401, 14687791, 14693207, 14698627, 14704009, 14709389, 14714773, 14720183,
      14725577, 14731001, 14736413, 14741813, 14747233, 14752631, 14758061, 14763487, 14768899, 14774329,
      14779759, 14785193, 14790623, 14796059, 14801491, 14806931, 14812367, 14817809, 14823251, 14828689,
      14834123, 14839567, 14845003, 14850413, 14855849, 14861299, 14866739, 14872183, 14877623, 14883059,
      14888509, 14893937, 14899349, 14904739, 14910191, 14915651, 14921107, 14926567, 14931989, 14937437,
      14942891, 14948347, 14953801, 14959253, 14964707, 14970143, 14975603, 14981059, 14986523, 14991997,
      14997457, 15002899, 15008363, 15013777, 15019223, 15024703, 15030181, 15035639, 15041119, 15046601,
      15052069, 15057547, 15063023, 15068507, 15073987, 15079469, 15084947, 15090421, 15095911, 15101357,
      15106849, 15112301, 15117797, 15123271, 15128767, 15134257, 15139757, 15145243, 15150743, 15156247,
      15161747, 15167249, 15172741, 15178249, 15183731, 15189233, 15194713, 15200203, 15205699, 15211199,
      15216703, 15222197, 15227713, 15233227, 15238733, 15244253, 15249763, 15255281, 15260803, 15266299,
      15271813, 15277333, 15282823, 15288341, 15293869, 15299381, 15304909, 15310423, 15315947, 15321457,
      15326959, 15332491, 15338009, 15343547, 15349067, 15354583, 15360109, 15365641, 15371173, 15376667,
      15382183, 15387709, 15393253, 15398791, 15404309, 15409841, 15415373, 15420907, 15426451, 15431993,
      15437533, 15443081, 15448637, 15454189, 15459739, 15465299, 15470843, 15476389, 15481933, 15487471,
      15493021, 15498559, 15504121, 15509657, 15515219, 15520789, 15526337, 15531883, 15537437, 15543001,
      15548569, 15554137, 15559669, 15565243, 15570809, 15576389, 15581941, 15587519, 15593101, 15598679,
      15604247, 15609827, 15615409, 15620987, 15626561, 15632143, 15637709, 15643301, 15648887, 15654469,
      15660031, 15665623, 15671197, 15676781, 15682367, 15687961, 15693541, 15699119, 15704713, 15710309,
      15715901, 15721487, 15727087, 15732683, 15738269, 15743867, 15749477, 15755063, 15760673, 15766273,
      15771883, 15777499, 15783109, 15788719, 15794333, 15799933, 15805513, 15811127, 15816743, 15822361,
      15827983, 15833599, 15839183, 15844771, 15850379, 15856003, 15861589, 15867209, 15872833, 15878419,
      15884051, 15889669, 15895291, 15900881, 15906511, 15912151, 15917791, 15923399, 15929029, 15934663,
      15940307, 15945947, 15951587, 15957223, 15962857, 15968467, 15974093, 15979723, 15985339, 15990983,
      15996637, 16002281, 16007923, 16013567, 16019209, 16024867, 16030523, 16036147, 16041803, 16047463,
      16053127, 16058789, 16064449, 16070113, 16075777, 16081423, 16087081, 16092749, 16098421, 16104079,
      16109749, 16115413, 16121089, 16126757, 16132411, 16138027, 16143697, 16149349, 16155031, 16160699,
      16166357, 16172041, 16177723, 16183379, 16189051, 16194719, 16200367, 16206059, 16211747, 16217437,
      16223111, 16228801, 16234489, 16240183, 16245877, 16251577, 16257271, 16262969, 16268671, 16274371,
      16280071, 16285769, 16291463, 16297153, 16302859, 16308569, 16314241, 16319911, 16325563, 16331267,
      16336981, 16342691, 16348403, 16354109, 16359787, 16365493, 16371211, 16376929, 16382629, 16388311,
      16394003, 16399729, 16405451, 16411177, 16416901, 16422617, 16428343, 16434073, 16439791, 16445521,
      16451251, 16456987, 16462723, 16468457, 16474193, 16479929, 16485653, 16491379, 16497121, 16502839,
      16508563, 16514297, 16520027, 16525757, 16531499, 16537237, 16542983, 16548713, 16554449, 16560199,
      16565947, 16571699, 16577453, 16583209, 16588967, 16594717, 16600477, 16606237, 16611989, 16617739,
      16623493, 16629259, 16635019, 16640779, 16646537, 16652291, 16658053, 16663819, 16669591, 16675363,
      16681123, 16686899, 16692673, 16698427, 16704197, 16709971, 16715737, 16721479, 16727261, 16733039,
      16738819, 16744601, 16750387, 16756163, 16761929, 16767701, 16773487, 16779253]
    14343929 16779253 4097 (by decide +kernel) (by decide +kernel)

lemma finite_cover (x : ℕ) (hx : 10 ^ 6 ≤ x) (hi : x < 2 ^ 24) :
    ∃ c : ℕ, c.Prime ∧ x < c ∧ (c-x)^2 < 2*x := by
  by_cases h0 : x < 1712639
  · exact run0 x (by omega) h0
  by_cases h1 : x < 2617633
  · exact run1 x (by omega) h1
  by_cases h2 : x < 3714527
  · exact run2 x (by omega) h2
  by_cases h3 : x < 5004451
  · exact run3 x (by omega) h3
  by_cases h4 : x < 6487003
  · exact run4 x (by omega) h4
  by_cases h5 : x < 8162017
  · exact run5 x (by omega) h5
  by_cases h6 : x < 10029451
  · exact run6 x (by omega) h6
  by_cases h7 : x < 12090503
  · exact run7 x (by omega) h7
  by_cases h8 : x < 14343929
  · exact run8 x (by omega) h8
  exact run9 x (by omega) (by omega)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a063535_R1.H1 := by
  intro h1 h2 h3 h4 k hk
  rcases lt_or_ge (Nat.nth Nat.Prime k) (2 ^ 24) with hlo | hhi
  · obtain ⟨c,hc,hl,hu⟩ := finite_cover _ hk hlo
    apply of_witness hc hl
    rw [sq] at hu
    have hs : c - Nat.nth Nat.Prime k ≤ Nat.sqrt (2 * Nat.nth Nat.Prime k - 1) :=
      Nat.le_sqrt.mpr (by omega)
    omega
  · obtain ⟨c,hc,hl,hu⟩ := sieve_witness h1 h2 h3 h4 _ (Nat.prime_nth_prime k) hhi
    exact of_witness hc hl hu

end OMA.R_oeis_a063535_R1_H1_R1
