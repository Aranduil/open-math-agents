import OMAStatements.S_oeis_a187822

/-!
# Parity, endpoint exclusions, and regime decomposition for OEIS A187822

Credit: @qma951654-ctrl. Let `primeCount k` count the prime partial sums of the
positive divisors of `k` taken in increasing order. We establish two unconditional
structural bounds directly in this reduction:

1. For every positive odd integer `k`, only odd divisor ranks `≥ 3` can produce
   an odd partial sum exceeding `2`, so `primeCount k ≤ (τ(k) - 1) / 2`.
2. For every even squarefree integer `k = 2u` with `ω(k) ≥ 3`, odd endpoints obey
   the rank-parity bound while both the top divisor `2u` (partial sum `3σ(u)`) and
   the third-largest divisor `2(u / u.minFac)` (partial sum `3(σ(u) - u) ≥ 12`) are
   even with composite partial sums, giving `primeCount k + 3 ≤ 3 · 2^(ω(k) - 2)`
   (attained at `k = 30`).

Combining these bounds with `primeCount k < τ(k)` reduces `OMA.S_oeis_a187822.main`
to four disjoint, `IsLeast`-free witness statements:
- `H1`: exact minimal even (and for `n ≥ 2`, non-squarefree) witnesses for `1 ≤ n ≤ 14`;
- `H2`: dominance over all even squarefree integers with `5` or `6` prime factors;
- `H3`: dominance over odd integers with `τ(k) ≥ 31` and `primeCount k ≥ 15`;
- `H4`: dominance over even squarefree integers with `ω(k) ≥ 7` and `primeCount k ≥ 15`.
-/

namespace OMA.R_oeis_a187822_R1
open Finset OMA.S_oeis_a187822

/-- Exact minimal witnesses for the first fourteen positive prime-prefix counts. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 14 →
    ∃ w : ℕ, 0 < w ∧ Even w ∧ (2 ≤ n → ¬ Squarefree w) ∧ primeCount w = n ∧
      ∀ m : ℕ, 0 < m → m < w → primeCount m ≠ n

/-- Every even squarefree integer with five or six distinct prime factors and at
least fifteen prime divisor-prefix sums has a strictly smaller positive witness
with the same prime-prefix count. -/
def H2 : Prop :=
  ∀ k : ℕ, Squarefree k → Even k →
    5 ≤ k.primeFactors.card → k.primeFactors.card ≤ 6 → 15 ≤ primeCount k →
    ∃ w : ℕ, 0 < w ∧ w < k ∧ primeCount w = primeCount k

/-- Every odd integer with at least 31 divisors and at least 15 prime
divisor-prefix sums has a strictly smaller positive witness with the same count. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → 31 ≤ k.divisors.card → 15 ≤ primeCount k →
    ∃ w : ℕ, 0 < w ∧ w < k ∧ primeCount w = primeCount k

/-- Every even squarefree integer with at least seven distinct prime factors and
at least fifteen prime divisor-prefix sums has a strictly smaller positive
witness with the same count. -/
def H4 : Prop :=
  ∀ k : ℕ, Squarefree k → Even k → 7 ≤ k.primeFactors.card → 15 ≤ primeCount k →
    ∃ w : ℕ, 0 < w ∧ w < k ∧ primeCount w = primeCount k

theorem primeCount_lt_divisorCount {k : ℕ} (hk : 0 < k) :
    primeCount k < k.divisors.card := by
  unfold primeCount
  apply card_lt_card
  apply filter_ssubset.mpr
  have hone : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk.ne'
  refine ⟨1, hone, ?_⟩
  have hprefix : k.divisors.filter (· ≤ 1) = {1} := by
    ext d
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => le_antisymm h.2 (Nat.pos_of_mem_divisors h.1),
      fun h => by subst d; exact ⟨hone, le_rfl⟩⟩
  simpa only [hprefix, sum_singleton] using Nat.not_prime_one

theorem card_divisors_of_squarefree {k : ℕ} (hs : Squarefree k) :
    k.divisors.card = 2 ^ k.primeFactors.card := by
  have hk : k ≠ 0 := hs.ne_zero
  rw [Nat.card_divisors hk]
  calc
    _ = ∏ _p ∈ k.primeFactors, (2 : ℕ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hprime, hdvd⟩ := (Nat.mem_primeFactors_of_ne_zero hk).mp hp
      rw [Nat.factorization_eq_one_of_squarefree hs hprime hdvd]
    _ = _ := by simp

private lemma prefix_card_lt {k a b : ℕ} (hab : a < b) (hb : b ∈ k.divisors) :
    (k.divisors.filter (· ≤ a)).card < (k.divisors.filter (· ≤ b)).card := by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨b, mem_filter.mpr ⟨hb, le_rfl⟩, fun h => hab.not_ge (mem_filter.mp h).2⟩
  · intro i hi
    obtain ⟨hi, hia⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, hia.trans hab.le⟩

private lemma prefix_one {k : ℕ} (hk : 0 < k) : k.divisors.filter (· ≤ 1) = {1} := by
  ext i
  simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨hi, hi1⟩ => le_antisymm hi1 (Nat.pos_of_mem_divisors hi),
    fun h => by subst h; exact ⟨Nat.one_mem_divisors.mpr hk.ne', le_rfl⟩⟩

theorem odd_primeCount_bound {k : ℕ} (hk : 0 < k) (ho : Odd k) :
    primeCount k ≤ (k.divisors.card - 1) / 2 := by
  let divisorPrefix (d : ℕ) := k.divisors.filter (· ≤ d)
  have prime_rk : ∀ {d : ℕ}, d ∈ k.divisors → (∑ i ∈ divisorPrefix d, i).Prime →
      1 < (divisorPrefix d).card ∧ Odd (divisorPrefix d).card := by
    intro d hd hp
    have hpos := Nat.pos_of_mem_divisors hd
    have hne : d ≠ 1 := by
      rintro rfl
      exact Nat.not_prime_one (by simpa [divisorPrefix, prefix_one hk] using hp)
    have hgt : 1 < d := by omega
    have hc := prefix_card_lt hgt hd
    rw [prefix_one hk, card_singleton] at hc
    have hod := ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    have hlarge : 2 < d := by obtain ⟨t, ht⟩ := hod; omega
    have hsum : d ≤ ∑ i ∈ divisorPrefix d, i :=
      single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
        (mem_filter.mpr ⟨hd, le_rfl⟩)
    have hodd := hp.odd_of_ne_two (by omega)
    have hall : ((divisorPrefix d).filter fun i => Odd i) = divisorPrefix d :=
      filter_eq_self.mpr fun _ hi => ho.of_dvd_nat (Nat.dvd_of_mem_divisors (mem_filter.mp hi).1)
    have hcard := (odd_sum_iff_odd_card_odd (s := divisorPrefix d) (fun i => i)).mp hodd
    exact ⟨hc, by simpa [hall] using hcard⟩
  let good := k.divisors.filter fun d => (∑ i ∈ divisorPrefix d, i).Prime
  let bound := (k.divisors.card - 1) / 2
  change good.card ≤ bound
  have hmap : Set.MapsTo (fun d => (divisorPrefix d).card / 2) (good : Set ℕ) (Icc 1 bound) := by
    intro d hd
    obtain ⟨hd, hp⟩ := mem_filter.mp hd
    obtain ⟨hg, ⟨t, ht⟩⟩ := prime_rk hd hp
    have hmax : (divisorPrefix d).card ≤ k.divisors.card := card_le_card (filter_subset _ _)
    have hteq : (divisorPrefix d).card = 2 * t + 1 := ht
    apply mem_Icc.mpr
    change 1 ≤ (divisorPrefix d).card / 2 ∧ (divisorPrefix d).card / 2 ≤ (k.divisors.card - 1) / 2
    omega
  have hinj : (good : Set ℕ).InjOn (fun d => (divisorPrefix d).card / 2) := by
    intro a ha b hb hab
    obtain ⟨ha, hpa⟩ := mem_filter.mp ha
    obtain ⟨hb, hpb⟩ := mem_filter.mp hb
    obtain ⟨_, ⟨ta, hta⟩⟩ := prime_rk ha hpa
    obtain ⟨_, ⟨tb, htb⟩⟩ := prime_rk hb hpb
    change (divisorPrefix a).card / 2 = (divisorPrefix b).card / 2 at hab
    dsimp only [divisorPrefix] at hta htb hab
    rcases lt_trichotomy a b with h | h | h
    · have := prefix_card_lt h hb; omega
    · exact h
    · have := prefix_card_lt h ha; omega
  simpa using card_le_card_of_injOn _ hmap hinj

private lemma card_odd_divisors_twice {k : ℕ} (hs : Squarefree k) (he : Even k) :
    (k.divisors.filter (fun i => Odd i)).card * 2 = k.divisors.card := by
  obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp he
  have hcop : (2 : ℕ).Coprime t :=
    Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs)
  have ht : t ≠ 0 := right_ne_zero_of_mul hs.ne_zero
  have hfilter : (2 * t).divisors.filter (fun i => Odd i) = t.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, ho⟩
      exact ⟨ho.coprime_two_right.dvd_of_dvd_mul_left hd.1, ht⟩
    · intro hd
      exact ⟨⟨dvd_mul_of_dvd_right hd.1 _, hs.ne_zero⟩, hcop.odd_of_left.of_dvd_nat hd.1⟩
  rw [hfilter, hcop.card_divisors_mul]
  have htwo : (Nat.divisors 2).card = 2 := by decide
  rw [htwo, Nat.mul_comm]

private lemma primeFactors_of_prime {p : ℕ} (hp : p.Prime) : p.primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, mem_singleton]
  exact ⟨fun ⟨hq, hd, _⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hd,
    fun h => by subst h; exact ⟨hp, dvd_refl _, hp.ne_zero⟩⟩

private lemma odd_coprime_two_of_squarefree {u : ℕ} (hs : Squarefree (2 * u)) :
    Odd u ∧ Nat.Coprime 2 u ∧ Squarefree u ∧ u ≠ 0 := by
  have hrel : IsRelPrime 2 u := IsRelPrime.of_squarefree_mul hs
  have hcop : Nat.Coprime 2 u := Nat.coprime_iff_isRelPrime.mpr hrel
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hs.ne_zero
  have hsq : Squarefree u := hs.squarefree_of_dvd (dvd_mul_left u 2)
  have hodd : Odd u := Nat.odd_iff.mpr (by
    have hnd : ¬ 2 ∣ u := fun h => by
      have := Nat.dvd_gcd (dvd_refl 2) h
      rw [hcop.gcd_eq_one] at this
      omega
    omega)
  exact ⟨hodd, hcop, hsq, hu0⟩

private lemma card_primeFactors_odd_part {u : ℕ} (hs : Squarefree (2 * u)) :
    (2 * u).primeFactors.card = u.primeFactors.card + 1 := by
  obtain ⟨_, hcop, _, _⟩ := odd_coprime_two_of_squarefree hs
  rw [hcop.primeFactors_mul, card_union_of_disjoint hcop.disjoint_primeFactors,
    primeFactors_of_prime Nat.prime_two, card_singleton, add_comm]

private lemma sum_divisors_two_mul {u : ℕ} (hcop : Nat.Coprime 2 u) (hu0 : u ≠ 0) :
    ∑ d ∈ (2 * u).divisors, d = 3 * ∑ x ∈ u.divisors, x := by
  have hmul : (2 * u).divisors = ((2 : ℕ).divisors ×ˢ u.divisors).image (fun p => p.1 * p.2) := by
    ext d
    simp only [mem_image, mem_product, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, _⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
      exact ⟨⟨a, b⟩, ⟨⟨ha, by decide⟩, ⟨hb, hu0⟩⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul ha hb, mul_ne_zero (by decide) hu0⟩
  rw [hmul, sum_image]
  · rw [sum_product]
    have hinner : ∀ x : ℕ, ∑ y ∈ u.divisors, x * y = x * ∑ y ∈ u.divisors, y :=
      fun x => (Finset.mul_sum u.divisors (fun y => y) x).symm
    simp_rw [hinner, ← Finset.sum_mul]
    have h2 : ∑ x ∈ (2 : ℕ).divisors, x = 3 := by decide
    rw [h2]
  · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [mem_coe, mem_product, Nat.mem_divisors] at h1 h2
    have hc1 : Nat.Coprime a1 b2 := (hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
    have hc2 : Nat.Coprime a2 b1 := (hcop.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
    have haeq : a1 = a2 := Nat.dvd_antisymm
      (hc1.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩) (hc2.dvd_of_dvd_mul_right ⟨b2, heq⟩)
    subst haeq
    have ha0 : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1 (by decide)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha0 heq)

private lemma not_prime_of_two_primeFactors {u : ℕ} (hu2 : 2 ≤ u.primeFactors.card) :
    1 < u ∧ ¬ u.Prime := by
  have hu1 : 1 < u := by
    by_contra! hle
    have hemp : u.primeFactors = ∅ := by
      ext q
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hd, _⟩
        have := hq.two_le
        have : q ≤ u := Nat.le_of_dvd (by omega) hd
        omega
      · intro h; cases h
    rw [hemp, card_empty] at hu2
    omega
  refine ⟨hu1, fun hpu => ?_⟩
  rw [primeFactors_of_prime hpu, card_singleton] at hu2
  omega

private lemma filter_gt_third_divisor {u : ℕ} (hs : Squarefree (2 * u))
    (hu2 : 2 ≤ u.primeFactors.card) :
    (2 * u).divisors.filter (fun e => ¬ e ≤ 2 * (u / u.minFac)) = {u, 2 * u} := by
  obtain ⟨hodd, _, _, hu0⟩ := odd_coprime_two_of_squarefree hs
  obtain ⟨hu1, _⟩ := not_prime_of_two_primeFactors hu2
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime hu1.ne'
  have hpu : p ∣ u := Nat.minFac_dvd u
  have hpodd : Odd p := hodd.of_dvd_nat hpu
  have hp_ge2 := hp.two_le
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hpodd; omega
  let q := u / p
  have hpq : p * q = u := Nat.mul_div_cancel' hpu
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, mul_zero] at hpq; exact (hu0 hpq.symm).elim
    · exact hpos
  ext e
  simp only [mem_filter, mem_insert, mem_singleton, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hgt⟩
    have hgt' : 2 * q < e := Nat.lt_of_not_ge hgt
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · simp at hc; omega
      · exact hpos
    have hlt_p : c < p := by
      by_contra! hge
      have h1 : 2 * q + 1 ≤ e := hgt'
      have h2 : p * (2 * q + 1) ≤ e * c := by nlinarith
      have h3 : e * c = 2 * (p * q) := by rw [← hc, hpq]
      nlinarith
    have hcop_cu : Nat.Coprime c u := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let g := Nat.gcd c u
      have hgp : g.minFac.Prime := Nat.minFac_prime hne
      have hg_c : g.minFac ∣ c := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left c u)
      have hg_u : g.minFac ∣ u := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right c u)
      have hple : p ≤ g.minFac := Nat.minFac_le_of_dvd hgp.two_le hg_u
      have hcle : g.minFac ≤ c := Nat.le_of_dvd hc0 hg_c
      omega
    have hc2 : c ∣ 2 := hcop_cu.dvd_of_dvd_mul_right ⟨e, by linarith⟩
    have hcle2 : c ≤ 2 := Nat.le_of_dvd (by decide) hc2
    rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
    · right; omega
    · left; omega
  · rintro (heq | heq)
    · rw [heq]
      refine ⟨⟨dvd_mul_left u 2, mul_ne_zero (by decide) hu0⟩, ?_⟩
      change ¬ u ≤ 2 * q
      nlinarith
    · rw [heq]
      refine ⟨⟨dvd_refl _, mul_ne_zero (by decide) hu0⟩, ?_⟩
      change ¬ 2 * u ≤ 2 * q
      nlinarith

theorem even_squarefree_count_bound_sharp {k : ℕ} (hs : Squarefree k) (he : Even k)
    (hr : 3 ≤ k.primeFactors.card) :
    primeCount k + 3 ≤ 3 * 2 ^ (k.primeFactors.card - 2) := by
  obtain ⟨u, rfl⟩ := even_iff_two_dvd.mp he
  obtain ⟨hodd, hcop, _, hu0⟩ := odd_coprime_two_of_squarefree hs
  have hcard_pf := card_primeFactors_odd_part hs
  have hu2 : 2 ≤ u.primeFactors.card := by omega
  obtain ⟨hu1, hnprime⟩ := not_prime_of_two_primeFactors hu2
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime hu1.ne'
  have hpu : p ∣ u := Nat.minFac_dvd u
  have hpodd : Odd p := hodd.of_dvd_nat hpu
  have hp_ge2 := hp.two_le
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hpodd; omega
  let q := u / p
  have hpq : p * q = u := Nat.mul_div_cancel' hpu
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, mul_zero] at hpq; exact (hu0 hpq.symm).elim
    · exact hpos
  let d0 := 2 * q
  let k := 2 * u
  let prefixDivs (d : ℕ) := k.divisors.filter (· ≤ d)
  let oddDivs := k.divisors.filter (fun d => Odd d)
  let primeEnds := k.divisors.filter (fun d => (∑ e ∈ prefixDivs d, e).Prime)
  let evenDivs := k.divisors.filter (fun d => ¬ Odd d)

  have hd0_not_prime : d0 ∉ primeEnds := by
    intro hmem
    have hpr := (mem_filter.mp hmem).2
    have hsplit := sum_filter_add_sum_filter_not k.divisors (· ≤ d0) (fun e => e)
    have hgt : k.divisors.filter (fun e => ¬ e ≤ d0) = {u, 2 * u} :=
      filter_gt_third_divisor hs hu2
    rw [hgt, sum_pair (by omega), sum_divisors_two_mul hcop hu0] at hsplit
    have hmem_u : u ∈ u.divisors := Nat.mem_divisors_self u hu0
    have herase := add_sum_erase u.divisors (fun x => x) hmem_u
    have hone_mem : 1 ∈ u.divisors.erase u :=
      mem_erase.mpr ⟨by omega, Nat.one_mem_divisors.mpr hu0⟩
    have hp_ne_u : p ≠ u := fun h => hnprime (h ▸ hp)
    have hp_mem : p ∈ (u.divisors.erase u).erase 1 :=
      mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨hp_ne_u, Nat.mem_divisors.mpr ⟨hpu, hu0⟩⟩⟩
    have hrest_ge : 4 ≤ ∑ x ∈ u.divisors.erase u, x := by
      have h1 := add_sum_erase (u.divisors.erase u) (fun x => x) hone_mem
      have h2 : p ≤ ∑ x ∈ (u.divisors.erase u).erase 1, x :=
        single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hp_mem
      omega
    have hsum_eq : ∑ e ∈ prefixDivs d0, e = 3 * ∑ x ∈ u.divisors.erase u, x := by
      change ∑ e ∈ k.divisors.filter (· ≤ d0), e = _
      omega
    have hdvd3 : 3 ∣ ∑ e ∈ prefixDivs d0, e := ⟨_, hsum_eq⟩
    exact Nat.not_prime_of_dvd_of_lt hdvd3 (by decide) (by omega) hpr

  have hk_pos : 0 < k := by dsimp [k]; omega
  let t := 2 ^ ((2 * u).primeFactors.card - 2)
  have hd_card := card_divisors_of_squarefree hs
  have hr' : (2 * u).primeFactors.card = ((2 * u).primeFactors.card - 2) + 2 := by omega
  have hsize : k.divisors.card = 4 * t := by
    calc
      k.divisors.card = 2 ^ (2 * u).primeFactors.card := hd_card
      _ = 2 ^ (((2 * u).primeFactors.card - 2) + 2) := congrArg (2 ^ ·) hr'
      _ = 4 * t := by simp [t, pow_add, Nat.mul_comm]
  have hhalf := card_odd_divisors_twice hs he
  change oddDivs.card * 2 = k.divisors.card at hhalf
  have hod : oddDivs.card = 2 * t := by omega

  have hk_not_prime : k ∉ primeEnds := by
    intro hmem
    have hp_k := (mem_filter.mp hmem).2
    have hpfx : prefixDivs k = k.divisors :=
      filter_eq_self.mpr fun x hx => Nat.le_of_dvd hk_pos (Nat.dvd_of_mem_divisors hx)
    rw [hpfx, sum_divisors_two_mul hcop hu0] at hp_k
    have h1mem : 1 ∈ u.divisors := Nat.one_mem_divisors.mpr hu0
    have humem : u ∈ u.divisors.erase 1 := mem_erase.mpr ⟨by omega, Nat.mem_divisors_self u hu0⟩
    have hsum_gt : 2 ≤ ∑ x ∈ u.divisors, x := by
      have h1 := add_sum_erase u.divisors (fun x => x) h1mem
      have h2 : u ≤ ∑ x ∈ u.divisors.erase 1, x :=
        single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) humem
      omega
    exact Nat.not_prime_of_dvd_of_lt ⟨_, rfl⟩ (by decide : 2 ≤ 3) (by omega) hp_k

  have hk_even : k ∈ evenDivs :=
    mem_filter.mpr ⟨Nat.mem_divisors_self k hk_pos.ne', Nat.not_odd_iff_even.mpr he⟩
  have hd0_dvd : d0 ∣ k := ⟨p, by dsimp [d0, k]; nlinarith⟩
  have hd0_ne : d0 ≠ k := by dsimp [d0, k]; nlinarith
  have hd0_even : d0 ∈ evenDivs.erase k :=
    mem_erase.mpr ⟨hd0_ne, mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd0_dvd, hk_pos.ne'⟩, Nat.not_odd_iff_even.mpr ⟨q, by dsimp [d0]; ring⟩⟩⟩
  have heven_sub : primeEnds.filter (fun d => ¬ Odd d) ⊆ (evenDivs.erase k).erase d0 := by
    intro d hd
    obtain ⟨hpe, hno⟩ := mem_filter.mp hd
    exact mem_erase.mpr ⟨fun h => hd0_not_prime (h ▸ hpe),
      mem_erase.mpr ⟨fun h => hk_not_prime (h ▸ hpe),
        mem_filter.mpr ⟨(mem_filter.mp hpe).1, hno⟩⟩⟩
  have heven_card : (primeEnds.filter (fun d => ¬ Odd d)).card + 2 ≤ evenDivs.card := by
    have hc := card_le_card heven_sub
    have he1 := card_erase_add_one hd0_even
    have he2 := card_erase_add_one hk_even
    omega

  let oddRank (d : ℕ) := (oddDivs.filter (· ≤ d)).card
  have odd_rank_lt : ∀ {a b : ℕ}, a < b → b ∈ oddDivs → oddRank a < oddRank b := by
    intro a b hab hb
    apply card_lt_card
    apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨b, mem_filter.mpr ⟨hb, le_rfl⟩, fun hh => hab.not_ge (mem_filter.mp hh).2⟩
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hab.le⟩
  have first_pfx : prefixDivs 1 = {1} := prefix_one hk_pos
  have rank_eq : ∀ d, oddRank d = ((prefixDivs d).filter (fun e => Odd e)).card := by
    intro d
    apply congrArg Finset.card
    ext e
    simp only [oddDivs, prefixDivs, mem_filter, and_left_comm, and_comm]
  have odd_prime_rk : ∀ {d : ℕ}, d ∈ primeEnds.filter (fun x => Odd x) →
      1 < oddRank d ∧ Odd (oddRank d) := by
    intro d hd
    obtain ⟨hd, ho⟩ := mem_filter.mp hd
    obtain ⟨hd, hp'⟩ := mem_filter.mp hd
    have hne : d ≠ 1 := by
      rintro rfl
      exact Nat.not_prime_one (by simpa only [first_pfx, sum_singleton] using hp')
    have hlarge : 2 < d := by obtain ⟨v, hv⟩ := ho; omega
    have hone : oddRank 1 = 1 := by rw [rank_eq, first_pfx]; decide
    have hsum : d ≤ ∑ e ∈ prefixDivs d, e :=
      single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) (mem_filter.mpr ⟨hd, le_rfl⟩)
    have hodd_sum := hp'.odd_of_ne_two (by omega)
    have hodd_rk : Odd (oddRank d) := by
      rw [rank_eq]
      exact (odd_sum_iff_odd_card_odd (s := prefixDivs d) (fun i => i)).mp hodd_sum
    exact ⟨hone ▸ odd_rank_lt (by omega) (mem_filter.mpr ⟨hd, ho⟩), hodd_rk⟩
  let goodOdd := primeEnds.filter (fun d => Odd d)
  have hmap : Set.MapsTo (fun d => oddRank d / 2) (goodOdd : Set ℕ) (Icc 1 (t - 1)) := by
    intro d hd
    obtain ⟨hg, ⟨v, hv⟩⟩ := odd_prime_rk hd
    have hrk : oddRank d ≤ oddDivs.card := card_le_card (filter_subset _ _)
    have hrk_eq : oddRank d = 2 * v + 1 := hv
    have hod_eq : oddDivs.card = 2 * t := hod
    apply mem_Icc.mpr
    change 1 ≤ oddRank d / 2 ∧ oddRank d / 2 ≤ t - 1
    omega
  have hinj : (goodOdd : Set ℕ).InjOn (fun d => oddRank d / 2) := by
    intro a ha b hb heq
    obtain ⟨_, ⟨va, hva⟩⟩ := odd_prime_rk ha
    obtain ⟨_, ⟨vb, hvb⟩⟩ := odd_prime_rk hb
    have memO (x : ℕ) (hx : x ∈ goodOdd) : x ∈ oddDivs := by
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx1).1, hx2⟩
    change oddRank a / 2 = oddRank b / 2 at heq
    rcases lt_trichotomy a b with h | h | h
    · have := odd_rank_lt h (memO _ hb); omega
    · exact h
    · have := odd_rank_lt h (memO _ ha); omega
  have hodd_card : (primeEnds.filter (fun d => Odd d)).card + 1 ≤ t := by
    have hc : goodOdd.card ≤ t - 1 := by simpa using card_le_card_of_injOn _ hmap hinj
    have ht_pos : 0 < t := pow_pos (by decide) _
    change goodOdd.card + 1 ≤ t
    omega

  have htotal := card_filter_add_card_filter_not (s := primeEnds) (fun d : ℕ => Odd d)
  have hparts := card_filter_add_card_filter_not (s := k.divisors) (fun d : ℕ => Odd d)
  change oddDivs.card + evenDivs.card = k.divisors.card at hparts
  change primeEnds.card + 3 ≤ 3 * t
  omega

/-- An even squarefree integer with at least 15 prime partial sums must have at
least five distinct prime factors. -/
theorem five_le_primeFactors_of_even_squarefree {k : ℕ}
    (hs : Squarefree k) (he : Even k) (h15 : 15 ≤ primeCount k) :
    5 ≤ k.primeFactors.card := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hs.ne_zero
  by_contra! hlt
  by_cases h2 : k.primeFactors.card ≤ 2
  · have hlt_div := primeCount_lt_divisorCount hk_pos
    rw [card_divisors_of_squarefree hs] at hlt_div
    have hpow : (2 : ℕ) ^ k.primeFactors.card ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) h2
    omega
  · have hge3 : 3 ≤ k.primeFactors.card := by omega
    have hsharp := even_squarefree_count_bound_sharp hs he hge3
    have hpow : (2 : ℕ) ^ (k.primeFactors.card - 2) ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a187822.main := by
  intro h1 h2 h3 h4 n k hk
  have hk_pos : 0 < k := hk.1.1
  have hk_eq : primeCount k = n := hk.1.2
  have heven : 0 < n → Even k := by
    intro hn0
    by_cases hn14 : n ≤ 14
    · obtain ⟨w, hw_pos, hw_ev, _, hw_cnt, hw_min⟩ := h1 n hn0 hn14
      have hle : k ≤ w := hk.2 ⟨hw_pos, hw_cnt⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hw_ev
      · exact (hw_min k hk_pos hlt hk_eq).elim
    · by_contra hnot_ev
      have ho : Odd k := Nat.not_even_iff_odd.mp hnot_ev
      have hub := odd_primeCount_bound hk_pos ho
      have htau31 : 31 ≤ k.divisors.card := by omega
      obtain ⟨w, hw_pos, hw_lt, hw_cnt⟩ := h3 k ho htau31 (by omega)
      have hle : k ≤ w := hk.2 ⟨hw_pos, hw_cnt.trans hk_eq⟩
      omega
  refine ⟨heven, ?_⟩
  intro hn1 hsqf
  have hev : Even k := heven (by omega)
  by_cases hn14 : n ≤ 14
  · obtain ⟨w, hw_pos, _, hw_nsqf, hw_cnt, hw_min⟩ := h1 n (by omega) hn14
    have hle : k ≤ w := hk.2 ⟨hw_pos, hw_cnt⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hw_nsqf hn1 hsqf
    · exact hw_min k hk_pos hlt hk_eq
  · have h15 : 15 ≤ primeCount k := by omega
    have hge5 := five_le_primeFactors_of_even_squarefree hsqf hev h15
    by_cases hle6 : k.primeFactors.card ≤ 6
    · obtain ⟨w, hw_pos, hw_lt, hw_cnt⟩ := h2 k hsqf hev hge5 hle6 h15
      have hle : k ≤ w := hk.2 ⟨hw_pos, hw_cnt.trans hk_eq⟩
      omega
    · obtain ⟨w, hw_pos, hw_lt, hw_cnt⟩ := h4 k hsqf hev (by omega) h15
      have hle : k ≤ w := hk.2 ⟨hw_pos, hw_cnt.trans hk_eq⟩
      omega

end OMA.R_oeis_a187822_R1
