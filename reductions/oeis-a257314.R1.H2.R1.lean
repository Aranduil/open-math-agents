import OMAReductions.R_oeis_a257314_R1

-- Reduction oeis-a257314.R1.H2.R1 of step oeis-a257314.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a257314_R1_H2_R1

/-!
A reciprocal-sum criterion for the greedy walk on shifted primes.

If a value is missed, every fixed prime eventually disappears. Write q for the
least prime factor of a late term m. A shifted prime divisible by both q and 3
is then unused as soon as q exceeds all earlier terms divisible by 3.
H1 supplies one at most q^6, so greed bounds the successor by q^6.

If m is at least q^12, charge its reciprocal to the squared reciprocal of
its successor. Distinctness makes these charges summable. In the other case
m and the prime m - 16 both avoid small factors, so H2 gives a summable
bound over dyadic intervals. H3 excludes convergence of the whole series.
-/

open OMA.S_oeis_a257314

-- The greedy invariants and propagation lemmas through spread are from
-- the proved part of the second reduction by @survexman, via the LTS Wiki.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L25-L27 (via LTS Wiki)
private lemma coprime16 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : Nat.Coprime 16 q := by
  have : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
  simpa using Nat.Coprime.pow_left 4 this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L30-L87 (via LTS Wiki)
private lemma inv (k : ℕ) : f k ≠ [] ∧ (f k).Nodup ∧ ∀ x ∈ f k, 16 < x ∧ (x - 16).Prime := by
  induction k with
  | zero => refine ⟨by simp [f], by simp [f], ?_⟩; simp [f]; norm_num
  | succ k ih =>
    obtain ⟨hne, hnd, hall⟩ := ih
    set h := (f k).headD 0 with hh
    have hmem : h ∈ f k := by
      cases hf : f k with
      | nil => exact absurd hf hne
      | cons x xs => simp [hh, hf]
    obtain ⟨h16, hhp⟩ := hall h hmem
    -- an odd prime factor of the head
    obtain ⟨q, hq, hq2, hqh⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ h := by
      by_cases h18 : h = 18
      · exact ⟨3, Nat.prime_three, by decide, by rw [h18]; norm_num⟩
      · have hodd : (h - 16) ≠ 2 := by omega
        have ho : Odd (h - 16) := hhp.odd_of_ne_two hodd
        have hoh : Odd h := by
          have : h = (h - 16) + 16 := by omega
          rw [this]; exact ho.add_even (by decide)
        refine ⟨h.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd h⟩
        intro h2
        have := Nat.minFac_dvd h
        rw [h2] at this
        exact (Nat.not_even_iff_odd.2 hoh) (even_iff_two_dvd.2 this)
    have hc : Nat.Coprime (16 * (q - 1)) q := by
      apply Nat.Coprime.mul_left (coprime16 hq hq2)
      have h1 : 1 ≤ q := hq.one_lt.le
      rw [Nat.coprime_comm, Nat.coprime_self_sub_right h1]
      exact Nat.coprime_one_right q
    obtain ⟨p, hpB, hp, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq ((f k).sum) hq.ne_zero hc
    have hdiv : q ∣ p + 16 := by
      have h1 : (p + 16) ≡ 16 * (q - 1) + 16 [MOD q] := Nat.ModEq.add_right 16 hmod
      have h2 : 16 * (q - 1) + 16 = 16 * q := by
        have := hq.one_lt; cases q with
        | zero => omega
        | succ q => simp [Nat.mul_succ]
      rw [h2] at h1
      exact (Nat.modEq_zero_iff_dvd).1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left q 16)))
    have hnot : p + 16 ∉ f k := by
      intro hm
      have := List.le_sum_of_mem hm
      omega
    have hS : p + 16 ∈ {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)} := by
      refine ⟨by simpa using hp, hnot, ?_⟩
      have hpos : 0 < Nat.gcd (p + 16) h := Nat.gcd_pos_of_pos_left _ (by omega)
      exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hdiv hqh))
    have hin := Nat.sInf_mem ⟨_, hS⟩
    obtain ⟨hxp, hxn, -⟩ := hin
    refine ⟨by simp [f], ?_, ?_⟩
    · simp only [f]
      exact List.nodup_cons.2 ⟨hxn, hnd⟩
    · intro x hx
      simp only [f, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by have := hxp.two_le; omega, hxp⟩
      · exact hall x hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L89-L90 (via LTS Wiki)
private lemma a_two (n : ℕ) : a (n + 2) = (f n).headD 0 := by
  simp [a]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L92-L94 (via LTS Wiki)
private lemma head_succ (k : ℕ) : (f (k + 1)).headD 0 =
    sInf {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)} := by
  simp [f]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L96-L119 (via LTS Wiki)
private lemma mem_f (k x : ℕ) : x ∈ f k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = x := by
  induction k with
  | zero =>
    simp only [f, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨2, by norm_num, by norm_num, by simp [a, f]⟩
      · exact ⟨1, by norm_num, by norm_num, by simp [a]⟩
    · rintro ⟨i, h1, h2, rfl⟩
      interval_cases i
      · right; simp [a]
      · left; simp [a, f]
  | succ k ih =>
    have hf : f (k + 1) = (f (k + 1)).headD 0 :: f k := by simp [f]
    rw [hf, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, h1, h2, rfl⟩)
      · exact ⟨k + 3, by omega, by omega, by rw [show k + 3 = (k + 1) + 2 by omega, a_two]⟩
      · exact ⟨i, h1, by omega, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      rcases Nat.lt_or_ge i (k + 3) with h | h
      · exact Or.inr ⟨i, h1, by omega, rfl⟩
      · left
        rw [show i = (k + 1) + 2 by omega, a_two]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L121-L122 (via LTS Wiki)
private lemma a_mem (n : ℕ) (hn : 1 ≤ n) : a n ∈ f n := by
  rw [mem_f]; exact ⟨n, hn, by omega, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L124-L125 (via LTS Wiki)
private lemma a_prime (n : ℕ) (hn : 1 ≤ n) : 16 < a n ∧ (a n - 16).Prime :=
  (inv n).2.2 _ (a_mem n hn)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L127-L132 (via LTS Wiki)
private lemma a_new (k : ℕ) : a (k + 3) ∉ f k := by
  obtain ⟨hne, hnd, hall⟩ := inv (k + 1)
  rw [show k + 3 = (k + 1) + 2 by omega, a_two]
  have hf : f (k + 1) = (f (k + 1)).headD 0 :: f k := by simp [f]
  rw [hf] at hnd
  exact (List.nodup_cons.1 hnd).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L134-L150 (via LTS Wiki)
private lemma a_inj : Set.InjOn a (Set.Ici 1) := by
  have key : ∀ i j, 1 ≤ i → i < j → a i ≠ a j := by
    intro i j hi hij
    rcases Nat.lt_or_ge j 3 with hj | hj
    · have : i = 1 ∧ j = 2 := by omega
      obtain ⟨rfl, rfl⟩ := this
      simp [a, f]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      intro he
      apply a_new k
      rw [← he, mem_f]
      exact ⟨i, hi, by omega, rfl⟩
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (key i j hi h)
  · exact h
  · exact absurd he.symm (key j i hj h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L152-L160 (via LTS Wiki)
private lemma greedy (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : (m - 16).Prime)
    (hg : 1 < Nat.gcd m (a n)) (hu : ∀ k ≥ 1, a k ≠ m) : a (n + 1) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 + 1 = (k + 1) + 2 by omega, a_two, head_succ]
  apply Nat.sInf_le
  refine ⟨hm, ?_, by rwa [← a_two]⟩
  rw [mem_f]
  rintro ⟨i, hi, -, he⟩
  exact hu i hi he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L162-L177 (via LTS Wiki)
private lemma used {q : ℕ} (hq : q.Prime) (hi : ∀ N, ∃ n ≥ N, q ∣ a n) {p : ℕ} (hp : p.Prime)
    (hd : q ∣ p + 16) : ∃ k ≥ 1, a k = p + 16 := by
  by_contra hc
  push Not at hc
  have hfin : {n | n ∈ Set.Ici 1 ∧ a n ≤ p + 16}.Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · exact (Set.finite_Iic (p + 16)).subset (by rintro _ ⟨n, hn, rfl⟩; exact hn.2)
    · exact a_inj.mono (fun n hn => hn.1)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn, hqn⟩ := hi (B + 2)
  have hg : 1 < Nat.gcd (p + 16) (a n) :=
    lt_of_lt_of_le hq.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd hqn))
  have := greedy n (by omega) (p + 16) (by simpa using hp) hg hc
  have h3 : n + 1 ≤ B := hB ⟨by simp, this⟩
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a257314.R2.lean#L179-L203 (via LTS Wiki)
private lemma spread {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2)
    (hi : ∀ N, ∃ n ≥ N, q ∣ a n) : ∀ N, ∃ n ≥ N, r ∣ a n := by
  intro N
  have : NeZero (q * r) := ⟨Nat.mul_ne_zero hq.ne_zero hr.ne_zero⟩
  have hu : IsUnit (-16 : ZMod (q * r)) := by
    have := (ZMod.isUnit_iff_coprime 16 (q * r)).2
      (Nat.Coprime.mul_right (coprime16 hq hq2) (coprime16 hr hr2))
    exact (by exact_mod_cast this : IsUnit (16 : ZMod (q * r))).neg
  have hT := Nat.infinite_setOfPred_prime_and_eq_mod hu
  have hk : ∀ p ∈ {p : ℕ | p.Prime ∧ (p : ZMod (q * r)) = -16},
      ∃ k ≥ 1, a k = p + 16 ∧ r ∣ a k := by
    rintro p ⟨hp, he⟩
    have hd : q * r ∣ p + 16 := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [he]; ring
    obtain ⟨k, hk, hak⟩ := used hq hi hp (dvd_trans (dvd_mul_right q r) hd)
    exact ⟨k, hk, hak, hak ▸ dvd_trans (dvd_mul_left r q) hd⟩
  by_contra hc
  push Not at hc
  apply hT
  refine Set.Finite.subset (((Set.finite_lt_nat N).image (fun k => a k - 16))) ?_
  intro p hp
  obtain ⟨k, -, hak, hrk⟩ := hk p hp
  refine ⟨k, ?_, by simp [hak]⟩
  by_contra hlt
  exact hc k (by simpa using hlt) hrk

private lemma cover_of_rec {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hi : ∀ N, ∃ n ≥ N, q ∣ a n) :
    ∀ p : ℕ, Nat.Prime p → ∃ n ≥ 1, a n = p + 16 := by
  intro p hp
  by_cases h : p = 2
  · subst p
    exact ⟨1, le_rfl, by simp [a]⟩
  have ho : Odd (p + 16) := (hp.odd_of_ne_two h).add_even (by decide)
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show p + 16 ≠ 1 by omega)
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hrd)
  exact used hr (spread hq hq2 hr hr2 hi) hp hrd

-- A finite collection of primes cannot keep appearing if coverage fails.
private lemma eventually_rough
    (hmiss : ¬ (∀ p : ℕ, Nat.Prime p → ∃ n ≥ 1, a n = p + 16))
    (K : ℕ) :
    ∃ N ≥ 2, ∀ n ≥ N, ∀ q : ℕ, q.Prime → q ∣ a n → K < q := by
  induction K with
  | zero =>
    exact ⟨2, le_rfl, fun _ _ _ hq _ => hq.pos⟩
  | succ K ih =>
    obtain ⟨N, hN, hb⟩ := ih
    by_cases hk : (K + 1).Prime
    · by_cases he : K + 1 = 2
      · refine ⟨N, hN, ?_⟩
        intro n hn q hq hd
        have := hb n hn q hq hd
        by_contra! hle
        have hq2 : q = 2 := by omega
        rw [hq2] at hd
        obtain ⟨hx, hp⟩ := a_prime n (by omega)
        have hodd := hp.odd_of_ne_two (by
          intro h
          have hae : a n = a 1 := by simpa [a] using (show a n = 18 by omega)
          have : n = 1 := a_inj (by show 1 ≤ n; omega) (Set.mem_Ici.mpr le_rfl) hae
          omega)
        have heven : Even (a n - 16) := even_iff_two_dvd.2 (Nat.dvd_sub hd (by decide))
        exact (Nat.not_even_iff_odd.2 hodd) heven
      · have hnr : ¬ ∀ M, ∃ n ≥ M, K + 1 ∣ a n :=
          fun hi => hmiss (cover_of_rec hk he hi)
        push Not at hnr
        obtain ⟨M, hM⟩ := hnr
        refine ⟨max N M, by omega, ?_⟩
        intro n hn q hq hd
        have := hb n (by omega) q hq hd
        by_contra! hle
        have heq : q = K + 1 := by omega
        subst q
        exact hM n (by omega) hd
    · refine ⟨N, hN, ?_⟩
      intro n hn q hq hd
      have := hb n hn q hq hd
      have : q ≠ K + 1 := by rintro rfl; contradiction
      omega

private lemma bounded_hits
    (hmiss : ¬ (∀ p : ℕ, Nat.Prime p → ∃ n ≥ 1, a n = p + 16))
    (K : ℕ) :
    ∃ B ≥ K, ∀ n ≥ 1, ∀ r : ℕ, r.Prime → r ≤ K → r ∣ a n → a n ≤ B := by
  obtain ⟨N, _, hN⟩ := eventually_rough hmiss K
  refine ⟨(f N).sum + K, by omega, ?_⟩
  intro n hn r hr hle hd
  have hnN : n < N := by
    by_contra! h
    exact (hN n h r hr hd).not_ge hle
  have hm : a n ∈ f N := (mem_f N _).2 ⟨n, hn, by omega, rfl⟩
  exact le_trans (List.le_sum_of_mem hm) (by omega)

-- Group each finite sum by the integer part of the base-two logarithm.
private lemma rough_summable (hsieve : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    ((((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
      (fun m : ℕ => (m - 16).Prime ∧ m < m.minFac ^ 12)).card : ℝ) * ((j : ℝ) + 1)^2) ≤
      C * 2 ^ j) :
    Summable fun m : ℕ =>
      if (m - 16).Prime ∧ m < m.minFac ^ 12 then 1 / (m : ℝ) else 0 := by
  obtain ⟨C, hC, hb⟩ := hsieve
  have hs : Summable (fun j : ℕ => C * (1 / ((j : ℝ) + 1) ^ 2)) := by
    have h : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr h).mul_left C
  refine summable_of_sum_le (c := ∑' j : ℕ, C * (1 / ((j : ℝ) + 1) ^ 2)) ?_ ?_
  · intro m
    change 0 ≤ if (m - 16).Prime ∧ m < m.minFac ^ 12 then 1 / (m : ℝ) else 0
    split <;> positivity
  intro s
  rw [← Finset.sum_filter]
  let u := s.filter fun m : ℕ => (m - 16).Prime ∧ m < m.minFac ^ 12
  let J := u.image (Nat.log 2)
  have maps : ∀ m ∈ u, Nat.log 2 m ∈ J := fun m hm => Finset.mem_image_of_mem _ hm
  change ∑ m ∈ u, 1 / (m : ℝ) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine le_trans (Finset.sum_le_sum ?_) (hs.sum_le_tsum J (by intros; positivity))
  intro j _
  let v := u.filter fun m => Nat.log 2 m = j
  let w := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
    (fun m : ℕ => (m - 16).Prime ∧ m < m.minFac ^ 12)
  have sub : v ⊆ w := by
    intro m hm
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hm
    have hp := (Finset.mem_filter.mp hm).2
    have h2 := hp.1.two_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hp⟩
    · rw [← he]
      exact Nat.pow_log_le_self _ (by omega)
    · rw [← he]
      exact Nat.lt_pow_succ_log_self (by decide) m
  calc
    ∑ m ∈ v, 1 / (m : ℝ) ≤ ∑ _m ∈ v, 1 / (2 : ℝ)^j := by
      refine Finset.sum_le_sum fun m hm => one_div_le_one_div_of_le (by positivity) ?_
      have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp (sub hm)).1).1
      exact_mod_cast hl
    _ = (v.card : ℝ) / (2 : ℝ)^j := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (w.card : ℝ) / (2 : ℝ)^j := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card sub) (by positivity)
    _ ≤ C * (1 / ((j : ℝ) + 1)^2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hb j

-- The candidate from H1 would exceed all previous multiples of 3 in the walk.
private lemma step_bound
    (hmiss : ¬ (∀ p : ℕ, Nat.Prime p → ∃ n ≥ 1, a n = p + 16))
    (hshort : ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
    ∃ p : ℕ, p.Prime ∧ 3 * q ∣ p + 16 ∧ p + 16 ≤ q ^ 6) :
    ∃ N ≥ 2, ∀ n ≥ N, a (n+1) ≤ (a n).minFac ^ 6 := by
  obtain ⟨B, hB⟩ := hshort
  obtain ⟨D, -, hD⟩ := bounded_hits hmiss 3
  obtain ⟨N, hN, htail⟩ := eventually_rough hmiss (max B D)
  refine ⟨N, hN, ?_⟩
  intro n hn
  let q := (a n).minFac
  have ha := (a_prime n (by omega)).1
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ a n := Nat.minFac_dvd _
  have hlarge := htail n hn q hq hd
  obtain ⟨p, hp, hdiv, hle⟩ := hB q hq (by omega)
  have hqdiv : q ∣ p + 16 := dvd_trans (dvd_mul_left _ _) hdiv
  have h3div : 3 ∣ p + 16 := dvd_trans (dvd_mul_right _ _) hdiv
  have hu : ∀ i ≥ 1, a i ≠ p + 16 := by
    intro i hi he
    have hm := hD i hi 3 Nat.prime_three le_rfl (by rwa [he])
    have := Nat.le_of_dvd (show 0 < p+16 by omega) hqdiv
    omega
  have hg : 1 < Nat.gcd (p + 16) (a n) := lt_of_lt_of_le hq.one_lt
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hqdiv hd))
  exact le_trans (greedy n (by omega) _ (by simpa using hp) hg hu) hle

private lemma summable_of_omission
    (hmiss : ¬ (∀ p : ℕ, Nat.Prime p → ∃ n ≥ 1, a n = p + 16))
    (hshort : ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
    ∃ p : ℕ, p.Prime ∧ 3 * q ∣ p + 16 ∧ p + 16 ≤ q ^ 6)
    (hsieve : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    ((((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
      (fun m : ℕ => (m - 16).Prime ∧ m < m.minFac ^ 12)).card : ℝ) * ((j : ℝ) + 1)^2) ≤
      C * 2 ^ j) :
    Summable (fun i : ℕ => 1 / (a (i + 1) : ℝ)) := by
  obtain ⟨N, hN, hstep⟩ := step_bound hmiss hshort
  have hin : Function.Injective (fun i : ℕ => a (i + N + 1)) := by
    intro i j he
    have : i + N + 1 = j + N + 1 := a_inj (by show 1 ≤ _; omega) (by show 1 ≤ _; omega) he
    omega
  have hnext : Function.Injective (fun i : ℕ => a (i + N + 1 + 1)) := by
    intro i j he
    have : i + N + 1 + 1 = j + N + 1 + 1 := a_inj (by show 1 ≤ _; omega) (by show 1 ≤ _; omega) he
    omega
  have hs : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
    (((rough_summable hsieve).comp_injective hin).add (hs.comp_injective hnext))
  intro i
  let n := i + N + 1
  change 1 / (a n : ℝ) ≤ (if (a n - 16).Prime ∧ a n < (a n).minFac ^ 12 then
    1 / (a n : ℝ) else 0) + 1 / (a (n + 1) : ℝ)^2
  have hn : N ≤ n := by dsimp [n]; omega
  have hp := (a_prime n (by omega)).2
  by_cases h : a n < (a n).minFac ^ 12
  · rw [if_pos ⟨hp, h⟩]
    exact le_add_of_nonneg_right (by positivity)
  rw [if_neg (fun hh => h hh.2), zero_add]
  have hx : a (n + 1) ^ 2 ≤ a n := calc
    a (n + 1) ^ 2 ≤ ((a n).minFac ^ 6) ^ 2 := Nat.pow_le_pow_left (hstep n hn) _
    _ = (a n).minFac ^ 12 := (pow_mul _ 6 2).symm
    _ ≤ a n := le_of_not_gt h
  have hpos : 0 < a (n+1) := lt_trans (by decide) (a_prime _ (by omega)).1
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx)

/-- A special case of the least prime bound in arithmetic progressions.
For odd primes q the residue -16 is a unit modulo 3q. An exponent below 6
as in Xylouris (arXiv 0906.2749) leaves room for the fixed factors and shift. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
    ∃ p : ℕ, p.Prime ∧ 3 * q ∣ p + 16 ∧ p + 16 ≤ q ^ 6

/-- An upper sieve estimate. For large j, sieve out the two residues 0 and 16
modulo each odd prime up to 2^(j/12). Small j can be absorbed in C. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    ((((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
      (fun m : ℕ => (m - 16).Prime ∧ m < m.minFac ^ 12)).card : ℝ) * ((j : ℝ) + 1)^2) ≤
      C * 2 ^ j

/-- Only the aggregate reciprocal mass of the walk remains to be bounded below.
For example, a lower bound c/(j+1) with fixed c > 0 for the mass of each
sufficiently late block of indices from 2^j up to 2^(j+1) would suffice. -/
def H3 : Prop :=
  ¬ Summable (fun i : ℕ => 1 / (a (i + 1) : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257314_R1.H2 := by
  intro hshort hsieve hdiv
  by_contra hmiss
  exact hdiv (summable_of_omission hmiss hshort hsieve)

end OMA.R_oeis_a257314_R1_H2_R1
