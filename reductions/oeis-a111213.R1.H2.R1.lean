import OMAReductions.R_oeis_a111213_R1

-- Reduction oeis-a111213.R1.H2.R1 of step oeis-a111213.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a111213_R1_H2_R1

open Finset Filter

/-!
We sift the 2k integers just above k² at the fourth root of k. The first
hypothesis is a finite problem on a divisor lattice, independent of the
location of the interval. A candidate construction is the lower linear
sieve with level k / (log k)² and parameter tending to 4. Its limiting
coefficient 4 log 3 motivates the choice 87/20. No sieve asymptotic is
assumed outside the four explicit hypotheses.

Two least-factor decompositions separate the surviving composites. Write
p for the first prime factor and q for the next, counting multiplicity.

* H2 bounds semiprimes by averaging prime counts over p.
* H3 handles p < q and k < pq among products with at least three factors.
  The remaining factor is then at most k and less than q², hence prime.
* H4 handles p < q and pq ≤ k. Here the remaining factor can be composite.

When p = q in the second decomposition, p³ ≤ k² + 2k. We bound the entire
contribution of these repeated factors by counting multiples of p².
In units of k / log k the resulting lower bound for primes is
87/20 - 12/5 - 13/20 - 5/4 - 1/40 = 1/40.
-/

/-- A lower sieve weight problem on the divisors of the small-prime product.
The absolute values allow for one unit of rounding per modulus. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let P := ∏ p ∈ k.primesLE with p^4 ≤ k, p
    ∃ w : ℕ → ℝ, (∀ m ∈ P.divisors,
      (∑ d ∈ m.divisors, w d) ≤ if m = 1 then 1 else 0) ∧
      87 * (k:ℝ) ≤ 20 * Real.log k *
        ∑ d ∈ P.divisors, (w d * (2*(k:ℝ)/d) - |w d|)

/-- Mean upper bound for prime cofactors of the least prime factor. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    5 * Real.log k * (↑(∑ p ∈ k.primesLE with k < p^4,
      (((k^2+2*k)/p).primeCounting - (k^2/p).primeCounting)) : ℝ) ≤ 12 * (k:ℝ)

/-- Three primes with first two distinct and their product above k. -/
def H3 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    20 * Real.log k * (↑(∑ p ∈ k.primesLE with k < p^4,
      (∑ q ∈ ((k^2+2*k)/p).sqrt.primesLE with p < q ∧ k < p*q,
        (((k^2+2*k)/(p*q)).primeCounting - (max (k^2/(p*q)) (q-1)).primeCounting))) : ℝ) ≤ 13 * (k:ℝ)

/-- Sifted quotients after removing distinct primes with product at most k. -/
def H4 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    4 * Real.log k * (↑(∑ p ∈ k.primesLE with k < p^4,
      (∑ q ∈ (k/p).primesLE with p < q,
        #((Ioc (k^2/(p*q)) ((k^2+2*k)/(p*q))).filter (fun m => q ≤ m.minFac)))) : ℝ) ≤ 5 * (k:ℝ)

lemma multiples_Ioc (a h d : ℕ) (hd : 0 < d) :
    #((Ioc a (a+h)).filter (fun m => d ∣ m)) = (a+h)/d - a/d := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun m _ => m*d)
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp h1,
      (Nat.le_div_iff_mul_le hd).mp h2⟩, dvd_mul_left d m⟩
  · intro m _ n _ he
    exact mul_right_cancel₀ hd.ne' he
  · intro n hn
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    refine ⟨n/d, mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hb⟩, Nat.div_mul_cancel hdiv⟩
    rwa [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel hdiv]

lemma multiple_error (a h d : ℕ) (hd : 0 < d) :
    |(↑(#((Ioc a (a+h)).filter (fun m => d ∣ m))) : ℝ) - (h:ℝ)/d| ≤ 1 := by
  rw [multiples_Ioc a h d hd, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right a h))]
  have hlow (u : ℕ) : (↑(u/d) : ℝ) * d ≤ u := by exact_mod_cast Nat.div_mul_le_self u d
  have hupp (u : ℕ) : (u:ℝ) < (↑(u/d) : ℝ) * d + d := by
    exact_mod_cast Nat.lt_div_mul_add (a := u) hd
  have h1 := hlow (a+h)
  have h2 := hupp (a+h)
  rw [Nat.cast_add] at h1 h2
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith [hlow a, hupp a]

lemma weight_total (a k P : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ P.divisors, (w d * (2*(k:ℝ)/d) - |w d|)) ≤
    ∑ m ∈ Ioc a (a+2*k), ∑ d ∈ P.divisors, if d ∣ m then w d else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have he := multiple_error a (2*k) d (Nat.pos_of_mem_divisors hd)
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  have hh := mul_le_mul_of_nonneg_left he (abs_nonneg (w d))
  rw [← abs_mul, mul_one] at hh
  linarith [(abs_le.mp hh).1]

lemma weight_pointwise {P : ℕ} (hP : 0 < P) (w : ℕ → ℝ)
    (hw : ∀ m ∈ P.divisors, (∑ d ∈ m.divisors, w d) ≤ if m = 1 then 1 else 0)
    (n : ℕ) : (∑ d ∈ P.divisors, if d ∣ n then w d else 0) ≤
      if Nat.gcd n P = 1 then 1 else 0 := by
  have he : (P.divisors.filter (fun d => d ∣ n)) = (Nat.gcd n P).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hP.ne' (Nat.gcd_dvd_right n P)]
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [← sum_filter, he]
  exact hw _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n P, hP.ne'⟩)

lemma rough_lower (h : H1) : ∀ᶠ k : ℕ in atTop,
    87 * (k:ℝ) ≤ 20 * Real.log k * (↑(#((Ioc (k^2) (k^2+2*k)).filter (fun n => k < n.minFac^4))) : ℝ) := by
  unfold H1 at h
  filter_upwards [h, eventually_ge_atTop 1] with k hw hk
  let S := k.primesLE.filter (fun p => p^4 ≤ k)
  let P := ∏ p ∈ S, p
  have hP : 0 < P := prod_pos fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
  obtain ⟨w, hweight, hmass⟩ := hw
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  refine hmass.trans (mul_le_mul_of_nonneg_left ((weight_total (k^2) k P w).trans ?_)
    (by positivity))
  rw [← sum_boole]
  apply sum_le_sum
  intro n hn
  apply (weight_pointwise hP w hweight n).trans
  by_cases hc : Nat.gcd n P = 1
  · have hn1 : 1 < n := by nlinarith [(mem_Ioc.mp hn).1]
    have hf := Nat.minFac_prime hn1.ne'
    have hrough : k < n.minFac^4 := by
      by_contra! hle
      have hsmall : n.minFac ≤ k := by
        exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hle
      have hm : n.minFac ∈ S := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hsmall,hf⟩,hle⟩
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_prod_of_mem (fun p => p) hm)
      rw [show Nat.gcd n (∏ p ∈ S, p) = 1 from hc] at hd
      exact hf.ne_one (Nat.dvd_one.mp hd)
    simp [hc,hrough]
  · simp only [if_neg hc]
    split <;> norm_num
lemma minFac_right {p m : ℕ} (hp : p.Prime) (hm : 1 < m) :
    (m * p).minFac = p ↔ p ≤ m.minFac := by
  constructor
  · intro h
    rw [← h]
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime hm.ne').two_le
      (dvd_mul_of_dvd_left (Nat.minFac_dvd m) p)
  · intro h
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left p m)) ?_
    have hq := Nat.minFac_prime (show m * p ≠ 1 by nlinarith [hp.two_le])
    rcases hq.dvd_mul.mp (Nat.minFac_dvd (m*p)) with hqm | hqp
    · exact h.trans (Nat.minFac_le_of_dvd hq.two_le hqm)
    · rcases hp.eq_one_or_self_of_dvd _ hqp with h1 | h2
      · exact (hq.ne_one h1).elim
      · exact h2.ge

lemma composite_fiber (A B p : ℕ) (hp : p.Prime) :
    #(((Ioc A B).filter (fun n => ¬n.Prime)).filter (fun n => n.minFac = p)) =
    #((Ioc (A / p) (B / p)).filter (fun m => p ≤ m.minFac)) := by
  symm
  apply card_bij (fun m _ => m * p)
  · intro m hm
    obtain ⟨hmI, hmin⟩ := mem_filter.mp hm
    obtain ⟨ha, hb⟩ := mem_Ioc.mp hmI
    have hm1 := hp.one_lt.trans_le (hmin.trans (Nat.minFac_le ((Nat.zero_le _).trans_lt ha)))
    have heq := (minFac_right hp hm1).mpr hmin
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hp.pos).mp ha, (Nat.le_div_iff_mul_le hp.pos).mp hb⟩, ?_⟩, heq⟩
    intro hprime
    have := hprime.minFac_eq.symm.trans heq
    nlinarith [hp.pos]
  · intro m _ n _ h
    exact mul_right_cancel₀ hp.ne_zero h
  · intro n hn
    obtain ⟨hnI, heq⟩ := mem_filter.mp hn
    obtain ⟨hnI, hncomp⟩ := mem_filter.mp hnI
    obtain ⟨ha, hb⟩ := mem_Ioc.mp hnI
    have hd : p ∣ n := heq ▸ Nat.minFac_dvd n
    have hmul := Nat.div_mul_cancel hd
    have hm : 1 < n / p := by
      have hle := Nat.minFac_le_div (show 0 < n by omega) hncomp
      rw [heq] at hle
      exact hp.one_lt.trans_le hle
    refine ⟨n / p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, hmul⟩
    · rw [Nat.div_lt_iff_lt_mul hp.pos, hmul]
      exact ha
    · rw [Nat.le_div_iff_mul_le hp.pos, hmul]
      exact hb
    · apply (minFac_right hp hm).mp
      rwa [hmul]

/-- Buchstab's decomposition, with an arbitrary predicate on the least factor. -/
lemma split_by_least (A B : ℕ) (hA : 1 ≤ A) (r : ℕ → Prop) [DecidablePred r] :
    #((Ioc A B).filter (fun n => r n.minFac)) =
    #((Ioc A B).filter (fun n => n.Prime ∧ r n)) +
    ∑ p ∈ B.sqrt.primesLE with r p, #((Ioc (A / p) (B / p)).filter
      (fun m => p ≤ m.minFac)) := by
  let S := Ioc A B
  let T := B.sqrt.primesLE.filter r
  have hf :
      ∑ p ∈ T, #((Ioc (A / p) (B / p)).filter (fun m => p ≤ m.minFac)) =
      #((S.filter (fun n => ¬n.Prime)).filter (fun n => n.minFac ∈ T)) := by
    rw [← sum_card_fiberwise_eq_card_filter (S.filter (fun n => ¬n.Prime)) T Nat.minFac]
    refine sum_congr rfl fun p hp => ?_
    exact (composite_fiber A B p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).symm
  have h1 : (S.filter (fun n => r n.minFac)).filter Nat.Prime =
      S.filter (fun n => n.Prime ∧ r n) := by
    ext n
    simp only [mem_filter]
    exact ⟨fun ⟨⟨h,h'⟩,hp⟩ => ⟨h,hp,hp.minFac_eq ▸ h'⟩,
      fun ⟨h,hp,h'⟩ => ⟨⟨h, by rwa [hp.minFac_eq]⟩, hp⟩⟩
  have h2 : (S.filter (fun n => r n.minFac)).filter (fun n => ¬n.Prime) =
      (S.filter (fun n => ¬n.Prime)).filter (fun n => n.minFac ∈ T) := by
    ext n
    simp only [mem_filter, T, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h, hr⟩, hn⟩
      obtain ⟨ha, hb⟩ := mem_Ioc.mp h
      have hsq := (Nat.minFac_sq_le_self (by omega : 0 < n) hn).trans hb
      rw [sq] at hsq
      exact ⟨⟨h,hn⟩, ⟨Nat.le_sqrt.mpr hsq, Nat.minFac_prime (by omega)⟩, hr⟩
    · rintro ⟨⟨h,hn⟩, _, hr⟩
      exact ⟨⟨h,hr⟩, hn⟩
  have he := card_filter_add_card_filter_not (s := S.filter (fun n => r n.minFac)) Nat.Prime
  rw [h1, h2, ← hf] at he
  exact he.symm

lemma count_primes_Ioc {a b : ℕ} (hab : a ≤ b) :
    #((Ioc a b).filter Nat.Prime) = b.primeCounting - a.primeCounting := by
  have hd : (Ioc a b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext n
    simp only [mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    grind
  have hc (n : ℕ) : #n.primesLE = n.primeCounting := by
    rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range]
  have hh : a.primesLE ⊆ b.primesLE := by
    intro n hn
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hn
    exact Nat.mem_primesLE.mpr ⟨hle.trans hab,hp⟩
  rw [hd, card_sdiff_of_subset hh, hc, hc]

lemma second_split {a b p : ℕ} (hp : p.Prime) (ha : p ≤ a) (hab : a ≤ b) :
    #((Ioc a b).filter (fun m => p ≤ m.minFac)) =
    (b.primeCounting - a.primeCounting) +
    ∑ q ∈ b.sqrt.primesLE with p ≤ q,
      #((Ioc (a/q) (b/q)).filter (fun m => q ≤ m.minFac)) := by
  have h : (Ioc a b).filter (fun m => m.Prime ∧ p ≤ m) = (Ioc a b).filter Nat.Prime := by
    ext m
    simp only [mem_filter, mem_Ioc]
    exact ⟨fun ⟨h₁,h₂,_⟩ => ⟨h₁,h₂⟩, fun ⟨h₁,h₂⟩ => ⟨h₁,h₂,ha.trans h₁.1.le⟩⟩
  rw [split_by_least a b (hp.one_le.trans ha) (fun q => p ≤ q), h, count_primes_Ioc hab]

/-- When the product of the first two factors crosses k, the quotient cannot
itself be composite. Keep both lower cutoffs, since neither implies the other. -/
lemma large_pair {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hk : k < p*q) (hs : q ≤ ((k^2+2*k)/p).sqrt) :
    #((Ioc (k^2/(p*q)) ((k^2+2*k)/(p*q))).filter (fun m => q ≤ m.minFac)) =
    ((k^2+2*k)/(p*q)).primeCounting - (max (k^2/(p*q)) (q-1)).primeCounting := by
  have hy : q ≤ (k^2+2*k)/(p*q) := by
    rw [← Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le hq.pos]
    exact Nat.le_sqrt.mp hs
  rw [← count_primes_Ioc (max_le (Nat.div_le_div_right (by omega : k^2 ≤ k^2+2*k))
    ((Nat.sub_le q 1).trans hy))]
  congr 1
  ext m
  simp only [mem_filter, mem_Ioc, max_lt_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩, hm⟩
    have hmpos : 0 < m := (Nat.zero_le _).trans_lt ha
    have hmk : m ≤ k := by
      have hle := (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hq.pos)).mp hb
      by_contra! h
      have := Nat.mul_le_mul h hk
      nlinarith
    have hsq : k < q*q := hk.trans_le (Nat.mul_le_mul_right q hpq)
    have hqm := hm.trans (Nat.minFac_le hmpos)
    refine ⟨⟨⟨ha, by have := hq.two_le; omega⟩, hb⟩, ?_⟩
    by_contra hn
    exact hsq.not_ge ((Nat.mul_le_mul hm hm).trans
      (by simpa [sq] using (Nat.minFac_sq_le_self hmpos hn).trans hmk))
  · rintro ⟨⟨⟨ha,hq'⟩,hb⟩,hm⟩
    exact ⟨⟨ha,hb⟩, by rw [hm.minFac_eq]; omega⟩

-- Credit for the reciprocal-square estimate: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a055940.lean#L313-L333 (via LTS Wiki)
lemma sum_inv_sq_le (M X : ℕ) (hM : 1 ≤ M) :
    ∑ b ∈ Ioc M X, (1 : ℝ) / ((b : ℝ) ^ 2) ≤ 1 / M := by
  have key : ∀ X : ℕ, M ≤ X → ∑ b ∈ Ioc M X, (1 : ℝ) / ((b : ℝ) ^ 2) ≤ 1 / M - 1 / X := by
    intro X hX
    induction X, hX using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hM hn
      have : (1 : ℝ) / ((((n + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / n - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases le_or_gt M X with h | h
  · have := key X h
    have : (0 : ℝ) ≤ 1 / X := by positivity
    linarith
  · rw [Ioc_eq_empty (by omega)]
    simp

lemma quotient_count (k p : ℕ) (hp : 0 < p) :
    (#(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p))) : ℝ) ≤
      2*(k:ℝ) * (1 / (p:ℝ)^2) + 1 := by
  let d := p*p
  have hd : 0 < d := Nat.mul_pos hp hp
  have ha := Nat.lt_div_mul_add (a := k^2) hd
  have hb := Nat.div_mul_le_self (k^2+2*k) d
  have hle : k^2/d ≤ (k^2+2*k)/d := Nat.div_le_div_right (by omega)
  have h : ((k^2+2*k)/d - k^2/d) * d ≤ 2*k + d := by
    rw [Nat.sub_mul]
    omega
  rw [Nat.card_Ioc]
  have hr : (((k^2+2*k)/d - k^2/d : ℕ) : ℝ) * (d:ℝ) ≤ 2*(k:ℝ) + (d:ℝ) := by
    exact_mod_cast h
  rw [← mul_div_assoc, mul_one, div_add_one (by positivity : (p:ℝ)^2 ≠ 0),
      le_div_iff₀ (by positivity)]
  simpa only [d, Nat.cast_mul, sq] using hr

lemma diagonal_bound {k t : ℕ} (ht : 1 ≤ t) (hlo : t^4 ≤ k) (hhi : k < (t+1)^4) :
    (↑((∑ p ∈ k.primesLE with k < p^4 ∧ p^3 ≤ k^2+2*k,
      #(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p)))) : ℕ) : ℝ) * t ≤ 10 * (k:ℝ) := by
  let P := k.primesLE.filter (fun p => k < p^4 ∧ p^3 ≤ k^2+2*k)
  have hsub : P ⊆ Ioc t ((t+1)^3) := by
    intro p hp
    obtain ⟨_,hp1,hp2⟩ := mem_filter.mp hp
    refine mem_Ioc.mpr ⟨(Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
      (hlo.trans_lt hp1), (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp ?_⟩
    calc
      p^3 ≤ (k+1)^2 := by nlinarith
      _ ≤ ((t+1)^4)^2 := Nat.pow_le_pow_left hhi 2
      _ ≤ ((t+1)^3)^3 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by decide)
  have hcard : (#P : ℝ) ≤ ((t:ℝ)+1)^3 := by
    have hc := card_le_card hsub
    rw [Nat.card_Ioc] at hc
    exact_mod_cast hc.trans (Nat.sub_le _ _)
  have hinv : (∑ p ∈ P, (1:ℝ) / (p:ℝ)^2) ≤ 1 / (t:ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
    exact sum_inv_sq_le t ((t+1)^3) ht
  have hpos : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk : (t:ℝ)^4 ≤ k := by exact_mod_cast hlo
  have hpoly : ((t:ℝ)+1)^3 * t ≤ 8 * k := by
    have hpow : ((t:ℝ)+1)^3 ≤ (2*(t:ℝ))^3 := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (t:ℝ))]
  rw [Nat.cast_sum]
  apply le_trans (mul_le_mul_of_nonneg_right
    (sum_le_sum (s := P) (fun p hp => quotient_count k p
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos)) (by positivity : 0 ≤ (t:ℝ)))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2*(k:ℝ))
  have htot := mul_le_mul_of_nonneg_right (add_le_add hmul hcard) (by positivity : 0 ≤ (t:ℝ))
  apply htot.trans
  rw [add_mul, mul_assoc, one_div, inv_mul_cancel₀ (by positivity), mul_one]
  linarith

lemma diagonal_small : ∀ᶠ k : ℕ in atTop,
    40 * Real.log k * (↑((∑ p ∈ k.primesLE with k < p^4 ∧ p^3 ≤ k^2+2*k,
      #(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p)))) : ℕ) : ℝ) ≤ k := by
  have hlog := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/3200)
  have htend : Tendsto (fun k : ℕ => ((Nat.nthRoot 4 k : ℝ)+1)) atTop atTop := by
    have ht : Tendsto (Nat.nthRoot 4) atTop atTop := by
      apply tendsto_atTop.mpr
      intro a
      filter_upwards [eventually_ge_atTop (a^4)] with k hk
      have ha := hk.trans_lt (Nat.lt_pow_nthRoot_add_one (by decide : 4 ≠ 0) k)
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp ha)
    exact tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  filter_upwards [eventually_ge_atTop 1, htend.eventually hlog] with k hk h
  let t := Nat.nthRoot 4 k
  have hlo : t^4 ≤ k := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hhi : k < (t+1)^4 := Nat.lt_pow_nthRoot_add_one (by decide) k
  have ht : 1 ≤ t := by
    by_contra! h0
    have : t = 0 := by omega
    simp [this] at hhi
    omega
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hlogt : Real.log ((t:ℝ)+1) ≤ 1 / 3200 * ((t:ℝ)+1) := by
    change ‖Real.log ((t:ℝ)+1)‖ ≤ (1:ℝ) / 3200 * ‖(t:ℝ)+1‖ at h
    rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ t+ (1:ℝ))] at h
    exact (Real.le_norm_self _).trans h
  have hlogk : Real.log k ≤ 4 * Real.log ((t:ℝ)+1) := by
    have hreal : (k:ℝ) ≤ ((t:ℝ)+1)^4 := by exact_mod_cast hhi.le
    have hh := Real.log_le_log (by positivity : 0 < (k:ℝ)) hreal
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have hmul : 40 * Real.log k ≤ (t:ℝ) / 10 := by linarith
  have hd := diagonal_bound ht hlo hhi
  apply le_trans (mul_le_mul_of_nonneg_right hmul (by positivity))
  linarith

lemma cofactor_estimate {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    #((Ioc (k^2/p) ((k^2+2*k)/p)).filter (fun m => p ≤ m.minFac)) ≤
    (((k^2+2*k)/p).primeCounting - (k^2/p).primeCounting) +
    (∑ q ∈ ((k^2+2*k)/p).sqrt.primesLE with p < q ∧ k < p*q,
        (((k^2+2*k)/(p*q)).primeCounting - (max (k^2/(p*q)) (q-1)).primeCounting)) +
    (∑ q ∈ (k/p).primesLE with p < q,
        #((Ioc (k^2/(p*q)) ((k^2+2*k)/(p*q))).filter (fun m => q ≤ m.minFac))) +
    (if p^3 ≤ k^2+2*k then #(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p))) else 0) := by
  have ha : p ≤ k^2/p := by
    rw [Nat.le_div_iff_mul_le hp.pos, sq]
    exact Nat.mul_le_mul hpk hpk
  have hab : k^2/p ≤ (k^2+2*k)/p := Nat.div_le_div_right (by omega)
  let Q := ((k^2+2*k)/p).sqrt.primesLE
  have hqsub : (k/p).primesLE.filter (fun q => p < q) =
      Q.filter (fun q => p < q ∧ p*q ≤ k) := by
    ext q
    simp only [Q, mem_filter, Nat.mem_primesLE, Nat.le_sqrt,
      Nat.le_div_iff_mul_le hp.pos]
    constructor
    · rintro ⟨⟨hk,hq⟩,hl⟩
      have hqk : q ≤ k := by nlinarith [hp.one_le]
      have h := Nat.mul_le_mul hqk hk
      exact ⟨⟨by nlinarith, hq⟩,hl,by rwa [mul_comm]⟩
    · rintro ⟨⟨_,hq⟩,hl,hk⟩
      exact ⟨⟨by rwa [mul_comm],hq⟩,hl⟩
  have hdiag : (if p^3 ≤ k^2+2*k then #(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p))) else 0) =
      ∑ q ∈ Q, if p = q then #(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p))) else 0 := by
    have hh : p ∈ Q ↔ p^3 ≤ k^2+2*k := by
      simp only [Q, Nat.mem_primesLE, hp, and_true, Nat.le_sqrt,
        Nat.le_div_iff_mul_le hp.pos, pow_succ, pow_zero, one_mul]
    simp only [sum_ite_eq, hh]
  rw [second_split hp ha hab, hqsub, hdiag, add_assoc, add_assoc]
  apply Nat.add_le_add_left
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  obtain ⟨hs,hq'⟩ := Nat.mem_primesLE.mp hq
  simp only [Nat.div_div_eq_div_mul]
  rcases lt_trichotomy p q with hl | he | hg
  · by_cases hk : k < p*q
    · simp only [hl.le, hl, hk, not_le.mpr hk, and_true, and_false, hl.ne, if_true, if_false,
        add_zero, large_pair hp hq' hl.le hk hs, le_refl]
    · simp [hl, hl.le, hk, le_of_not_gt hk, hl.ne]
  · subst q
    simpa using (card_le_card (filter_subset (fun m : ℕ => p ≤ m.minFac)
      (Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p)))))
  · simp [not_le.mpr hg]

/-- The rough count is bounded by primes, two distinct product ranges for the
second Buchstab step, the semiprimes and an explicit square-divisor error. -/
lemma rough_bound (k : ℕ) (hk : 1 ≤ k) :
    #((Ioc (k^2) (k^2+2*k)).filter (fun n => k < n.minFac^4)) ≤
    #((Ioc (k^2) (k^2+2*k)).filter Nat.Prime) +
    (∑ p ∈ k.primesLE with k < p^4,
      (((k^2+2*k)/p).primeCounting - (k^2/p).primeCounting)) +
    (∑ p ∈ k.primesLE with k < p^4,
      (∑ q ∈ ((k^2+2*k)/p).sqrt.primesLE with p < q ∧ k < p*q,
        (((k^2+2*k)/(p*q)).primeCounting - (max (k^2/(p*q)) (q-1)).primeCounting))) +
    (∑ p ∈ k.primesLE with k < p^4,
      (∑ q ∈ (k/p).primesLE with p < q,
        #((Ioc (k^2/(p*q)) ((k^2+2*k)/(p*q))).filter (fun m => q ≤ m.minFac)))) +
    ((∑ p ∈ k.primesLE with k < p^4 ∧ p^3 ≤ k^2+2*k,
      #(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p)))) : ℕ) := by
  have hroot : (k^2+2*k).sqrt = k := by
    symm
    rw [Nat.eq_sqrt']
    constructor <;> nlinarith
  have he : ((∑ p ∈ k.primesLE with k < p^4 ∧ p^3 ≤ k^2+2*k,
      #(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p)))) : ℕ) = ∑ p ∈ k.primesLE with k < p^4,
      (if p^3 ≤ k^2+2*k then #(Ioc (k^2/(p*p)) ((k^2+2*k)/(p*p))) else 0) := by
    rw [← sum_filter, filter_filter]
  rw [split_by_least (k^2) (k^2+2*k) (by nlinarith) (fun p => k < p^4), hroot,
    he, add_assoc, add_assoc, add_assoc]
  apply Nat.add_le_add
  · apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1⟩
  · rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpk,hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    simpa only [add_assoc] using cofactor_estimate hpr hpk

lemma prime_lower (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) ≤ 40 * Real.log k *
      (↑(#((Ioc (k^2) (k^2+2*k)).filter Nat.Prime)) : ℝ) := by
  have hrough := rough_lower h₁
  unfold H2 at h₂
  unfold H3 at h₃
  unfold H4 at h₄
  filter_upwards [hrough,h₂,h₃,h₄,diagonal_small,eventually_ge_atTop 1] with k hr hs ht hu hd hk
  have h := rough_bound k hk
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add] at h'
  have hl := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have hweight := mul_le_mul_of_nonneg_left h' hl
  linarith only [hr,hs,ht,hu,hd,hweight]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a111213_R1.H2 := by
  unfold OMA.R_oeis_a111213_R1.H2
  intro h₁ h₂ h₃ h₄
  obtain ⟨N,hN⟩ := eventually_atTop.1 (prime_lower h₁ h₂ h₃ h₄)
  apply (Set.finite_Iio (N+1)).subset
  intro k hk
  change k < N+1
  by_contra! hle
  have h := hN k (by omega)
  have he : (Ioc (k^2) (k^2+2*k)).filter Nat.Prime = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    exact hk p hlo (by nlinarith) hp
  simp [he] at h
  omega

end OMA.R_oeis_a111213_R1_H2_R1
