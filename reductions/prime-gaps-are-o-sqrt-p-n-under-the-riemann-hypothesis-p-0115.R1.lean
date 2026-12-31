import OMAStatements.S_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115

-- Reduction prime-gaps-are-o-sqrt-p-n-under-the-riemann-hypothesis-p-0115.R1 of Prime gaps are $O(\sqrt{p_n})$ under the Riemann hypothesis
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115_R1

open Finset

/- Work in (x,y] with x = t² and y = x + 64t. Write L = 64t / log x.
The divisor weights in H1 would leave more than 4.25 L integers after sieving
by primes through the eighth root of y. The exact Buchstab decomposition
below charges composite survivors once each to the three sums in H2–H4.
The proposed upper coefficients 1.35, 1.95 and 0.95 sum to 4.25.
For orientation the long-interval Buchstab model gives about 1.123, 1.609
and 0.759 respectively. The short-interval inequalities are hypotheses.
For background on linear sieve constants see H. Iwaniec, On the error term
in the linear sieve, Section 3. -/

/-- Lower linear sieve. The two sets support positive and negative weights.
One approach uses the Rosser weights on squarefree products of primes up to
y^(1/8), in descending order, retaining a prefix of even length k only when
the product before the kth prime times its cube lies below the sieve level.
At level t / log² t the limiting sieve parameter is 4, suggesting 4 log 3.
The margin in the inequality pays one rounding unit per divisor. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    let x := t^2
    let h := 64*t
    let y := x+h
    let L := (h : ℝ) / Real.log x
    ∃ U V : Finset ℕ,
      (∀ d ∈ U, 0 < d) ∧ (∀ d ∈ V, 0 < d) ∧
      (∀ d ∈ U, d = 1 ∨ d.minFac^8 ≤ y) ∧
      (∀ d ∈ U, ∀ p : ℕ, p.Prime → p^8 ≤ y → (d = 1 ∨ p ≤ d.minFac) →
        ¬ p*p ∣ d ∧ (if p ∣ d then d/p else p*d) ∈ V) ∧
      85 * L < 20 * ((∑ d ∈ U, ((h : ℝ) / d - 1)) - (∑ d ∈ V, ((h : ℝ) / d + 1)))

/-- Upper sieve for cofactors with all prime factors at least p, where
p is between the eighth and sixth roots of the upper endpoint. -/
def H2 : Prop :=
  RiemannHypothesis → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    let x := t^2
    let h := 64*t
    let y := x+h
    let L := (h : ℝ) / Real.log x
    20 * ((∑ p ∈ Icc 2 y with p.Prime ∧ y < p^8 ∧ p^6 ≤ y,
        #{m ∈ Ioc (x/p) (y/p) | p ≤ m.minFac} : ℕ) : ℝ) ≤ 27 * L

/-- Upper bound for prime pairs p ≤ q in a hyperbolic strip.
Both primes exceed the sixth root of the upper endpoint. -/
def H3 : Prop :=
  RiemannHypothesis → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    let x := t^2
    let h := 64*t
    let y := x+h
    let L := (h : ℝ) / Real.log x
    20 * ((∑ p ∈ Icc 2 y with p.Prime ∧ y < p^6,
        #{q ∈ Ioc (x/p) (y/p) | p ≤ q ∧ q.Prime} : ℕ) : ℝ) ≤ 39 * L

/-- Upper bound for three-factor products with the first two primes removed
in increasing order, allowing ties. The remaining factor can be composite. -/
def H4 : Prop :=
  RiemannHypothesis → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    let x := t^2
    let h := 64*t
    let y := x+h
    let L := (h : ℝ) / Real.log x
    20 * ((∑ p ∈ Icc 2 y with p.Prime ∧ y < p^6,
        ∑ q ∈ Icc 2 (y/p) with q.Prime ∧ p ≤ q,
          #{m ∈ Ioc (x/p/q) (y/p/q) | q ≤ m.minFac} : ℕ) : ℝ) ≤ 19 * L

lemma next_prime_bound (n q : ℕ) (hq : q.Prime) (h : Nat.nth Nat.Prime n < q) :
    Nat.nth Nat.Prime (n + 1) ≤ q := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hn : n < Nat.count Nat.Prime q := by
    rw [← hmono.lt_iff_lt, Nat.nth_count hq]
    exact h
  exact (hmono.monotone hn).trans_eq (Nat.nth_count hq)

/-- A fixed shift of the square root handles every index below the threshold too. -/
lemma windows_to_gaps (A N : ℕ)
    (hw : ∀ t : ℕ, N ≤ t → ∃ q : ℕ, q.Prime ∧ t^2 < q ∧ q ≤ t^2 + A*t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (Nat.nth Nat.Prime (n+1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) ≤
        C * Real.sqrt (Nat.nth Nat.Prime n : ℝ) := by
  let d := N+1
  let B := 2*d + A + (d^2 + A*d)
  have hd : 0 < d := Nat.succ_pos _
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(B : ℝ), by exact_mod_cast hB, ?_⟩
  intro n
  let p := Nat.nth Nat.Prime n
  let k := p.sqrt
  have hk : 1 ≤ k := Nat.sqrt_pos.mpr (Nat.prime_nth_prime n).pos
  obtain ⟨q, hq, h1, h2⟩ := hw (k+d) (by unfold d; omega)
  have hp : p < q := by
    apply lt_trans _ h1
    rw [pow_two]
    have hu : k.succ ≤ k + d := by omega
    exact (Nat.lt_succ_sqrt p).trans_le (Nat.mul_le_mul hu hu)
  have hn : Nat.nth Nat.Prime (n+1) ≤ p + B*k := by
    calc
      _ ≤ q := next_prime_bound n q hq hp
      _ ≤ (k+d)^2 + A*(k+d) := h2
      _ = k*k + (2*d+A)*k + (d^2+A*d) := by ring
      _ ≤ p + (2*d+A)*k + (d^2+A*d)*k :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.sqrt_le p) _)
          (Nat.le_mul_of_pos_right _ hk)
      _ = p + B*k := by unfold B; ring
  have hc : (Nat.nth Nat.Prime (n+1) : ℝ) ≤ (p : ℝ) + B * (k : ℝ) := by
    exact_mod_cast hn
  exact (sub_le_iff_le_add'.mpr hc).trans
    (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity))

lemma count_multiples (x h d : ℕ) :
    #{n ∈ Ioc x (x+h) | d ∣ n} = (x+h)/d - x/d := by
  have hsub : {n ∈ Ioc 0 x | d ∣ n} ⊆ {n ∈ Ioc 0 (x+h) | d ∣ n} :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.le_add_right _ _))
  have heq : {n ∈ Ioc x (x+h) | d ∣ n} =
      {n ∈ Ioc 0 (x+h) | d ∣ n} \ {n ∈ Ioc 0 x | d ∣ n} := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [heq, card_sdiff_of_subset hsub, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]

lemma multiple_bounds (x h d : ℕ) (hd : 0 < d) :
    (h : ℝ) / d - 1 ≤ (#{n ∈ Ioc x (x+h) | d ∣ n} : ℝ) ∧
    (#{n ∈ Ioc x (x+h) | d ∣ n} : ℝ) ≤ (h : ℝ) / d + 1 := by
  rw [count_multiples, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right _ _))]
  have h1 : (d : ℝ) * (↑(x/d) : ℝ) + ↑(x%d) = (x : ℝ) := by
    exact_mod_cast Nat.div_add_mod x d
  have h2 : (d : ℝ) * (↑((x+h)/d) : ℝ) + ↑((x+h)%d) = (x : ℝ) + h := by
    exact_mod_cast Nat.div_add_mod (x+h) d
  have h3 : (↑(x%d) : ℝ) < d := by exact_mod_cast Nat.mod_lt x hd
  have h4 : (↑((x+h)%d) : ℝ) < d := by exact_mod_cast Nat.mod_lt (x+h) hd
  have h5 : (0 : ℝ) < d := by exact_mod_cast hd
  have h6 : (0 : ℝ) ≤ ↑(x%d) := by positivity
  have h7 : (0 : ℝ) ≤ ↑((x+h)%d) := by positivity
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ h5]
    linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ h5]
    linarith

lemma flip_divisor_inj (p : ℕ) (hp : p.Prime) (d : ℕ) (hs : ¬ p*p ∣ d) :
    let f := fun a : ℕ => if p ∣ a then a/p else p*a
    f (f d) = d := by
  dsimp
  by_cases h : p ∣ d
  · have h' : ¬p ∣ d/p := fun ha => hs ((Nat.dvd_div_iff_mul_dvd h).mp ha)
    rw [if_pos h, if_neg h', Nat.mul_div_cancel' h]
  · rw [if_neg h, if_pos (dvd_mul_right p d), Nat.mul_div_right _ hp.pos]

/-- For a discarded n, toggling its least prime injects contributing positive
weights into negative ones. A survivor has at most the unit positive divisor. -/
lemma weight_pointwise (y : ℕ) (U V : Finset ℕ)
    (hu : ∀ d ∈ U, d = 1 ∨ d.minFac^8 ≤ y)
    (hc : ∀ d ∈ U, ∀ p : ℕ, p.Prime → p^8 ≤ y → (d = 1 ∨ p ≤ d.minFac) →
      ¬ p*p ∣ d ∧ (if p ∣ d then d/p else p*d) ∈ V)
    (n : ℕ) (hn : 1 < n) :
    #{d ∈ U | d ∣ n} ≤ #{d ∈ V | d ∣ n} + if y < n.minFac^8 then 1 else 0 := by
  have hmin (d : ℕ) (hd : d ∣ n) : d = 1 ∨ n.minFac ≤ d.minFac := by
    by_cases he : d = 1
    · exact Or.inl he
    · exact Or.inr (Nat.minFac_le_of_dvd (Nat.minFac_prime he).two_le
        ((Nat.minFac_dvd d).trans hd))
  split
  next h =>
    have heq (d : ℕ) (hd : d ∈ U.filter (· ∣ n)) : d = 1 := by
      obtain ⟨hU, hdv⟩ := mem_filter.mp hd
      rcases hmin d hdv with rfl | hl
      · rfl
      rcases hu d hU with he | hs
      · exact he
      exact False.elim ((not_le.mpr h) ((Nat.pow_le_pow_left hl 8).trans hs))
    have hone : #{d ∈ U | d ∣ n} ≤ 1 :=
      card_le_one.mpr fun a ha b hb => (heq a ha).trans (heq b hb).symm
    omega
  next h =>
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdv : p ∣ n := Nat.minFac_dvd n
    let f := fun a : ℕ => if p ∣ a then a/p else p*a
    have hpair (d : ℕ) (hd : d ∈ U.filter (· ∣ n)) : ¬ p*p ∣ d ∧ f d ∈ V := by
      obtain ⟨hU, hd'⟩ := mem_filter.mp hd
      exact hc d hU p hp (le_of_not_gt h) (hmin d hd')
    rw [Nat.add_zero]
    apply card_le_card_of_injOn f
    · intro d hd
      refine mem_filter.mpr ⟨(hpair d hd).2, ?_⟩
      have hd' := (mem_filter.mp hd).2
      dsimp [f]
      split
      next hp' =>
        exact (dvd_of_mul_left_dvd (show p * (d/p) ∣ d by rw [Nat.mul_div_cancel' hp'])).trans hd'
      next hp' => exact (hp.coprime_iff_not_dvd.mpr hp').mul_dvd_of_dvd_of_dvd hdv hd'
    · intro a ha b hb hab
      have ha' : f (f a) = a := flip_divisor_inj p hp a (hpair a ha).1
      have hb' : f (f b) = b := flip_divisor_inj p hp b (hpair b hb).1
      exact ha'.symm.trans ((congrArg f hab).trans hb')

lemma interchange_counts (I S : Finset ℕ) :
    (∑ n ∈ I, #{d ∈ S | d ∣ n}) = ∑ d ∈ S, #{n ∈ I | d ∣ n} := by
  calc
    _ = ∑ n ∈ I, ∑ d ∈ S, if d ∣ n then 1 else 0 := by simp [sum_boole]
    _ = ∑ d ∈ S, ∑ n ∈ I, if d ∣ n then 1 else 0 := sum_comm
    _ = _ := by simp [sum_boole]

/-- Sum the divisor inequality and charge one rounding unit per weight. -/
lemma lower_sieve (x h y : ℕ) (hx : 0 < x) (U V : Finset ℕ)
    (hU : ∀ d ∈ U, 0 < d) (hV : ∀ d ∈ V, 0 < d)
    (hu : ∀ d ∈ U, d = 1 ∨ d.minFac^8 ≤ y)
    (hc : ∀ d ∈ U, ∀ p : ℕ, p.Prime → p^8 ≤ y → (d = 1 ∨ p ≤ d.minFac) →
      ¬ p*p ∣ d ∧ (if p ∣ d then d/p else p*d) ∈ V) :
    (∑ d ∈ U, ((h : ℝ) / d - 1)) - (∑ d ∈ V, ((h : ℝ) / d + 1)) ≤
      (#{n ∈ Ioc x (x+h) | y < n.minFac^8} : ℝ) := by
  have hs := sum_le_sum (s := Ioc x (x+h)) (fun n hn =>
    weight_pointwise y U V hu hc n (lt_of_le_of_lt hx (mem_Ioc.mp hn).1))
  rw [sum_add_distrib, interchange_counts, interchange_counts, sum_boole, Nat.cast_id] at hs
  have hs' : (∑ d ∈ U, (#{n ∈ Ioc x (x+h) | d ∣ n} : ℝ)) ≤
      (∑ d ∈ V, (#{n ∈ Ioc x (x+h) | d ∣ n} : ℝ)) +
        (#{n ∈ Ioc x (x+h) | y < n.minFac^8} : ℝ) := by exact_mod_cast hs
  rw [sub_le_iff_le_add']
  exact (sum_le_sum (fun d hd => (multiple_bounds x h d (hU d hd)).1)).trans
    (hs'.trans (add_le_add_left
      (sum_le_sum (fun d hd => (multiple_bounds x h d (hV d hd)).2)) _))

lemma least_factor_of_product {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h : p ≤ m.minFac) : (p*m).minFac = p := by
  have htwo := hp.two_le
  have hpm : 2 ≤ p*m := htwo.trans (Nat.le_mul_of_pos_right p hm)
  apply le_antisymm (Nat.minFac_le_of_dvd htwo (dvd_mul_right p m))
  have hd := Nat.minFac_prime (n := p*m) (by omega)
  rcases hd.dvd_mul.mp (Nat.minFac_dvd (p*m)) with h1 | h2
  · rcases hp.eq_one_or_self_of_dvd _ h1 with he | he
    · exact False.elim (hd.ne_one he)
    · exact le_of_eq he.symm
  · exact h.trans (Nat.minFac_le_of_dvd hd.two_le h2)

/-- A Buchstab decomposition with the least prime permitted to repeat. -/
lemma peel_factor (x y : ℕ) (P : ℕ → Prop) [DecidablePred P] (hP : ¬P 1) :
    #{n ∈ Ioc x y | P n.minFac} =
    #{n ∈ Ioc x y | P n ∧ n.Prime} +
      ∑ p ∈ Icc 2 y with p.Prime ∧ P p,
        #{m ∈ Ioc (x/p) (y/p) | p ≤ m.minFac} := by
  let S := {n ∈ Ioc x y | P n.minFac}
  have heq : S.filter Nat.Prime = {n ∈ Ioc x y | P n ∧ n.Prime} := by
    ext n
    simp only [S, mem_filter]
    by_cases hn : n.Prime
    · simp [hn]
    · simp [hn]
  have hcard := card_filter_add_card_filter_not (s := S) Nat.Prime
  change #S = _
  rw [← hcard, heq, ← card_sigma]
  congr 1
  refine card_bij' (fun n _ => ⟨n.minFac, n / n.minFac⟩)
    (fun z _ => z.1 * z.2) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [S, mem_filter, mem_Ioc] at hn
    obtain ⟨⟨⟨hxn, hny⟩, hpn⟩, hnp⟩ := hn
    have hn1 : n ≠ 1 := by
      rintro rfl
      exact hP (by simpa only [Nat.minFac_one] using hpn)
    have hn0 : 0 < n := by omega
    have hp := Nat.minFac_prime hn1
    have hm : 2 ≤ n / n.minFac := hp.two_le.trans (Nat.minFac_le_div hn0 hnp)
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hp.two_le, (Nat.minFac_le hn0).trans hny⟩, hp, hpn⟩, mem_filter.mpr ⟨?_, ?_⟩⟩
    · refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr ?_, Nat.div_le_div_right hny⟩
      rw [Nat.div_mul_cancel (Nat.minFac_dvd n)]
      exact hxn
    · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : n / n.minFac ≠ 1)).two_le
        ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
  · rintro ⟨p,m⟩ hz
    simp only [mem_sigma, mem_filter, mem_Icc, mem_Ioc] at hz
    obtain ⟨⟨⟨hp2,_⟩, hp, hPp⟩, ⟨hx, hy⟩, hm⟩ := hz
    have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hx
    have hm2 := hm.trans (Nat.minFac_le hm0)
    have hx' := (Nat.div_lt_iff_lt_mul hp.pos).mp hx
    have hy' := (Nat.le_div_iff_mul_le hp.pos).mp hy
    rw [mul_comm] at hx' hy'
    simp only [S, mem_filter, mem_Ioc]
    exact ⟨⟨⟨hx',hy'⟩, by rw [least_factor_of_product hp hm0 hm]; exact hPp⟩,
      Nat.not_prime_mul hp.ne_one (by omega)⟩
  · intro n _
    exact Nat.mul_div_cancel' (Nat.minFac_dvd n)
  · rintro ⟨p,m⟩ hz
    simp only [mem_sigma, mem_filter, mem_Icc, mem_Ioc] at hz
    obtain ⟨⟨_, hp, _⟩, ⟨hx,_⟩, hm⟩ := hz
    dsimp
    rw [least_factor_of_product hp (lt_of_le_of_lt (Nat.zero_le _) hx) hm, Nat.mul_div_right _ hp.pos]

/-- Separate the small least factors, prime pairs and remaining products. -/
lemma rough_count_split (x y : ℕ) (hy : 1 ≤ y) :
    #{n ∈ Ioc x y | y < n.minFac^8} =
    #{n ∈ Ioc x y | y < n^8 ∧ n.Prime} +
      (∑ p ∈ Icc 2 y with p.Prime ∧ y < p^8 ∧ p^6 ≤ y,
        #{m ∈ Ioc (x/p) (y/p) | p ≤ m.minFac}) +
      (∑ p ∈ Icc 2 y with p.Prime ∧ y < p^6,
        #{q ∈ Ioc (x/p) (y/p) | p ≤ q ∧ q.Prime}) +
      (∑ p ∈ Icc 2 y with p.Prime ∧ y < p^6,
        ∑ q ∈ Icc 2 (y/p) with q.Prime ∧ p ≤ q,
          #{m ∈ Ioc (x/p/q) (y/p/q) | q ≤ m.minFac}) := by
  let S := {p ∈ Icc 2 y | p.Prime ∧ y < p^8}
  let B := {p ∈ Icc 2 y | p.Prime ∧ y < p^6}
  let g := fun p : ℕ => #{m ∈ Ioc (x/p) (y/p) | p ≤ m.minFac}
  have h1 : {p ∈ S | p^6 ≤ y} = {p ∈ Icc 2 y | p.Prime ∧ y < p^8 ∧ p^6 ≤ y} := by
    ext p
    simp only [S, mem_filter, and_assoc]
  have h2 : {p ∈ S | ¬p^6 ≤ y} = B := by
    ext p
    simp only [S, B, mem_filter, mem_Icc, not_le]
    constructor
    · exact fun h => ⟨h.1.1, h.1.2.1, h.2⟩
    · rintro ⟨hp, hpr, h⟩
      have h68 : p^6 ≤ p^8 := Nat.pow_le_pow_right hpr.pos (by decide)
      exact ⟨⟨hp, hpr, lt_of_lt_of_le h h68⟩, h⟩
  have h3 := sum_filter_add_sum_filter_not S (fun p => p^6 ≤ y) g
  rw [h1, h2] at h3
  have h4 : (∑ p ∈ B, g p) =
      (∑ p ∈ Icc 2 y with p.Prime ∧ y < p^6,
        #{q ∈ Ioc (x/p) (y/p) | p ≤ q ∧ q.Prime}) +
      (∑ p ∈ Icc 2 y with p.Prime ∧ y < p^6,
        ∑ q ∈ Icc 2 (y/p) with q.Prime ∧ p ≤ q,
          #{m ∈ Ioc (x/p/q) (y/p/q) | q ≤ m.minFac}) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro p hp
    have hprime := (mem_filter.mp hp).2.1
    exact peel_factor (x/p) (y/p) (fun q => p ≤ q) (not_le.mpr hprime.one_lt)
  rw [peel_factor x y (fun p => y < p^8) (by simpa only [one_pow] using not_lt.mpr hy)]
  rw [h4] at h3
  change _ + (∑ p ∈ S, g p) = _
  rw [← h3, ← add_assoc, ← add_assoc]

/-- The strict lower bound leaves a positive prime count after all three losses. -/
lemma prime_of_bounds (x y : ℕ) (hy : 1 ≤ y) (L : ℝ)
    (hs : 85 * L < 20 * (#{n ∈ Ioc x y | y < n.minFac^8} : ℝ))
    (ha : 20 * ((∑ p ∈ Icc 2 y with p.Prime ∧ y < p^8 ∧ p^6 ≤ y,
        #{m ∈ Ioc (x/p) (y/p) | p ≤ m.minFac} : ℕ) : ℝ) ≤ 27 * L)
    (hb : 20 * ((∑ p ∈ Icc 2 y with p.Prime ∧ y < p^6,
        #{q ∈ Ioc (x/p) (y/p) | p ≤ q ∧ q.Prime} : ℕ) : ℝ) ≤ 39 * L)
    (hc : 20 * ((∑ p ∈ Icc 2 y with p.Prime ∧ y < p^6,
        ∑ q ∈ Icc 2 (y/p) with q.Prime ∧ p ≤ q,
          #{m ∈ Ioc (x/p/q) (y/p/q) | q ≤ m.minFac} : ℕ) : ℝ) ≤ 19 * L) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ y := by
  rw [rough_count_split x y hy] at hs
  simp only [Nat.cast_add] at hs
  have hp : 0 < (#{n ∈ Ioc x y | y < n^8 ∧ n.Prime} : ℝ) := by
    linarith only [hs, ha, hb, hc]
  have hp' : 0 < #{n ∈ Ioc x y | y < n^8 ∧ n.Prime} := by exact_mod_cast hp
  obtain ⟨q, hq⟩ := card_pos.mp hp'
  obtain ⟨hxy, _, hprime⟩ := mem_filter.mp hq
  exact ⟨q, hprime, mem_Ioc.mp hxy⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115.main := by
  intro h1 h2 h3 h4 rh
  obtain ⟨N₁, h₁⟩ := h1
  obtain ⟨N₂, h₂⟩ := h2 rh
  obtain ⟨N₃, h₃⟩ := h3 rh
  obtain ⟨N₄, h₄⟩ := h4 rh
  apply windows_to_gaps 64 (N₁+N₂+N₃+N₄+2)
  intro t ht
  have ht' : 2 ≤ t := by omega
  have hx : 0 < t^2 := by positivity
  obtain ⟨U, V, hU, hV, hu, hc, hmass⟩ := h₁ t (by omega)
  have hlo := lower_sieve (t^2) (64*t) (t^2+64*t) hx U V hU hV hu hc
  have hfull := hmass.trans_le (mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 20))
  exact prime_of_bounds (t^2) (t^2+64*t) (by omega) _ hfull
    (h₂ t (by omega)) (h₃ t (by omega)) (h₄ t (by omega))

end OMA.R_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115_R1
