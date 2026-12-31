import OMAStatements.S_arxiv_2608_24930_c2

-- Reduction arxiv-2608.24930-c2.R1 of On the sum of least prime factors in short intervals
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2608_24930_c2_R1

open Filter Finset
open OMA.S_arxiv_2608_24930_c2

-- Count ordered pairs of primes up to Y, including the diagonal.
def H1 : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ Y : ℝ in atTop,
    let S := (range (⌊Y⌋₊ + 1)).filter Nat.Prime
    (∑ p ∈ S, ((S.filter fun q : ℕ => |(p : ℝ) - q| ≤ Real.log Y).card : ℝ)) ≤
      K * Y / Real.log Y

-- For each exceptional proportion choose just one fixed coefficient.
-- At almost all the required integer starts the interval should contain
-- at least three quarters of b / log Y primes.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ᶠ Y : ℝ in atTop,
    let b := a * (Real.log Y)^2
    (((Icc ⌈Y⌉₊ ⌊3*Y⌋₊).filter fun k : ℕ =>
      (((Icc k (k + ⌊b⌋₊)).filter Nat.Prime).card : ℝ) * (4*Real.log Y) < 3*b).card : ℝ) ≤ ε*Y

-- The cutoff forces a prime cofactor. The ordering also makes the map
-- from prime pairs to products injective, including squares.
lemma prod_lpf {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p*q).minFac = p := by
  have hn : p*q ≠ 1 := by
    have := hp.two_le
    have := hq.two_le
    nlinarith
  have hm := Nat.minFac_prime hn
  have hl := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h|h
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp h
  · exact le_antisymm hl (hle.trans ((Nat.prime_dvd_prime_iff_eq hm hq).mp h).symm.le)

lemma prod_composite {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    2 ≤ p*q ∧ ¬ (p*q).Prime := by
  have := hp.two_le
  have := hq.two_le
  constructor
  · nlinarith
  · intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_right p q)
    nlinarith

lemma large_lpf {n : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime) (h : n < n.minFac^3) :
    ∃ q, Nat.Prime q ∧ n.minFac ≤ q ∧ n.minFac * q = n := by
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  have hpn := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp := hpn.two_le
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have hle : n.minFac ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hpn.pos
    nlinarith
  refine ⟨q, ?_, hle, hq.symm⟩
  by_contra hnp
  have hq' := Nat.minFac_sq_le_self (show 0 < q by omega) hnp
  have hl := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd q) (show q ∣ n from ⟨n.minFac, hq.trans (Nat.mul_comm _ _)⟩))
  have hl2 : n.minFac^2 ≤ q := (Nat.pow_le_pow_left hl 2).trans hq'
  nlinarith [Nat.mul_le_mul_left n.minFac hl2]

lemma count_fibres {α : Type} (E : Finset α) (f : α → ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (hf : ∀ a ∈ E, f a ∈ s) (hw : ∀ p ∈ s, 0 ≤ w p)
    (he : ∀ a ∈ E, ((E.filter fun b => f b = f a).card : ℝ) ≤ w (f a)) :
    (E.card : ℝ) ≤ ∑ p ∈ s, w p := by
  classical
  have h := sum_fiberwise_of_maps_to hf (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h]
  refine sum_le_sum fun p hp => ?_
  by_cases hx : ∃ a ∈ E, f a = p
  · obtain ⟨a,ha,rfl⟩ := hx
    exact he a ha
  · have : (E.filter fun b => f b = p) = ∅ := by
      ext b
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun h => hx ⟨b,h⟩
    rw [this, card_empty, Nat.cast_zero]
    exact hw p hp

-- Split the edges according to the size of the first fibre.
-- In the second class, the large first fibre forces a large neighbourhood
-- of the second endpoint, which pays for the whole second fibre.
lemma edge_count (E : Finset (ℕ × ℕ)) (d e a : ℝ) (ha : 0 < a)
    (hp : ∀ u ∈ E, ∀ v ∈ E, u.2 = v.2 → |(u.1 : ℝ) - v.1| ≤ d)
    (hq : ∀ u ∈ E, ∀ v ∈ E, u.1 = v.1 → |(u.2 : ℝ) - v.2| ≤ e) :
    (E.card : ℝ) ≤
      a * (∑ p ∈ E.image Prod.fst, (((E.image Prod.fst).filter
        fun r : ℕ => |(p : ℝ) - r| ≤ d).card : ℝ)) +
      (∑ q ∈ E.image Prod.snd, (((E.image Prod.snd).filter
        fun r : ℕ => |(q : ℝ) - r| ≤ e).card : ℝ)) / a := by
  classical
  let D (p : ℕ) : ℝ := ((E.image Prod.fst).filter fun r : ℕ => |(p : ℝ) - r| ≤ d).card
  let F (q : ℕ) : ℝ := ((E.image Prod.snd).filter fun r : ℕ => |(q : ℝ) - r| ≤ e).card
  let good (u : ℕ × ℕ) := ((E.filter fun v => v.1 = u.1).card : ℝ) ≤ a * D u.1
  have h1 : ((E.filter good).card : ℝ) ≤ a * ∑ p ∈ E.image Prod.fst, D p := by
    rw [mul_sum]
    apply count_fibres _ Prod.fst
    · exact fun u hu => mem_image_of_mem _ (mem_filter.mp hu).1
    · intro p _
      unfold D
      positivity
    · intro u hu
      refine le_trans ?_ (mem_filter.mp hu).2
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset good E))
  have h2 : ((E.filter fun u => ¬good u).card : ℝ) ≤
      (∑ q ∈ E.image Prod.snd, F q) / a := by
    rw [sum_div]
    apply count_fibres _ Prod.snd
    · exact fun u hu => mem_image_of_mem _ (mem_filter.mp hu).1
    · intro q _
      unfold F
      positivity
    · intro u hu
      obtain ⟨hu,hn⟩ := mem_filter.mp hu
      rw [le_div_iff₀ ha, mul_comm]
      have hd : ((((E.filter fun z => ¬ good z).filter fun v => v.2 = u.2).card) : ℝ) ≤ D u.1 := by
        unfold D
        rw [Nat.cast_le]
        apply card_le_card_of_injOn Prod.fst
        · intro v hv
          obtain ⟨hv,hv2⟩ := mem_filter.mp hv
          have hve := (mem_filter.mp hv).1
          exact mem_filter.mpr ⟨mem_image_of_mem _ hve, hp u hu v hve hv2.symm⟩
        · intro v hv w hw he
          exact Prod.ext he ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
      refine (mul_le_mul_of_nonneg_left hd ha.le).trans ((lt_of_not_ge hn).le.trans ?_)
      unfold F
      rw [Nat.cast_le]
      apply card_le_card_of_injOn Prod.snd
      · intro v hv
        obtain ⟨hv,hv1⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨mem_image_of_mem _ hv, hq u hu v hv hv1.symm⟩
      · intro v hv w hw he
        exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) he
  have h := add_le_add h1 h2
  rwa [← Nat.cast_add, card_filter_add_card_filter_not] at h

lemma close_factor {b u v x w d : ℝ} (hb : 0 < b)
    (hu : x ≤ u*b ∧ u*b ≤ x+w) (hv : x ≤ v*b ∧ v*b ≤ x+w)
    (hd : w ≤ d*b) : |u-v| ≤ d := by
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hb
    linarith
  · apply le_of_mul_le_mul_right _ hb
    linarith

lemma block_algebra {K C t L z : ℝ} (hK : 1 ≤ K) (hC : 0 < C)
    (ht : 0 < t) (hz : 1 ≤ z) (hzL : z ≤ L) :
    z^3 * (K * (2*t/z^2) * (1/L + (C*L^2/z^2)/L^2)) +
    K * (4*t*z^2) * (1/L + (4*C*L^2*z^2)/L^2) / z^3 ≤
      K * t * z * (6 + 18*C) := by
  have hz0 : 0 < z := by linarith
  have hl : 0 < L := by linarith
  have hk : 0 < K := by linarith
  calc
    _ = K*t*z * (2/L + 2*C/z^2 + 4/(L*z^2) + 16*C) := by
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsq : 1 ≤ z^2 := one_le_pow₀ hz
      have hl1 : 1 ≤ L := hz.trans hzL
      have h1 : 2 / L ≤ 2 := div_le_self (by norm_num) hl1
      have h2 : 2*C/z^2 ≤ 2*C := div_le_self (by positivity) hsq
      have h3 : 4/(L*z^2) ≤ 4 := div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le hl1 hsq)
      linarith

-- Write t = sqrt x and L = log x. For t z² ≤ q < 4 t z², use the
-- degree comparison with weight z³. The block costs O(1/z), so doubling
-- z gives a convergent geometric sum independent of the number of blocks.
set_option maxHeartbeats 800000 in
lemma one_block {x K C L t z : ℝ} (ht : 0 < t) (htx : t^2 = x) (hL : L^4 ≤ t)
    (hz : 1 ≤ z) (hzL : z ≤ L) (hk : 1 ≤ K) (hc : 0 < C)
    (bound : ∀ Y d : ℝ, 0 < Y → x ≤ Y^4 → 0 ≤ d →
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) →
      (∑ p ∈ s, ((s.filter fun q : ℕ => |(p : ℝ) - q| ≤ d).card : ℝ)) ≤
        K * Y * (1 / L + d / L^2))
    (E : Finset (ℕ × ℕ))
    (he : ∀ u ∈ E, Nat.Prime u.1 ∧ Nat.Prime u.2 ∧
      (x ≤ (u.1 : ℝ)*u.2 ∧ (u.1 : ℝ)*u.2 ≤ x + t*(C*L^2)) ∧
      (u.1 : ℝ)*u.2 ≤ 2*x ∧ t*z^2 ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) < t*L^2)
    (hu : ∀ u ∈ E, (u.2 : ℝ) < 4*t*z^2) :
    ∑ u ∈ E, 1 / (u.2 : ℝ) ≤ K * (6+18*C) / z := by
  have hz0 : 0 < z := by linarith
  have hl0 : 0 < L := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ (hz.trans hzL) : 1 ≤ L^4).trans hL
  have hs : 1 ≤ z^2 := one_le_pow₀ hz
  have hp : ∀ u ∈ E, (u.1 : ℝ) ≤ 2*t/z^2 := by
    intro u h
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ ht
    calc
      _ = (u.1 : ℝ)*(t*z^2) := by ring
      _ ≤ (u.1 : ℝ)*u.2 := mul_le_mul_of_nonneg_left (he u h).2.2.2.2.1 (by positivity)
      _ ≤ 2*x := (he u h).2.2.2.1
      _ = 2*t*t := by rw [← htx]; ring
  have hp0 : x ≤ (2*t/z^2)^4 := by
    have hz4 : z^4 ≤ t := le_trans (by gcongr) hL
    have hp2 : t ≤ (2*t/z^2)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hz4 ht.le, sq_nonneg t]
    rw [← htx, show (4:ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ ht.le hp2 2
  have hq0 : x ≤ (4*t*z^2)^4 := by
    refine hp0.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact (div_le_self (by positivity) hs).trans (by nlinarith [mul_le_mul_of_nonneg_left hs ht.le])
  have bp := bound (2*t/z^2) (C*L^2/z^2) (by positivity) hp0 (by positivity)
    (E.image Prod.fst) (by
      intro p hmem
      obtain ⟨u,h,rfl⟩ := mem_image.mp hmem
      exact ⟨(he u h).1, hp u h⟩)
  have bq := bound (4*t*z^2) (4*C*L^2*z^2) (by positivity) hq0 (by positivity)
    (E.image Prod.snd) (by
      intro q hmem
      obtain ⟨u,h,rfl⟩ := mem_image.mp hmem
      exact ⟨(he u h).2.1, (hu u h).le⟩)
  have eb := edge_count E (C*L^2/z^2) (4*C*L^2*z^2) (z^3) (by positivity) (by
    intro u h v g eq
    have hv := (he v g).2.2.1
    rw [← eq] at hv
    have hq : (0:ℝ) < u.2 := by exact_mod_cast (he u h).2.1.pos
    apply close_factor hq (he u h).2.2.1 hv
    calc
      _ = C*L^2/z^2*(t*z^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (he u h).2.2.2.2.1 (by positivity)) (by
    intro u h v g eq
    have hv := (he v g).2.2.1
    rw [← eq, mul_comm (u.1 : ℝ)] at hv
    have hw := (he u h).2.2.1
    rw [mul_comm (u.1 : ℝ)] at hw
    have hpo : (0:ℝ) < u.1 := by exact_mod_cast (he u h).1.pos
    apply close_factor hpo hw hv
    have a : t ≤ 4*z^2*(u.1 : ℝ) := by
      apply le_of_mul_le_mul_right _ ht
      nlinarith only [htx, hw.1, mul_le_mul_of_nonneg_right (hu u h).le hpo.le]
    nlinarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ C*L^2 by positivity)])
  have en := eb.trans ((add_le_add (mul_le_mul_of_nonneg_left bp (by positivity))
    (div_le_div_of_nonneg_right bq (by positivity))).trans (block_algebra hk hc ht hz hzL))
  calc
    _ ≤ ∑ _u ∈ E, 1 / (t*z^2) := by
      exact sum_le_sum fun u h => one_div_le_one_div_of_le (by positivity) (he u h).2.2.2.2.1
    _ = (E.card : ℝ) * (1/(t*z^2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ K*t*z*(6+18*C) * (1/(t*z^2)) := mul_le_mul_of_nonneg_right en (by positivity)
    _ = _ := by field_simp

lemma block_sum {x K C L t : ℝ} (ht : 0 < t) (htx : t^2 = x) (hL : L^4 ≤ t)
    (hL1 : 1 ≤ L) (hk : 1 ≤ K) (hc : 0 < C)
    (bound : ∀ Y d : ℝ, 0 < Y → x ≤ Y^4 → 0 ≤ d →
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) →
      (∑ p ∈ s, ((s.filter fun q : ℕ => |(p : ℝ) - q| ≤ d).card : ℝ)) ≤
        K * Y * (1 / L + d / L^2))
    (n : ℕ) (z : ℝ) (hz : 1 ≤ z) (hn : L ≤ 2^n*z)
    (E : Finset (ℕ × ℕ))
    (he : ∀ u ∈ E, Nat.Prime u.1 ∧ Nat.Prime u.2 ∧
      (x ≤ (u.1 : ℝ)*u.2 ∧ (u.1 : ℝ)*u.2 ≤ x + t*(C*L^2)) ∧
      (u.1 : ℝ)*u.2 ≤ 2*x ∧ t*z^2 ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) < t*L^2) :
    ∑ u ∈ E, 1 / (u.2 : ℝ) ≤ 2*K * (6+18*C) / z := by
  have hk0 : 0 < K := by linarith
  induction n generalizing z E with
  | zero =>
    simp only [pow_zero, one_mul] at hn
    have hl0 : 0 < L := by linarith
    have hz0 : 0 < z := by linarith
    have hem : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨h1,h2⟩ := (he u hu).2.2.2.2
      exact h2.not_ge ((show t*L^2 ≤ t*z^2 by gcongr).trans h1)
    rw [hem, sum_empty]
    positivity
  | succ n ih =>
    have hz0 : 0 < z := by linarith
    have hnext : L ≤ 2^n * (2*z) := by rw [pow_succ] at hn; linarith
    let small (u : ℕ × ℕ) := (u.2 : ℝ) < 4*t*z^2
    have tail := ih (2*z) (by linarith) hnext (E.filter fun u => ¬ small u) (by
      intro u hu
      obtain ⟨hg,hr⟩ := mem_filter.mp hu
      obtain ⟨hp,hq,hw,hb,_,hf⟩ := he u hg
      exact ⟨hp,hq,hw,hb,by unfold small at hr; linarith,hf⟩)
    rw [← sum_filter_add_sum_filter_not E small]
    have head : (∑ u ∈ E.filter small, 1 / (u.2 : ℝ)) ≤ K * (6+18*C) / z := by
      by_cases hl : z ≤ L
      · exact one_block ht htx hL hz hl hk hc bound _ (fun u h => he u (mem_filter.mp h).1)
          (fun _ h => (mem_filter.mp h).2)
      · have hl0 : 0 < L := by linarith
        have hzL := le_of_not_ge hl
        have hem : E = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro u hu
          obtain ⟨h1,h2⟩ := (he u hu).2.2.2.2
          exact h2.not_ge ((show t*L^2 ≤ t*z^2 by gcongr).trans h1)
        rw [hem, filter_empty, sum_empty]
        positivity
    refine (add_le_add head tail).trans (le_of_eq ?_)
    field_simp
    ring

-- All least factors up to 2t/L² together cost at most 2C+4,
-- even if every integer in the interval is counted.
lemma small_terms {x t L C : ℝ} (ht : 1 ≤ t) (htx : t^2 = x)
    (hl : 1 ≤ L) (hc : 0 < C)
    (s : Finset ℕ)
    (hs : ∀ n ∈ s, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + t*(C*L^2) ∧ (n.minFac : ℝ) ≤ 2*t/L^2) :
    ∑ n ∈ s, (n.minFac : ℝ) / n ≤ 2*C+4 := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < L := by linarith
  have hx : 0 < x := htx ▸ sq_pos_of_pos ht0
  have sub : s ⊆ Icc ⌊x⌋₊ ⌊x+t*(C*L^2)⌋₊ := by
    intro n hn
    refine mem_Icc.mpr ⟨?_, Nat.le_floor (hs n hn).2.1⟩
    exact_mod_cast (Nat.floor_le hx.le).trans (hs n hn).1
  have hn : (s.card : ℝ) ≤ t*(C*L^2)+2 := by
    have ho : ⌊x⌋₊ ≤ ⌊x+t*(C*L^2)⌋₊ := Nat.floor_mono (by linarith [show 0 < t*(C*L^2) by positivity])
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h
    linarith [Nat.lt_floor_add_one x, Nat.floor_le (show 0 ≤ x+t*(C*L^2) by positivity)]
  calc
    _ ≤ ∑ _n ∈ s, 2*t/L^2 / x := by
      apply sum_le_sum
      intro n h
      exact div_le_div₀ (by positivity) (hs n h).2.2 hx (hs n h).1
    _ = (s.card : ℝ) * (2*t/L^2 / x) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (t*(C*L^2)+2) * (2*t/L^2 / x) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 2*C + 4 / (t*L^2) := by rw [← htx]; field_simp; ring
    _ ≤ 2*C + 4 := add_le_add le_rfl (div_le_self (by norm_num)
      (one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hl)))

lemma threshold {x t L : ℝ} (ht : 0 < t) (htx : t^2 = x)
    (hl : 1 ≤ L) (hl6 : L^6 ≤ t) : 2*x ≤ (2*t/L^2)^3 := by
  have hl0 : 0 < L := by linarith
  rw [div_pow, le_div_iff₀ (by positivity), ← htx]
  nlinarith only [mul_le_mul_of_nonneg_left hl6 (sq_nonneg t), show 0 < t^3 by positivity]

lemma large_terms {x t L C K : ℝ} (ht : 0 < t) (htx : t^2 = x)
    (hl : 1 ≤ L) (hl6 : L^6 ≤ t) (hc : 0 < C) (hk : 1 ≤ K)
    (bound : ∀ Y d : ℝ, 0 < Y → x ≤ Y^4 → 0 ≤ d →
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) →
      (∑ p ∈ s, ((s.filter fun q : ℕ => |(p : ℝ) - q| ≤ d).card : ℝ)) ≤
        K * Y * (1 / L + d / L^2))
    (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2 ≤ n ∧ ¬ n.Prime ∧ x ≤ (n : ℝ) ∧
      (n : ℝ) ≤ x+t*(C*L^2) ∧ (n : ℝ) ≤ 2*x ∧ 2*t/L^2 < (n.minFac : ℝ)) :
    ∑ n ∈ s, (n.minFac : ℝ) / n ≤ 2*K*(6+18*C) := by
  have hl0 : 0 < L := by linarith
  have hq : ∀ n ∈ s, ∃ q, Nat.Prime q ∧ n.minFac ≤ q ∧ n.minFac * q = n := by
    intro n h
    obtain ⟨h1,h2,_,_,hb,hp⟩ := hs n h
    apply large_lpf h1 h2
    have h3 : (n : ℝ) < (n.minFac : ℝ)^3 :=
      lt_of_le_of_lt (hb.trans (threshold ht htx hl hl6)) (by gcongr)
    exact_mod_cast h3
  choose! q hq using hq
  let f : ℕ → ℕ × ℕ := fun n => (n.minFac, q n)
  have inj : Set.InjOn f ↑s := by
    intro n hn m hm eq
    rw [← (hq n hn).2.2, ← (hq m hm).2.2]
    exact congrArg (fun u : ℕ × ℕ => u.1*u.2) eq
  have hsum : (∑ u ∈ s.image f, 1 / (u.2 : ℝ)) = ∑ n ∈ s, (n.minFac : ℝ) / n := by
    rw [sum_image inj]
    apply sum_congr rfl
    intro n hn
    have hp : (0:ℝ) < n.minFac := by exact_mod_cast Nat.minFac_pos n
    have he : (n.minFac : ℝ) * q n = n := by exact_mod_cast (hq n hn).2.2
    change 1 / (q n : ℝ) = _
    rw [← he]
    field_simp
  rw [← hsum]
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 2)
  have hl4 : L^4 ≤ t := (pow_le_pow_right₀ hl (show 4 ≤ 6 by decide)).trans hl6
  rw [← div_one (2*K*(6+18*C))]
  apply block_sum ht htx hl4 hl hk hc bound N 1 le_rfl (by simpa using hN.le)
  intro u hu
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
  obtain ⟨h1,_,h3,h4,h5,h6⟩ := hs n hn
  obtain ⟨hq1,hq2,hq3⟩ := hq n hn
  have he : (n.minFac : ℝ) * q n = n := by exact_mod_cast hq3
  dsimp only [f]
  rw [he, one_pow, mul_one]
  refine ⟨Nat.minFac_prime (by omega), hq1, ⟨h3,h4⟩, h5, ?_, ?_⟩
  · have hle : (n.minFac : ℝ) ≤ q n := by exact_mod_cast hq2
    nlinarith only [htx, h3, he, ht, mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α:=ℝ) (q n))]
  · have hg : (0:ℝ) < q n := by exact_mod_cast hq1.pos
    rw [div_lt_iff₀ (by positivity)] at h6
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*t)
    nlinarith only [mul_lt_mul_of_pos_right h6 hg,
      mul_le_mul_of_nonneg_right (he.le.trans h5) (sq_nonneg L),
      congrArg (fun z => z * L^2) htx]

lemma logs_sqrt_event (n : ℕ) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ x : ℝ in atTop, B * Real.log x ^ n ≤ Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) (by norm_num : (0:ℝ) < 1/2)).bound
    (show 0 < 1/B by positivity)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := by linarith
  have hl := Real.log_nonneg hx1
  simp only [Real.rpow_natCast, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (pow_nonneg hl n), abs_of_nonneg (Real.sqrt_nonneg x)] at hx
  calc
    _ ≤ B*(1/B*Real.sqrt x) := mul_le_mul_of_nonneg_left hx hb.le
    _ = _ := by field_simp

lemma upper_window (C : ℝ) (hc : 0 < C)
    (input : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
    ∀ Y d : ℝ, 0 < Y → x ≤ Y^4 → 0 ≤ d →
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) →
    (∑ p ∈ s, ((s.filter fun q : ℕ => |(p : ℝ) - q| ≤ d).card : ℝ)) ≤
      K * Y * (1 / Real.log x + d / (Real.log x)^2)) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, windowSum C x ≤ B := by
  obtain ⟨K,hk,hbound⟩ := input
  refine ⟨2*C+4 + 2*K*(6+18*C), ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    logs_sqrt_event 6 (show (0:ℝ)<1 by norm_num), logs_sqrt_event 2 hc]
    with x hb hx ht hl hl6 hcl
  let t := Real.sqrt x
  let L := Real.log x
  have hx0 : 0 ≤ x := by linarith
  have ht0 : 0 < t := by change 1 ≤ t at ht; linarith
  have he : t^2 = x := Real.sq_sqrt hx0
  have h6 : L^6 ≤ t := by simpa only [one_mul] using hl6
  have hU : upperEndpoint C x = x + t*(C*L^2) := by unfold upperEndpoint; dsimp [L,t]; ring
  have hu0 : 0 ≤ upperEndpoint C x := by rw [hU]; positivity
  have hu2 : upperEndpoint C x ≤ 2*x := by
    rw [hU]
    change C * L^2 ≤ t at hcl
    nlinarith only [he, mul_le_mul_of_nonneg_left hcl ht0.le]
  let s := (range (⌊upperEndpoint C x⌋₊ + 1)).filter
    (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ x ≤ (n : ℝ))
  have hm : ∀ n ∈ s, 2 ≤ n ∧ ¬ n.Prime ∧ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ upperEndpoint C x := by
    intro n hn
    obtain ⟨hn1,h1,h2,h3⟩ := mem_filter.mp hn
    have hf := Nat.le_of_lt_succ (mem_range.mp hn1)
    exact ⟨h1,h2,h3,(Nat.cast_le.mpr hf).trans (Nat.floor_le hu0)⟩
  let small (n : ℕ) := (n.minFac : ℝ) ≤ 2*t/L^2
  change (∑ n ∈ s, (n.minFac : ℝ) / n) ≤ _
  rw [← sum_filter_add_sum_filter_not s small]
  apply add_le_add
  · apply small_terms ht he hl hc
    intro n hn
    obtain ⟨hn,hsmall⟩ := mem_filter.mp hn
    obtain ⟨_,_,h1,h2⟩ := hm n hn
    exact ⟨h1,h2.trans_eq hU,hsmall⟩
  · apply large_terms ht0 he hl h6 hc hk hb
    intro n hn
    obtain ⟨hn,hbig⟩ := mem_filter.mp hn
    obtain ⟨h1,h2,h3,h4⟩ := hm n hn
    exact ⟨h1,h2,h3,h4.trans_eq hU,h4.trans hu2,lt_of_not_ge hbig⟩

-- A maximal separated subfamily covers the poor starts. On pulling
-- the cover back by p ↦ x/p, each cluster gives many close prime pairs.
lemma separated_cover (s : Finset ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ J : Finset ℝ, J ⊆ s ∧
      (∀ y ∈ J, ∀ z ∈ J, y ≠ z → h ≤ |y-z|) ∧
      ∀ x ∈ s, ∃ y ∈ J, |x-y| < h := by
  classical
  let good (J : Finset ℝ) := ∀ y ∈ J, ∀ z ∈ J, y ≠ z → h ≤ |y-z|
  have hex : (s.powerset.filter good).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [good]⟩⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image _ Finset.card hex
  obtain ⟨sub,sep⟩ := mem_filter.mp hJ
  have js := mem_powerset.mp sub
  refine ⟨J,js,sep,?_⟩
  intro x hx
  by_contra! hbad
  have hn : x ∉ J := by
    intro hxj
    have := hbad x hxj
    rw [sub_self, abs_zero] at this
    exact hh.not_ge this
  have hg : good (insert x J) := by
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl | hy1 <;> rcases mem_insert.mp hz with rfl | hz1
    · exact (ne rfl).elim
    · exact hbad z hz1
    · rw [abs_sub_comm]
      exact hbad y hy1
    · exact sep y hy1 z hz1 ne
  have hc := hmax (insert x J) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx js),hg⟩)
  rw [card_insert_of_notMem hn] at hc
  omega

lemma packing (B : Finset ℕ) (J : Finset ℝ) (g : ℕ → ℝ) (d : ℝ)
    (hg : ∀ p ∈ B, g p ∈ J)
    (hd : ∀ p ∈ B, ∀ q ∈ B, g p = g q → |(p : ℝ)-q| ≤ d) :
    (B.card : ℝ)^2 ≤ (J.card : ℝ) *
      ∑ p ∈ B, ((B.filter fun q : ℕ => |(p : ℝ)-q| ≤ d).card : ℝ) := by
  classical
  let N (z : ℝ) := ((B.filter fun p => g p = z).card : ℝ)
  have h1 : ∑ z ∈ J, N z = (B.card : ℝ) := by
    simpa only [N, sum_const, nsmul_eq_mul, mul_one] using
      (sum_fiberwise_of_maps_to hg (fun _ => (1:ℝ)))
  have h2 : ∑ z ∈ J, (N z)^2 = ∑ p ∈ B, N (g p) := by
    rw [← sum_fiberwise_of_maps_to hg (fun p => N (g p))]
    refine sum_congr rfl fun z _ => ?_
    calc
      _ = ∑ _p ∈ B.filter (fun p => g p = z), N z := by
        rw [sum_const,nsmul_eq_mul,sq]
      _ = _ := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  have hs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) N
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,h1,h2] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro p hp
  unfold N
  rw [Nat.cast_le]
  apply card_le_card
  intro q hq
  obtain ⟨hqb,he⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hqb,hd p hp q hqb he.symm⟩

lemma inverse_gap {p q P Q x y h : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hP : 0 < P)
    (hQ : 0 < Q) (he : x = 2*P*Q) (hp : p ≤ 2*P) (hq : q ≤ 2*P)
    (h1 : |x/p-y| < h) (h2 : |x/q-y| < h) :
    |p-q| ≤ 4*P*h/Q := by
  have hh : 0 < h := (abs_nonneg _).trans_lt h1
  have hh2 : |x/q - x/p| ≤ 2*h := by
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hmul : x * |p-q| ≤ 2*h * (2*P*(2*P)) := by
    have hx : 0 < x := by rw [he]; positivity
    calc
      _ = |x*(p-q)| := by rw [abs_mul,abs_of_pos hx]
      _ = |(x/q-x/p)*(p*q)| := by congr 1; field_simp
      _ = |x/q-x/p| * (p*q) := by rw [abs_mul,abs_of_pos (by positivity : 0 < p*q)]
      _ ≤ _ := mul_le_mul hh2 (by gcongr) (by positivity) (by positivity)
  rw [le_div_iff₀ hQ]
  apply le_of_mul_le_mul_left _ hP
  rw [he] at hmul
  linarith

lemma packing_bound {P Q h K L ε N J : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hh : 0 < h) (hk : 1 ≤ K) (hl : 0 < L)
    (hd : L ≤ P*h/Q) (hε : ε = 1/(1024*K))
    (hj : J * h ≤ ε*Q)
    (hn : N^2 ≤ J * (K*(2*P)*(1/L + (4*P*h/Q)/L^2))) :
    N * (8*L) ≤ P := by
  have hk0 : 0 < K := by linarith
  have he0 : 0 < ε := by rw [hε]; positivity
  have ha : 1/L ≤ (P*h/Q)/L^2 := by
    rw [div_le_div_iff₀ hl (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hd hl.le]
  have hb : N^2 ≤ (ε*Q/h) * (K*(2*P)*((P*h/Q)/L^2 + (4*P*h/Q)/L^2)) := by
    refine hn.trans (le_trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hh).mpr hj)
      (by positivity)) ?_)
    gcongr
  have heq : (ε*Q/h) * (K*(2*P)*((P*h/Q)/L^2 + (4*P*h/Q)/L^2)) =
      10/1024 * (P/L)^2 := by
    rw [hε]
    field_simp
    ring
  rw [heq] at hb
  have ha' : N ≤ (P/L)/8 := by
    have h0 : 0 < P/L := by positivity
    nlinarith [sq_nonneg (P/L)]
  rw [mul_comm 8, ← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right ha' hl.le,
    div_mul_cancel₀ P hl.ne']

set_option maxHeartbeats 600000 in
lemma few_bad {x P Q h K L ε : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (he : x = 2*P*Q) (hy : x ≤ (2*P)^4)
    (hh : 0 < h) (hk : 1 ≤ K) (hl : 0 < L)
    (hd : L ≤ P*h/Q) (hε : ε = 1/(1024*K))
    (bound : ∀ Y d : ℝ, 0 < Y → x ≤ Y^4 → 0 ≤ d →
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) →
      (∑ p ∈ s, ((s.filter fun q : ℕ => |(p : ℝ) - q| ≤ d).card : ℝ)) ≤
        K * Y * (1 / L + d / L^2))
    (sparse : ∀ s : Finset ℝ,
      (∀ y ∈ s, Q ≤ y ∧ y ≤ 2*Q ∧
        (((Icc ⌈y⌉₊ ⌊y+h⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log Q) < h) →
      (∀ y ∈ s, ∀ z ∈ s, y ≠ z → h ≤ |y-z|) →
      (s.card : ℝ) * h ≤ ε * Q)
    (B : Finset ℕ)
    (hb : ∀ p ∈ B, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P ∧
      (((Icc ⌈x/p⌉₊ ⌊x/p+h⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log Q) < h) :
    (B.card : ℝ) * (8*L) ≤ P := by
  classical
  let f := fun p : ℕ => x/(p:ℝ)
  obtain ⟨J,hj,hsep,hcover⟩ := separated_cover (B.image f) hh
  have low : (J.card : ℝ)*h ≤ ε*Q := by
    apply sparse J _ hsep
    intro y hy'
    obtain ⟨p,hp',rfl⟩ := mem_image.mp (hj hy')
    obtain ⟨hpr,ha,hb',hc⟩ := hb p hp'
    have hpo : (0:ℝ) < p := hp.trans_le ha
    refine ⟨(le_div_iff₀ hpo).mpr ?_, (div_le_iff₀ hpo).mpr ?_,hc⟩
    · nlinarith only [he, mul_le_mul_of_nonneg_left hb' hq.le]
    · nlinarith only [he, mul_le_mul_of_nonneg_right ha hq.le]
  have hcov : ∀ p ∈ B, ∃ y ∈ J, |f p-y| < h :=
    fun p hp' => hcover _ (mem_image_of_mem f hp')
  choose! g hg hdist using hcov
  apply packing_bound hp hq hh hk hl hd hε low
  have pack := packing B J g (4*P*h/Q) hg (by
    intro p ha q hb' hg'
    have a := hdist p ha
    rw [hg'] at a
    exact inverse_gap (hp.trans_le (hb p ha).2.1) (hp.trans_le (hb q hb').2.1) hp hq he
      (hb p ha).2.2.1 (hb q hb').2.2.1 a (hdist q hb'))
  exact pack.trans (mul_le_mul_of_nonneg_left (bound _ _ (by positivity) hy (by positivity)
    B (fun p hpb => ⟨(hb p hpb).1,(hb p hpb).2.2.1⟩)) (by positivity))

lemma prime_pool {P L ε : ℝ} (hp : 1 < P) (hl : Real.log P ≤ L)
    (he : ε < 1 / 2)
    (sparse : ∀ s : Finset ℝ,
      (∀ y ∈ s, P ≤ y ∧ y ≤ 2*P ∧
        (((Icc ⌈y⌉₊ ⌊y+P/2⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log P) < P/2) →
      (∀ y ∈ s, ∀ z ∈ s, y ≠ z → P/2 ≤ |y-z|) →
      (s.card : ℝ) * (P/2) ≤ ε * P) :
    P ≤ (((Icc ⌈P⌉₊ ⌊P+P/2⌋₊).filter Nat.Prime).card : ℝ) * (4*L) := by
  have hp0 : 0 < P := by linarith
  by_contra! hbad
  have h := sparse {P} (by
    intro y hy
    rw [mem_singleton.mp hy]
    refine ⟨le_rfl,by linarith,?_⟩
    nlinarith only [hbad,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ)
      ((Icc ⌈P⌉₊ ⌊P+P/2⌋₊).filter Nat.Prime).card)]) (by
    intro y hy z hz hn
    exact (hn ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim)
  rw [card_singleton,Nat.cast_one] at h
  nlinarith only [h,mul_lt_mul_of_pos_right he hp0]

lemma many_good {x P Q h K L ε : ℝ} (hp : 1 < P) (hq : 0 < Q)
    (he : x = 2*P*Q) (hy : x ≤ (2*P)^4)
    (hh : 0 < h) (hk : 1 ≤ K) (hl : 0 < L)
    (hd : L ≤ P*h/Q) (hε : ε = 1/(1024*K))
    (bound : ∀ Y d : ℝ, 0 < Y → x ≤ Y^4 → 0 ≤ d →
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) →
      (∑ p ∈ s, ((s.filter fun q : ℕ => |(p : ℝ) - q| ≤ d).card : ℝ)) ≤
        K * Y * (1 / L + d / L^2))
    (sparse : ∀ s : Finset ℝ,
      (∀ y ∈ s, Q ≤ y ∧ y ≤ 2*Q ∧
        (((Icc ⌈y⌉₊ ⌊y+h⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log Q) < h) →
      (∀ y ∈ s, ∀ z ∈ s, y ≠ z → h ≤ |y-z|) →
      (s.card : ℝ) * h ≤ ε * Q)
    (pool : P ≤ (((Icc ⌈P⌉₊ ⌊P+P/2⌋₊).filter Nat.Prime).card : ℝ) * (4*L)) :
    ∃ G : Finset ℕ, P ≤ (G.card : ℝ) * (8*L) ∧
      ∀ p ∈ G, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P ∧
        h ≤ (((Icc ⌈x/p⌉₊ ⌊x/p+h⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log Q) := by
  classical
  let s := (Icc ⌈P⌉₊ ⌊P+P/2⌋₊).filter Nat.Prime
  have hp0 : 0 < P := by linarith
  have hs : ∀ p ∈ s, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P := by
    intro p ha
    obtain ⟨hi,hr⟩ := mem_filter.mp ha
    obtain ⟨hl',hu⟩ := mem_Icc.mp hi
    exact ⟨hr,Nat.ceil_le.mp hl',((Nat.cast_le.mpr hu).trans
      (Nat.floor_le (by positivity))).trans (by linarith)⟩
  let bad := fun p : ℕ =>
    (((Icc ⌈x/p⌉₊ ⌊x/p+h⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log Q) < h
  have b := few_bad hp0 hq he hy hh hk hl hd hε bound sparse (s.filter bad) (by
    intro p ha
    obtain ⟨hs',hb⟩ := mem_filter.mp ha
    exact ⟨(hs p hs').1, (hs p hs').2.1, (hs p hs').2.2,hb⟩)
  refine ⟨s.filter (fun p => ¬bad p),?_,?_⟩
  · change P ≤ (s.card : ℝ) * (4*L) at pool
    rw [← card_filter_add_card_filter_not bad (s:=s),Nat.cast_add] at pool
    linarith
  · intro p ha
    obtain ⟨hs',hb⟩ := mem_filter.mp ha
    exact ⟨(hs p hs').1, (hs p hs').2.1, (hs p hs').2.2,le_of_not_gt hb⟩

set_option maxHeartbeats 600000 in
lemma pair_lower {x C P Q h L : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hl : 0 < L) (hlog : Real.log Q ≤ L)
    (he : x = 2*P*Q) (hpq : 2*P ≤ Q)
    (hh : 0 < h) (hhq : h ≤ Q/2) (hw : x + 2*P*h ≤ upperEndpoint C x)
    (G : Finset ℕ) (hn : P ≤ (G.card : ℝ) * (8*L))
    (hg : ∀ p ∈ G, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P ∧
      h ≤ (((Icc ⌈x/p⌉₊ ⌊x/p+h⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log Q)) :
    P*h/(48*Q*L^2) ≤ windowSum C x := by
  classical
  have hx : 0 < x := by rw [he]; positivity
  let R := fun p : ℕ => (Icc ⌈x/p⌉₊ ⌊x/p+h⌋₊).filter Nat.Prime
  let A := fun p : ℕ => (R p).image (fun q => p*q)
  let S := (range (⌊upperEndpoint C x⌋₊ + 1)).filter
    (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ x ≤ (n : ℝ))
  have info : ∀ p ∈ G, ∀ q ∈ R p, p*q ∈ S ∧ (p*q).minFac = p ∧ (q:ℝ) ≤ 3*Q := by
    intro p ha q hb
    obtain ⟨hpr,hp1,hp2,_⟩ := hg p ha
    obtain ⟨hi,hqr⟩ := mem_filter.mp hb
    obtain ⟨hl',hu⟩ := mem_Icc.mp hi
    have hpo := hp.trans_le hp1
    have h1 := Nat.ceil_le.mp hl'
    have h2 : (q:ℝ) ≤ x/p+h := (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
    have h3 : Q ≤ x/p := (le_div_iff₀ hpo).mpr (by
      nlinarith only [he,mul_le_mul_of_nonneg_left hp2 hq.le])
    have h4 : x/p ≤ 2*Q := (div_le_iff₀ hpo).mpr (by
      nlinarith only [he,mul_le_mul_of_nonneg_left hp1 hq.le])
    have hle : (p:ℝ) ≤ q := hp2.trans (hpq.trans (h3.trans h1))
    have hlo : x ≤ ((p*q:ℕ):ℝ) := by
      rw [Nat.cast_mul,mul_comm]
      exact (div_le_iff₀ hpo).mp h1
    have hup : ((p*q:ℕ):ℝ) ≤ upperEndpoint C x := by
      rw [Nat.cast_mul]
      apply le_trans _ hw
      nlinarith only [mul_le_mul_of_nonneg_left h2 hpo.le,
        mul_div_cancel₀ x hpo.ne',mul_le_mul_of_nonneg_right hp2 hh.le]
    obtain ⟨hc1,hc2⟩ := prod_composite hpr hqr
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hup)),hc1,hc2,hlo⟩,
      prod_lpf hpr hqr (by exact_mod_cast hle),by linarith⟩
  have ha : ∀ p ∈ G, ∀ n ∈ A p, n ∈ S ∧ n.minFac = p := by
    intro p h n hn'
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hn'
    exact ⟨(info p h q hq').1,(info p h q hq').2.1⟩
  have hd : (G : Set ℕ).PairwiseDisjoint A := by
    intro p h r hr hne
    apply disjoint_left.mpr
    intro n h1 h2
    exact hne ((ha p h n h1).2.symm.trans (ha r hr n h2).2)
  have sub : G.biUnion A ⊆ S := by
    intro n hb
    obtain ⟨p,h1,h2⟩ := mem_biUnion.mp hb
    exact (ha p h1 n h2).1
  change _ ≤ ∑ n ∈ S, (n.minFac : ℝ) / n
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  rw [sum_biUnion hd]
  calc
    _ ≤ ∑ _p ∈ G, h/(6*Q*L) := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
      nlinarith only [hn,mul_le_mul_of_nonneg_right hn hh.le]
    _ ≤ _ := by
      apply sum_le_sum
      intro p ha'
      have pp : 0 < p := (hg p ha').1.pos
      have hin : Set.InjOn (fun q => p*q) ↑(R p) :=
        fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left pp eq
      unfold A
      rw [sum_image hin]
      calc
        _ ≤ ∑ _q ∈ R p, 1 / (3*Q) := by
          rw [sum_const,nsmul_eq_mul]
          have b : h ≤ ((R p).card : ℝ)*(2*L) :=
            (hg p ha').2.2.2.trans (by gcongr)
          field_simp
          linarith
        _ ≤ _ := by
          apply sum_le_sum
          intro q hq'
          have hq0 : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hq').2.pos
          have hp0 : (0:ℝ) < p := by exact_mod_cast pp
          rw [(info p ha' q hq').2.1, Nat.cast_mul]
          exact (one_div_le_one_div_of_le hq0 (info p ha' q hq').2.2).trans_eq (by field_simp)

-- Choose M large enough to use the long intervals supplied by the density
-- estimate. The smaller primes are near P = t/(2M), and their partners
-- start near Q = M t. This allows arbitrarily small fixed C.
set_option maxHeartbeats 950000 in
lemma lower_window (C : ℝ) (hc : 0 < C)
    (input : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
    ∀ Y d : ℝ, 0 < Y → x ≤ Y^4 → 0 ≤ d →
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) →
    (∑ p ∈ s, ((s.filter fun q : ℕ => |(p : ℝ) - q| ≤ d).card : ℝ)) ≤
      K * Y * (1 / Real.log x + d / (Real.log x)^2))
    (density : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ h : ℝ, A * (Real.log Y)^2 ≤ h → h ≤ Y / 2 →
    ∀ s : Finset ℝ,
    (∀ y ∈ s, Y ≤ y ∧ y ≤ 2*Y ∧
      (((Icc ⌈y⌉₊ ⌊y+h⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log Y) < h) →
    (∀ y ∈ s, ∀ z ∈ s, y ≠ z → h ≤ |y-z|) →
    (s.card : ℝ) * h ≤ ε * Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c ≤ windowSum C x := by
  obtain ⟨K,hk,hbound⟩ := input
  have hk0 : 0 < K := by linarith
  let ε := 1/(1024*K)
  have he : ε < 1/2 := by
    unfold ε
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨A,ha,hd⟩ := density ε (by unfold ε; positivity)
  let M := max 1 (A/C)
  have hm : 1 ≤ M := le_max_left _ _
  have hm0 : 0 < M := by linarith
  have hmA : A ≤ C*M := by
    rw [mul_comm, ← div_le_iff₀ hc]
    exact le_max_right _ _
  have tp := Real.tendsto_sqrt_atTop.atTop_div_const (by positivity : 0 < 2*M)
  have tq := Real.tendsto_sqrt_atTop.const_mul_atTop hm0
  refine ⟨C/(96*M),by positivity,?_⟩
  filter_upwards [hbound, tp.eventually hd, tq.eventually hd,
    tp.eventually (eventually_gt_atTop 1),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (M^4)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*M/C)),
    eventually_gt_atTop (1:ℝ),
    logs_sqrt_event 2 (show 0 < 4*M*A by positivity),
    logs_sqrt_event 2 (show 0 < 2*C by positivity)]
    with x hb sp sq hp ht4 hL hx ht1 ht2
  let t := Real.sqrt x
  let L := Real.log x
  let P := t/(2*M)
  let Q := M*t
  let h := C*M*L^2
  change 1 < P at hp
  change M^4 ≤ t at ht4
  change 2*M/C ≤ L at hL
  change 4*M*A*L^2 ≤ t at ht1
  change 2*C*L^2 ≤ t at ht2
  have hl : 0 < L := Real.log_pos hx
  have hh : 0 < h := by unfold h; positivity
  have hp0 : 0 < P := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have htx : t^2 = x := Real.sq_sqrt (by linarith)
  have hx2 : x = 2*P*Q := by rw [← htx]; unfold P Q; field_simp
  have hpq : 2*P ≤ Q := by
    unfold P Q
    field_simp
    nlinarith
  have hq1 : 1 < Q := by linarith
  have hqx : Q ≤ x := by
    have hmt : M ≤ t := le_trans (by simpa using
      (pow_le_pow_right₀ hm (show 1 ≤ 4 by decide))) ht4
    unfold Q
    nlinarith only [htx, mul_le_mul_of_nonneg_right hmt ht.le]
  have hpx : P ≤ x := by linarith
  have hlogp : Real.log P ≤ L := Real.log_le_log hp0 hpx
  have hlogq : Real.log Q ≤ L := Real.log_le_log hq hqx
  have hy : x ≤ (2*P)^4 := by
    rw [← htx]
    unfold P
    field_simp
    nlinarith only [ht4, mul_le_mul_of_nonneg_left ht4 ht.le,
      show t ≤ t^2 from le_self_pow₀ ((one_le_pow₀ hm).trans ht4) (by decide)]
  have hdP : A * (Real.log P)^2 ≤ P/2 := by
    refine le_trans (b:=A*L^2) (by have := Real.log_pos hp; gcongr) ?_
    unfold P
    field_simp
    linarith
  have hdQ : A * (Real.log Q)^2 ≤ h := by
    unfold h
    have := Real.log_pos hq1
    gcongr
  have hhq : h ≤ Q/2 := by
    unfold h Q
    nlinarith only [mul_le_mul_of_nonneg_left ht2 hm0.le]
  have hL' : L ≤ P*h/Q := by
    unfold P h Q
    rw [div_le_iff₀ hc] at hL
    field_simp
    linarith
  have pool := prime_pool hp hlogp he (sp _ hdP le_rfl)
  obtain ⟨G,hn,hg⟩ := many_good hp hq hx2 hy hh hk hl hL' rfl hb (sq _ hdQ hhq) pool
  have hw : x + 2*P*h ≤ upperEndpoint C x := by
    apply le_of_eq
    unfold upperEndpoint
    change x + 2*P*h = x+C*t*L^2
    unfold P h
    field_simp
  have hlo := pair_lower hp0 hq hl hlogq hx2 hpq hh hhq hw G hn hg
  refine le_trans (le_of_eq ?_) hlo
  unfold P h Q
  field_simp
  norm_num

-- Pass from distance log Y to general radii by charging a pair to
-- the endpoint with more neighbours within log Y.
lemma local_bins (s : Finset ℕ) (p : ℕ) {d L : ℝ} (hd : 0 ≤ d) (hl : 0 < L) :
    let D := fun u : ℕ => (s.filter fun q : ℕ => |(u:ℝ)-q| ≤ L).card
    ((s.filter fun q : ℕ => |(p:ℝ)-q| ≤ d ∧ D q ≤ D p).card : ℝ) ≤
      (2*d/L+1)*(D p : ℝ) := by
  classical
  intro D
  let E := s.filter fun q : ℕ => |(p:ℝ)-q| ≤ d ∧ D q ≤ D p
  let f := fun q : ℕ => ((q:ℝ)+d-p)/L
  let g := fun q => ⌊f q⌋₊
  have hf : ∀ q ∈ E, 0 ≤ f q ∧ f q ≤ 2*d/L := by
    intro q hq
    obtain ⟨a,b⟩ := abs_le.mp (mem_filter.mp hq).2.1
    exact ⟨div_nonneg (by linarith) hl.le, div_le_div_of_nonneg_right (by linarith) hl.le⟩
  have hg : ∀ q ∈ E, g q ∈ range (⌊2*d/L⌋₊+1) :=
    fun q hq => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hf q hq).2))
  have h := count_fibres E g _ (fun _ => (D p:ℝ)) hg (by intros; positivity) (by
    intro q hq
    rw [Nat.cast_le]
    refine le_trans (card_le_card ?_) (mem_filter.mp hq).2.2
    intro r hr
    obtain ⟨hr',he⟩ := mem_filter.mp hr
    have hq1 : (g q : ℝ) ≤ f q := Nat.floor_le (hf q hq).1
    have hr1 : (g r : ℝ) ≤ f r := Nat.floor_le (hf r hr').1
    have hq2 : f q < (g q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr2 : f r < (g r : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [he] at hr1 hr2
    have lo : -1 ≤ f q-f r := by linarith
    have hi : f q-f r ≤ 1 := by linarith
    unfold f at lo hi
    rw [← sub_div, le_div_iff₀ hl] at lo
    rw [← sub_div, div_le_iff₀ hl] at hi
    exact mem_filter.mpr ⟨(mem_filter.mp hr').1, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_left
    (Nat.floor_le (by positivity)) 1) (by positivity))

lemma enlarge_radius (s : Finset ℕ) {d L : ℝ} (hd : 0 ≤ d) (hl : 0 < L) :
    (∑ p ∈ s, ((s.filter fun q : ℕ => |(p:ℝ)-q| ≤ d).card : ℝ)) ≤
    2*(2*d/L+1) * ∑ p ∈ s, ((s.filter fun q : ℕ => |(p:ℝ)-q| ≤ L).card : ℝ) := by
  classical
  let D := fun p : ℕ => (s.filter fun q : ℕ => |(p:ℝ)-q| ≤ L).card
  let F := fun p q : ℕ => if |(p:ℝ)-q| ≤ d ∧ D q ≤ D p then (1:ℝ) else 0
  have hb : (∑ p ∈ s, ∑ q ∈ s, F p q) ≤
      (2*d/L+1) * ∑ p ∈ s, (D p : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    unfold F
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
    exact local_bins s p hd hl
  calc
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, (F p q + F q p) := by
      refine sum_le_sum fun p _ => ?_
      rw [← mul_one (((s.filter fun q : ℕ => |(p:ℝ)-q| ≤ d).card : ℝ)), ← nsmul_eq_mul,
        ← sum_const, sum_filter]
      refine sum_le_sum fun q _ => ?_
      unfold F
      rw [abs_sub_comm (q : ℝ) (p : ℝ)]
      split_ifs <;> norm_num
      all_goals grind
    _ = 2 * (∑ p ∈ s, ∑ q ∈ s, F p q) := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun p q => F q p),two_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by norm_num)

lemma scale_estimate {K Y d L l : ℝ} (hk : 0 < K) (hy : 0 < Y) (hd : 0 ≤ d)
    (hl : 0 < l) (hL : 0 < L) (hc : L ≤ 4*l) :
    2*(2*d/l+1) * (K*Y/l) ≤ 64*K*Y*(1/L + d/L^2) := by
  have a : 1/l ≤ 4/L := by rw [div_le_div_iff₀ hl hL]; linarith
  have b : 1/l^2 ≤ 16/L^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ hL.le hc 2]
  calc
    _ = K*Y*(2*(1/l)+4*d*(1/l^2)) := by ring
    _ ≤ K*Y*(2*(4/L)+4*d*(16/L^2)) := by gcongr
    _ ≤ K*Y*(64*(1/L)+4*d*(16/L^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_left
      field_simp
      norm_num
    _ = _ := by ring

lemma all_distances (short : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ Y : ℝ in atTop,
    let S := (range (⌊Y⌋₊ + 1)).filter Nat.Prime
    (∑ p ∈ S, ((S.filter fun q : ℕ => |(p : ℝ) - q| ≤ Real.log Y).card : ℝ)) ≤
      K * Y / Real.log Y) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
    ∀ Y d : ℝ, 0 < Y → x ≤ Y^4 → 0 ≤ d →
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ Y) →
    (∑ p ∈ s, ((s.filter fun q : ℕ => |(p : ℝ) - q| ≤ d).card : ℝ)) ≤
      K * Y * (1 / Real.log x + d / (Real.log x)^2) := by
  obtain ⟨K,hk,hk'⟩ := short
  have hk0 : 0 < K := by linarith
  obtain ⟨y0,hy0⟩ := eventually_atTop.mp hk'
  refine ⟨64*K,by linarith,?_⟩
  filter_upwards [eventually_gt_atTop ((max 1 y0)^4)] with x hx
  intro Y d hy hxy hd s hs
  have hy1 : max 1 y0 < Y := by
    by_contra! h
    exact hx.not_ge (hxy.trans (pow_le_pow_left₀ hy.le h 4))
  have hx1 : 1 < x := lt_of_le_of_lt (one_le_pow₀ (le_max_left 1 y0)) hx
  have hl := Real.log_pos ((le_max_left 1 y0).trans_lt hy1)
  have hL := Real.log_pos hx1
  have hcomp := Real.log_le_log (show 0 < x by linarith) hxy
  rw [Real.log_pow] at hcomp
  norm_num at hcomp
  let S := (range (⌊Y⌋₊+1)).filter Nat.Prime
  have hsub : s ⊆ S := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hs p hp).2)),
      (hs p hp).1⟩
  apply le_trans _ (scale_estimate hk0 hy hd hl hL hcomp)
  apply le_trans _ ((enlarge_radius S hd hl).trans (mul_le_mul_of_nonneg_left
    (hy0 Y ((le_max_right 1 y0).trans hy1.le)) (by positivity)))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
  exact sum_le_sum fun p _ => Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hsub))

-- Double count prime incidences. A long poor interval contains at
-- least h/8 poor integer starts of the single shorter length.
lemma subinterval_count (s : Finset ℕ) {y h b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ k ∈ s, y ≤ (k:ℝ) ∧ (k:ℝ) ≤ y+h-b) :
    (∑ k ∈ s, (((Icc k (k + ⌊b⌋₊)).filter Nat.Prime).card : ℝ)) ≤
    (((Icc ⌈y⌉₊ ⌊y+h⌋₊).filter Nat.Prime).card : ℝ) * (b+1) := by
  let S := (Icc ⌈y⌉₊ ⌊y+h⌋₊).filter Nat.Prime
  let W := fun k : ℕ => Icc k (k+⌊b⌋₊)
  have sub : ∀ k ∈ s, (W k).filter Nat.Prime = S.filter fun p => p ∈ W k := by
    intro k hk
    ext p
    simp only [mem_filter, S]
    constructor
    · rintro ⟨hkp,hr⟩
      obtain ⟨hl,hu⟩ := mem_Icc.mp hkp
      have hu' := (Nat.cast_le (α:=ℝ)).mpr hu
      rw [Nat.cast_add] at hu'
      have hp : (p:ℝ) ≤ y+h := by linarith [(hs k hk).2,Nat.floor_le hb]
      exact ⟨⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr ((hs k hk).1.trans (Nat.cast_le.mpr hl)),
        Nat.le_floor hp⟩,hr⟩,hkp⟩
    · exact fun a => ⟨a.2,a.1.2⟩
  calc
    _ = ∑ k ∈ s, ∑ p ∈ S, if p ∈ W k then (1:ℝ) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← sub k hk]
    _ = ∑ p ∈ S, ∑ k ∈ s, if p ∈ W k then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _p ∈ S, (b+1) := by
      refine sum_le_sum fun p _ => ?_
      rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
      have hs' : (s.filter fun k => p ∈ W k) ⊆ Icc (p-⌊b⌋₊) p := by
        intro k hk
        obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hk).2
        exact mem_Icc.mpr ⟨by omega,h1⟩
      have hn := card_le_card hs'
      rw [Nat.card_Icc] at hn
      have hl : (s.filter fun k => p ∈ W k).card ≤ ⌊b⌋₊ + 1 := by omega
      have hr := (Nat.cast_le (α:=ℝ)).mpr hl
      rw [Nat.cast_add,Nat.cast_one] at hr
      linarith [Nat.floor_le hb]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma deficient_subintervals {L y h b : ℝ} (hy : 0 < y)
    (hb : 8 ≤ b) (hh : 16*b ≤ h)
    (hpoor : (((Icc ⌈y⌉₊ ⌊y+h⌋₊).filter Nat.Prime).card : ℝ) * (2*L) < h)
    (hl : 0 < L) :
    h/8 ≤ (((Icc ⌈y⌉₊ ⌊y+h-b⌋₊).filter fun k : ℕ =>
      (((Icc k (k + ⌊b⌋₊)).filter Nat.Prime).card : ℝ) * (4*L) < 3*b).card : ℝ) := by
  classical
  let T := Icc ⌈y⌉₊ ⌊y+h-b⌋₊
  let cnt := fun k : ℕ => (((Icc k (k+⌊b⌋₊)).filter Nat.Prime).card : ℝ)
  let poor := fun k => cnt k * (4*L) < 3*b
  let good := T.filter fun k => ¬poor k
  have hb0 : 0 < b := by linarith
  have hh0 : 0 < h := by linarith
  have hh1 : 0 ≤ y+h-b := by linarith
  have ht : 7*h/8 ≤ (T.card : ℝ) := by
    have h1 := Nat.ceil_lt_add_one hy.le
    have h2 := Nat.lt_floor_add_one (y+h-b)
    have hc : ⌈y⌉₊ ≤ ⌊y+h-b⌋₊ + 1 := by
      rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one]
      linarith
    unfold T
    rw [Nat.card_Icc, Nat.cast_sub hc, Nat.cast_add, Nat.cast_one]
    linarith
  have hs := subinterval_count good hb0.le (by
    intro k hk
    obtain ⟨hu,hv⟩ := mem_Icc.mp (mem_filter.mp hk).1
    exact ⟨Nat.ceil_le.mp hu,(Nat.cast_le.mpr hv).trans (Nat.floor_le hh1)⟩)
  have hcnt : (good.card : ℝ)*(3*b) ≤ (∑ k ∈ good, cnt k)*(4*L) := by
    rw [sum_mul, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun k hk => le_of_not_gt (mem_filter.mp hk).2
  have hk : (good.card : ℝ) ≤ 3*h/4 := by
    have hg := hcnt.trans (mul_le_mul_of_nonneg_right hs (by positivity))
    have hd := mul_le_mul_of_nonneg_right hpoor.le (show 0 ≤ 2*(b+1) by positivity)
    apply le_of_mul_le_mul_right _ hb0
    linarith only [hg,hd,mul_le_mul_of_nonneg_left hb hh0.le]
  change h/8 ≤ ((T.filter poor).card:ℝ)
  rw [← card_filter_add_card_filter_not poor (s:=T), Nat.cast_add] at ht
  unfold good at hk
  linarith

lemma all_lengths (short : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ᶠ Y : ℝ in atTop,
    let b := a * (Real.log Y)^2
    (((Icc ⌈Y⌉₊ ⌊3*Y⌋₊).filter fun k : ℕ =>
      (((Icc k (k + ⌊b⌋₊)).filter Nat.Prime).card : ℝ) * (4*Real.log Y) < 3*b).card : ℝ) ≤ ε*Y) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ h : ℝ, A * (Real.log Y)^2 ≤ h → h ≤ Y / 2 →
    ∀ s : Finset ℝ,
    (∀ y ∈ s, Y ≤ y ∧ y ≤ 2*Y ∧
      (((Icc ⌈y⌉₊ ⌊y+h⌋₊).filter Nat.Prime).card : ℝ) * (2 * Real.log Y) < h) →
    (∀ y ∈ s, ∀ z ∈ s, y ≠ z → h ≤ |y-z|) →
    (s.card : ℝ) * h ≤ ε * Y := by
  classical
  intro ε hε
  obtain ⟨a,ha,hshort⟩ := short (ε/8) (by positivity)
  refine ⟨16*a,by positivity,?_⟩
  filter_upwards [hshort, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8/a+1))] with Y hcount hy hl
  intro h hh hh' s hpoor hsep
  let b := a*(Real.log Y)^2
  let poor := fun k : ℕ =>
      (((Icc k (k+⌊b⌋₊)).filter Nat.Prime).card : ℝ)*(4*Real.log Y) < 3*b
  let T := fun y : ℝ => (Icc ⌈y⌉₊ ⌊y+h-b⌋₊).filter poor
  have hb : 8 ≤ b := by
    have ha1 : 8/a ≤ Real.log Y := by linarith
    have ha2 : 1 ≤ Real.log Y := by linarith [show 0 < 8/a by positivity]
    have ha3 := (div_le_iff₀ ha).mp ha1
    exact ha3.trans (by unfold b; rw [mul_comm]; gcongr; exact le_self_pow₀ ha2 (by decide))
  have hbig : 16*b ≤ h := by unfold b; linarith
  have hk : ∀ y ∈ s, ∀ k ∈ T y, y ≤ (k:ℝ) ∧ (k:ℝ) ≤ y+h-b := by
    intro y hys k hkt
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hkt).1
    exact ⟨Nat.ceil_le.mp h1,(Nat.cast_le.mpr h2).trans
      (Nat.floor_le (by linarith [(hpoor y hys).1]))⟩
  have hd : (s : Set ℝ).PairwiseDisjoint T := by
    intro y hy' z hz' hn
    apply disjoint_left.mpr
    intro k h1 h2
    have h3 := hsep y hy' z hz' hn
    have h4 := hk y hy' k h1
    have h5 := hk z hz' k h2
    exact h3.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hs : s.biUnion T ⊆ (Icc ⌈Y⌉₊ ⌊3*Y⌋₊).filter poor := by
    intro k hks
    obtain ⟨y,hys,hkt⟩ := mem_biUnion.mp hks
    obtain ⟨h1,h2⟩ := hk y hys k hkt
    obtain ⟨h3,h4,_⟩ := hpoor y hys
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr (h3.trans h1),Nat.le_floor
      (by linarith)⟩,(mem_filter.mp hkt).2⟩
  have hbnd : (s.card : ℝ) * (h/8) ≤ (ε/8)*Y := by
    apply le_trans _ ((Nat.cast_le.mpr (card_le_card hs)).trans hcount)
    rw [card_biUnion hd, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hys => ?_
    obtain ⟨h1,_,h3⟩ := hpoor y hys
    exact deficient_subintervals (by linarith : 0 < y) hb hbig h3 (Real.log_pos hy)
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_24930_c2.main := by
  intro h1 h2
  have dist := all_distances h1
  have intervals := all_lengths h2
  intro C hc
  obtain ⟨B,hu⟩ := upper_window C hc dist
  obtain ⟨c,hc0,hl⟩ := lower_window C hc dist intervals
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hu.and hl)
  refine ⟨B+4*C,c,X,hc0,?_⟩
  intro x hx
  obtain ⟨h1',h2'⟩ := hX x hx
  exact ⟨abs_le.mpr (by constructor <;> linarith),h2'⟩

end OMA.R_arxiv_2608_24930_c2_R1
