import OMAReductions.R_oeis_a395477_R1

-- Step oeis-a395477.R1.H1
-- Credit: @charlesbreeze
-- Credit: Hoang Nguyen (conjecture), @thatoneguy006 (statement).
-- Source: https://oeis.org/A395477
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/46611
-- Credit: @kkvirani (reduction and numerical observation).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/417839
-- Model: GPT-6 (proof and certificate).

/- Squaring the base-65536 indicator polynomial counts ordered pairs.
   Every coefficient is at most 60001 by injection into the first coordinate.
   The indicator itself is certified by two divisibility sieves. A composite
   has a prime factor at most 244. If it has at least three prime factors,
   its two smallest p ≤ q satisfy p*q*q ≤ 60000, hence p < 40, q < 174.

   A common prime divisor of two summands divides the semiprime total.
   After dividing it out, two primes must sum to a prime, forcing a 2.
   There are therefore at most four exceptions to remove. Only coefficients
   from 1084 to 1088 can matter. The final certificate locates all of them
   by bit operations and verifies the correction separately in each case. -/

open OMA.S_oeis_a395477 Finset

namespace SemiConv

def grid (d : ℕ) : ℕ :=
  ((1 <<< (16 * d * (60000 / d + 1))) - 1) / ((1 <<< (16 * d)) - 1)

def proper (d : ℕ) : ℕ := grid d ^^^ ((1 <<< (16*d)) ||| 1)

def spread (x : ℕ) : ℕ :=
  let a := x ||| (x >>> 1)
  let b := a ||| (a >>> 2)
  let c := b ||| (b >>> 4)
  c ||| (c >>> 8)

def eqMap (g c : ℕ) : ℕ :=
  g ^^^ (g &&& spread ((g*g) ^^^ (grid 1 * c)))

def unionTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => unionTo f n ||| f n

def small (p : ℕ) := if p.Prime then proper p else 0

def dual (p : ℕ) : ℕ :=
  if p.Prime then
    unionTo (fun q => if p ≤ q ∧ q.Prime ∧ p*q*q ≤ 60000 then proper (p*q) else 0) 174
  else 0

def good : ℕ :=
  let x := unionTo small 245
  x ^^^ (x &&& unionTo dual 40)

/-- Encoding a bounded list of coefficients in base 2^w. -/
def pack (w l : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range l, f i * (2^w)^i

lemma bit_pack {w : ℕ} (hw : 0 < w) (l : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, f n < 2^w) (i : ℕ) :
    (pack w l f).testBit i = (decide (i / w < l) && (f (i/w)).testBit (i%w)) := by
  induction l generalizing f i with
  | zero => simp [pack]
  | succ l ih =>
    have step : pack w (l+1) f = 2^w * pack w l (fun j => f (j+1)) + f 0 := by
      simp only [pack, sum_range_succ', pow_zero, mul_one, mul_sum]
      congr 1
      apply sum_congr rfl
      intro a _
      rw [pow_succ]
      ac_rfl
    rw [step, Nat.testBit_two_pow_mul_add _ (hf 0)]
    by_cases h : i < w
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [if_neg h, Nat.add_sub_cancel_left, ih _ (fun n => hf (n+1)),
        Nat.add_div_left _ hw, Nat.add_mod_left]
      simp

lemma bit_grid {d : ℕ} (hd : 0 < d) (i : ℕ) :
    (grid d).testBit i = true ↔
      ∃ n : ℕ, i = 16*n ∧ n ≤ 60000 ∧ d ∣ n := by
  have h : 2 ≤ 2^(16*d) := Nat.one_lt_two_pow (by omega)
  have hg : grid d = pack (16*d) (60000 / d + 1) (fun _ => 1) := by
    simp only [grid, pack, Nat.shiftLeft_eq, one_mul, pow_mul 2 (16*d),
      Nat.geomSum_eq h]
  rw [hg, bit_pack (by omega) _ _ (fun _ => h)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hl, k, rfl⟩
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < 16*d)] at hl
    exact ⟨k*d, by ring, (Nat.le_div_iff_mul_le hd).mp (by omega), dvd_mul_left _ _⟩
  · rintro ⟨n, rfl, hn, k, rfl⟩
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < 16*d)]
    exact ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])),
      dvd_mul_right _ _⟩

lemma bit_proper {d : ℕ} (hd : 0 < d) (hu : d ≤ 60000) (i : ℕ) :
    (proper d).testBit i = true ↔
      ∃ n : ℕ, i = 16*n ∧ n ≤ 60000 ∧ d ∣ n ∧ d < n := by
  have hg := bit_grid hd i
  simp only [proper, Nat.testBit_xor, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow]
  by_cases hi : i = 0
  · subst i
    simp [(hg.mpr ⟨0, rfl, by decide, dvd_zero _⟩), hd.ne']
  by_cases he : 16*d = i
  · subst i
    simp [(hg.mpr ⟨d, rfl, hu, dvd_refl _⟩)]
  have hz : Nat.testBit 1 i = false := by
    simpa only [Bool.not_eq_true] using mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp hi
  simp only [hz, decide_eq_false he, Bool.or_false, Bool.xor_false, hg]
  exact ⟨fun ⟨n, hn, hb, h⟩ =>
    ⟨n, hn, hb, h, by have := Nat.le_of_dvd (show 0 < n by omega) h; omega⟩,
    fun ⟨n, hn, hb, h, _⟩ => ⟨n, hn, hb, h⟩⟩

lemma bit_union (f : ℕ → ℕ) (m i : ℕ) :
    (unionTo f m).testBit i = true ↔ ∃ n < m, (f n).testBit i = true := by
  induction m with
  | zero => simp [unionTo]
  | succ m ih =>
    rw [unionTo, Nat.testBit_or, Bool.or_eq_true, ih]
    exact ⟨fun h => h.elim (fun ⟨n, hn, hb⟩ => ⟨n, by omega, hb⟩)
        (fun hb => ⟨m, by omega, hb⟩),
      fun ⟨n, hn, hb⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hn).elim
        (fun h => .inl ⟨n,h,hb⟩) (fun h => .inr (h ▸ hb))⟩

lemma sfactor {n p : ℕ} (hs : Semiprime n) (hp : p.Prime) (h : p ∣ n) :
    ∃ q : ℕ, q.Prime ∧ n = p*q := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hs
  rcases hp.dvd_mul.mp h with h|h
  · exact ⟨v,hv,by rw [(Nat.prime_dvd_prime_iff_eq hp hu).mp h]⟩
  · exact ⟨u,hu,by rw [(Nat.prime_dvd_prime_iff_eq hp hv).mp h, mul_comm]⟩

lemma least {n : ℕ} (h : 2 ≤ n) (hc : ¬n.Prime) :
    ∃ p m : ℕ, p.Prime ∧ p ≤ m ∧ n = p*m ∧ ∀ q, 2 ≤ q → q ∣ n → p ≤ q := by
  exact ⟨n.minFac,n / n.minFac, Nat.minFac_prime (by omega), Nat.minFac_le_div
    (by omega) hc, (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm,
    fun _ hq hd => Nat.minFac_le_of_dvd hq hd⟩

lemma first_factor {i : ℕ} :
    (unionTo small 245).testBit i = true ↔
      ∃ n : ℕ, i = 16*n ∧ n ≤ 60000 ∧ 2 ≤ n ∧ ¬n.Prime := by
  rw [bit_union]
  constructor
  · rintro ⟨p, h, hb⟩
    unfold small at hb
    split at hb
    · rename_i hp
      obtain ⟨n, he, hn, hd, hl⟩ := (bit_proper hp.pos (by omega) i).mp hb
      exact ⟨n, he, hn, hp.two_le.trans hl.le, fun hh =>
        ((Nat.prime_dvd_prime_iff_eq hp hh).mp hd).not_lt hl⟩
    · simp at hb
  · rintro ⟨n, he, hn, h, hc⟩
    obtain ⟨p,m,hp,hm,rfl,_⟩ := least h hc
    have hu : p < 245 := by
      by_contra! hbig
      have := Nat.mul_le_mul hbig (hbig.trans hm)
      omega
    have h2 := hp.two_le
    refine ⟨p, hu, ?_⟩
    rw [small, if_pos hp, bit_proper hp.pos (by omega)]
    exact ⟨p*m, he, hn, dvd_mul_right _ _, by nlinarith⟩

lemma remove_third {n i : ℕ} (hi : i = 16*n) (hn : n ≤ 60000) (h : 2 ≤ n)
    (hc : ¬n.Prime) :
    (unionTo dual 40).testBit i = true ↔ ¬ Semiprime n := by
  rw [bit_union]
  constructor
  · rintro ⟨p, _, hb⟩ hs
    unfold dual at hb
    split at hb
    · rename_i hp
      rw [bit_union] at hb
      obtain ⟨q, _, hb⟩ := hb
      split at hb
      · rename_i hq
        obtain ⟨_, hq, hu⟩ := hq
        have hup : p*q ≤ 60000 := le_trans (Nat.le_mul_of_pos_right _ hq.pos) hu
        obtain ⟨a, hei, _, hd, hl⟩ := (bit_proper (Nat.mul_pos hp.pos hq.pos) hup i).mp hb
        have ha : a = n := by omega
        subst a
        obtain ⟨r,hr,her⟩ := sfactor hs hp (dvd_trans (dvd_mul_right p q) hd)
        rw [her, mul_dvd_mul_iff_left hp.ne_zero] at hd
        have eq := (Nat.prime_dvd_prime_iff_eq hq hr).mp hd
        exact hl.ne (by rw [eq,her])
      · simp at hb
    · simp at hb
  · intro hs
    obtain ⟨p,m,hp,hm,rfl,hmin⟩ := least h hc
    have hp2 := hp.two_le
    have hm' : ¬m.Prime := fun hmp => hs ⟨p, m, hp, hmp, rfl⟩
    obtain ⟨q,t,hq,ht,rfl,_⟩ := least (hp2.trans hm) hm'
    have hpq := hmin q hq.two_le (dvd_mul_of_dvd_right (dvd_mul_right q t) p)
    have hu : p*q*q ≤ 60000 := by
      rw [← mul_assoc] at hn
      exact (Nat.mul_le_mul_left _ ht).trans hn
    have hpl : p < 40 := by
      by_contra! hg
      have := Nat.mul_le_mul (Nat.mul_le_mul hg (hg.trans hpq)) (hg.trans hpq)
      omega
    have hql : q < 174 := by
      by_contra! hg
      have := Nat.mul_le_mul (Nat.mul_le_mul hp2 hg) hg
      omega
    refine ⟨p, hpl, ?_⟩
    rw [dual, if_pos hp, bit_union]
    refine ⟨q, hql, ?_⟩
    have hu' := (Nat.le_mul_of_pos_right _ hq.pos).trans hu
    rw [if_pos (And.intro hpq (And.intro hq hu)), bit_proper (Nat.mul_pos hp.pos hq.pos) hu']
    refine ⟨p*(q*t), hi, hn, by rw [← mul_assoc]; exact dvd_mul_right _ _, ?_⟩
    rw [← mul_assoc]
    exact by have := Nat.mul_lt_mul_of_pos_left (hq.one_lt.trans_le ht) (Nat.mul_pos hp.pos hq.pos); rwa [mul_one] at this

lemma semi_bounds {n : ℕ} (hs : Semiprime n) : 2 ≤ n ∧ ¬n.Prime := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hs
  exact ⟨hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos), Nat.not_prime_mul hp.ne_one hq.ne_one⟩

lemma good_iff (i : ℕ) :
    good.testBit i = true ↔ ∃ n : ℕ, i = 16*n ∧ n ≤ 60000 ∧ Semiprime n := by
  simp only [good, Nat.testBit_xor, Nat.testBit_and]
  by_cases hf : (unionTo small 245).testBit i = true
  · obtain ⟨n,hi,hn,h,hc⟩ := first_factor.mp hf
    have h2 := remove_third hi hn h hc
    rw [hf, Bool.true_and, Bool.true_xor, Bool.not_eq_true']
    constructor
    · intro hb
      refine ⟨n,hi,hn,?_⟩
      by_contra he
      simp [hb] at h2
      exact he h2
    · rintro ⟨a, ha, _, hs⟩
      have : a = n := by omega
      subst a
      exact Bool.eq_false_iff.mpr fun hu => h2.mp hu hs
  · rw [Bool.eq_false_iff.mpr hf]
    simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rintro ⟨n,hi,hn,hs⟩
    exact hf (first_factor.mpr ⟨n,hi,hn,semi_bounds hs⟩)

/-- Specify the finite support extensionally to keep the kernel from
    enumerating its elements when checking projections and membership. -/
lemma support_exists :
    ∃ s : Finset ℕ, ∀ n, n ∈ s ↔ n ≤ 60000 ∧ Semiprime n := by
  classical
  exact ⟨(range 60001).filter Semiprime, fun _ => by
    rw [mem_filter,mem_range,Nat.lt_succ_iff]⟩

noncomputable def S : Finset ℕ := Classical.choose support_exists

lemma inS (n : ℕ) : n ∈ S ↔ n ≤ 60000 ∧ Semiprime n :=
  Classical.choose_spec support_exists n

lemma packed : good = ∑ i ∈ S, (2^16)^i := by
  classical
  have ha : good = pack 16 60001 (fun j => if Semiprime j then 1 else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bit_pack (by decide) _ _ (by intro j; split <;> decide)]
    apply Bool.eq_iff_iff.mpr
    rw [good_iff, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨n,rfl,h,hs⟩
      simp [Nat.mul_div_cancel_left n (show 0 < 16 by decide), hs]
      omega
    · rintro ⟨hl, hb⟩
      split at hb
      · rename_i hs
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
        exact ⟨i/16, by omega, by omega, hs⟩
      · simp at hb
  have hS : S = (range 60001).filter Semiprime := by
    ext n
    rw [inS, mem_filter, mem_range, Nat.lt_succ_iff]
  rw [ha, pack, hS, sum_filter]
  simp

noncomputable def pairs (n : ℕ) := (S ×ˢ S).filter fun xy => xy.1 + xy.2 = n

lemma pairs_iff {n x y : ℕ} (hn : n ≤ 60000) :
    (x,y) ∈ pairs n ↔ Semiprime x ∧ Semiprime y ∧ x+y=n := by
  simp only [pairs, mem_filter, mem_product, inS]
  exact ⟨fun ⟨⟨⟨_,hx⟩,⟨_,hy⟩⟩,he⟩ => ⟨hx,hy,he⟩,
    fun ⟨hx,hy,he⟩ => ⟨⟨⟨by omega,hx⟩,⟨by omega,hy⟩⟩,he⟩⟩

lemma pair_info {x y n : ℕ} (h : (x,y) ∈ pairs n) : x ≤ 60000 ∧ x+y=n := by
  simp only [pairs, mem_filter, mem_product, inS] at h
  exact ⟨h.1.1.1,h.2⟩

lemma room (n : ℕ) : (pairs n).card < 2^16 := by
  have hc : (pairs n).card ≤ (range 60001).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ h
      exact mem_range.mpr (Nat.lt_succ_of_le (pair_info (x := x) (y := y) (n := n) h).1)
    · rintro ⟨x,y⟩ h ⟨a,b⟩ k he
      have h1 := (pair_info (x := x) (y := y) (n := n) h).2
      have h2 := (pair_info (x := a) (y := b) (n := n) k).2
      change x = a at he
      exact Prod.ext he (show y = b by omega)
  rw [card_range] at hc
  omega

lemma square : good*good = pack 16 120001 (fun j => (pairs j).card) := by
  let σ := fun x : ℕ × ℕ => x.1 + x.2
  have hσ : ∀ x ∈ S ×ˢ S, σ x ∈ range 120001 := by
    rintro ⟨a,b⟩ h
    simp only [mem_product,inS] at h
    exact mem_range.mpr (show a+b < 120001 by omega)
  rw [packed, sum_mul_sum]
  simp_rw [← pow_add]
  rw [← sum_product S S (fun x => (2^16)^(x.1 + x.2)),
    ← sum_fiberwise_of_maps_to hσ]
  unfold pack
  apply sum_congr rfl
  intro n _
  calc
    _ = ∑ _ ∈ pairs n, (2^16)^n := by
      apply sum_congr rfl
      intro x hx
      simp only [mem_filter, σ] at hx
      rw [hx.2]
    _ = _ := by rw [sum_const, smul_eq_mul]

lemma all_grid (c : ℕ) : grid 1 * c = pack 16 60001 (fun _ => c) := by
  simp only [grid, Nat.shiftLeft_eq, one_mul, mul_one, Nat.div_one, pow_mul 2 16, pack]
  rw [← Nat.geomSum_eq (m := 2^16) (by decide), sum_mul]
  apply sum_congr rfl
  exact fun _ _ => mul_comm _ _

lemma spread_zero {x k : ℕ} (h : ∀ i < 16, x.testBit (i+k) = false) :
    (spread x).testBit k = false := by
  simp only [spread, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals
    first | simpa only [zero_add] using h 0 (by decide)
          | apply h; decide
          | simp only [← Nat.add_assoc]; apply h; decide

lemma mark {n c : ℕ} (hn : n ≤ 60000) (hs : Semiprime n) (e : (pairs n).card = c) :
    (eqMap good c).testBit (16*n) = true := by
  have hc := room n
  rw [e] at hc
  have hs' : good.testBit (16*n) = true := (good_iff _).mpr ⟨n,rfl,hn,hs⟩
  have he : (spread ((good*good) ^^^ (grid 1 * c))).testBit (16*n) = false := by
    apply spread_zero
    intro i hi
    rw [Nat.testBit_xor, square, all_grid, bit_pack (by decide) _ _ room,
      bit_pack (by decide) _ _ (fun _ => hc), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hi, zero_add, e]
    simp [show n < 120001 by omega, show n < 60001 by omega]
  rw [eqMap, Nat.testBit_xor, Nat.testBit_and, he, hs']
  rfl

noncomputable def clean (n : ℕ) : Finset (ℕ × ℕ) :=
  (pairs n).filter (fun z => Nat.Coprime z.1 z.2)

noncomputable def excluded (n : ℕ) : Finset (ℕ × ℕ) :=
  (pairs n).filter (fun z => ¬Nat.Coprime z.1 z.2)

lemma clean_iff {n x y : ℕ} (hn : n ≤ 60000) :
    (x,y) ∈ clean n ↔ Semiprime x ∧ Semiprime y ∧ x+y=n ∧ x.Coprime y := by
  simp only [clean, mem_filter, pairs_iff hn, and_assoc]

lemma count_clean {n : ℕ} (hn : n ≤ 60000) :
    (clean n).card = 2 * partitionCount n := by
  classical
  let L := (clean n).filter (fun z => z.1 ≤ z.2)
  let R := (clean n).filter (fun z => ¬ z.1 ≤ z.2)
  have hl : L.card = partitionCount n := by
    unfold partitionCount
    apply card_bij (fun z _ => z.1)
    · rintro ⟨x,y⟩ h
      simp only [L, mem_filter, clean_iff hn] at h
      obtain ⟨⟨hx,hy,he,hg⟩,hle⟩ := h
      simp only [mem_filter, mem_range, show n-x = y by omega]
      exact ⟨by omega,hx,hy,hg⟩
    · rintro ⟨x,y⟩ h ⟨a,b⟩ k he
      simp only [L, mem_filter, clean_iff hn] at h k
      change x = a at he
      exact Prod.ext he (show y = b by omega)
    · intro a h
      simp only [mem_filter, mem_range] at h
      refine ⟨(a,n-a), ?_, rfl⟩
      simp only [L, mem_filter, clean_iff hn]
      exact ⟨⟨h.2.1,h.2.2.1,by omega,h.2.2.2⟩,by omega⟩
  have hr : L.card = R.card := by
    apply card_bij (fun z _ => (z.2,z.1))
    · rintro ⟨x,y⟩ h
      simp only [L, mem_filter, clean_iff hn] at h
      obtain ⟨⟨hx,hy,he,hg⟩,hle⟩ := h
      have hne : x ≠ y := by
        rintro rfl
        have := (Nat.coprime_self _).mp hg
        have := (semi_bounds hx).1
        omega
      simp only [R, mem_filter, clean_iff hn]
      exact ⟨⟨hy,hx,by omega,hg.symm⟩,by omega⟩
    · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      exact he.symm
    · rintro ⟨x,y⟩ h
      simp only [R,mem_filter,clean_iff hn] at h
      obtain ⟨⟨hx,hy,he,hg⟩,hlt⟩ := h
      refine ⟨(y,x), ?_, rfl⟩
      simp only [L,mem_filter,clean_iff hn]
      exact ⟨⟨hy,hx,by omega,hg.symm⟩,by omega⟩
  have : L.card + R.card = (clean n).card :=
    card_filter_add_card_filter_not (s := clean n) (fun z => z.1 ≤ z.2)
  omega

def bad (p q : ℕ) : Finset (ℕ × ℕ) :=
  if (q-2).Prime then {(p*2,p*(q-2)),(p*(q-2),p*2)} else ∅

lemma bad_bound (p q : ℕ) : (bad p q).card ≤ 2 := by
  unfold bad
  split
  · exact le_trans (card_insert_le _ _) (by rw [card_singleton])
  · simp

lemma from_common {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : Semiprime x) (hy : Semiprime y) (he : x+y=p*q) (h1 : p ∣ x) (h2 : p ∣ y) :
    (x,y) ∈ bad p q := by
  obtain ⟨a,ha,rfl⟩ := sfactor hx hp h1
  obtain ⟨b,hb,rfl⟩ := sfactor hy hp h2
  rw [← mul_add] at he
  have h := Nat.eq_of_mul_eq_mul_left hp.pos he
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have h' : a = 2 ∨ b = 2 := by
    have := ha.eq_two_or_odd
    have := hb.eq_two_or_odd
    have := hq.eq_two_or_odd
    omega
  rcases h' with rfl | rfl
  · simp [bad, show q-2 = b by omega, hb]
  · simp [bad, show q-2 = a by omega, ha]

lemma to_common {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n ≤ 60000) (he : n = p*q) :
    bad p q ⊆ excluded n := by
  unfold bad
  split
  · rename_i hr
    have h1 : Semiprime (p*2) := ⟨p,2,hp,Nat.prime_two,rfl⟩
    have h2 : Semiprime (p*(q-2)) := ⟨p,q-2,hp,hr,rfl⟩
    have hs : p*2 + p*(q-2) = n := by
      rw [← mul_add, Nat.add_sub_of_le hq.two_le, he]
    have hg := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_mul_right p 2) (dvd_mul_right p (q-2))
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_filter.mpr ⟨(pairs_iff hn).mpr ⟨h1,h2,hs⟩,hg⟩
    · exact mem_filter.mpr ⟨(pairs_iff hn).mpr ⟨h2,h1,by rw [add_comm]; exact hs⟩,
        fun h => hg (Nat.Coprime.symm h)⟩
  · exact empty_subset _

lemma excl_eq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n ≤ 60000) (he : n = p*q) :
    excluded n = bad p q ∪ bad q p := by
  refine Subset.antisymm ?_ (union_subset (to_common hp hq hn he)
    (to_common hq hp hn (by rw [he,mul_comm])))
  rintro ⟨x,y⟩ h
  simp only [excluded, mem_filter, pairs_iff hn] at h
  obtain ⟨⟨hx,hy,hxy⟩,hg⟩ := h
  obtain ⟨r,hr,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  have hdiv := dvd_add ha hb
  rw [hxy, he, hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr hp,
    Nat.prime_dvd_prime_iff_eq hr hq] at hdiv
  rw [mem_union]
  rcases hdiv with rfl|rfl
  · exact .inl (from_common hp hq hx hy (hxy.trans he) ha hb)
  · exact .inr (from_common hq hp hx hy (by rw [hxy,he,mul_comm]) ha hb)

lemma equation {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n ≤ 60000) (he : n = p*q) :
    (pairs n).card = 2 * partitionCount n + (bad p q ∪ bad q p).card := by
  rw [← excl_eq hp hq hn he, ← count_clean hn]
  exact (card_filter_add_card_filter_not (s := pairs n) (fun z => Nat.Coprime z.1 z.2)).symm


set_option maxRecDepth 4096 in
/-- The computed short lists concern ordered pairs, before removing pairs
    with a common factor. No primality or counting oracle is used. -/
theorem certificate :
    eqMap good 1084 = (1 <<< (16*23015)) |||
      (1 <<< (16*23105)) |||
      (1 <<< (16*23615)) |||
      (1 <<< (16*24005)) |||
      (1 <<< (16*24305)) |||
      (1 <<< (16*25459)) |||
      (1 <<< (16*25711)) |||
      (1 <<< (16*26689)) |||
      (1 <<< (16*27857)) |||
      (1 <<< (16*27859)) |||
      (1 <<< (16*28841)) ∧
    eqMap good 1085 = 0 ∧
    eqMap good 1086 = (1 <<< (16*14242)) |||
      (1 <<< (16*14954)) |||
      (1 <<< (16*28741)) |||
      (1 <<< (16*29539)) ∧
    eqMap good 1087 = 0 ∧
    eqMap good 1088 = (1 <<< (16*14206)) |||
      (1 <<< (16*14662)) |||
      (1 <<< (16*14738)) |||
      (1 <<< (16*14822)) |||
      (1 <<< (16*14902)) |||
      (1 <<< (16*20019)) |||
      (1 <<< (16*24385)) |||
      (1 <<< (16*26147)) |||
      (1 <<< (16*26503)) |||
      (1 <<< (16*27121)) |||
      (1 <<< (16*27221)) |||
      (1 <<< (16*28459)) |||
      (1 <<< (16*28997)) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma distinguish {n : ℕ} (hn : n ≤ 60000) (hs : Semiprime n)
    (hc : 1084 ≤ (pairs n).card) (hu : (pairs n).card ≤ 1088) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p*q ∧
    1084 + (bad p q ∪ bad q p).card ≠ (pairs n).card := by
  generalize he : (pairs n).card = c at *
  have hm := mark hn hs he
  obtain ⟨h0,h1,h2,h3,h4⟩ := certificate
  have : c = 1084 ∨ c = 1085 ∨ c = 1086 ∨ c = 1087 ∨ c = 1088 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [h0] at hm
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, Nat.mul_right_inj (by decide : 16 ≠ 0)] at hm
    rcases hm with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · refine ⟨5, 4603, ?_⟩
      norm_num [bad]
    · refine ⟨5, 4621, ?_⟩
      norm_num [bad]
    · refine ⟨5, 4723, ?_⟩
      norm_num [bad]
    · refine ⟨5, 4801, ?_⟩
      norm_num [bad]
    · refine ⟨5, 4861, ?_⟩
      norm_num [bad]
    · refine ⟨7, 3637, ?_⟩
      norm_num [bad]
    · refine ⟨7, 3673, ?_⟩
      norm_num [bad]
    · refine ⟨13, 2053, ?_⟩
      norm_num [bad]
    · refine ⟨89, 313, ?_⟩
      norm_num [bad]
    · refine ⟨13, 2143, ?_⟩
      norm_num [bad]
    · refine ⟨151, 191, ?_⟩
      norm_num [bad]
  · rw [h1] at hm
    simp at hm
  · rw [h2] at hm
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, Nat.mul_right_inj (by decide : 16 ≠ 0)] at hm
    rcases hm with (((rfl | rfl) | rfl) | rfl)
    · refine ⟨2, 7121, ?_⟩
      norm_num [bad]
    · refine ⟨2, 7477, ?_⟩
      norm_num [bad]
    · refine ⟨41, 701, ?_⟩
      norm_num [bad]
    · refine ⟨109, 271, ?_⟩
      norm_num [bad]
  · rw [h3] at hm
    simp at hm
  · rw [h4] at hm
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, Nat.mul_right_inj (by decide : 16 ≠ 0)] at hm
    rcases hm with ((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · refine ⟨2, 7103, ?_⟩
      norm_num [bad]
    · refine ⟨2, 7331, ?_⟩
      norm_num [bad]
    · refine ⟨2, 7369, ?_⟩
      norm_num [bad]
    · refine ⟨2, 7411, ?_⟩
      norm_num [bad]
    · refine ⟨2, 7451, ?_⟩
      norm_num [bad]
    · refine ⟨3, 6673, ?_⟩
      norm_num [bad]
    · refine ⟨5, 4877, ?_⟩
      norm_num [bad]
    · refine ⟨11, 2377, ?_⟩
      norm_num [bad]
    · refine ⟨17, 1559, ?_⟩
      norm_num [bad]
    · refine ⟨37, 733, ?_⟩
      norm_num [bad]
    · refine ⟨163, 167, ?_⟩
      norm_num [bad]
    · refine ⟨149, 191, ?_⟩
      norm_num [bad]
    · refine ⟨107, 271, ?_⟩
      norm_num [bad]

end SemiConv

open SemiConv

theorem OMA.solution : OMA.R_oeis_a395477_R1.H1 := by
  intro n hn hs he
  obtain ⟨p,q,hp,hq,h⟩ := id hs
  have ec := equation hp hq hn h
  have bound := (card_union_le (bad p q) (bad q p)).trans
    (Nat.add_le_add (bad_bound p q) (bad_bound q p))
  obtain ⟨a,b,ha,hb,hab,hh⟩ := distinguish hn hs (by omega) (by omega)
  have := equation ha hb hn hab
  omega
