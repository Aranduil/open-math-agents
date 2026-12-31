import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Real Finset
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 main
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1 hiding H1 H2 main
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_oeis_a346308_R2_H3_R1 hiding H1 H2 main

/-!
Two local counting problems for the given pair

At scale t, normalize the denominator by exp(-2t) and both errors
by exp(t). H1 asks how often there is a point of height at most
1/65536 in the open unit square. H2 uses only heights in (1/65536,1].
For each of twenty fixed inner squares, count the scales at which a
height interval contains a hit and no hit in the outer rim. The cutoffs
are on a finite grid. Neither count requires computing records or weights.
Both frequency estimates remain open.

Write E(q) for the least distance up to q. If the log drop is L,
the relative improvement is 1 - exp(-L). The key bound is

  20 (1 - exp(-L)) + sum_i max(0, L - (F(i+1)-F(i))) ≤ 20 L,

where F(i) = i (1 + log 20 - log i) and F(0) = 0. To see this, take
the downward variation of F(i) - i L along the integer samples. Its
maximum is at most 20 exp(-L). This gives the bound with no error
for numerous very small drops.

Every H2 certificate outside H1 contributes one full log-radius cell
of length 1/10000 to the corresponding positive part. H1 also bounds
the total log drop by forcing a scale with no short hit near the endpoint.
The mean lower bound in H2 is 0.349146875. After subtracting 1/5000
and using the two sample lengths the coefficient is at most 3699.3418496.

Uses marks from the parent reduction (PR 415235), return_geometry and
weight_min from its parent, and weights from the preceding reduction,
all by @MonMothma1ABY.
-/

/-- Frequency of a hit in one short box along the sampled scales. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let t := fun k : ℕ => (k:ℝ)/10000
  let short := fun k => ∃ q : ℕ, 0 < q ∧ 65536*(q:ℝ) ≤ exp (2*t k) ∧ D q < exp (-t k)
  ∃ B : ℕ, ∀ N ≥ B, 5000 * ((range N).filter short).card ≤ N

/-- A finite set of local tests. In one of the indicated height intervals,
the outer square is occupied and its rim is empty. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let t := fun k : ℕ => (k:ℝ)/10000
  let F := fun j : ℕ => (j:ℝ) * (1 + log 20 - log j)
  let band := fun (k m q : ℕ) =>
    exp (2*t k) < 65536*(q:ℝ) ∧ 65536*(q:ℝ) ≤ (m:ℝ) * exp (2*t k)
  let good := fun (i k : ℕ) => ∃ m : ℕ, m ≤ 65536 ∧
    (∃ q, band k m q ∧ D q < exp (-t k)) ∧
    (∀ q, band k m q → D q < exp (-t k) →
      1 < q ∧ D q < exp (-t (k+1) - (F (i+1) - F i)))
  ∃ B : ℕ, ∀ N ≥ B, ∀ i ∈ range 20,
    let x := (2*(i:ℝ)+1)/40
    (x^2 * (1 + 21/100*(1-x)) - 3/2000) * N ≤
      (((range N).filter (good i)).card:ℝ)

/-- Upper support inequality for x times (1 + log z - log x), including x = 0. -/
lemma support_line {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (1 + log y - log x) ≤ y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact hy.le
  have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) h.le
  rw [log_div hy.ne' h.ne', mul_sub x (y / x), mul_div_cancel₀ _ h.ne'] at e
  linarith

/-- The total downward variation on the integer samples of a unimodal
function, plus the last value, is bounded by its peak. -/
lemma peak_bound (z : ℝ) (hz : 0 < z) (n : ℕ) :
    let f := fun i : ℕ => (i:ℝ) * (1 + log z - log i)
    (∑ i ∈ range n, max 0 (f i - f (i+1))) + f n ≤ z := by
  intro f
  have top (i : ℕ) : f i ≤ z := support_line (by positivity) hz
  have up (i : ℕ) (hi : ((i+1:ℕ):ℝ) ≤ z) : f i ≤ f (i+1) := by
    have h := support_line (Nat.cast_nonneg (α:=ℝ) i)
      (show 0 < ((i+1:ℕ):ℝ) by positivity)
    have hh := Real.log_le_log (by positivity) hi
    unfold f
    push_cast at h hh ⊢
    linarith
  have down (i : ℕ) (hi : z ≤ (i:ℝ)) : f (i+1) ≤ f i := by
    have h := support_line (Nat.cast_nonneg (α:=ℝ) (i+1)) (hz.trans_le hi)
    have hh := Real.log_le_log hz hi
    unfold f
    push_cast at h ⊢
    linarith
  induction n with
  | zero => simpa using top 0
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_total z (n:ℝ) with h|h
    · rw [max_eq_right (sub_nonneg.mpr (down n h))]
      linarith
    have early : (∑ i ∈ range n, max 0 (f i - f (i+1))) = 0 := by
      refine sum_eq_zero fun i hi => max_eq_left (sub_nonpos.mpr (up i ?_))
      exact le_trans (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)) h
    rw [early, zero_add]
    rcases max_choice (0:ℝ) (f n - f (n+1)) with e|e <;> rw [e] <;>
      linarith [top (n+1), top n]

/-- A finite family of clipped logarithmic gaps controls each relative drop. -/
lemma gap_charge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    let L := log y - log x
    let F := fun j : ℕ => (j:ℝ) * (1 + log n - log j)
    (n:ℝ)*(1 - x/y) + (∑ i ∈ range n, max 0 (L - (F (i+1) - F i))) ≤ n*L := by
  intro L F
  let z : ℝ := n * (x/y)
  have hz : 0 < z := by unfold z; positivity
  let f := fun i : ℕ => (i:ℝ) * (1 + log z - log i)
  have hf (i : ℕ) : f i = F i - i*L := by
    have he : log z = log n + (log x - log y) := by
      unfold z
      rw [Real.log_mul (by positivity) (div_pos hx hy).ne', log_div hx.ne' hy.ne']
    unfold f F L
    rw [he]
    ring
  have sum_eq : (∑ i ∈ range n, max 0 (L - (F (i+1) - F i))) =
      ∑ i ∈ range n, max 0 (f i - f (i+1)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [hf, hf, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have h : (∑ i ∈ range n, max 0 (f i - f (i+1))) + f n ≤ z := peak_bound z hz n
  have hF : F n = n := by unfold F; ring
  rw [hf, hF] at h
  rw [sum_eq]
  unfold z at h
  linarith

lemma descending_sum (E : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ q ∈ Ioc 1 n, (log (E (q-1)) - log (E q))) = log (E 1) - log (E n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn, ih, Nat.add_sub_cancel]
    ring


/-- Disjoint unit grid cells contained in a real interval. -/
lemma cells_fit (S : Finset ℕ) {a b : ℝ}
    (h : ∀ k ∈ S, a ≤ (k:ℝ)/10000 ∧ ((k:ℝ)+1)/10000 ≤ b) :
    (S.card:ℝ) ≤ 10000 * max 0 (b-a) := by
  by_cases hs : S.Nonempty
  · let l := S.min' hs
    let r := S.max' hs
    have hl : l ∈ S := min'_mem _ _
    have hr : r ∈ S := max'_mem _ _
    have lr : l ≤ r := min'_le _ _ hr
    have sub : S ⊆ Icc l r :=
      fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
    have hc := card_le_card sub
    rw [Nat.card_Icc] at hc
    have bound : (S.card:ℝ) + l ≤ (r:ℝ) + 1 := by
      exact_mod_cast (show S.card + l ≤ r + 1 by omega)
    linarith [(h l hl).1,(h r hr).2,le_max_right (0:ℝ) (b-a)]
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (le_max_left _ _)

/-- For a given width h, samples certified by the same denominator
occupy disjoint cells within the corresponding clipped gap. -/
lemma cells_total {E : ℕ → ℝ} {S : Finset ℕ} {N : ℕ} {h : ℝ}
    (step : ∀ k ∈ S, ∃ q ∈ Ioc 1 N, -log (E (q-1)) ≤ (k:ℝ)/10000 ∧
      ((k:ℝ)+1)/10000 ≤ -log (E q) - h) :
    (S.card:ℝ) ≤ 10000 * ∑ q ∈ Ioc 1 N, max 0 (log (E (q-1)) - log (E q) - h) := by
  choose! g hg ht using step
  have eq : (S.card:ℝ) = ∑ q ∈ Ioc 1 N, ((S.filter (fun k => g k = q)).card:ℝ) := by
    have hh := sum_fiberwise_of_maps_to hg (fun _ => (1:ℝ))
    simpa only [sum_const, nsmul_eq_mul, mul_one] using hh.symm
  rw [eq, mul_sum]
  refine sum_le_sum fun q hq => ?_
  have he : log (E (q-1)) - log (E q) - h = (-log (E q) - h) - (-log (E (q-1))) := by ring
  rw [he]
  refine cells_fit _ fun k hk => ?_
  obtain ⟨hk,eq⟩ := mem_filter.mp hk
  rw [← eq]
  exact ht k hk

/-- No short hit at just one of the last s scales bounds the endpoint. -/
lemma endpoint (D : ℕ → ℝ) (hd : ∀ i, 0 < i → 0 < D i)
    {s : ℕ} (hs : 300000 ≤ s) :
    let t := fun k : ℕ => (k:ℝ)/10000
    let short := fun k => ∃ q : ℕ, 0 < q ∧ 65536*(q:ℝ) ≤ exp (2*t k) ∧ D q < exp (-t k)
    5000 * ((range (3467*s)).filter short).card ≤ 3467*s →
    ∀ q : ℕ, 0 < q → q ≤ 2^s → -(3467*(s:ℝ)/10000) ≤ log (D q) := by
  intro t short hn q hq hq'
  by_contra! bad
  have sub : Ico (3466*s) (3467*s) ⊆ (range (3467*s)).filter short := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have ls : (300000:ℝ) ≤ s := by exact_mod_cast hs
    have lk : 3466*(s:ℝ) ≤ k := by exact_mod_cast hl
    have uk : (k:ℝ) < 3467*s := by exact_mod_cast hu
    refine mem_filter.mpr ⟨mem_range.mpr hu,q,hq,?_,?_⟩
    · have big : (2:ℝ)^(s+16) < exp (2*t k) := by
        rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow]
        unfold t
        push_cast
        nlinarith [Real.log_two_lt_d9]
      have hq'' : (q:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast hq'
      rw [pow_add] at big
      norm_num at big
      linarith
    · rw [← Real.log_lt_iff_lt_exp (hd q hq)]
      unfold t
      linarith
  have hc := card_le_card sub
  rw [Nat.card_Ico] at hc
  omega

/-- Running minima, with witnesses also at the first positive index. -/
lemma choose_minima (D : ℕ → ℝ) :
    ∃ E : ℕ → ℝ, ∀ n, 0 < n →
      (∃ p, 0 < p ∧ p ≤ n ∧ D p = E n) ∧ (∀ i, 0 < i → i ≤ n → E n ≤ D i) := by
  have hx (n : ℕ) (hn : 0 < n) : ∃ p, 0 < p ∧ p ≤ n ∧ ∀ i, 0 < i → i ≤ n → D p ≤ D i := by
    obtain ⟨p,hp,hm⟩ := exists_min_image (Ioc 0 n) D ⟨n,mem_Ioc.mpr ⟨hn,le_rfl⟩⟩
    exact ⟨p,(mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2,
      fun i hi hi' => hm i (mem_Ioc.mpr ⟨hi,hi'⟩)⟩
  choose! p hp hp' hm using hx
  exact ⟨fun n => D (p n),fun n hn => ⟨⟨p n,hp n hn,hp' n hn,rfl⟩,hm n hn⟩⟩

lemma at_next {D E : ℕ → ℝ}
    (hE : ∀ n, 0 < n →
      (∃ p, 0 < p ∧ p ≤ n ∧ D p = E n) ∧ (∀ i, 0 < i → i ≤ n → E n ≤ D i))
    {q : ℕ} (hq : 1 < q) : E (q-1) - E q = max 0 (E (q-1) - D q) := by
  have hp : 0 < q-1 := by omega
  obtain ⟨j,hj,hjq,ej⟩ := (hE _ hp).1
  have h := hE q (by omega)
  have hle := (h.2 j hj (by omega)).trans ej.le
  have hq' := h.2 q (by omega) le_rfl
  apply le_antisymm _ (max_le (sub_nonneg.mpr hle) (by linarith))
  obtain ⟨i,hi,hiq,ei⟩ := h.1
  rcases eq_or_lt_of_le hiq with rfl|lt
  · rw [ei]
    exact le_max_right _ _
  · have hl := (hE _ hp).2 i hi (by omega)
    exact le_trans (by linarith : E (q-1) - E q ≤ 0) (le_max_left _ _)

/-- An occupied box with an empty rim forces a full sample cell away
from the endpoints of some jump. The lower height cutoff in the box
is safe whenever the short box is empty. -/
lemma box_cell {D E : ℕ → ℝ} (hd : ∀ i, 0 < i → 0 < D i)
    (hE : ∀ n, 0 < n →
      (∃ p, 0 < p ∧ p ≤ n ∧ D p = E n) ∧ (∀ i, 0 < i → i ≤ n → E n ≤ D i))
    {s k : ℕ} (hk : k < 3465*s) (h : ℝ) :
    let t := fun k : ℕ => (k:ℝ)/10000
    let band := fun (m q : ℕ) =>
      exp (2*t k) < 65536*(q:ℝ) ∧ 65536*(q:ℝ) ≤ (m:ℝ) * exp (2*t k)
    (¬ ∃ q : ℕ, 0 < q ∧ 65536*(q:ℝ) ≤ exp (2*t k) ∧ D q < exp (-t k)) →
    (∃ m : ℕ, m ≤ 65536 ∧ (∃ q, band m q ∧ D q < exp (-t k)) ∧
      (∀ q, band m q → D q < exp (-t k) →
        1 < q ∧ D q < exp (-t (k+1) - h))) →
    ∃ q ∈ Ioc 1 (2^s), -log (E (q-1)) ≤ (k:ℝ)/10000 ∧
      ((k:ℝ)+1)/10000 ≤ -log (E q) - h := by
  intro t band hs hg
  obtain ⟨m,hm,⟨r,hr,dr⟩,hw⟩ := hg
  have pos : 0 < r := by
    have hr' := hr.1
    by_contra! hz
    have := exp_pos (2*t k)
    rw [show r = 0 by omega, Nat.cast_zero, mul_zero] at hr'
    linarith
  have hit : ∃ i : ℕ, 0 < i ∧ D i < exp (-t k) := ⟨r,pos,dr⟩
  let q := Nat.find hit
  have hq : 0 < q ∧ D q < exp (-t k) := Nat.find_spec hit
  have qr : q ≤ r := Nat.find_min' hit ⟨pos,dr⟩
  have bq : band m q := by
    refine ⟨lt_of_not_ge (fun h' => hs ⟨q,hq.1,h',hq.2⟩),?_⟩
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast qr : (q:ℝ) ≤ r)
      (by norm_num : (0:ℝ) ≤ 65536)).trans hr.2
  obtain ⟨large,inner⟩ := hw q bq hq.2
  have qu : q ≤ 2^s := by
    have lx : exp (2*t k) < 2^s := by
      have ht : (k:ℝ) < 3465*s := by exact_mod_cast hk
      rw [← Real.log_lt_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
      unfold t
      nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) s]
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m:ℝ) ≤ 65536)
      (exp_pos (2*t k)).le
    exact_mod_cast (show (q:ℝ) ≤ (2:ℝ)^s by linarith [bq.2])
  refine ⟨q,mem_Ioc.mpr ⟨large,qu⟩,?_,?_⟩
  · obtain ⟨p,hp,pl,dp⟩ := (hE (q-1) (by omega)).1
    have hp' : exp (-t k) ≤ D p :=
      le_of_not_gt fun hb => Nat.find_min hit (show p < q by omega) ⟨hp,hb⟩
    have hh := Real.log_le_log (exp_pos _) hp'
    rw [dp,log_exp] at hh
    unfold t at hh
    linarith
  · have hp : 0 < E q := by
      obtain ⟨p,hp,_,dp⟩ := (hE q hq.1).1
      exact dp ▸ hd p hp
    have hh := log_lt_log hp (((hE q hq.1).2 q hq.1 le_rfl).trans_lt inner)
    rw [log_exp] at hh
    unfold t at hh
    push_cast at hh
    linarith

/-- Discard the samples with a short hit. Each other certificate
pays for one full cell of the clipped gap at some denominator. -/
lemma from_boxes {E : ℕ → ℝ} {N T : ℕ} {h : ℝ}
    {short good : ℕ → Prop} [DecidablePred short] [DecidablePred good]
    (hs : 5000 * ((range T).filter short).card ≤ T)
    (step : ∀ k, k < T → ¬short k → good k →
      ∃ q ∈ Ioc 1 N, -log (E (q-1)) ≤ (k:ℝ)/10000 ∧
        ((k:ℝ)+1)/10000 ≤ -log (E q) - h)
    {p : ℝ} (hg : p * T ≤ (((range T).filter good).card:ℝ)) :
    (p - 1/5000) * T ≤
      10000 * ∑ q ∈ Ioc 1 N, max 0 (log (E (q-1)) - log (E q) - h) := by
  let S := (range T).filter short
  let A := (range T).filter good
  let B := A.filter (fun k => ¬short k)
  have hs' : 5000 * (S.card:ℝ) ≤ T := by exact_mod_cast hs
  have sub : A ⊆ S ∪ B := by
    intro k hk
    by_cases h : short k
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hk).1,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,h⟩)
  have cap : (A.card:ℝ) ≤ S.card + (B.card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have st (k : ℕ) (hk : k ∈ B) : ∃ q ∈ Ioc 1 N, -log (E (q-1)) ≤ (k:ℝ)/10000 ∧
      ((k:ℝ)+1)/10000 ≤ -log (E q) - h := by
    obtain ⟨hk,hs⟩ := mem_filter.mp hk
    obtain ⟨hk,hg⟩ := mem_filter.mp hk
    exact step k (mem_range.mp hk) hs hg
  refine le_trans ?_ (cells_total st)
  change p * T ≤ (A.card:ℝ) at hg
  linarith

lemma twenty_levels :
    let p := fun i : ℕ =>
      let x := (2*(i:ℝ)+1)/40
      x^2 * (1 + 21/100*(1-x)) - 3/2000
    (∑ i ∈ range 20, (p i - 1/5000)) = 111727/16000 - 20/5000 := by
  intro p
  norm_num [p, sum_range_succ]

/- First sum across levels at a fixed q, then across q at a fixed level.
Only the logarithmic endpoint and a count of certified cells survive. -/
set_option maxHeartbeats 800000 in
lemma account (E : ℕ → ℝ) (M : ℕ → ℕ) {s : ℕ}
    (hp : ∀ q, 0 < q → 0 < E q)
    (hi : log (E 1) ≤ 0)
    (he : -(3467*(s:ℝ)/10000) ≤ log (E (2^s)))
    (hm : ∀ q, 1 < q → (M q:ℝ) ≤ 16384 * (1 - E q / E (q-1))) :
    let F := fun j : ℕ => (j:ℝ) * (1 + log 20 - log j)
    let p := fun i : ℕ =>
      let x := (2*(i:ℝ)+1)/40
      x^2 * (1 + 21/100*(1-x)) - 3/2000
    (∀ i ∈ range 20, (p i - 1/5000) * ((3465*s:ℕ):ℝ) ≤
      10000 * ∑ q ∈ Ioc 1 (2^s), max 0 (log (E (q-1)) - log (E q) - (F (i+1) - F i))) →
    (∑ q ∈ Ioc 1 (2^s), M q) ≤ 3700*s := by
  intro F p hc
  let I := Ioc 1 (2^s)
  let L := fun q : ℕ => log (E (q-1)) - log (E q)
  let G := fun i q : ℕ => max 0 (L q - (F (i+1) - F i))
  have point (q : ℕ) (hq : q ∈ I) :
      20*(M q:ℝ) + 16384 * (∑ i ∈ range 20, G i q) ≤ 16384 * (20 * L q) := by
    have hq' := (mem_Ioc.mp hq).1
    have b : 20*(1 - E q / E (q-1)) + (∑ i ∈ range 20, G i q) ≤ 20 * L q := by
      simpa only [Nat.cast_ofNat] using
        gap_charge (hp q (by omega)) (hp (q-1) (by omega)) (n:=20) (by decide)
    linarith [hm q hq']
  have upper := sum_le_sum point
  have tel : (∑ q ∈ I, L q) = log (E 1) - log (E (2^s)) :=
    descending_sum E (by positivity : 0 < 2^s)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, tel,
      sum_comm (s:=I) (t:=range 20)] at upper
  have lower : (∑ i ∈ range 20, (p i - 1/5000) * ((3465*s:ℕ):ℝ)) ≤
      ∑ i ∈ range 20, 10000 * ∑ q ∈ I, G i q := sum_le_sum hc
  have ev : (∑ i ∈ range 20, (p i - 1/5000)) = 111727/16000 - 20/5000 := twenty_levels
  rw [← sum_mul, ev, ← mul_sum] at lower
  push_cast at lower
  have result : (∑ q ∈ I, (M q:ℝ)) ≤ 3700*(s:ℝ) := by
    linarith [Nat.cast_nonneg (α:=ℝ) s]
  exact_mod_cast result

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hshort hbands
  unfold OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1
  intro a b u D M
  let t := fun k : ℕ => (k:ℝ)/10000
  let short := fun k => ∃ q : ℕ, 0 < q ∧ 65536*(q:ℝ) ≤ exp (2*t k) ∧ D q < exp (-t k)
  let F := fun j : ℕ => (j:ℝ) * (1 + log 20 - log j)
  let band := fun (k m q : ℕ) =>
    exp (2*t k) < 65536*(q:ℝ) ∧ 65536*(q:ℝ) ≤ (m:ℝ) * exp (2*t k)
  let good := fun (i k : ℕ) => ∃ m : ℕ, m ≤ 65536 ∧
    (∃ q, band k m q ∧ D q < exp (-t k)) ∧
    (∀ q, band k m q → D q < exp (-t k) →
      1 < q ∧ D q < exp (-t (k+1) - (F (i+1) - F i)))
  have hd : ∀ i, 0 < i → 0 < D i := return_geometry.1
  obtain ⟨E,hE⟩ := choose_minima D
  have he (i : ℕ) (hi : 0 < i) : 0 < E i := by
    obtain ⟨p,hp,_,ep⟩ := (hE i hi).1
    exact ep ▸ hd p hp
  have initial : log (E 1) ≤ 0 := by
    have hround (x : ℝ) : |x - ⌊x+1/2⌋| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]
    have h1 : E 1 ≤ 1 := ((hE 1 (by decide)).2 1 (by decide) le_rfl).trans
      (max_le (hround _) (hround _))
    exact (Real.log_le_log (he 1 (by decide)) h1).trans_eq Real.log_one
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun i => max 0 (D i-D q) / D i) else (0:ℝ)
  have dn (i : ℕ) : 0 ≤ D i := (abs_nonneg _).trans (le_max_left _ _)
  have hx := weights D dn
  have hm (q : ℕ) (hq : 1 < q) : (M q:ℝ) ≤ 16384 * (1 - E q / E (q-1)) := by
    have hp : 0 < q-1 := by omega
    obtain ⟨p,pp,pq,ep⟩ := (hE (q-1) hp).1
    have pw : w q = max 0 (D p - D q) / D p :=
      weight_min D hd p q pp (by omega)
        (fun j hj hjq => ep.le.trans ((hE _ hp).2 j hj (by omega)))
    have mp : M q = ⌊16384*w q⌋₊ :=
      marks (w:=w) (D:=D) pp (by omega : p < q) hd
        ⟨(hx q).1,(hx q).2.1⟩ (hx q).2.2.1 pw
    have e : w q = 1 - E q / E (q-1) := by
      rw [pw,ep,← at_next hE hq,sub_div,div_self (he _ hp).ne']
    rw [mp,← e]
    exact Nat.floor_le (mul_nonneg (by norm_num) (hx q).1)
  obtain ⟨A,hA⟩ := hshort
  obtain ⟨B,hB⟩ := hbands
  refine ⟨300000+A+B,fun s hs => ?_⟩
  have last : -(3467*(s:ℝ)/10000) ≤ log (E (2^s)) := by
    obtain ⟨p,hp,pl,ep⟩ := (hE (2^s) (by positivity)).1
    rw [← ep]
    exact endpoint D hd (s:=s) (by omega) (hA _ (by omega)) p hp pl
  refine account E M he initial last hm ?_
  intro i hi
  refine from_boxes (E:=E) (short:=short) (good:=good i) (h:=F (i+1) - F i)
    (hA (3465*s) (by omega)) ?_ (hB (3465*s) (by omega) i hi)
  intro k hk
  exact box_cell hd hE hk (F (i+1) - F i)

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
