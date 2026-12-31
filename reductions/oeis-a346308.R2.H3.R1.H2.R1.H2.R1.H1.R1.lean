import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H1_R1

open Real Finset
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1 hiding H1 H2 main
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_oeis_a346308_R2_H3_R1 hiding H1 H2 main
open scoped Classical

/-!
Pair the record improvements

At q, make one mark for each r such that D(q) lies at least r/16384 below
every earlier positive distance in relative terms. The first
hypothesis is an upper bound on the number of marks, involving only
the two simultaneous approximations.

The second hypothesis asks for a supply of pairs. X i j records how many
marks at i are paired with marks at j. A diagonal entry is allowed.
Only the row capacities and a single integer comparison on each used
pair have to be checked. Both hypotheses remain open.

Indeed, the comparison implies Y i + Y j ≤ 0. At every positive level
a positive contribution from one partner forces a negative contribution
from the other. This needs no separation of the scores from the levels.
Thus only unmatched marks cost anything, even for all 128 levels together.

A completed record beyond 2^32 has scaled mass within 5/4 of its mark
count. There are at most 128 earlier records, and at most 4*s records
through 2^s. Stop at the first dyadic radius with return above 2^s.
The overshoot costs at most one doubling. The variable part of the
scaled cost is at most (3700 - 3544 + 4*(5/4))*s = 161*s.

Uses the return and fiber lemmas of the parent and the joint approximation,
rounding, weights and packing lemmas of the earlier reductions by @MonMothma1ABY.
-/

/-- An upper density estimate for simultaneous distance improvements. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let M := fun q : ℕ => ((Ioc 0 16384).filter (fun r : ℕ =>
    ∀ i : ℕ, 0 < i → i < q → 16384*D q + r*D i ≤ 16384*D i)).card
  ∃ B : ℕ, ∀ s ≥ B, (∑ q ∈ Ioc 1 (2^s), M q) ≤ 3700*s

/-- A symmetric packing of pairs of marks. A positive diagonal entry
is permitted only when the score at that denominator is nonpositive. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let F := fun q : ℕ => 200*(∑ i ∈ range q, if hit i then q-1-i else 0)
  let G := fun q : ℕ => (q-1)*⌊100*(q*a*b)⌋₊
  let M := fun q : ℕ => ((Ioc 0 16384).filter (fun r : ℕ =>
    ∀ i : ℕ, 0 < i → i < q → 16384*D q + r*D i ≤ 16384*D i)).card
  ∀ B : ℕ, ∃ s > B,
    let I := Ioc 1 (2^s : ℕ)
    ∃ X : ℕ → ℕ → ℕ,
      (∀ i ∈ I, (∑ j ∈ I, X i j) ≤ M i) ∧
      (∀ i ∈ I, ∀ j ∈ I, X i j = X j i) ∧
      (∀ i ∈ I, ∀ j ∈ I, 0 < X i j →
        F i*(j-1) + F j*(i-1) ≤ G i*(j-1) + G j*(i-1)) ∧
      3544*s ≤ ∑ i ∈ I, ∑ j ∈ I, X i j

lemma block_cap (d : ℕ → ℝ) (hu : ∀ k, 0 < k → d k ≤ 1/(k:ℝ))
    {M N : ℕ} (hp : 0 < M) (hlt : N ≤ 2*M) :
    (∑ k ∈ Ioc M N, d k) ≤ 1 := by
  have point (k : ℕ) (hk : k ∈ Ioc M N) : d k ≤ 1/(M:ℝ) := by
    have h := (mem_Ioc.mp hk).1
    exact (hu k (hp.trans h)).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.le))
  refine (sum_le_sum point).trans ?_
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (show 0 < (M:ℝ) by positivity), one_mul]
  exact_mod_cast (show N-M ≤ M by omega)

/-- Count each earlier hit by the number of strict prefixes containing it. -/
lemma counted {P : ℕ → Prop} [DecidablePred P] (q : ℕ) :
    (∑ i ∈ range q, Nat.count P i) = ∑ i ∈ range q, if P i then q-1-i else 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => if P i then q+1-1-i else 0)]
    have hc : Nat.count P q = ∑ i ∈ range q, if P i then 1 else 0 := by
      clear ih
      induction q with
      | zero => simp
      | succ q ihq => rw [Nat.count_succ, ihq, sum_range_succ]
    rw [hc, ← sum_add_distrib]
    simp only [Nat.add_sub_cancel, Nat.sub_self, ite_self, add_zero]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    split <;> omega

lemma score_upper (P : ℕ → Prop) [DecidablePred P] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℕ} (hq : 1 < q) :
    let F := 200*(∑ i ∈ range q, if P i then q-1-i else 0)
    let G := (q-1)*⌊100*(q*a*b)⌋₊
    let y := 2*(∑ i ∈ range q, (Nat.count P i : ℝ)) / ((q:ℝ)-1) - q*a*b
    100*((q:ℝ)-1)*y ≤ (F:ℝ)-G := by
  intro F G y
  have hp : (0:ℝ) < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hq)
  have h : ((⌊100*(q*a*b)⌋₊:ℕ):ℝ) ≤ 100*(q*a*b) := Nat.floor_le (by positivity)
  unfold F G y
  rw [← counted, Nat.cast_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ q by omega)]
  push_cast
  rw [mul_sub, mul_assoc, mul_div_cancel₀ _ hp.ne']
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/-- Take the first crossing. A jump may skip many denominators. -/
lemma times (Q : ℕ → ℕ)
    (hl : ∀ m : ℕ, 2^m ≤ Q (8*2^m))
    (hu : ∀ k : ℕ, 0 < k → Q k ≤ k*k)
    {s B : ℕ} (hn : 2*B+6 < s) :
    ∃ m > B, Q (8*2^(m-1)) ≤ 2^s ∧ 2^s < Q (8*2^m) ∧ s ≤ 2*m+6 := by
  have high (s : ℕ) : Q (8*2^s) ≤ 2^(2*s+6) := by
    apply (hu _ (by positivity)).trans
    rw [show 2*s+6 = (3+s)+(3+s) by omega, pow_add, pow_add 2 3 s]
    rfl
  have hex : ∃ m : ℕ, 2^s < Q (8*2^m) := by
    refine ⟨s+1, lt_of_lt_of_le ?_ (hl _)⟩
    exact (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (by omega))
  let m := Nat.find hex
  have hm : 2^s < Q (8*2^m) := Nat.find_spec hex
  have h : s ≤ 2*m+6 := by
    by_contra! hh
    exact (hm.trans_le (high m)).not_ge (Nat.pow_le_pow_right (by decide) hh.le)
  have hB : B < m := by omega
  exact ⟨m,hB,le_of_not_gt (Nat.find_min hex (show m-1 < m by omega)),hm,h⟩

/-- Only the smallest predecessor distance matters to the r-th test. -/
lemma marks {D w : ℕ → ℝ} {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hd : ∀ i, 0 < i → 0 < D i)
    (hw : 0 ≤ w q ∧ w q ≤ 1)
    (hb : ∀ i, 0 < i → i < q → w q * D i ≤ max 0 (D i - D q))
    (he : w q = max 0 (D p - D q) / D p) :
    ((Ioc 0 16384).filter (fun r : ℕ => ∀ i : ℕ, 0 < i → i < q →
      16384*D q + r*D i ≤ 16384*D i)).card = ⌊16384*w q⌋₊ := by
  have hx : 0 ≤ 16384*w q := mul_nonneg (by norm_num) hw.1
  suffices h : (Ioc 0 16384).filter (fun r : ℕ => ∀ i : ℕ, 0 < i → i < q →
      16384*D q + r*D i ≤ 16384*D i) = Ioc 0 ⌊16384*w q⌋₊ by
    rw [h,Nat.card_Ioc,Nat.sub_zero]
  ext r
  rw [mem_filter,mem_Ioc,mem_Ioc,Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨hr,_⟩,ha⟩
    have h := ha p hp hpq
    refine ⟨hr,?_⟩
    rw [he, ← mul_div_assoc,le_div_iff₀ (hd p hp)]
    linarith [le_max_right (0:ℝ) (D p-D q)]
  · rintro ⟨hr,ha⟩
    have hr' : (r:ℝ) ≤ 16384 := by linarith [hw.2]
    refine ⟨⟨hr,by exact_mod_cast hr'⟩,?_⟩
    intro i hi hiq
    have hh := hb i hi hiq
    have hl := mul_le_mul_of_nonneg_right ha (hd i hi).le
    have ht : 0 < (r:ℝ)*D i := mul_pos (by positivity) (hd i hi)
    rcases max_choice (0:ℝ) (D i-D q) with h|h <;> rw [h] at hh <;> linarith

/-- Compare the entire fiber with the number of marks. Only the initial
records need a coarse error bound. -/
lemma fiber_marks {D w : ℕ → ℝ} {Q M : ℕ → ℕ}
    (hd : ∀ i, 0 < i → 0 < D i)
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hmin : ∀ p q : ℕ, 0 < p → p < q → (∀ j, 0 < j → j < q → D p ≤ D j) →
      w q = max 0 (D p - D q) / D p)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hmark : ∀ q, 1 < q → M q = ⌊16384*w q⌋₊)
    (hbase : Q 65536 ≤ 2^32)
    {s K q : ℕ} (hK : 0 < K) (hq : 1 < q) (hr : q ≤ 2^s) (hlt : q < Q K) :
    let mass := (((Ioc 1024 K).filter (fun k => Q k = q)).card:ℝ)*D q
    let J := fun t : ℕ => (Ioc 1 (2^t)).filter (fun i => 0 < w i)
    |16384*mass - M q| ≤
      (if q ∈ J 32 then 16384 else 0) + (if q ∈ J s then 5/4 else 0) := by
  intro mass J
  have pos : 0 < q := by omega
  have low : (M q:ℝ) ≤ 16384*w q := by
    rw [hmark q hq]
    exact Nat.floor_le (mul_nonneg (by norm_num) (hw q).1)
  by_cases h : 0 < w q
  · have hj : q ∈ J s := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,hr⟩,h⟩
    rw [if_pos hj]
    by_cases small : q ≤ 2^32
    · have hj' : q ∈ J 32 := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,small⟩,h⟩
      have upper : mass ≤ 1 := fiber_limit hQ K q
      have lower : 0 ≤ mass := mul_nonneg (Nat.cast_nonneg _) (hd q pos).le
      rw [if_pos hj', abs_le]
      constructor <;> linarith [(hw q).2,Nat.cast_nonneg (α:=ℝ) (M q)]
    have hn : q ∉ J 32 := fun hj' => small (mem_Ioc.mp (mem_filter.mp hj').1).2
    rw [if_neg hn,zero_add]
    obtain ⟨p,hi,hj',hm⟩ := previous_min D hq
    have he := hmin p q hi hj' hm
    have dec : D q < D p := by
      by_contra! hh
      rw [he,max_eq_left (sub_nonpos.mpr hh),zero_div] at h
      exact lt_irrefl _ h
    have early : D p < 1/65536 := by
      obtain ⟨ha,hb,_⟩ := hQ 65536 (by decide)
      have t := (hm _ ha (hbase.trans_lt (lt_of_not_ge small))).trans_lt hb
      norm_num at t
      exact t
    have hf := fiber_eq hQ hK hi hj' hlt (hd q pos) (hd p hi)
      (early.trans (by norm_num)) hm
    have herr : |w q - mass| ≤ 1/65536 := by
      unfold mass
      rw [hf,he,max_eq_right (sub_nonneg.mpr dec.le)]
      exact (ceil_mass (hd q pos) dec).trans (dec.trans early).le
    have up : 16384*w q < (M q:ℝ) + 1 := by
      rw [hmark q hq]
      exact Nat.lt_floor_add_one _
    rw [abs_le] at herr ⊢
    constructor <;> linarith
  · have hoff := off_record hd hQ hmin hq h K
    have hw0 := le_antisymm (le_of_not_gt h) (hw q).1
    have hm : M q = 0 := by simp [hmark q hq,hw0]
    simp [mass,hoff,hm,J,h]

lemma scores_add {i j F G U V : ℕ} {x y : ℝ}
    (hi : 1 < i) (hj : 1 < j)
    (hx : 100*((i:ℝ)-1)*x ≤ (F:ℝ)-G)
    (hy : 100*((j:ℝ)-1)*y ≤ (U:ℝ)-V)
    (h : F*(j-1)+U*(i-1) ≤ G*(j-1)+V*(i-1)) : x+y ≤ 0 := by
  have a : (0:ℝ) < (i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hi)
  have b : (0:ℝ) < (j:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hj)
  have e : (F:ℝ)*((j-1:ℕ):ℝ)+U*((i-1:ℕ):ℝ) ≤
      G*((j-1:ℕ):ℝ)+V*((i-1:ℕ):ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one] at e
  apply (mul_le_mul_iff_right₀ (show 0 < 100*((i:ℝ)-1)*((j:ℝ)-1) by positivity)).mp
  linarith [mul_le_mul_of_nonneg_right hx b.le,mul_le_mul_of_nonneg_right hy a.le]

/-- A pair works simultaneously at all positive levels, including equality. -/
lemma partners {L x y : ℝ} (hL : 0 < L) (h : x+y ≤ 0) :
    let f := fun z : ℝ => if L*(1+|z|) ≤ |z| then (if z < 0 then (-1:ℝ) else 1) else 0
    f x + f y ≤ 0 := by
  intro f
  have single (u v : ℝ) (hu : u+v ≤ 0) (hf : 0 < f u) : f u = 1 ∧ f v = -1 := by
    unfold f at hf ⊢
    split_ifs at hf with ht hn <;> try norm_num at hf
    have hp : 0 ≤ u := le_of_not_gt hn
    rw [abs_of_nonneg hp] at ht
    have pu : 0 < u := lt_of_lt_of_le (by positivity) ht
    have vn : v < 0 := by linarith
    have hv : L*(1+|v|) ≤ |v| := by
      rw [abs_of_neg vn]
      have b : L ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right b (show 0 ≤ -v-u by linarith)]
    have ht' : L*(1+|u|) ≤ |u| := by rwa [abs_of_nonneg hp]
    simp only [if_pos ht',if_neg hn,if_pos hv,if_pos vn]
    simp
  by_cases hx : 0 < f x
  · obtain ⟨a,b⟩ := single x y h hx
    linarith
  by_cases hy : 0 < f y
  · obtain ⟨a,b⟩ := single y x (by linarith) hy
    linarith
  linarith

/-- Bound the whole sum by the number of unused marks. The symmetric
matrix may have a diagonal and its entries need not be zero or one. -/
lemma unused (I : Finset ℕ) (M : ℕ → ℕ) (X : ℕ → ℕ → ℕ) (f : ℕ → ℝ)
    (hcap : ∀ i ∈ I, (∑ j ∈ I, X i j) ≤ M i)
    (hsym : ∀ i ∈ I, ∀ j ∈ I, X i j = X j i)
    (hp : ∀ i ∈ I, ∀ j ∈ I, 0 < X i j → f i + f j ≤ 0)
    (hf : ∀ i, f i ≤ 1) :
    (∑ i ∈ I, (M i:ℝ)*f i) ≤
      (∑ i ∈ I, (M i:ℝ)) - ∑ i ∈ I, ∑ j ∈ I, (X i j:ℝ) := by
  have cancel : (∑ i ∈ I, ∑ j ∈ I, (X i j:ℝ)*f i) ≤ 0 := by
    have h : (∑ i ∈ I, ∑ j ∈ I, ((X i j:ℝ)*f i + (X j i:ℝ)*f j)) ≤ 0 := by
      refine sum_nonpos fun i hi => sum_nonpos fun j hj => ?_
      rw [← hsym i hi j hj,← mul_add]
      by_cases he : X i j = 0
      · simp [he]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hp i hi j hj (Nat.pos_of_ne_zero he))
    simp only [sum_add_distrib] at h
    have swap : (∑ i ∈ I, ∑ j ∈ I, (X j i:ℝ)*f j) =
        ∑ i ∈ I, ∑ j ∈ I, (X i j:ℝ)*f i := sum_comm
    rw [swap] at h
    linarith
  have point (i : ℕ) (hi : i ∈ I) :
      (M i:ℝ)*f i ≤ ((M i:ℝ) - ∑ j ∈ I, (X i j:ℝ)) + ∑ j ∈ I, (X i j:ℝ)*f i := by
    have t : (∑ j ∈ I, (X i j:ℝ)) ≤ (M i:ℝ) := by exact_mod_cast hcap i hi
    rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_left (hf i) (sub_nonneg.mpr t)]
  have u := sum_le_sum point
  rw [sum_add_distrib,sum_sub_distrib] at u
  linarith

lemma scaled_sum {s : ℕ} {mass w f : ℕ → ℝ} {M : ℕ → ℕ}
    (hp : ∀ t : ℕ, ((Ioc 1 (2^t)).filter (fun i => 0 < w i)).card ≤ 4*t)
    (he : ∀ q ∈ Ioc 1 (2^s),
      |16384*mass q - M q| ≤
      (if q ∈ (Ioc 1 (2^32)).filter (fun i => 0 < w i) then 16384 else 0) +
      (if q ∈ (Ioc 1 (2^s)).filter (fun i => 0 < w i) then 5/4 else 0))
    (hf : ∀ q, |f q| ≤ 1)
    (hs : (∑ q ∈ Ioc 1 (2^s), (M q:ℝ)*f q) ≤ 156*(s:ℝ)) :
    (∑ q ∈ Ioc 1 (2^s), mass q*f q) ≤ 161*(s:ℝ)/16384 + 128 := by
  let I := Ioc 1 (2^s)
  let J := fun t : ℕ => (Ioc 1 (2^t)).filter (fun i => 0 < w i)
  have bound (q : ℕ) (hq : q ∈ I) :
      16384*(mass q*f q) ≤ (M q:ℝ)*f q +
      ((if q ∈ J 32 then 16384 else 0) + (if q ∈ J s then 5/4 else 0)) := by
    have t : (16384*mass q - M q)*f q ≤ |16384*mass q - M q| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf q)
    have u := t.trans (he q hq)
    unfold J
    linarith
  have c : ((J 32).card:ℝ) ≤ 4*32 := by exact_mod_cast hp 32
  have d : ((J s).card:ℝ) ≤ 4*(s:ℝ) := by exact_mod_cast hp s
  have h := sum_le_sum bound
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at h
  change (∑ q ∈ I, mass q*f q) ≤ _
  change (∑ q ∈ I, (M q:ℝ)*f q) ≤ _ at hs
  linarith [sum_indicator_cap I (J 32) (show (0:ℝ) ≤ 16384 by norm_num),
    sum_indicator_cap I (J s) (show (0:ℝ) ≤ 5/4 by norm_num)]

/-- Compare all the level tests with a single signed sum over denominators.
The indices whose returns overshoot R lie in the final doubling. -/
lemma shared_bound (D f : ℕ → ℝ) (Q : ℕ → ℕ)
    {A R : ℕ} (hA : 0 < A)
    (hd : ∀ k, 0 ≤ D (Q k))
    (hr : ∀ k : ℕ, 0 < k → D (Q k) ≤ 1/(k:ℝ))
    (hbig : ∀ k, 1024 < k → 1 < Q k)
    (hAq : ∀ k, 1024 < k → k ≤ A → Q k ≤ R)
    (hf : ∀ i, f i ≤ 1) :
    let I := Ioc 1024 (2*A)
    let mass := fun q => (((I.filter (fun k => Q k = q)).card:ℝ)*D q)
    (∑ k ∈ I, D (Q k)*f (Q k)) ≤ (∑ q ∈ Ioc 1 R, mass q*f q) + 1 := by
  intro I mass
  let J := I.filter (fun k => Q k ≤ R)
  let g := fun q => D q*f q
  have fib : (∑ k ∈ J, g (Q k)) = ∑ q ∈ Ioc 1 R, mass q*f q := by
    have maps (k : ℕ) (hk : k ∈ J) : Q k ∈ Ioc 1 R :=
      mem_Ioc.mpr ⟨hbig k (mem_Ioc.mp (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun q hq => ?_
    have he : J.filter (fun k => Q k = q) = I.filter (fun k => Q k = q) := by
      ext k
      simp only [J,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,h.2.symm ▸ (mem_Ioc.mp hq).2⟩,h.2⟩⟩
    rw [he]
    calc
      _ = ∑ _k ∈ I.filter (fun k => Q k = q), g q := by
        exact sum_congr rfl fun k hk => congrArg g (mem_filter.mp hk).2
      _ = _ := by
        rw [sum_const,nsmul_eq_mul]
        unfold g mass
        ring
  have hedge : (∑ k ∈ I, if A < k then D (Q k) else 0) ≤ 1 := by
    rw [← sum_filter]
    apply le_trans _ (block_cap (fun k => D (Q k)) hr hA le_rfl)
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_Ioc.mpr ⟨(mem_filter.mp hk).2, (mem_Ioc.mp (mem_filter.mp hk).1).2⟩
    · exact fun k _ _ => hd k
  rw [← fib]
  refine le_trans ?_ (add_le_add le_rfl hedge)
  unfold J
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk' := (mem_Ioc.mp hk).1
  have dp := hd k
  by_cases inside : Q k ≤ R
  · rw [if_pos inside]
    unfold g
    split <;> linarith
  · have h : A < k := lt_of_not_ge fun ht => inside (hAq k hk' ht)
    rw [if_neg inside,if_pos h,zero_add]
    exact mul_le_of_le_one_right dp (hf _)

lemma overhead {s m : ℕ} (hs : 1000000 ≤ s) (hm : s ≤ 2*m+6) :
    161*(s:ℝ)/16384 + 128 + 1 ≤ (m:ℝ)/50 := by
  have l : (1000000:ℝ) ≤ s := by exact_mod_cast hs
  have h : (s:ℝ) ≤ 2*(m:ℝ)+6 := by exact_mod_cast hm
  linarith

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro htotal hpairs
  unfold OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1.H1
  intro a b u D Q hit Y B
  let F := fun q : ℕ => 200*(∑ i ∈ range q, if hit i then q-1-i else 0)
  let G := fun q : ℕ => (q-1)*⌊100*(q*a*b)⌋₊
  let M := fun q : ℕ => ((Ioc 0 16384).filter (fun r : ℕ =>
    ∀ i : ℕ, 0 < i → i < q → 16384*D q + r*D i ≤ 16384*D i)).card
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun i => max 0 (D i-D q) / D i) else (0:ℝ)
  have dn (i : ℕ) : 0 ≤ D i := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨hd,hQ,hbig,hl⟩ := return_geometry
  have hu (k : ℕ) (hk : 0 < k) : Q k ≤ k*k := by
    obtain ⟨q,hq,hup,⟨v,hv⟩,⟨t,ht⟩⟩ := joint a b k hk
    have hdq : D q < 1/(k:ℝ) := max_lt ((round_nearest _ v).trans_lt hv)
      ((round_nearest _ t).trans_lt ht)
    exact (le_of_not_gt fun h => hdq.not_ge ((hQ k hk).2.2 q hq h)).trans hup
  have hx := weights D dn
  have hw (q : ℕ) : 0 ≤ w q ∧ w q ≤ 1 := ⟨(hx q).1,(hx q).2.1⟩
  have hmin := weight_min D hd
  have mark_eq (q : ℕ) (hq : 1 < q) : M q = ⌊16384*w q⌋₊ := by
    obtain ⟨p,hp,hpq,hm⟩ := previous_min D hq
    exact marks (w:=w) (D:=D) hp hpq hd (hw q) (hx q).2.2.1 (hmin p q hp hpq hm)
  have packed (s : ℕ) : ((Ioc 1 (2^s)).filter (fun i => 0 < w i)).card ≤ 4*s := by
    have e := pack a b w (fun q => (hx q).2.2.2)
    simpa only [pow_zero,zero_add] using pack_many e 0 s
  obtain ⟨B₀,htotal⟩ := htotal
  obtain ⟨s,hs,hcnt⟩ := hpairs (2*B+6+1000000+B₀)
  have high : 1000000 ≤ s := by omega
  have hB₀ : B₀ ≤ s := by omega
  obtain ⟨m,hm,hlow,hcross,hscale⟩ := times Q hl hu (show 2*B+6 < s by omega)
  let R : ℕ := 2^s
  let A := 8*2^(m-1)
  have hkm : 8*2^m = 2*A := by
    have he : 2^m = 2^(m-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m by omega)]
    unfold A
    rw [he]
    ring
  have hA : 0 < A := by unfold A; positivity
  have hc : R < Q (2*A) := by rw [← hkm]; exact hcross
  have prior (k : ℕ) (hk : 1024 < k) (ha : k ≤ A) : Q k ≤ R :=
    (ordered_return (D:=D) (Q:=Q) hQ (by omega) ha).trans hlow
  have upper (q : ℕ) (hq : 1 < q) : 100*((q:ℝ)-1)*Y q ≤ (F q:ℝ)-G q :=
    score_upper hit (by unfold a; positivity : 0 ≤ a) (by unfold b; positivity : 0 ≤ b) hq
  let mass := fun q => ((((Ioc 1024 (2*A)).filter (fun k => Q k = q)).card:ℝ)*D q)
  have hbase : Q 65536 ≤ 2^32 := (hu 65536 (by decide)).trans (by norm_num)
  obtain ⟨X,hcap,hsym,hxy,hsize⟩ := hcnt
  have combined (i : ℕ) (hi : i ∈ Ioc 1 R) (j : ℕ) (hj : j ∈ Ioc 1 R)
      (hij : 0 < X i j) : Y i + Y j ≤ 0 :=
    scores_add (mem_Ioc.mp hi).1 (mem_Ioc.mp hj).1 (upper i (mem_Ioc.mp hi).1)
      (upper j (mem_Ioc.mp hj).1) (hxy i hi j hj hij)
  have a1 : (∑ q ∈ Ioc 1 R, (M q:ℝ)) ≤ 3700*(s:ℝ) := by
    have t : (∑ q ∈ Ioc 1 R, M q) ≤ 3700*s := htotal s hB₀
    exact_mod_cast t
  have a2 : 3544*(s:ℝ) ≤ ∑ i ∈ Ioc 1 R, ∑ j ∈ Ioc 1 R, (X i j:ℝ) := by
    exact_mod_cast hsize
  refine ⟨m,hm,?_⟩
  intro L I l _hl
  have hL : 0 < L l := by unfold L; positivity
  let f := fun q : ℕ => if L l*(1+|Y q|) ≤ |Y q|
    then (if Y q < 0 then (-1:ℝ) else 1) else 0
  have hf (q : ℕ) : |f q| ≤ 1 := by unfold f; split_ifs <;> norm_num
  have hf' (q : ℕ) : f q ≤ 1 := (le_abs_self _).trans (hf q)
  have left : (∑ i ∈ Ioc 1 R, (M i:ℝ)*f i) ≤ 156*(s:ℝ) := by
    have h := unused (Ioc 1 R) M X f hcap hsym
      (fun i hi j hj e => partners hL (combined i hi j hj e)) hf'
    linarith
  have bound : (∑ q ∈ Ioc 1 R, mass q*f q) ≤ 161*(s:ℝ)/16384 + 128 := by
    refine scaled_sum (s:=s) (mass:=mass) (w:=w) (M:=M) packed ?_ hf left
    intro q hq
    obtain ⟨hq1,hqr⟩ := mem_Ioc.mp hq
    exact fiber_marks (Q:=Q) (D:=D) (w:=w) (M:=M) hd hQ hmin hw mark_eq hbase
      (by positivity : 0 < 2*A) hq1 hqr (hqr.trans_lt hc)
  have h := shared_bound D f Q hA (fun _ => dn _)
    (fun k hk => (hQ k hk).2.1.le) hbig prior hf'
  have goal := h.trans ((add_le_add bound (le_refl 1)).trans (overhead high hscale))
  unfold I
  rw [hkm,sum_filter]
  refine le_trans (le_of_eq ?_) goal
  refine sum_congr rfl fun k _ => ?_
  unfold f
  split_ifs <;> ring

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H1_R1
