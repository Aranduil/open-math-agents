import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1

open Real Finset OMA.R_oeis_a346308_R2_H3_R1_H2_R1 OMA.R_oeis_a346308_R2_H3_R1
open scoped Classical

/-!
From threshold counts at first returns to a signed moment

Let Q(k) be the first simultaneous return of distance strictly below 1/k.
Let Y(q) be twice the triangular average of the common count, centered by q a b.
At 128 fixed levels we compare the mass D(Q(k)) at positive and negative
excursions of Y(Q(k)). The two directions can use unrelated prefix lengths.
No estimate for a moving window is required of either hypothesis.

The grid consists of the fifth roots of the midpoints of 128 equal parts of
[0,1]. Averaging its tests recovers the soft fifth power to within 1/256.
Each doubling interval of k carries mass at most one. At consecutive record
distances y > x the integer radii for the new record form [ceil(1/y),ceil(1/x)).
Their mass differs from the relative drop by at most x. The count identity and
the individual fractional part estimates make the total error at each late
complete record at most 1/4000. Packing controls the number of such errors.

If the required windows all failed on a tail, bounded jumps would force a
single orientation. Halving the prefix length repeatedly would then force
signed prefix drift greater than n/38 at every sufficiently large n.
The grid estimate at one late scale in that orientation contradicts this.

Uses the proved joint, obstruct, round_nearest, weights, pack, pack_many,
soft_unit, centered_count, triangular and frac_control of @MonMothma1ABY
in the two imported reductions. The hypotheses below remain open.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a346308.R2.H3.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a346308.R2.H3.R1.H2.R1.lean (via LTS Wiki)

/-- Cofinal prefixes with limited excess of positive returns at all fixed levels. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Y := fun q : ℕ => 2*(∑ i ∈ range q, (Nat.count hit i : ℝ)) / ((q:ℝ)-1) - q*a*b
  ∀ B : ℕ, ∃ m > B,
    let L := fun j : ℕ => (((j:ℝ)+1/2)/128) ^ ((5:ℝ)⁻¹)
    let I : Finset ℕ := Ioc 1024 (8*2^m)
    ∀ j ∈ range 128, (∑ k ∈ I.filter (fun k => L j * (1+|Y (Q k)|) ≤ |Y (Q k)|),
      (if Y (Q k) < 0 then -D (Q k) else D (Q k))) ≤ (m:ℝ)/50

/-- Cofinal prefixes with limited excess of negative returns at all fixed levels. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Y := fun q : ℕ => 2*(∑ i ∈ range q, (Nat.count hit i : ℝ)) / ((q:ℝ)-1) - q*a*b
  ∀ B : ℕ, ∃ m > B,
    let L := fun j : ℕ => (((j:ℝ)+1/2)/128) ^ ((5:ℝ)⁻¹)
    let I : Finset ℕ := Ioc 1024 (8*2^m)
    ∀ j ∈ range 128, (∑ k ∈ I.filter (fun k => L j * (1+|Y (Q k)|) ≤ |Y (Q k)|),
      (if Y (Q k) < 0 then D (Q k) else -D (Q k))) ≤ (m:ℝ)/50

lemma midpoints (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    |x - ((((range 128).filter (fun j : ℕ => ((j:ℝ)+1/2)/128 ≤ x)).card:ℝ)/128)| ≤ 1/256 := by
  let l := 128*x + 1/2
  have hl : 0 ≤ l := by unfold l; positivity
  have hl' := Nat.floor_le hl
  have hu' := Nat.lt_floor_add_one l
  have hn : ⌊l⌋₊ ≤ 128 := by
    have h : (⌊l⌋₊:ℝ) < 129 := by unfold l at *; linarith
    have : ⌊l⌋₊ < 129 := by exact_mod_cast h
    omega
  have e : (range 128).filter (fun j : ℕ => ((j:ℝ)+1/2)/128 ≤ x) = range ⌊l⌋₊ := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    constructor
    · rintro ⟨_,h⟩
      rw [← Nat.succ_le_iff,Nat.le_floor_iff hl,Nat.cast_succ]
      unfold l
      linarith
    · intro h
      have a := h.trans_le hn
      rw [← Nat.succ_le_iff,Nat.le_floor_iff hl,Nat.cast_succ] at h
      unfold l at h
      exact ⟨a,by linarith⟩
  rw [e,card_range,abs_le]
  unfold l at *
  constructor <;> linarith

lemma fixed_level (y : ℝ) :
    let L := fun j : ℕ => (((j:ℝ)+1/2)/128) ^ ((5:ℝ)⁻¹)
    let J := (range 128).filter (fun j : ℕ => L j * (1+|y|) ≤ |y|)
    |(|y|/(1+|y|))^5 - (J.card:ℝ)/128| ≤ 1/256 := by
  intro L J
  have e : J = (range 128).filter (fun j : ℕ => ((j:ℝ)+1/2)/128 ≤ (|y|/(1+|y|))^5) := by
    refine filter_congr fun j _ => ?_
    have h : (L j)^5 = ((j:ℝ)+1/2)/128 := by
      have t := Real.rpow_inv_natCast_pow (show (0:ℝ) ≤ ((j:ℝ)+1/2)/128 by positivity)
        (show (5:ℕ) ≠ 0 by decide)
      simpa only [L,Nat.cast_ofNat] using t
    rw [← le_div_iff₀ (by positivity),← h]
    exact (pow_le_pow_iff_left₀ (by unfold L; positivity) (by positivity) (by decide)).symm
  rw [e]
  exact midpoints _ (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)))

lemma sum_dyadic (d : ℕ → ℝ) (hu : ∀ k, 0 < k → d k ≤ 1/(k:ℝ)) (n : ℕ) :
    (∑ k ∈ Ioc 1 (2^n), d k) ≤ (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a : ℕ := 2^n
    have ha : 0 < a := by unfold a; positivity
    have e : (2:ℕ)^(n+1) = 2*a := by rw [pow_succ,mul_comm]
    have b : (∑ k ∈ Ioc a (2*a), d k) ≤ 1 := by
      have point (k : ℕ) (hk : k ∈ Ioc a (2*a)) : d k ≤ 1/(a:ℝ) := by
        have h := (mem_Ioc.mp hk).1
        exact (hu k (ha.trans h)).trans
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.le))
      apply (sum_le_sum point).trans
      rw [sum_const,Nat.card_Ioc,show 2*a-a=a by omega,nsmul_eq_mul]
      apply le_of_eq
      field_simp
    rw [e,← Ioc_union_Ioc_eq_Ioc (show 1 ≤ a from ha) (show a ≤ 2*a by omega),
      sum_union (by
        refine disjoint_left.mpr fun i hi hj => ?_
        exact (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2),Nat.cast_succ]
    exact add_le_add ih b

lemma radius_sum (d : ℕ → ℝ) (hd : ∀ k, 0 < k → 0 ≤ d k)
    (hu : ∀ k, 0 < k → d k ≤ 1/(k:ℝ)) (m : ℕ) :
    (∑ k ∈ Ioc 1024 (8*2^m), d k) ≤ (m:ℝ)+3 := by
  have h := sum_dyadic d hu (3+m)
  rw [pow_add, show (2:ℕ)^3=8 by decide, Nat.cast_add, Nat.cast_ofNat, add_comm (3:ℝ)] at h
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨by omega,up⟩
  · intro i hi _
    exact hd i (lt_trans (by decide) (mem_Ioc.mp hi).1)

lemma fixed_point_estimate (y d s : ℝ) (hd : 0 ≤ d) (hs : s = 1 ∨ s = -1) :
    let L := fun j : ℕ => (((j:ℝ)+1/2)/128) ^ ((5:ℝ)⁻¹)
    let c := s * (if y < 0 then -d else d)
    s*(d*(y/(1+|y|))^5) ≤
      (∑ j ∈ range 128, if L j * (1+|y|) ≤ |y| then c else 0)/128 + d/256 := by
  intro L c
  let J := (range 128).filter (fun j => L j * (1+|y|) ≤ |y|)
  have approx : |(|y|/(1+|y|))^5 - (J.card:ℝ)/128| ≤ 1/256 := fixed_level y
  have hc : |c| = d := by
    unfold c
    rw [abs_mul,show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
    split <;> simp [abs_of_nonneg hd]
  have e : s*(d*(y/(1+|y|))^5) = c*(|y|/(1+|y|))^5 := by
    unfold c
    split
    · rename_i h
      rw [abs_of_neg h]
      ring
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have h := mul_le_mul_of_nonneg_left approx hd
  rw [← hc,← abs_mul] at h
  rw [hc] at h
  rw [e,← sum_filter,sum_const,nsmul_eq_mul]
  change c*(|y|/(1+|y|))^5 ≤ ((J.card:ℝ)*c)/128 + d/256
  linarith [(abs_le.mp h).2]

lemma grid_transfer (y d : ℕ → ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hd : ∀ k, 0 < k → 0 ≤ d k) (hu : ∀ k, 0 < k → d k ≤ 1/(k:ℝ)) (m : ℕ) :
    let L := fun j : ℕ => (((j:ℝ)+1/2)/128) ^ ((5:ℝ)⁻¹)
    let I : Finset ℕ := Ioc 1024 (8*2^m)
    (∀ j ∈ range 128, (∑ k ∈ I.filter (fun k => L j * (1+|y k|) ≤ |y k|),
      s * (if y k < 0 then -d k else d k)) ≤ (m:ℝ)/50) →
    (∑ k ∈ I, s * (d k * (y k / (1+|y k|))^5)) ≤ (m:ℝ)/50 + ((m:ℝ)+3)/256 := by
  intro L I tails
  let c := fun k => s * (if y k < 0 then -d k else d k)
  have pt (k : ℕ) (hk : k ∈ I) : s * (d k * (y k / (1+|y k|))^5) ≤
      (∑ j ∈ range 128, if L j * (1+|y k|) ≤ |y k| then c k else 0)/128 + d k/256 :=
    fixed_point_estimate (y k) (d k) s (hd k (lt_trans (by decide) (mem_Ioc.mp hk).1)) hs
  apply (sum_le_sum pt).trans
  rw [sum_add_distrib,← sum_div,← sum_div,sum_comm]
  apply add_le_add _ (div_le_div_of_nonneg_right (radius_sum d hd hu m) (by norm_num))
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
  have h (j : ℕ) (hj : j ∈ range 128) :
      (∑ k ∈ I, if L j * (1+|y k|) ≤ |y k| then c k else 0) ≤ (m:ℝ)/50 := by
    rw [← sum_filter]
    exact tails j hj
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  norm_num
  linarith

lemma soft_diff (x y : ℝ) :
    |x/(1+|x|) - y/(1+|y|)| ≤ 2 * |x-y| := by
  have hx : 0 < 1+|x| := by positivity
  have hy : 0 < 1+|y| := by positivity
  rw [div_sub_div _ _ hx.ne' hy.ne',abs_div,abs_of_pos (mul_pos hx hy),
    div_le_iff₀ (mul_pos hx hy)]
  rw [show x*(1+|y|)-(1+|x|)*y = (x-y)*(1+|y|) + y*(|y|-|x|) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hy]
  have h := abs_abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h
  have h' := mul_le_mul_of_nonneg_left h (abs_nonneg y)
  have h'' := mul_nonneg (abs_nonneg (x-y)) (mul_nonneg (abs_nonneg x) hy.le)
  linarith [abs_nonneg (x-y)]

lemma small_power {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |x^n - y^n| ≤ (n:ℝ)*|x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x - y^n*y = (x^n-y^n)*x + y^n*(x-y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,Nat.cast_succ]
    have a := mul_le_of_le_one_right (abs_nonneg (x^n-y^n)) hx
    have b := mul_le_of_le_one_left (abs_nonneg (x-y)) (show |y|^n ≤ 1 from pow_le_one₀ (abs_nonneg y) hy)
    linarith

lemma count_error {x y w z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hw : 0 ≤ w) (hu : w ≤ 1) (h : |x-y| ≤ 2*(1/50000))
    (hz : |w-z| ≤ 1/(16*1000^2)) :
    |w*x^5 - z*y^5| ≤ 1/4000 := by
  rw [show w*x^5 - z*y^5 = w*(x^5-y^5) + (w-z)*y^5 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_pow]
  have e := small_power hx hy 5
  norm_num at e
  have a := mul_le_of_le_one_left (abs_nonneg (x^5-y^5)) hu
  have b := mul_le_of_le_one_right (abs_nonneg (w-z)) (show |y|^5 ≤ 1 from pow_le_one₀ (abs_nonneg y) hy)
  linarith

lemma ceil_err (x : ℝ) (hx : 0 < x) :
    1 ≤ (⌈1/x⌉₊:ℝ) * x ∧ (⌈1/x⌉₊:ℝ)*x < 1+x := by
  have h := Nat.le_ceil (1/x)
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 1/x by positivity)
  refine ⟨(div_le_iff₀ hx).mp h,?_⟩
  have hh := mul_lt_mul_of_pos_right hu hx
  rwa [add_mul,one_mul,div_mul_cancel₀ _ hx.ne'] at hh

lemma ceil_mass {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    |(y-x)/y - ((Ico ⌈1/y⌉₊ ⌈1/x⌉₊).card : ℝ) * x| ≤ x := by
  have hy := hx.trans hxy
  have hab : ⌈1/y⌉₊ ≤ ⌈1/x⌉₊ := Nat.ceil_mono (one_div_le_one_div_of_le hx hxy.le)
  rw [Nat.card_Ico,Nat.cast_sub hab]
  have a := ceil_err x hx
  have b := ceil_err y hy
  have e : 1 - x/y = (y-x)/y := by field_simp
  have hl : x/y ≤ (⌈1/y⌉₊:ℝ)*x := (div_le_iff₀ hy).mpr
    (by linarith [mul_le_mul_of_nonneg_right b.1 hx.le])
  have hu : (⌈1/y⌉₊:ℝ)*x ≤ x/y+x := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hy]
    linarith [mul_le_mul_of_nonneg_right b.2.le hx.le]
  rw [← e, abs_le]
  constructor <;> linarith

lemma weight_min (D : ℕ → ℝ) (hd : ∀ i, 0 < i → 0 < D i) :
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  ∀ p q : ℕ, 0 < p → p < q → (∀ j, 0 < j → j < q → D p ≤ D j) →
    w q = max 0 (D p - D q) / D p := by
  intro w p q hp hpq hm
  have h : p ∈ Ico 1 q := mem_Ico.mpr ⟨hp,hpq⟩
  have hne : (Ico 1 q).Nonempty := ⟨p,h⟩
  unfold w
  rw [dif_pos hne]
  refine le_antisymm (inf'_le _ h) (le_inf' hne _ fun j hj => ?_)
  obtain ⟨hj,hjq⟩ := mem_Ico.mp hj
  have dp := hd p hp
  have dj := hd j hj
  have dq := hd q (hp.trans hpq)
  have hjp := hm j hj hjq
  by_cases lt : D p ≤ D q
  · rw [max_eq_left (sub_nonpos.mpr lt),zero_div]
    exact div_nonneg (le_max_left _ _) dj.le
  rw [max_eq_right (by linarith : 0 ≤ D p-D q),max_eq_right (by linarith : 0 ≤ D j-D q),
    div_le_div_iff₀ dp dj]
  linarith [mul_le_mul_of_nonneg_left hjp dq.le]

lemma first_iff {D : ℕ → ℝ} {Q : ℕ → ℕ}
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    {k q : ℕ} (hk : 0 < k) (hq : 0 < q) :
    Q k = q ↔ D q < 1/(k:ℝ) ∧ ∀ j, 0 < j → j < q → 1/(k:ℝ) ≤ D j := by
  obtain ⟨hi,h,h'⟩ := hQ k hk
  constructor
  · rintro rfl
    exact ⟨h,h'⟩
  · rintro ⟨hl,hu⟩
    exact le_antisymm (le_of_not_gt fun e => hl.not_ge (h' q hq e))
      (le_of_not_gt fun e => h.not_ge (hu _ hi e))

lemma ordered_return {D : ℕ → ℝ} {Q : ℕ → ℕ}
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : Q i ≤ Q j := by
  obtain ⟨hp,hd,_⟩ := hQ j (hi.trans_le h)
  exact le_of_not_gt fun he =>
    (hd.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h))).not_ge
      ((hQ i hi).2.2 (Q j) hp he)

lemma fiber_limit {D : ℕ → ℝ} {Q : ℕ → ℕ}
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (K q : ℕ) :
    ((((Ioc 1024 K).filter (fun i => Q i = q)).card:ℝ) * D q) ≤ 1 := by
  let J := (Ioc 1024 K).filter (fun i => Q i = q)
  change (J.card:ℝ)*D q ≤ 1
  rcases J.eq_empty_or_nonempty with e|he
  · simp [e]
  let k := J.max' he
  have hk : k ∈ J := J.max'_mem he
  obtain ⟨hmem,heq⟩ := mem_filter.mp hk
  have hp : 0 < k := lt_trans (by decide) (mem_Ioc.mp hmem).1
  have bord : J.card ≤ k := by
    have hsub : J ⊆ Ioc 0 k := by
      intro i hi
      exact mem_Ioc.mpr ⟨lt_trans (by decide) (mem_Ioc.mp (mem_filter.mp hi).1).1,
        le_max' _ i hi⟩
    simpa using card_le_card hsub
  have hlt := (hQ k hp).2.1
  rw [heq] at hlt
  have a : (J.card:ℝ) ≤ (k:ℝ) := by exact_mod_cast bord
  apply (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg J.card)).trans
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (show (0:ℝ)<k by exact_mod_cast hp),one_mul]
  exact a

lemma fiber_eq {D : ℕ → ℝ} {Q : ℕ → ℕ}
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    {K p q : ℕ} (hK : 0 < K) (hp : 0 < p) (hpq : p < q) (hql : q < Q K)
    (hx : 0 < D q) (hy : 0 < D p) (hl : D p < 1/1024)
    (hm : ∀ j, 0 < j → j < q → D p ≤ D j) :
    (Ioc 1024 K).filter (fun i => Q i = q) = Ico ⌈1/D p⌉₊ ⌈1/D q⌉₊ := by
  have hq := hp.trans hpq
  have hlo : (1024:ℝ) < 1/D p := (lt_div_iff₀ hy).mpr (by linarith)
  have hhi : 1/D q ≤ (K:ℝ) := by
    have h := (hQ K hK).2.2 q hq hql
    rw [div_le_iff₀ (by positivity)] at h
    exact (div_le_iff₀ hx).mpr (by linarith)
  ext i
  rw [mem_filter,mem_Ioc,mem_Ico,Nat.ceil_le,Nat.lt_ceil]
  constructor
  · rintro ⟨⟨hi,_⟩,e⟩
    have i0 : 0 < i := by omega
    have hr : (0:ℝ) < i := by positivity
    obtain ⟨hs,ht⟩ := (first_iff hQ i0 hq).mp e
    have h := ht p hp hpq
    rw [div_le_iff₀ hr] at h
    rw [lt_div_iff₀ hr] at hs
    rw [div_le_iff₀ hy,lt_div_iff₀ hx]
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    have hh : (1024:ℝ) < i := hlo.trans_le h1
    have lo : 1024 < i := by exact_mod_cast hh
    have hi : i ≤ K := by exact_mod_cast (h2.le.trans hhi)
    have i0 : 0 < i := by omega
    refine ⟨⟨lo,hi⟩,(first_iff hQ i0 hq).mpr ⟨?_,?_⟩⟩
    · rw [lt_div_iff₀ hx] at h2
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    · intro j hj hjq
      rw [div_le_iff₀ hy] at h1
      exact le_trans ((div_le_iff₀ (by positivity)).mpr (by linarith)) (hm j hj hjq)

lemma previous_min (D : ℕ → ℝ) {q : ℕ} (hq : 1 < q) :
    ∃ p, 0 < p ∧ p < q ∧ ∀ j, 0 < j → j < q → D p ≤ D j := by
  obtain ⟨p,hp,hm⟩ := exists_min_image (Ico 1 q) D ⟨1,mem_Ico.mpr ⟨le_rfl,hq⟩⟩
  exact ⟨p,(mem_Ico.mp hp).1,(mem_Ico.mp hp).2,
    fun j hj hjq => hm j (mem_Ico.mpr ⟨hj,hjq⟩)⟩

lemma off_record {D w : ℕ → ℝ} {Q : ℕ → ℕ} (hd : ∀ i, 0 < i → 0 < D i)
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hmin : ∀ p q : ℕ, 0 < p → p < q → (∀ j, 0 < j → j < q → D p ≤ D j) →
      w q = max 0 (D p - D q) / D p)
    {q : ℕ} (hq : 1 < q) (hw : ¬ 0 < w q) (K : ℕ) :
    ((Ioc 1024 K).filter (fun k => Q k = q)) = ∅ := by
  obtain ⟨p,hp,hl,hm⟩ := previous_min D hq
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have h := (first_iff hQ (lt_trans (by decide) (mem_Ioc.mp hi).1) (hp.trans hl)).mp he
  have hlt := h.1.trans_le (h.2 p hp hl)
  apply hw
  rw [hmin p q hp hl hm,max_eq_right (sub_nonneg.mpr hlt.le)]
  exact div_pos (sub_pos.mpr hlt) (hd p hp)

lemma late_error {D w v z : ℕ → ℝ} {Q : ℕ → ℕ}
    (hd : ∀ i, 0 < i → 0 < D i)
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hmin : ∀ p q : ℕ, 0 < p → p < q → (∀ j, 0 < j → j < q → D p ≤ D j) →
      w q = max 0 (D p - D q) / D p)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ i, |v i| ≤ 1) (hz : ∀ i, |z i| ≤ 1)
    (hprox : ∀ q : ℕ, 1000^2 < q → D q < 1/(16*1000^2) →
      |v q - z q| ≤ 2*(1/50000))
    {K q : ℕ} (hK : 0 < K) (hq : Q 16000000 + 1000^2 < q) (hl : q < Q K)
    (hp : 0 < w q) :
  let mass := fun q => (((Ioc 1024 K).filter (fun k => Q k = q)).card:ℝ) * D q
  |w q * v q ^ 5 - mass q * z q ^ 5| ≤ 1/4000 := by
  intro mass
  obtain ⟨p,hi,hj,hm⟩ := previous_min D (show 1 < q by omega)
  have h := hmin p q hi hj hm
  have hr : D q < D p := by
    by_contra! hn
    rw [h,max_eq_left (sub_nonpos.mpr hn),zero_div] at hp
    exact (lt_irrefl _) hp
  have hpre : D p < 1/(16*1000^2) := by
    obtain ⟨ht,hu,_⟩ := hQ 16000000 (by decide)
    apply lt_of_le_of_lt (hm _ ht (by omega))
    norm_num at hu ⊢
    exact hu
  have hq' := hr.trans hpre
  have hf := fiber_eq hQ hK hi hj hl (hd q (hi.trans hj)) (hd p hi)
    (hpre.trans (by norm_num)) hm
  apply count_error (hv q) (hz q) (hw q).1 (hw q).2 (hprox q (by omega) hq')
  unfold mass
  rw [hf,h,max_eq_right (sub_nonneg.mpr hr.le)]
  exact (ceil_mass (hd q (hi.trans hj)) hr).trans hq'.le

lemma sum_indicator_cap (I J : Finset ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i ∈ I, if i ∈ J then a else 0) ≤ (J.card:ℝ)*a := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : I.filter (fun i => i ∈ J) ⊆ J := fun _ hi => (mem_filter.mp hi).2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card h) ha

lemma two_bound {x y w r : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    |w*x^5 - r*y^5| ≤ 2 := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hw.1,abs_of_nonneg hr.1]
  have a := mul_le_one₀ hw.2 (by positivity) (show |x|^5 ≤ 1 from pow_le_one₀ (abs_nonneg _) hx)
  have b := mul_le_one₀ hr.2 (by positivity) (show |y|^5 ≤ 1 from pow_le_one₀ (abs_nonneg _) hy)
  linarith

set_option maxHeartbeats 850000 in
lemma total_error_bound {D w v z : ℕ → ℝ} {Q : ℕ → ℕ}
    (hd : ∀ i, 0 < i → 0 < D i)
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hmin : ∀ p q : ℕ, 0 < p → p < q → (∀ j, 0 < j → j < q → D p ≤ D j) →
      w q = max 0 (D p - D q) / D p)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ i, |v i| ≤ 1) (hz : ∀ i, |z i| ≤ 1)
    (hprox : ∀ q : ℕ, 1000^2 < q → D q < 1/(16*1000^2) →
      |v q - z q| ≤ 2*(1/50000))
    (hp : ∀ n : ℕ, ((Ioc 1 (2^n)).filter (fun i => 0 < w i)).card ≤ 4*n)
    {K n : ℕ} (hK : 0 < K) (hN : Q K ≤ 2^(n+1)) :
  let mass := fun q => (((Ioc 1024 K).filter (fun k => Q k = q)).card:ℝ) * D q
  let H : ℕ := Q 16000000 + 1000^2
  |(∑ q ∈ Ioc 1 (Q K), w q * v q ^ 5) - (∑ q ∈ Ioc 1 (Q K), mass q * z q ^ 5)| ≤
    (H:ℝ)*2 + 2 + 4*((n:ℝ)+1) * (1/4000) := by
  intro mass H
  let I := Ioc 1 (Q K)
  let J := (Ioc 1 (2^(n+1))).filter (fun q => 0 < w q)
  let A := Ioc 0 H
  let B : Finset ℕ := {Q K}
  have point (q : ℕ) (hi : q ∈ I) :
      |w q * v q ^ 5 - mass q * z q ^ 5| ≤
        ((if q ∈ A then 2 else 0) + (if q ∈ B then 2 else 0)) +
          (if q ∈ J then 1/4000 else 0) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have pos : 0 < q := by omega
    have hb : 0 ≤ mass q ∧ mass q ≤ 1 :=
      ⟨mul_nonneg (Nat.cast_nonneg _) (hd q pos).le, fiber_limit hQ K q⟩
    have h2 := two_bound (hv q) (hz q) (hw q) hb
    by_cases ha : q ∈ A
    · rw [if_pos ha]
      split_ifs <;> linarith
    by_cases he : q ∈ B
    · rw [if_pos he]
      split_ifs <;> linarith
    rw [if_neg ha,if_neg he,zero_add,zero_add]
    have hq : H < q := lt_of_not_ge fun h => ha (mem_Ioc.mpr ⟨pos,h⟩)
    have hq' : q < Q K := lt_of_le_of_ne hu fun h => he (mem_singleton.mpr h)
    by_cases hg : 0 < w q
    · have hj : q ∈ J := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans hN⟩,hg⟩
      rw [if_pos hj]
      exact late_error hd hQ hmin hw hv hz hprox hK hq hq' hg
    have hoff := off_record hd hQ hmin hl hg K
    have hzero : w q = 0 := le_antisymm (le_of_not_gt hg) (hw q).1
    have j0 : q ∉ J := fun h => hg (mem_filter.mp h).2
    rw [if_neg j0]
    unfold mass
    rw [hoff,card_empty,Nat.cast_zero,hzero,zero_mul,zero_mul,zero_mul,sub_zero,abs_zero]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum point).trans
  rw [sum_add_distrib,sum_add_distrib]
  have a := sum_indicator_cap I A (show (0:ℝ) ≤ 2 by norm_num)
  have b := sum_indicator_cap I B (show (0:ℝ) ≤ 2 by norm_num)
  have c := sum_indicator_cap I J (show (0:ℝ) ≤ 1/4000 by norm_num)
  have ha : A.card = H := by simp [A]
  have hb : B.card = 1 := by simp [B]
  have hc : (J.card:ℝ) ≤ 4*((n:ℝ)+1) := by exact_mod_cast hp (n+1)
  rw [ha] at a
  rw [hb,Nat.cast_one,one_mul] at b
  exact add_le_add (add_le_add a b) (c.trans (mul_le_mul_of_nonneg_right hc (by norm_num)))

lemma block_bound (w v : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hp : ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4)
    (A B : ℕ) (hab : B ≤ 2*A) :
    |∑ i ∈ Ioc A B, w i * v i ^ 5| ≤ 4 := by
  let J := (Ioc A B).filter (fun i => 0 < w i)
  have he : ∑ i ∈ Ioc A B, w i * v i ^ 5 = ∑ i ∈ J, w i * v i ^ 5 := by
    unfold J
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    · rename_i h
      rw [le_antisymm (le_of_not_gt h) (hw i).1,zero_mul]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have point (i : ℕ) (_ : i ∈ J) : |w i * v i ^ 5| ≤ 1 := by
    rw [abs_mul,abs_pow,abs_of_nonneg (hw i).1]
    exact mul_le_one₀ (hw i).2 (by positivity) (pow_le_one₀ (abs_nonneg _) (hv i))
  apply (sum_le_sum point).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  have sub : J ⊆ (Ioc A (2*A)).filter (fun i => 0 < w i) := by
    intro i hi
    obtain ⟨hm,hg⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2.trans hab⟩,hg⟩
  exact_mod_cast (card_le_card sub).trans (hp A)

lemma prefixes (f : ℕ → ℝ) (n m : ℕ) (h : n ≤ m) :
    (∑ i ∈ Ioc 1 (2^m), f i) - (∑ i ∈ Ioc 1 (2^n), f i) =
      ∑ i ∈ Ioc (2^n) (2^m), f i := by
  have h1 : 1 ≤ (2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
  have h2 : (2:ℕ)^n ≤ 2^m := by gcongr; norm_num
  rw [← Ioc_union_Ioc_eq_Ioc h1 h2, sum_union (by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2)]
  ring

lemma small_jump (P : ℕ → ℝ) (hp : ∀ n, |P (n+1) - P n| ≤ 4) (n : ℕ) :
    |(P ((n+1)+(n+1)) - P (n+1)) - (P (n+n) - P n)| ≤ 12 := by
  rw [show (n+1)+(n+1) = n+n+1+1 by omega]
  have a := abs_le.mp (hp n)
  have b := abs_le.mp (hp (n+n))
  have c := abs_le.mp (hp (n+n+1))
  rw [abs_le]
  constructor <;> linarith

lemma fixed_orientation (S : ℕ → ℝ) (B : ℕ)
    (jump : ∀ n, |S (n+1) - S n| ≤ 12)
    (bad : ∀ n > B, (n:ℝ) / 36 < |S n|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ n ≥ B+433, (n:ℝ)/36 < s * S n := by
  let m := B + 433
  have choose : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (m:ℝ)/36 < s * S m := by
    have h := bad m (by unfold m; omega)
    rcases le_total 0 (S m) with hp|hp
    · exact ⟨1,Or.inl rfl,by simpa [abs_of_nonneg hp] using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa [abs_of_nonpos hp] using h⟩
  obtain ⟨s,hs,h⟩ := choose
  refine ⟨s,hs,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    have hh : (433:ℝ) ≤ n := by exact_mod_cast (show 433 ≤ n by omega)
    have j := abs_le.mp (jump n)
    have b := bad (n+1) (by omega)
    rcases hs with rfl|rfl
    · rw [abs_of_pos (show 0 < S (n+1) by linarith)] at b
      simpa using b
    · rw [abs_of_neg (show S (n+1) < 0 by linarith)] at b
      simpa using b

lemma prefix_drift (P : ℕ → ℝ) (hp : ∀ n, |P (n+1) - P n| ≤ 4)
    (hz : P 0 = 0) (N : ℕ)
    (hg : ∀ n ≥ N, (n:ℝ)/36 < P (n+n) - P n) :
    ∃ B : ℕ, ∀ n > B, (n:ℝ)/38 < P n := by
  let M := N + 6000
  have rough (n : ℕ) : -4 * (n:ℝ) ≤ P n := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      push_cast
      linarith [(abs_le.mp (hp n)).1]
  have lower (n : ℕ) : (n:ℝ)/37 ≤ P n + 10 * M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 2*M
      · have hn : (n:ℝ) < 2*M := by exact_mod_cast h
        linarith [rough n, Nat.cast_nonneg (α:=ℝ) n]
      let k := n / 2
      have hk : M ≤ k := by unfold k; omega
      have hk' : (6000:ℝ) ≤ k := by
        exact_mod_cast (show 6000 ≤ k by unfold M at hk; omega)
      have hlt : k < n := by unfold M at h; unfold k; omega
      have h1 := ih k hlt
      have h2 := hg k (by unfold M at hk; omega)
      have h3 := (abs_le.mp (hp (k+k))).1
      have eq : n = k+k ∨ n = k+k+1 := by unfold k; omega
      rcases eq with eq|eq <;> rw [eq] <;> push_cast <;> linarith
  refine ⟨15000*M, fun n hn => ?_⟩
  have he : (15000:ℝ)*M < n := by exact_mod_cast hn
  linarith [lower n, Nat.cast_nonneg (α:=ℝ) M]

lemma small_windows (w v : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hp : ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4)
    (h : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ B : ℕ, ∃ n > B,
      s * (∑ i ∈ Ioc 1 (2^n), w i * v i ^ 5) ≤ (n:ℝ)/38) :
    ∀ B : ℕ, ∃ n > B,
      |∑ i ∈ Ioc (2^n) (2^(n+n)), w i * v i ^ 5| ≤ (n:ℝ)/36 := by
  let f := fun i => w i * v i ^ 5
  let P := fun n : ℕ => ∑ i ∈ Ioc 1 (2^n), f i
  have hb (n : ℕ) : |P (n+1) - P n| ≤ 4 := by
    unfold P
    rw [prefixes f n (n+1) (by omega), pow_succ, mul_comm (2^n:ℕ) 2]
    exact block_bound w v hw hv hp _ _ le_rfl
  intro B
  by_contra! hbad
  have fail (n : ℕ) (hn : n > B) : (n:ℝ)/36 < |P (n+n) - P n| := by
    unfold P
    rw [prefixes f n (n+n) (by omega)]
    exact hbad n hn
  obtain ⟨s,hs,hg⟩ := fixed_orientation _ _ (small_jump P hb) fail
  have hb' (n : ℕ) : |s * P (n+1) - s * P n| ≤ 4 := by
    rw [← mul_sub, abs_mul, show |s| = 1 by rcases hs with rfl|rfl <;> norm_num, one_mul]
    exact hb n
  have hz : s * P 0 = 0 := by simp [P]
  obtain ⟨M,hM⟩ := prefix_drift (fun n => s * P n) hb' hz (B+433) (by
    intro n hn
    simpa only [mul_sub] using hg n hn)
  obtain ⟨n,hn,hle⟩ := h s hs M
  exact (hM n hn).not_ge hle

lemma by_radius {D : ℕ → ℝ} {Q : ℕ → ℕ}
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hbig : ∀ k, 1024 < k → 1 < Q k) (K : ℕ) (z : ℕ → ℝ) :
  let mass := fun q => (((Ioc 1024 K).filter (fun k => Q k = q)).card:ℝ) * D q
  (∑ q ∈ Ioc 1 (Q K), mass q * z q ^ 5) =
    ∑ k ∈ Ioc 1024 K, D (Q k) * z (Q k) ^ 5 := by
  intro mass
  have h (i : ℕ) (hi : i ∈ Ioc 1024 K) : Q i ∈ Ioc 1 (Q K) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨hbig i hl,ordered_return hQ (by omega) hu⟩
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun q _ => ?_
  unfold mass
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

lemma partial_block (w v : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hp : ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4)
    {N n : ℕ} (hl : 2^n ≤ N) (hu : N ≤ 2^(n+1)) :
    |(∑ q ∈ Ioc 1 N, w q * v q ^ 5) - (∑ q ∈ Ioc 1 (2^n), w q * v q ^ 5)| ≤ 4 := by
  have h1 : 1 ≤ (2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
  rw [← Ioc_union_Ioc_eq_Ioc h1 hl, sum_union (by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2),add_sub_cancel_left]
  rw [pow_succ,mul_comm] at hu
  exact block_bound w v hw hv hp _ _ hu

lemma prefix_scalar {m n H x y z s : ℝ} (hs : s = 1 ∨ s = -1)
    (hm : 10000*(H+4) < m) (hh : 0 ≤ H) (hn : m ≤ n)
    (hx : |y-x| ≤ 4) (hy : |y-z| ≤ H*2 + 2 + 4*(n+1)*(1/4000))
    (hz : s*z ≤ m/50 + (m+3)/256) : s*x ≤ n/38 := by
  rw [abs_le] at hx hy
  rcases hs with rfl|rfl <;> linarith

set_option maxHeartbeats 850000 in
lemma from_tails {D w v Y : ℕ → ℝ} {Q : ℕ → ℕ}
    (hd : ∀ i, 0 < i → 0 < D i)
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hmin : ∀ p q : ℕ, 0 < p → p < q → (∀ j, 0 < j → j < q → D p ≤ D j) →
      w q = max 0 (D p - D q) / D p)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ i, |v i| ≤ 1)
    (hprox : ∀ q : ℕ, 1000^2 < q → D q < 1/(16*1000^2) →
      |v q - Y q/(1+|Y q|)| ≤ 2*(1/50000))
    (hp : ∀ n : ℕ, ((Ioc 1 (2^n)).filter (fun i => 0 < w i)).card ≤ 4*n)
    (hpack : ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4)
    (hbig : ∀ k, 1024 < k → 1 < Q k)
    (hlarge : ∀ m : ℕ, 2^m ≤ Q (8*2^m))
    (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ B : ℕ, ∃ m > B,
      let L := fun j : ℕ => (((j:ℝ)+1/2)/128) ^ ((5:ℝ)⁻¹)
      let I : Finset ℕ := Ioc 1024 (8*2^m)
      ∀ j ∈ range 128, (∑ k ∈ I.filter (fun k => L j * (1+|Y (Q k)|) ≤ |Y (Q k)|),
        s * (if Y (Q k) < 0 then -D (Q k) else D (Q k))) ≤ (m:ℝ)/50) :
    ∀ B : ℕ, ∃ n > B,
      |∑ i ∈ Ioc (2^n) (2^(n+n)), w i * v i ^ 5| ≤ (n:ℝ)/36 := by
  apply small_windows w v hw hv hpack
  intro s hs B
  let H : ℕ := Q 16000000 + 1000^2
  obtain ⟨m,hm,h⟩ := ht s hs (B + 10000*(H+4))
  let K := 8*2^m
  let n := Nat.log 2 (Q K)
  let z := fun q => Y q/(1+|Y q|)
  have hk : 0 < K := by unfold K; positivity
  have he : m ≤ n := Nat.le_log_of_pow_le (by decide) (hlarge m)
  have hu : Q K ≤ 2^(n+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hl : 2^n ≤ Q K := Nat.pow_log_le_self _ (hQ K hk).1.ne'
  have hz (i : ℕ) : |z i| ≤ 1 := by
    unfold z
    rw [abs_div,abs_of_pos (show 0 < 1+|Y i| by positivity),div_le_iff₀ (by positivity)]
    linarith
  have a := partial_block w v hw hv hpack hl hu
  have b := total_error_bound hd hQ hmin hw hv hz hprox hp hk hu
  dsimp only at b
  have eq := by_radius hQ hbig K z
  dsimp only at eq
  rw [eq] at b
  have c := grid_transfer (fun k => Y (Q k)) (fun k => D (Q k)) s hs
    (fun k hk => (hd _ (hQ k hk).1).le) (fun k hk => (hQ k hk).2.1.le) m h
  rw [← mul_sum] at c
  refine ⟨n,lt_of_lt_of_le ((Nat.le_add_right B _).trans_lt hm) he,
    prefix_scalar hs (H:=(H:ℝ)) ?_ (Nat.cast_nonneg H) ?_ a b c⟩
  · exact_mod_cast (show 10000*(H+4) < m from (Nat.le_add_left _ B).trans_lt hm)
  · exact_mod_cast he

lemma count_identity {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (q : ℕ) (hq : 1 < q) :
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Y := fun q : ℕ => 2*(∑ i ∈ range q, (Nat.count hit i : ℝ)) / ((q:ℝ)-1) - q*a*b
  ((q:ℝ)-1)*(W q - Y q) =
    a*(2*(∑ i ∈ range q, X b i)-((q:ℝ)-1)) +
    b*(2*(∑ i ∈ range q, X a i)-((q:ℝ)-1)) := by
  intro X d T W hit Y
  have hh (n : ℕ) : (Nat.count hit n : ℝ) =
      T n + n*a*b - a * X b n - b * X a n :=
    centered_count ha ha' hb hb' n
  have hq' : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hq)
  unfold W Y
  simp_rw [hh, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum]
  field_simp
  linear_combination -(a*b) * triangular q (by omega)

lemma count_near {q : ℕ} (hq : 1000^2 < q) :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Y := fun q : ℕ => 2*(∑ i ∈ range q, (Nat.count hit i : ℝ)) / ((q:ℝ)-1) - q*a*b
  D q < 1/(16*1000^2) → |W q - Y q| ≤ 1/50000 := by
  intro a b u D X d T W hit Y hd
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha' : a < 1 := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hb' : b < 1 := by
    unfold b
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hq1 : 1 < q := by omega
  have hp : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hq1)
  have ex : ∃ k : ℤ, |q*a-k| < 1/(16*1000^2) := ⟨⌊q*a+1/2⌋,(max_lt_iff.mp hd).1⟩
  have ey : ∃ k : ℤ, |q*b-k| < 1/(16*1000^2) := ⟨⌊q*b+1/2⌋,(max_lt_iff.mp hd).2⟩
  have hx : |2*(∑ i ∈ range q, X a i)-((q:ℝ)-1)| ≤ 9*(((q:ℝ)-1)/1000^2) := by
    have hi := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
    simpa [X,a] using frac_control (d:=2) (r:=1000) (q:=q) hi (by positivity)
      (by norm_num) (by decide) hq (by simpa [a] using ex)
  have hy : |2*(∑ i ∈ range q, X b i)-((q:ℝ)-1)| ≤ 9*(((q:ℝ)-1)/1000^2) := by
    have hi := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel)
    simpa [X,b] using frac_control (d:=3) (r:=1000) (q:=q) hi (by positivity)
      (by norm_num; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
      (by decide) hq (by simpa [b] using ey)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,count_identity ha ha' hb hb' q hq1]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb,abs_of_pos hp]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha'.le).trans hy)
    ((mul_le_of_le_one_left (abs_nonneg _) hb'.le).trans hx)).trans (by linarith)

lemma return_geometry :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}
  (∀ i, 0 < i → 0 < D i) ∧
  (∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
    ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j) ∧
  (∀ k, 1024 < k → 1 < Q k) ∧ ∀ m : ℕ, 2^m ≤ Q (8*2^m) := by
  intro a b u D Q
  have low (i r : ℕ) (hi : 0 < i) (hr : 0 < r) (h : D i < 2/(16*(r:ℝ))) : r < i := by
    have irr := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
    apply obstruct irr (by positivity) (by norm_num) hi hr (z:=⌊i*a+1/2⌋)
    have ht : |u a i| < 2/(16*(r:ℝ)) := (le_max_left _ _).trans_lt h
    simpa [a,u] using ht
  have hd (i : ℕ) (hi : 0 < i) : 0 < D i := by
    by_contra! h
    exact (lt_irrefl i) (low i i hi hi (lt_of_le_of_lt h (by positivity)))
  have hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j := by
    intro k hk
    obtain ⟨q,hq,_,⟨v,hv⟩,⟨t,ht⟩⟩ := joint a b k hk
    have h : D q < 1/(k:ℝ) := max_lt ((round_nearest _ v).trans_lt hv)
      ((round_nearest _ t).trans_lt ht)
    have hn : {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}.Nonempty := ⟨q,hq,h⟩
    have hh : 0 < Q k ∧ D (Q k) < 1/(k:ℝ) := Nat.sInf_mem hn
    refine ⟨hh.1,hh.2,?_⟩
    intro j hj hjq
    exact le_of_not_gt fun h => hjq.not_ge (Nat.sInf_le ⟨hj,h⟩)
  have large (m : ℕ) : 2^m ≤ Q (8*2^m) := by
    obtain ⟨hp,he,_⟩ := hQ (8*2^m) (by positivity)
    refine (low _ (2^m) hp (by positivity) ?_).le
    push_cast at he ⊢
    convert he using 1
    ring
  refine ⟨hd,hQ,?_,large⟩
  intro k hk
  exact lt_of_lt_of_le (show 1 < (2:ℕ)^1 by decide) ((large 1).trans
    (ordered_return hQ (by decide) (by omega)))

lemma flip_sign (x y : ℝ) :
    -(if x < 0 then -y else y) = (if x < 0 then y else -y) := by
  split <;> simp

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let w := fun q : ℕ => if h : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' h (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  let V := fun q => W q / (1+|W q|)
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Y := fun q : ℕ => 2*(∑ i ∈ range q, (Nat.count hit i : ℝ)) / ((q:ℝ)-1) - q*a*b
  obtain ⟨hd,hQ,hbig,hlarge⟩ := return_geometry
  have hn (i : ℕ) : 0 ≤ D i := (abs_nonneg _).trans (le_max_left _ _)
  have hw (i : ℕ) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨(weights D hn i).1,(weights D hn i).2.1⟩
  have hp : ∀ A : ℕ, ((Ioc A (2*A)).filter (fun i => 0 < w i)).card ≤ 4 :=
    pack a b w (fun i => (weights D hn i).2.2.2)
  have hp' (n : ℕ) : ((Ioc 1 (2^n)).filter (fun i => 0 < w i)).card ≤ 4*n := by
    simpa only [pow_zero,zero_add] using pack_many hp 0 n
  have prox (q : ℕ) (hq : 1000^2 < q) (he : D q < 1/(16*1000^2)) :
      |V q - Y q/(1+|Y q|)| ≤ 2*(1/50000) :=
    (soft_diff (W q) (Y q)).trans (mul_le_mul_of_nonneg_left (count_near hq he) (by norm_num))
  refine from_tails (D:=D) (Q:=Q) (w:=w) (v:=V) (Y:=Y) hd hQ (weight_min D hd)
    hw (fun i => soft_unit (W i)) prox hp' hp hbig hlarge ?_
  intro s hs B
  rcases hs with rfl|rfl
  · obtain ⟨m,hm,h⟩ := h1 B
    refine ⟨m,hm,?_⟩
    dsimp only
    simp only [one_mul]
    exact h
  · obtain ⟨m,hm,h⟩ := h2 B
    refine ⟨m,hm,?_⟩
    dsimp only
    simp only [neg_one_mul, flip_sign]
    exact h

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1
