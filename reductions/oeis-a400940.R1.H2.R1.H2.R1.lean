import OMAReductions.R_oeis_a400940_R1_H2_R1

-- Reduction oeis-a400940.R1.H2.R1.H2.R1 of step oeis-a400940.R1.H2.R1.H2
-- Credit: @GTXFerrari

/-!
# A single dyadic column suffices for the signed proposal estimate

Source: Zlatko Damijanić, https://oeis.org/A400939 and
https://oeis.org/A400940. This uses the identity binary_count proved
in the parent reduction by @Ethant35.

We count proposals, with their multiplicities. odd_column_iff removes the
simultaneous quantification over all large widths and all tails. It is
an unconditional characterization of this step, with no hypothesis about
the frequency of falls. A shifted comparison of populations handles the
widths, and a finite pigeonhole argument extracts one fixed multiplier.

The two remaining estimates use smooth weights without testing for an exact
match. H1 asks for enough proximity to the first sixteen multiples.
H2 asks for concentration of that weight. Neither estimate is proved here.
-/

namespace OMA.R_oeis_a400940_R1_H2_R1_H2_R1

open OMA.S_oeis_a400940 Finset Filter

/-- The first moment of the proximity weights captures a positive share
of the baseline population along arbitrarily long prefixes. -/
def H1 : Prop :=
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
  let W := fun t i : ℕ => 1 / (1 + 2 * (Nat.dist (y i) t : ℝ)^2)
  let A := fun r N : ℕ => ∑ b ∈ range N, ∑ u ∈ range 16,
    ∑ i ∈ range ((u+1)*2^(b+1)), W ((u+1)*2^(b+1)) i ^ r
  ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, ∃ N ≥ R,
    c * (∑ b ∈ range N, M 1 b) ≤ A 1 N

/-- A gap above one third in the ratio of second to first moments,
allowing a bounded initial error. -/
def H2 : Prop :=
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  let W := fun t i : ℕ => 1 / (1 + 2 * (Nat.dist (y i) t : ℝ)^2)
  let A := fun r N : ℕ => ∑ b ∈ range N, ∑ u ∈ range 16,
    ∑ i ∈ range ((u+1)*2^(b+1)), W ((u+1)*2^(b+1)) i ^ r
  ∃ ε C : ℝ, 0 < ε ∧ ∀ N : ℕ, (1+ε) * A 1 N ≤ C + 3 * A 2 N

lemma pop_mono (y : ℕ → ℕ) {x z : ℕ} (h : x ≤ z) :
    ((range x).filter fun i => y i ≤ x).card ≤
    ((range z).filter fun i => y i ≤ z).card := by
  apply card_le_card
  intro i hi
  obtain ⟨hr,hy⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le h),hy.trans h⟩

lemma baseline_le (y : ℕ → ℕ) (b : ℕ) :
  let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
  M 1 b ≤ 1 := by
  intro S M
  have h : (S 1 b).card ≤ 2^(b+1) := by
    simpa [S] using (card_filter_le (range (1*2^(b+1))) (fun i => y i ≤ 1*2^(b+1)))
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(b+1))).mpr
  rw [one_mul]
  exact_mod_cast h

/-- Shifting the baseline by k rows costs at most k in baseline units. -/
lemma scale_bound (y : ℕ → ℕ) (p k N : ℕ) (hp : p ≤ 2^k) :
  let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
  (∑ b ∈ range N, M p b) ≤ (2:ℝ)^k * ((∑ b ∈ range N, M 1 b) + k) := by
  intro S M
  have row (b : ℕ) : M p b ≤ (2:ℝ)^k * M 1 (k+b) := by
    have l : p*2^(b+1) ≤ 1*2^(k+b+1) := by
      rw [one_mul, add_assoc, pow_add 2 k (b+1)]
      exact Nat.mul_le_mul_right _ hp
    have hc : ((S p b).card : ℝ) ≤ (S 1 (k+b)).card := by
      exact_mod_cast pop_mono y l
    unfold M
    rw [add_assoc k b 1, pow_add (2:ℝ) k (b+1), ← mul_div_assoc,
      mul_div_mul_left _ _ (by positivity : (2:ℝ)^k ≠ 0)]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have small (b : ℕ) : M 1 b ≤ 1 := baseline_le y b
  have hs : (∑ b ∈ range N, M 1 (k+b)) ≤ (∑ b ∈ range N, M 1 b) + k := by
    have lo : 0 ≤ ∑ b ∈ range k, M 1 b :=
      sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hi : (∑ b ∈ range k, M 1 (N+b)) ≤ (k : ℝ) := by
      simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using
        sum_le_sum (s := range k) (f := fun b => M 1 (N+b)) (g := fun _ => 1)
          (fun b _ => small (N+b))
    have eq := sum_range_add (M 1) k N
    rw [add_comm k N, sum_range_add] at eq
    linarith
  calc
    _ ≤ ∑ b ∈ range N, (2:ℝ)^k * M 1 (k+b) := sum_le_sum fun b _ => row b
    _ = (2:ℝ)^k * ∑ b ∈ range N, M 1 (k+b) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- An exact, disjoint decomposition into columns at each scale.
The strict growth condition makes the shorter index bounds valid. -/
lemma columns (y : ℕ → ℕ) (hy : ∀ i, i < y i) (p b : ℕ) :
  let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let T := fun p b : ℕ => (((S p b).filter fun i => 2^(b+1) ∣ y i).card : ℝ)
  let U := fun u b : ℕ =>
    (((range (u*2^(b+1))).filter fun i => y i = u*2^(b+1)).card : ℝ)
  T p b = ∑ j ∈ range p, U (j+1) b := by
  intro S T U
  let q := 2^(b+1)
  let V (j : ℕ) := (range ((j+1)*q)).filter fun i => y i = (j+1)*q
  have hq : 0 < q := by unfold q; positivity
  have block : (S p b).filter (fun i => 2^(b+1) ∣ y i) =
      (range p).biUnion V := by
    ext i
    constructor
    · intro hi
      obtain ⟨hs,hd⟩ := mem_filter.mp hi
      obtain ⟨_,hle⟩ := mem_filter.mp hs
      obtain ⟨a,ha⟩ := hd
      rw [mul_comm] at ha
      have ha0 : 0 < a := Nat.pos_of_ne_zero (by
        intro e
        have := hy i
        rw [e,zero_mul] at ha
        omega)
      have hap := Nat.le_of_mul_le_mul_right (ha ▸ hle : a*q ≤ p*q) hq
      refine mem_biUnion.mpr ⟨a-1,mem_range.mpr (by omega),?_⟩
      unfold V
      rw [Nat.sub_add_cancel ha0]
      exact mem_filter.mpr ⟨mem_range.mpr ((hy i).trans_eq ha), ha⟩
    · intro hi
      obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hi
      obtain ⟨_,he⟩ := mem_filter.mp hv
      have le := he.le.trans (Nat.mul_le_mul_right q (show j+1 ≤ p from mem_range.mp hj))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((hy i).trans_le le),le⟩,
        he ▸ dvd_mul_left q (j+1)⟩
  have disj : (↑(range p) : Set ℕ).PairwiseDisjoint V := by
    intro j _ k _ ne
    apply disjoint_left.mpr
    intro i hj hk
    have eq := (mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2
    exact ne (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hq eq))
  unfold T U
  rw [block, card_biUnion disj, Nat.cast_sum]

/-- A lower estimate on arbitrarily long prefixes of a sum of finitely
many counts can be assigned to one fixed summand. -/
lemma choose_column (M : ℕ → ℝ) (U : ℕ → ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    {c C : ℝ} (hc : 0 < c)
    (h : ∀ R : ℕ, ∃ N ≥ R, c * M N ≤ C + ∑ j ∈ range p, U (j+1) N) :
    ∃ u : ℕ, 0 < u ∧ ∃ d D : ℝ, 0 < d ∧ ∀ R : ℕ, ∃ N ≥ R, d * M N ≤ D + U u N := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  by_contra! hn
  have bad : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range p, C + p * U (j+1) N < c * M N := by
    rw [Finset.eventually_all]
    intro j _
    obtain ⟨R,hR⟩ := hn (j+1) (by omega) (c/p) (C/p) (by positivity)
    filter_upwards [eventually_ge_atTop R] with N hN
    have t := (mul_lt_mul_of_pos_left (hR N hN) hp')
    field_simp at t
    linarith
  obtain ⟨R,hR⟩ := eventually_atTop.1 bad
  obtain ⟨N,hN,good⟩ := h R
  have s := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hp.ne') (hR N hN)
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_range,
    nsmul_eq_mul, nsmul_eq_mul] at s
  linarith only [s, mul_le_mul_of_nonneg_left good hp'.le]

/-- Arbitrarily large widths and arbitrary initial rows collapse to
one fixed width on prefixes, still with a bounded additive error. -/
theorem width_iff :
    OMA.R_oeis_a400940_R1_H2_R1.H2 ↔
    (let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
    let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
    let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
    let T := fun p b : ℕ => (((S p b).filter fun i => 2^(b+1) ∣ y i).card : ℝ)
    ∃ P : ℕ, 0 < P ∧ ∃ c C : ℝ, 0 < c ∧ ∀ R : ℕ, ∃ N ≥ R,
      c * (∑ b ∈ range N, M 1 b) ≤ C + ∑ b ∈ range N, T P b) := by
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
  let T := fun p b : ℕ => (((S p b).filter fun i => 2^(b+1) ∣ y i).card : ℝ)
  let D := fun p b : ℕ => (∑ j ∈ range (b+1), (2:ℝ)^j *
    ∑ i ∈ S p b with 2^j ∣ y i, (-1:ℝ)^(y i / 2^j)) / 2^(b+1)
  have balance (p B N : ℕ) :
      (∑ b ∈ Ico B N, T p b) =
        (∑ b ∈ Ico B N, M p b) + ∑ b ∈ Ico B N, D p b := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ =>
      OMA.R_oeis_a400940_R1_H2_R1.binary_count (S p b) y (b+1)
  constructor
  · rintro ⟨L,h⟩
    let p := L+1
    obtain ⟨a,C,ha,good⟩ := h p (Nat.le_succ _) 0
    refine ⟨p,Nat.succ_pos L,1-a,C,sub_pos.mpr ha,?_⟩
    intro R
    obtain ⟨N,hN,hn⟩ := good R
    refine ⟨N,hN,?_⟩
    change 0 - (∑ b ∈ Ico 0 N, D p b) ≤ C + a * ∑ b ∈ Ico 0 N, M p b at hn
    have eq := balance p 0 N
    rw [Nat.Ico_zero_eq_range] at eq hn
    have le : (∑ b ∈ range N, M 1 b) ≤ ∑ b ∈ range N, M p b := by
      refine sum_le_sum fun b _ => div_le_div_of_nonneg_right ?_ (by positivity)
      exact Nat.cast_le.mpr (pop_mono y (Nat.mul_le_mul_right _ (by unfold p; omega)))
    change (1-a) * (∑ b ∈ range N, M 1 b) ≤ C + ∑ b ∈ range N, T p b
    linarith only [hn,eq,mul_le_mul_of_nonneg_left le (sub_pos.mpr ha).le]
  · rintro ⟨P,hP,c,C,hc,good⟩
    refine ⟨P,?_⟩
    intro p hp B
    let d := c / 2^p
    have hd : 0 < d := by unfold d; positivity
    let F := ∑ b ∈ range B, T p b
    refine ⟨1-d,C+c*p+F,by linarith,?_⟩
    intro R
    obtain ⟨N,hN,hn⟩ := good (max B R)
    have hb : B ≤ N := by omega
    refine ⟨N,by omega,?_⟩
    change 0 - (∑ b ∈ Ico B N, D p b) ≤ C+c*p+F+(1-d) * ∑ b ∈ Ico B N, M p b
    change c * (∑ b ∈ range N, M 1 b) ≤ C + ∑ b ∈ range N, T P b at hn
    have le : (∑ b ∈ range N, T P b) ≤ ∑ b ∈ range N, T p b := by
      refine sum_le_sum fun b _ => Nat.cast_le.mpr (card_le_card ?_)
      intro i hi
      obtain ⟨h,hd⟩ := mem_filter.mp hi
      obtain ⟨hr,hy⟩ := mem_filter.mp h
      have ht := Nat.mul_le_mul_right (2^(b+1)) hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le ht),
        hy.trans ht⟩, hd⟩
    have scaled : d * (∑ b ∈ Ico B N, M p b) ≤ c * ((∑ b ∈ range N, M 1 b) + p) := by
      have r : (∑ b ∈ Ico B N, M p b) ≤ ∑ b ∈ range N, M p b :=
        sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
          fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
      have t := mul_le_mul_of_nonneg_left (r.trans
        (scale_bound y p p N (Nat.lt_two_pow_self (n := p)).le)) hd.le
      rwa [← mul_assoc, show d * 2^p = c from div_mul_cancel₀ _ (by positivity)] at t
    have s : (∑ b ∈ range N, T p b) = F + ∑ b ∈ Ico B N, T p b :=
      (sum_range_add_sum_Ico (T p) hb).symm
    linarith only [s,hn,le,scaled,balance p B N]

lemma proposal_large (i : ℕ) :
    i < (history (2*i+1)).headD 1 + (2*i+3) := by omega

/-- Necessary and sufficient. One fixed multiplier may depend on the
walk, but not on the prefix. There is no requirement that every column
is reached. If the baseline mass is bounded the criterion is automatic. -/
theorem column_iff :
    OMA.R_oeis_a400940_R1_H2_R1.H2 ↔
    (let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
    let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
    let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
    let U := fun u b : ℕ =>
      (((range (u*2^(b+1))).filter fun i => y i = u*2^(b+1)).card : ℝ)
    ∃ u : ℕ, 0 < u ∧ ∃ c C : ℝ, 0 < c ∧ ∀ R : ℕ, ∃ N ≥ R,
      c * (∑ b ∈ range N, M 1 b) ≤ C + ∑ b ∈ range N, U u b) := by
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
  let T := fun p b : ℕ => (((S p b).filter fun i => 2^(b+1) ∣ y i).card : ℝ)
  let U := fun u b : ℕ =>
    (((range (u*2^(b+1))).filter fun i => y i = u*2^(b+1)).card : ℝ)
  rw [width_iff]
  constructor
  · rintro ⟨p,hp,c,C,hc,good⟩
    refine choose_column (fun N => ∑ b ∈ range N, M 1 b)
      (fun u N => ∑ b ∈ range N, U u b) hp (C := C) hc ?_
    intro R
    obtain ⟨N,hN,hn⟩ := good R
    refine ⟨N,hN,?_⟩
    rw [sum_comm]
    apply le_trans hn
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun b _ => columns y proposal_large p b
  · rintro ⟨u,hu,c,C,hc,good⟩
    refine ⟨u,hu,c,C,hc,?_⟩
    intro R
    obtain ⟨N,hN,hn⟩ := good R
    refine ⟨N,hN,hn.trans (add_le_add_right ?_ C)⟩
    apply sum_le_sum
    intro b _
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,he.le⟩,he ▸ dvd_mul_left _ _⟩

/-- Moving a power of two from the multiplier into the row number
only adds finitely many initial rows. -/
lemma odd_shift (M : ℕ → ℝ) (U : ℕ → ℕ → ℝ)
    (small : ∀ b, M b ≤ 1) (pos : ∀ u b, 0 ≤ U u b)
    (shift : ∀ k m b : ℕ, U (2^k*m) b = U m (k+b))
    {u : ℕ} (hu : 0 < u) {c C : ℝ}
    (hc : 0 < c) (good : ∀ R : ℕ, ∃ N ≥ R,
      c * (∑ b ∈ range N, M b) ≤ C + ∑ b ∈ range N, U u b) :
    ∃ m : ℕ, Odd m ∧ ∃ D : ℝ, ∀ R : ℕ, ∃ N ≥ R,
      c * (∑ b ∈ range N, M b) ≤ D + ∑ b ∈ range N, U m b := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hu.ne'
  refine ⟨m,hm,C+c*k,?_⟩
  intro R
  obtain ⟨N,hN,hn⟩ := good R
  refine ⟨k+N,by omega,?_⟩
  have hi : (∑ b ∈ range k, M (N+b)) ≤ (k : ℝ) := by
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := range k) (f := fun b => M (N+b)) (g := fun _ => 1)
        (fun b _ => small (N+b))
  have le : (∑ b ∈ range (k+N), M b) ≤ (∑ b ∈ range N, M b) + k := by
    rw [add_comm k N, sum_range_add]
    exact add_le_add_right hi _
  have lo : 0 ≤ ∑ b ∈ range k, U m b := sum_nonneg fun b _ => pos m b
  simp_rw [shift] at hn
  rw [sum_range_add (U m)]
  linarith only [mul_le_mul_of_nonneg_left le hc.le,lo,hn]

/-- The step is equivalent to positive relative frequency on a single
fixed odd column, measured against the dyadic population at width one.
If this population stays bounded, the first proposal 6 suffices. -/
theorem odd_column_iff :
    OMA.R_oeis_a400940_R1_H2_R1.H2 ↔
    (let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
    let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
    let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
    let U := fun u b : ℕ =>
      (((range (u*2^(b+1))).filter fun i => y i = u*2^(b+1)).card : ℝ)
    ∃ u : ℕ, Odd u ∧ ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, ∃ N ≥ R,
      c * (∑ b ∈ range N, M 1 b) ≤ ∑ b ∈ range N, U u b) := by
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let M := fun p b : ℕ => ((S p b).card : ℝ) / 2^(b+1)
  let U := fun u b : ℕ =>
    (((range (u*2^(b+1))).filter fun i => y i = u*2^(b+1)).card : ℝ)
  rw [column_iff]
  constructor
  · rintro ⟨u,hu,c,C,hc,good⟩
    have small (b : ℕ) : M 1 b ≤ 1 := baseline_le y b
    have pos (m b : ℕ) : 0 ≤ U m b := Nat.cast_nonneg _
    have shift (k m b : ℕ) : U (2^k*m) b = U m (k+b) := by
      have t : 2^k*m*2^(b+1) = m*2^(k+b+1) := by
        rw [add_assoc k b 1, pow_add 2 k (b+1)]
        ring
      unfold U
      rw [t]
    obtain ⟨m,hm,D,frequent⟩ := odd_shift (M 1) U small pos shift hu hc (C := C) good
    by_cases h : ∃ R : ℕ, ∀ N ≥ R, 2*D ≤ c * (∑ b ∈ range N, M 1 b)
    · obtain ⟨R₀,hR⟩ := h
      refine ⟨m,hm,c/2,by positivity,?_⟩
      intro R
      obtain ⟨N,hN,hn⟩ := frequent (max R R₀)
      refine ⟨N,by omega,?_⟩
      change c/2 * (∑ b ∈ range N, M 1 b) ≤ ∑ b ∈ range N, U m b
      linarith only [hn,hR N (by omega)]
    · push Not at h
      refine ⟨3,⟨1,rfl⟩,c/(1+|2*D|),by positivity,?_⟩
      intro R
      obtain ⟨N,hN,hn⟩ := h (max R 1)
      refine ⟨N,by omega,?_⟩
      change c/(1+|2*D|) * (∑ b ∈ range N, M 1 b) ≤ ∑ b ∈ range N, U 3 b
      have one : 1 ≤ U 3 0 := by
        have h0 : 0 ∈ (range (3*2^(0+1))).filter (fun i => y i = 3*2^(0+1)) := by
          exact mem_filter.mpr ⟨by decide,by change (history 1).headD 1 + 3 = 6; decide⟩
        unfold U
        exact_mod_cast (show 1 ≤ _ from card_pos.mpr ⟨0,h0⟩)
      apply le_trans (b := (1:ℝ))
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith only [hn,le_abs_self (2*D)]
      · exact one.trans (single_le_sum (f := U 3) (fun i _ => pos 3 i)
          (mem_range.mpr (show 0 < N by omega)))
  · rintro ⟨m,hm,c,hc,good⟩
    have hm0 : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
    refine ⟨m,hm0,c,0,hc,?_⟩
    intro R
    obtain ⟨N,hN,hn⟩ := good R
    exact ⟨N,hN,by rw [zero_add]; exact hn⟩

/-- For a miss the weight is at most 1/3. For a hit it is 1. -/
lemma local_charge (x t : ℕ) :
    let w := 1 / (1 + 2 * (Nat.dist x t : ℝ)^2)
    3*w^2 ≤ w + 2 * (if x = t then 1 else 0) := by
  intro w
  by_cases h : x = t
  · norm_num [h,w]
  have hd : 1 ≤ (Nat.dist x t : ℝ) := by exact_mod_cast Nat.dist_pos_of_ne h
  have bound : 3*w ≤ 1 := by
    dsimp [w]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hw : 0 ≤ w := by unfold w; positivity
  rw [if_neg h]
  nlinarith [mul_le_mul_of_nonneg_right bound hw]

lemma local_sum (y : ℕ → ℕ) (t : ℕ) :
  let W := fun t i : ℕ => 1 / (1 + 2 * (Nat.dist (y i) t : ℝ)^2)
  3 * (∑ i ∈ range t, W t i ^ 2) ≤
    (∑ i ∈ range t, W t i ^ 1) +
      2 * (((range t).filter fun i => y i = t).card : ℝ) := by
  intro W
  have eq : (((range t).filter fun i => y i = t).card : ℝ) =
      ∑ i ∈ range t, (if y i = t then 1 else 0) := by
    rw [← sum_filter]; simp
  rw [eq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [pow_one]
  exact local_charge (y i) t

theorem concentration_bound (N : ℕ) :
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  let S := fun p b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let T := fun p b : ℕ => (((S p b).filter fun i => 2^(b+1) ∣ y i).card : ℝ)
  let W := fun t i : ℕ => 1 / (1 + 2 * (Nat.dist (y i) t : ℝ)^2)
  let A := fun r N : ℕ => ∑ b ∈ range N, ∑ u ∈ range 16,
    ∑ i ∈ range ((u+1)*2^(b+1)), W ((u+1)*2^(b+1)) i ^ r
  3 * A 2 N ≤ A 1 N + 2 * ∑ b ∈ range N, T 16 b := by
  intro y S T W A
  unfold A
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h := columns y proposal_large 16 b
  dsimp only at h
  unfold T S
  rw [h, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => local_sum y ((j+1)*2^(b+1))

theorem main : H1 → H2 → OMA.R_oeis_a400940_R1_H2_R1.H2 := by
  rintro ⟨c,hc,good⟩ ⟨ε,C,he,est⟩
  apply width_iff.mpr
  refine ⟨16,by decide,ε*c/2,C/2,by positivity,?_⟩
  intro R
  obtain ⟨N,hN,hn⟩ := good R
  refine ⟨N,hN,?_⟩
  have e := est N
  have r := concentration_bound N
  dsimp only at e r hn ⊢
  linarith only [e,r,mul_le_mul_of_nonneg_left hn he.le]

end OMA.R_oeis_a400940_R1_H2_R1_H2_R1
