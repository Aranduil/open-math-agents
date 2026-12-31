import OMAStatements.S_oeis_a364663_c2

-- Reduction oeis-a364663-c2.R2 of oeis-a364663-c2
-- Credit: @neurofoo
-- Source: https://oeis.org/A364663
-- Credit: @sunidhiashtekar (first-hit idea in desk note 3338510)
-- Credit: @vavo (list lemmas, cubic envelope and initial certificate)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402681 (via LTS Wiki)

/-!
The only outstanding condition is a lower product test at strict records.
At a record of height z the difference of consecutive cubes asks for
(z-7)(z-8), rather than the square (z-7)^2. All other indices inherit
the envelope from an earlier value. We need no upper product test.

The converse asymptotic uses a lag estimate. Once the reference height
u is large, even a lag of (u+7)^2+1 costs at most 1+δ units of height.
Accumulating these drops down the query chain costs at most (1+δ)a(n)
plus a constant depending only on δ. This also works for reflected indices.
-/

namespace OMA.R_oeis_a364663_c2_R2

open OMA.S_oeis_a364663_c2
open Filter Topology

def H1 : Prop := ∀ n : ℕ, 256 ≤ n → (∀ i ≤ n, a i < a (n+1)) →
    (a (n+1) - 7) * (a (n+1) - 8) ≤ a n * a (n-1)

/-- An abstract lower bound for the depth of a decreasing chain.
The height need not be monotone, and only the cubic drop is constrained. -/
def H2 : Prop := ∀ (t : ℕ → ℝ) (g : ℕ → ℕ), t 0 = 0 →
    (∀ i, 0 ≤ t i) →
    (∀ n, ∃ j ≤ n, g (n+1) = g j + 1 ∧
      t (n+1)^3 ≤ t j ^ 3 + 3 * ((t (n+1) + 7)^2 + 1)) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ i, t i ≤ (1+δ) * (g i : ℝ) + 100/δ

-- Credit: @vavo
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402681 (via LTS Wiki)
lemma table_length (n : ℕ) : (table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, extend, ih]

lemma read_table (i n : ℕ) (h : i ≤ n) : (table n).getD i 0 = a i := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ n ih =>
    rcases h.eq_or_lt with rfl | hlt
    · rfl
    · rw [table, extend, List.getD_append _ _ _ _ (by simp [table_length]; omega)]
      exact ih (by omega)

lemma read_last (n : ℕ) : a (n+1) = (table n).getD (Nat.dist n (a n * a (n-1))) 0 + 1 := by
  change (extend (table n)).getD (n+1) 0 = _
  unfold extend
  rw [List.getD_append_right _ _ _ _ (by simp [table_length])]
  simp only [table_length, Nat.add_sub_cancel, Nat.sub_self, read_table n n le_rfl,
    read_table (n-1) n (Nat.sub_le n 1)]
  rfl

lemma step (n : ℕ) (h : Nat.dist n (a n * a (n-1)) ≤ n) : a (n+1) = a (Nat.dist n (a n * a (n-1))) + 1 := by
  rw [read_last, read_table _ _ h]

lemma range_iff (n : ℕ) : Nat.dist n (a n * a (n-1)) ≤ n ↔ a n * a (n-1) ≤ 2*n := by
  unfold Nat.dist
  omega

lemma square_le {u n : ℕ} (hn : 256 ≤ n) (hu : (u-7)^3 ≤ 3*n) : u*u ≤ n := by
  by_cases h : u ≤ 16
  · exact (Nat.mul_le_mul h h).trans hn
  obtain ⟨d, hd⟩ : ∃ d : ℕ, u = d + 17 := ⟨u-17, by omega⟩
  have e : u-7 = d+10 := by omega
  rw [e] at hu
  rw [hd]
  nlinarith [Nat.zero_le (d^3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma start_range : ∀ i ∈ List.range 257,
    Nat.dist i (a i * a (i-1)) ≤ i ∧ (a i - 7)^3 ≤ 3*i ∧ 3*i ≤ (a i + 8)^3 := by
  decide +kernel

lemma record_step {z q p : ℕ} (hprod : (z-7)*(z-8) ≤ p)
    (hprev : (z-1-7)^3 ≤ 3*q) : (z-7)^3 ≤ 3*(q+p+1) := by
  by_cases h : z ≤ 7
  · simp [Nat.sub_eq_zero_of_le h]
  have h₁ : z-7 = (z-8)+1 := by omega
  have h₂ : z-1-7 = z-8 := by omega
  rw [h₁] at hprod ⊢
  rw [h₂] at hprev
  nlinarith

theorem envelope (h : H1) (i : ℕ) :
    Nat.dist i (a i * a (i-1)) ≤ i ∧ (a i - 7)^3 ≤ 3*i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i < 257
    · have b := start_range i (List.mem_range.mpr hsmall)
      exact ⟨b.1,b.2.1⟩
    obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
    have hn : 256 ≤ n := by omega
    have hx := square_le hn (ih n (by omega)).2
    have hy := square_le (u := a (n-1)) hn
      (le_trans (ih (n-1) (by omega)).2 (by omega))
    have hxy : a n * a (n-1) ≤ n := by
      rcases le_total (a n) (a (n-1)) with hle|hle
      · exact le_trans (Nat.mul_le_mul_right _ hle) hy
      · exact le_trans (Nat.mul_le_mul_left _ hle) hx
    have hc : (a (n+1) - 7)^3 ≤ 3*(n+1) := by
      by_cases recd : ∀ i ≤ n, a i < a (n+1)
      · have hr := (ih n (by omega)).1
        have ha := step n hr
        have hb : Nat.dist n (a n * a (n-1)) + a n * a (n-1) = n := by
          rw [Nat.dist_eq_sub_of_le_right hxy, Nat.sub_add_cancel hxy]
        have hu := (ih (Nat.dist n (a n * a (n-1))) (by omega)).2
        rw [show a (Nat.dist n (a n * a (n-1))) = a (n+1)-1 by omega] at hu
        have hh := record_step (h n hn recd) hu
        rw [hb] at hh
        exact hh
      · push Not at recd
        obtain ⟨i,hi,hz⟩ := recd
        exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right hz 7) 3).trans
          ((ih i (by omega)).2.trans (by omega))
    refine ⟨(range_iff _).mpr ?_, hc⟩
    have hz := square_le (show 256 ≤ n+1 by omega) hc
    rw [Nat.add_sub_cancel]
    apply le_trans _ (show n+1 ≤ 2*(n+1) by omega)
    rcases le_total (a (n+1)) (a n) with hle|hle
    · exact le_trans (Nat.mul_le_mul_right _ hle) (by omega)
    · exact le_trans (Nat.mul_le_mul_left _ hle) hz

lemma short_drop (u v δ : ℝ) (hv : 0 ≤ v) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hbig : 100/δ ≤ u) (h : u^3 ≤ v^3 + 3*((u+7)^2+1)) :
    u ≤ v + (1+δ) := by
  have hdu : 100 ≤ u*δ := (div_le_iff₀ hd).mp hbig
  have hu : 0 ≤ u := (by positivity : (0:ℝ) ≤ 100/δ).trans hbig
  have hu' : 100 ≤ u := hdu.trans (by simpa using mul_le_mul_of_nonneg_left hd' hu)
  by_contra! bad
  have hv' : v^3 < (u-(1+δ))^3 := by
    exact pow_lt_pow_left₀ (by linarith) hv (by decide)
  have hq : 3*u^2-6*u ≤ u^2+u*(u-(1+δ))+(u-(1+δ))^2 := by
    nlinarith only [sq_nonneg (1+δ), mul_le_mul_of_nonneg_left hd' hu]
  have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1+δ)
  have hp : 3*((u+7)^2+1) ≤ (1+δ)*(3*u^2-6*u) := by
    nlinarith only [hu', mul_le_mul_of_nonneg_right hdu hu, mul_le_mul_of_nonneg_left hd' hu]
  have diff : (1+δ)*(u^2+u*(u-(1+δ))+(u-(1+δ))^2) =
      u^3 - (u-(1+δ))^3 := by ring
  linarith only [h,hv',hp,hm,diff]

theorem chain_depth : H2 := by
  intro t g h0 ht step' δ hd hd' i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [h0]; positivity
    | succ n =>
      by_cases h : t (n+1) ≤ 100/δ
      · exact h.trans (le_add_of_nonneg_left (by positivity))
      obtain ⟨j,hj,hg,hl⟩ := step' n
      have hs := short_drop _ _ _ (ht j) hd hd' (le_of_not_ge h) hl
      rw [hg, Nat.cast_add, Nat.cast_one]
      linarith only [hs, ih j (by omega)]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364663_c2.main := by
  intro h bound
  refine ⟨fun i => (envelope h i).1, ?_⟩
  let t (n : ℕ) := (3 * (n : ℝ)) ^ ((1 : ℝ)/3)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have pos (i : ℕ) : 0 ≤ t i := by unfold t; positivity
  have cube (i : ℕ) : (t i)^3 = 3*(i:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have up (i : ℕ) : (a i:ℝ) ≤ t i + 7 := by
    have hc : ((↑(a i - 7) : ℝ))^3 ≤ 3*(i:ℝ) := by exact_mod_cast (envelope h i).2
    have h₁ : ((a i - 7 : ℕ) : ℝ) ≤ t i := by
      by_contra! hlt
      have hbad : (t i)^3 < ((↑(a i - 7) : ℝ))^3 :=
        pow_lt_pow_left₀ hlt (pos i) (by decide)
      linarith only [hc,hbad,cube i]
    have h₂ : (a i : ℝ) ≤ (↑(a i-7) : ℝ) + 7 := by
      exact_mod_cast (show a i ≤ a i - 7 + 7 by omega)
    linarith
  have lag (n : ℕ) : ∃ j ≤ n, a (n+1) = a j + 1 ∧
      t (n+1)^3 ≤ t j ^ 3 + 3 * ((t (n+1) + 7)^2 + 1) := by
    let j := Nat.dist n (a n * a (n-1))
    have hj : j ≤ n := (envelope h n).1
    refine ⟨j,hj,step n hj,?_⟩
    have sm (i : ℕ) (hi : i ≤ n+1) : (a i:ℝ) ≤ t (n+1)+7 := by
      refine (up i).trans ?_
      unfold t
      gcongr
    have hp : (a n:ℝ) * a (n-1) ≤ (t (n+1)+7)^2 := by
      rw [sq]
      exact mul_le_mul (sm n (by omega)) (sm (n-1) (by omega)) (by positivity)
        (by have := pos (n+1); positivity)
    have hj' : (n:ℝ) ≤ (j:ℝ) + (a n:ℝ)*a (n-1) := by
      exact_mod_cast (show n ≤ j + a n * a (n-1) by unfold j Nat.dist; omega)
    rw [cube,cube,Nat.cast_add,Nat.cast_one]
    linarith only [hp, hj']
  have t0 : t 0 = 0 := by
    unfold t
    rw [Nat.cast_zero, mul_zero, Real.zero_rpow (by norm_num)]
  have low := bound t a t0 pos lag
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := min (ε/4) 1
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1 := min_le_right _ _
  have he : 4*δ ≤ ε := by linarith [show δ ≤ ε/4 from min_le_left _ _]
  filter_upwards [ht.eventually (eventually_gt_atTop ((100/δ+7)/δ))] with i hi
  have hp : 0 < t i := lt_trans (by positivity) hi
  have hbig : 100/δ+7 < t i*δ := (div_lt_iff₀ hd).mp hi
  change dist ((a i:ℝ) / t i) 1 < ε
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, lt_div_iff₀ hp,
    sub_lt_iff_lt_add, div_lt_iff₀ hp]
  have hεt := mul_le_mul_of_nonneg_right he hp.le
  have hb := mul_le_mul_of_nonneg_left (up i) hd.le
  have hb' := mul_le_mul_of_nonneg_right hd' (by norm_num : (0:ℝ) ≤ 7)
  constructor
  · linarith only [low δ hd hd' i,hbig,hεt,hb,hb',mul_pos hp hd]
  · linarith only [up i,hbig,hεt,mul_pos hp hd,show 0 < 100/δ by positivity]

end OMA.R_oeis_a364663_c2_R2
