import OMAStatements.S_oeis_a002450

-- Credit: @dchaplinsky

/-!
OEIS A002450. Local concentration and changes of orbit class.

If neighboring starting values usually have a common future, the indicator
of reaching 1 has sublinear total variation. Its normalized prefix counts
then have only linear scaling limits. Doubling is exact on even inputs,
and for odd inputs the 3x+1 step supplies a second dilation. The logarithms
of these two dilations generate a dense subgroup.

H1 is a qualitative consequence of Axiom Math's explicit lower bound
(https://github.com/AxiomMath/CollatzPositiveDensity, theorem
positive_density_collatz_and_collatzAccel_reaches_of_coprime_six).
It is a hypothesis here. H2 and H3 are open assumptions. H3 concerns
arbitrarily large intervals of a fixed relative width for each tolerance.
The width and common target need not be uniform in the tolerance.
For related boundary criteria see Open Collatz, BOUNDARY-01 and MIDPOINT-01
(https://opencollatz.com/pdf/open-collatz-overview.pdf, pp. 45-46).
-/
namespace OMA.R_oeis_a002450_R3
open OMA.S_oeis_a002450 Function Filter Finset Topology
open scoped Classical

/-- Every positive target prime to six has a basin of positive lower density. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → a % 2 = 1 → a % 3 ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*N ≤ ∑ i ∈ range N, if ∃ t : ℕ, collatz^[t] i = a then (1:ℝ) else 0

/-- Almost all neighboring pairs coalesce, allowing different arrival times. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ i ∈ range N, if ∃ s t : ℕ, collatz^[s] i = collatz^[t] (i+1)
      then (0:ℝ) else 1) / N) atTop (𝓝 0)

/-- At each tolerance, some fixed relative window admits arbitrarily large
    almost completely coalescing samples. The target can vary with the sample. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ a : ℕ, (∑ i ∈ Ico (m*N) ((m+1)*N),
      if ∃ t : ℕ, collatz^[t] i = a then (0:ℝ) else 1) ≤ ε*N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/Erdos644.erdos_644.parts.ii.R3.H3.lean#L11-L34 (via LTS Wiki)
lemma irrational_log_three_two : Irrational (Real.log 3 / Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rintro ⟨q, hq⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_eq_div_iff hd.ne' h2.ne'] at hq
  have hn : (0 : ℝ) < q.num := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h h2.le
    nlinarith [mul_pos h3 hd]
  have hi : 0 ≤ q.num := by exact_mod_cast hn.le
  have hh : Real.log ((3 : ℝ) ^ q.den) = Real.log ((2 : ℝ) ^ q.num.toNat) := by
    rw [Real.log_pow, Real.log_pow]
    have hc : (q.num.toNat : ℝ) = q.num := by
      exact_mod_cast Int.toNat_of_nonneg hi
    rw [hc]
    linarith
  have hp := Real.log_injOn_pos (by positivity : 0 < (3 : ℝ) ^ q.den)
    (by positivity : 0 < (2 : ℝ) ^ q.num.toNat) hh
  have hnat : (3 : ℕ) ^ q.den = 2 ^ q.num.toNat := by exact_mod_cast hp
  have hdvd : 3 ∣ (3 : ℕ) ^ q.den := dvd_pow_self 3 q.den_ne_zero
  rw [hnat] at hdvd
  have hf := Nat.prime_three.dvd_of_dvd_pow hdvd
  norm_num at hf

private theorem scaling_unique (F : ℝ → ℝ)
    (hc : ContinuousOn F (Set.Ioi 0))
    (h2 : ∀ x : ℝ, 0 < x → F (2*x) = 2*F x)
    (h3 : ∀ x : ℝ, 0 < x → F (3*x) = 3*F x) :
    ∀ x : ℝ, 0 < x → F x = x * F 1 := by
  let G (t : ℝ) := F (Real.exp t) / Real.exp t
  have cg : Continuous G :=
    (hc.comp_continuous Real.continuous_exp (fun t => Real.exp_pos t)).div
      Real.continuous_exp (fun t => (Real.exp_pos t).ne')
  have per (a : ℝ) (ha : 0 < a) (h : ∀ x : ℝ, 0 < x → F (a*x) = a*F x) :
      Periodic G (Real.log a) := by
    intro t
    unfold G
    rw [Real.exp_add,Real.exp_log ha,mul_comm _ a,h _ (Real.exp_pos _)]
    exact mul_div_mul_left _ _ ha.ne'
  have dense := dense_addSubgroupClosure_pair_iff.mpr irrational_log_three_two
  have constG (t : ℝ) : G t = G 0 := by
    refine dense.induction (P := fun x => G x = G 0) ?_ (isClosed_eq cg continuous_const) t
    intro x hx
    have hp : Periodic G x := by
      refine AddSubgroup.closure_induction (p := fun r _ => Periodic G r) ?_
        (by intro t; simp) (fun _ _ _ _ a b => a.add_period b) (fun _ _ a => a.neg) hx
      intro r hr
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact per 3 (by norm_num) h3
      · exact per 2 (by norm_num) h2
    simpa using hp 0
  intro x hx
  have h := constG (Real.log x)
  simp only [G,Real.exp_zero,Real.exp_log hx,div_one] at h
  exact (div_eq_iff hx.ne').mp h |>.trans (mul_comm _ _)

private theorem prefix_bounds (f S : ℕ → ℝ)
    (rng : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    {n m : ℕ} (h : n ≤ m) : S n ≤ S m ∧ S m - S n ≤ (m : ℝ)-n := by
  have he : S m - S n = ∑ i ∈ Ico n m, f i := by
    rw [hs,hs,← sum_range_add_sum_Ico f h]
    ring
  refine ⟨sub_nonneg.mp (he.symm ▸ sum_nonneg (fun i _ => (rng i).1)),?_⟩
  rw [he]
  calc
    _ ≤ ∑ _i ∈ Ico n m, (1:ℝ) := sum_le_sum (fun i _ => (rng i).2)
    _ = _ := by simp [Nat.cast_sub h]

/-- Every sample in the block differs from the anchor by at most
    the variation within the block. -/
private theorem block_estimate (f S V : ℕ → ℝ)
    (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    (hv : ∀ n, V n = ∑ i ∈ range n, |f (i+1)-f i|)
    {a b k : ℕ} (ha : a ≤ k) (hb : k ≤ b) :
    |(S b-S a) - ((b:ℝ)-a)*f k| ≤ ((b:ℝ)-a)*(V b-V a) := by
  have ab := ha.trans hb
  have mono {i j : ℕ} (h : i ≤ j) : V i ≤ V j := by
    rw [hv,hv,← sum_range_add_sum_Ico (fun r => |f (r+1)-f r|) h]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
  have small {i j : ℕ} (h : i ≤ j) : |f j-f i| ≤ V j-V i := by
    rw [hv,hv,← sum_range_add_sum_Ico (fun r => |f (r+1)-f r|) h,add_sub_cancel_left]
    have z := abs_sum_le_sum_abs (fun r => f (r+1)-f r) (Ico i j)
    rwa [sum_Ico_sub f h] at z
  have bound (i : ℕ) (hi : i ∈ Ico a b) : |f i - f k| ≤ V b - V a := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    rcases le_total i k with l|l
    · rw [abs_sub_comm]
      exact (small l).trans (sub_le_sub (mono hb) (mono h₁))
    · exact (small l).trans (sub_le_sub (mono h₂.le) (mono ha))
  have z := ((abs_sum_le_sum_abs (fun i => f i - f k) (Ico a b))).trans
    (sum_le_sum bound)
  rw [sum_sub_distrib,sum_const,sum_const,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub ab] at z
  rw [hs,hs,← sum_range_add_sum_Ico f ab,add_sub_cancel_left]
  exact z

private theorem scale_blocks (f S V : ℕ → ℝ)
    (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    (hv : ∀ n, V n = ∑ i ∈ range n, |f (i+1)-f i|)
    (p q r t : ℕ) (hr : r ≤ p) (ht : t ≤ q)
    (matchAt : ∀ i, f (p*i+r) = f (q*i+t)) (n : ℕ) :
    |q*S (p*n) - p*S (q*n)| ≤ (p:ℝ)*q*(V (p*n)+V (q*n)) := by
  induction n with
  | zero => simp [hs,hv]
  | succ n ih =>
    have u := block_estimate f S V hs hv (a:=p*n) (b:=p*n+p) (k:=p*n+r) (by omega) (by omega)
    have v := block_estimate f S V hs hv (a:=q*n) (b:=q*n+q) (k:=q*n+t) (by omega) (by omega)
    rw [matchAt] at u
    simp only [Nat.cast_add,add_sub_cancel_left] at u v
    rw [Nat.mul_succ,Nat.mul_succ]
    have u' := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) q)
    have v' := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) p)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),← abs_mul] at u'
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),← abs_mul] at v'
    simp only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)] at u' v'
    rw [abs_le] at u' v' ih ⊢
    constructor <;> linarith only [u'.1,u'.2,v'.1,v'.2,ih.1,ih.2]

/-- Take one scaling limit for every positive real argument at once. -/
private theorem cluster (f S : ℕ → ℝ)
    (rng : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    (l : Ultrafilter ℕ) :
    ∃ F : ℝ → ℝ, ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ => S ⌊x*n⌋₊ / n) (l : Filter ℕ) (𝓝 (F x)) := by
  have one (x : ℝ) : ∃ y : ℝ, 0 < x →
      Tendsto (fun n : ℕ => S ⌊x*n⌋₊ / n) (l : Filter ℕ) (𝓝 y) := by
    by_cases h : 0 < x
    · let g (n : ℕ) := S ⌊x*n⌋₊ / n
      have b (n : ℕ) : g n ∈ Set.Icc (0:ℝ) x := by
        have hn := prefix_bounds f S rng hs (Nat.zero_le ⌊x*n⌋₊)
        have z : S 0 = 0 := by simp [hs]
        rw [z,sub_zero,Nat.cast_zero,sub_zero] at hn
        refine ⟨div_nonneg hn.1 (by positivity),?_⟩
        rcases Nat.eq_zero_or_pos n with rfl|hp
        · simpa [g] using h.le
        exact (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
          (hn.2.trans (Nat.floor_le (by positivity)))
      have sub : (l.map g : Filter ℝ) ≤ 𝓟 (Set.Icc (0:ℝ) x) := by
        rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
        exact mem_of_superset univ_mem (fun n _ => b n)
      obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map g) sub
      rw [Ultrafilter.coe_map] at hy
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose F hf using one
  exact ⟨F,hf⟩

private theorem floor_limit {l : Filter ℕ} (hl : l ≤ atTop)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (⌊x*n⌋₊ : ℝ)/n) l (𝓝 x) :=
  ((tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop).mono_left hl

private theorem cluster_cont (f S : ℕ → ℝ)
    (rng : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (F : ℝ → ℝ)
    (lim : ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => S ⌊x*n⌋₊ / n) l (𝓝 (F x))) :
    ContinuousOn F (Set.Ioi 0) := by
  have bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      F x ≤ F y ∧ F y - F x ≤ y-x := by
    have hy := hx.trans_le hxy
    have b (n : ℕ) := prefix_bounds f S rng hs
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg (α:=ℝ) n)))
    constructor
    · exact le_of_tendsto_of_tendsto (lim x hx) (lim y hy)
        (Eventually.of_forall (fun n => div_le_div_of_nonneg_right (b n).1 (by positivity)))
    · apply le_of_tendsto_of_tendsto ((lim y hy).sub (lim x hx))
        ((floor_limit hl hy).sub (floor_limit hl hx))
      filter_upwards with n
      simp only [← sub_div]
      exact div_le_div_of_nonneg_right (b n).2 (by positivity)
  apply LipschitzOnWith.continuousOn (K:=1)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · obtain ⟨h₁,h₂⟩ := bounds hx h
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁),abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr h)]
  · obtain ⟨h₁,h₂⟩ := bounds hy h
    rwa [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h)]

private theorem cross_limit (f S V : ℕ → ℝ)
    (rng : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    (hv : ∀ n, V n = ∑ i ∈ range n, |f (i+1)-f i|)
    (hsmall : Tendsto (fun n : ℕ => V n / n) atTop (𝓝 0))
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (F : ℝ → ℝ)
    (lim : ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => S ⌊x*n⌋₊ / n) l (𝓝 (F x)))
    (p q r t : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : r ≤ p) (ht : t ≤ q)
    (matchAt : ∀ i, f (p*i+r) = f (q*i+t)) (x : ℝ) (hx : 0 < x) :
    (q:ℝ)*F (p*x) = (p:ℝ)*F (q*x) := by
  have large : Tendsto (fun n : ℕ => (n : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.mono_left hl
  have ss (a : ℕ) (ha : 0 < a) :
      Tendsto (fun n : ℕ => S (a*⌊x*n⌋₊) / n) l (𝓝 (F (a*x))) := by
    have z := lim (a*x) (by positivity)
    have z' := z.sub ((tendsto_const_nhds (x:=(a:ℝ))).div_atTop large)
    rw [sub_zero] at z'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z' z
    all_goals
      filter_upwards with n
      have hh : a * ⌊x*n⌋₊ ≤ ⌊(a:ℝ)*x*n⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
      obtain ⟨le,upper⟩ := prefix_bounds f S rng hs hh
      first
      | exact div_le_div_of_nonneg_right le (by positivity)
      | simp only [← sub_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have u := Nat.floor_le (show 0 ≤ (a:ℝ)*x*n by positivity)
        have v := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (x*n)) (Nat.cast_pos.mpr ha : (0:ℝ)<a)
        rw [Nat.cast_mul] at upper
        linarith
  have vs (a : ℕ) (ha : 0 < a) :
      Tendsto (fun n : ℕ => V (a*⌊x*n⌋₊) / n) l (𝓝 0) := by
    have up : Tendsto (fun n : ℕ => a * ⌊x*n⌋₊) l atTop := by
      apply tendsto_atTop_mono' l _ ((tendsto_nat_floor_mul_atTop x hx).mono_left hl)
      exact Eventually.of_forall (fun n => Nat.le_mul_of_pos_left _ ha)
    have z := (hsmall.comp up).mul ((floor_limit hl hx).const_mul (a:ℝ))
    rw [zero_mul] at z
    apply z.congr'
    filter_upwards [up.eventually (eventually_gt_atTop 0),hl (eventually_gt_atTop 0)] with n hn hn'
    change V (a*⌊x*n⌋₊) / (↑(a*⌊x*n⌋₊) : ℝ) * (a * ((⌊x*n⌋₊:ℝ)/n)) = _
    have nz : (↑(a*⌊x*n⌋₊) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← mul_div_assoc,← Nat.cast_mul]
    field_simp
  have lhs := (((ss p hp).const_mul (q:ℝ)).sub ((ss q hq).const_mul (p:ℝ))).abs
  have rhs := ((vs p hp).add (vs q hq)).const_mul ((p:ℝ)*q)
  have he : |(q:ℝ)*F (p*x) - p*F (q*x)| ≤ (p:ℝ)*q*(0+0) := by
    apply le_of_tendsto_of_tendsto lhs rhs
    filter_upwards with n
    have e := div_le_div_of_nonneg_right
      (scale_blocks f S V hs hv p q r t hr ht matchAt ⌊x*n⌋₊) (Nat.cast_nonneg (α:=ℝ) n)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),sub_div,mul_div_assoc,mul_div_assoc,
      mul_div_assoc,add_div] at e
    exact e
  simpa [abs_nonpos_iff,sub_eq_zero] using he

/-- Neighbor agreement gives identical limiting proportions in a fixed
    window and in the initial interval, along any free ultrafilter. -/
theorem window (f S V : ℕ → ℝ)
    (rng : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    (hv : ∀ n, V n = ∑ i ∈ range n, |f (i+1)-f i|)
    (hsmall : Tendsto (fun n : ℕ => V n / n) atTop (𝓝 0))
    (h2 : ∀ i, f (2*i) = f i) (h6 : ∀ i, f (6*i+4) = f (2*i+1))
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => (S ((m+1)*n) - S (m*n)) / n - S n / n)
      (l : Filter ℕ) (𝓝 0) := by
  obtain ⟨F,lim⟩ := cluster f S rng hs l
  have two (x : ℝ) (hx : 0 < x) : F (2*x) = 2*F x := by
    have e := cross_limit f S V rng hs hv hsmall hl F lim 2 1 0 0
      (by decide) (by decide) (by decide) (by decide) (fun i => by simpa using h2 i) x hx
    simpa using e
  have three (x : ℝ) (hx : 0 < x) : F (3*x) = 3*F x := by
    have e := cross_limit f S V rng hs hv hsmall hl F lim 6 2 4 1
      (by decide) (by decide) (by decide) (by decide) h6 x hx
    norm_num at e
    rw [show 6*x = 2*(3*x) by ring,two _ (by positivity),two _ hx] at e
    linarith
  have fixed (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n : ℕ => S (k*n)/n) (l : Filter ℕ) (𝓝 ((k:ℝ)*F 1)) := by
    have eq := scaling_unique F (cluster_cont f S rng hs hl F lim) two three k
      (by positivity)
    rw [← eq]
    have h := lim k (by positivity)
    simpa only [← Nat.cast_mul,Nat.floor_natCast] using h
  have h := ((fixed (m+1) (by omega)).sub (fixed m hm)).sub (fixed 1 (by decide))
  rw [show ((↑(m+1):ℝ)*F 1 - m*F 1) - (↑(1:ℕ):ℝ)*F 1 = 0 by push_cast; ring] at h
  simpa only [one_mul,sub_div] using h

private theorem reach_step (n : ℕ) :
    (∃ i : ℕ, collatz^[i] (collatz n) = 1) ↔ (∃ i : ℕ, collatz^[i] n = 1) := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i+1,by simpa only [iterate_succ_apply] using h⟩
  · rintro ⟨i,h⟩
    cases i with
    | zero =>
      change n = 1 at h
      subst n
      exact ⟨2,by decide⟩
    | succ i => exact ⟨i,by simpa only [iterate_succ_apply] using h⟩

private theorem color_eq (f : ℕ → ℝ)
    (hf : ∀ i, f i = if ∃ t : ℕ, collatz^[t] i = 1 then 1 else 0)
    (n : ℕ) : f (collatz n) = f n := by
  rw [hf,hf n,reach_step]

private theorem shared (f : ℕ → ℝ)
    (hf : ∀ i, f i = if ∃ t : ℕ, collatz^[t] i = 1 then 1 else 0)
    (n i : ℕ) : f (collatz^[i] n) = f n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',color_eq f hf,ih]

private theorem small_variation (h : H2) (f V : ℕ → ℝ)
    (hf : ∀ i, f i = if ∃ t : ℕ, collatz^[t] i = 1 then 1 else 0)
    (hv : ∀ n, V n = ∑ i ∈ range n, |f (i+1)-f i|) :
    Tendsto (fun n : ℕ => V n / n) atTop (𝓝 0) := by
  unfold H2 at h
  refine squeeze_zero' (Eventually.of_forall ?_) (Eventually.of_forall ?_) h
  · intro n
    rw [hv]
    exact div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
  · intro n
    rw [hv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    split_ifs with same
    · obtain ⟨s,t,e⟩ := same
      rw [← shared f hf i s,← shared f hf (i+1) t,e,sub_self,abs_zero]
    · rw [hf,hf i]
      split_ifs <;> norm_num

private theorem strip_even (f : ℕ → ℝ) (step : ∀ n, f (collatz n) = f n)
    (n : ℕ) (hn : 0 < n) :
    ∃ b : ℕ, 0 < b ∧ b % 2 = 1 ∧ f b = f n ∧ (n % 3 ≠ 0 → b % 3 ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%2=0
    · obtain ⟨b,hb,hodd,eq,h3⟩ := ih (n/2) (by omega) (by omega)
      have half := step n
      rw [collatz,if_pos he] at half
      exact ⟨b,hb,hodd,eq.trans half,fun h => h3 (by omega)⟩
    · exact ⟨n,hn,by omega,rfl,id⟩

private theorem unit_color (f : ℕ → ℝ) (step : ∀ n, f (collatz n) = f n)
    (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, 0 < a ∧ a%2=1 ∧ a%3≠0 ∧ f a = f n := by
  obtain ⟨b,_,hodd,hb,_⟩ := strip_even f step n hn
  obtain ⟨a,ha,ho,e,h3⟩ := strip_even f step (3*b+1) (by omega)
  have g := step b
  rw [collatz,if_neg (by omega)] at g
  exact ⟨a,ha,ho,h3 (by omega),e.trans (g.trans hb)⟩

private theorem mixed (pre : H1) (f S : ℕ → ℝ)
    (hf : ∀ i, f i = if ∃ t : ℕ, collatz^[t] i = 1 then 1 else 0)
    (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    (a : ℕ) (ha : 0 < a) (ha2 : a%2=1) (ha3 : a%3≠0) (zero : f a = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ S n / n ∧ S n / n ≤ 1 - c := by
  obtain ⟨c,hc,one⟩ := pre 1 (by decide) (by decide) (by decide)
  obtain ⟨d,hd,other⟩ := pre a ha ha2 ha3
  refine ⟨min c d,lt_min hc hd,?_⟩
  filter_upwards [one,other,eventually_gt_atTop 0] with n hn hbad hp
  have pos : (0:ℝ) < n := by exact_mod_cast hp
  have lo : c*n ≤ S n := by
    rw [hs]
    simpa only [hf] using hn
  have hi : d*n ≤ n - S n := by
    refine hbad.trans ?_
    have hsum : (n : ℝ) - S n = ∑ i ∈ range n, (1-f i) := by
      simp [sum_sub_distrib,hs]
    rw [hsum]
    apply sum_le_sum
    intro i _
    split_ifs with hit
    · obtain ⟨k,e⟩ := hit
      rw [← shared f hf i k,e,zero,sub_zero]
    · rw [hf]
      split_ifs <;> norm_num
  constructor
  · exact (min_le_left c d).trans ((le_div_iff₀ pos).mpr lo)
  · apply (div_le_iff₀ pos).mpr
    have q := mul_le_mul_of_nonneg_right (min_le_right c d) pos.le
    linarith

private theorem close_to_target (f S : ℕ → ℝ)
    (hf : ∀ i, f i = if ∃ t : ℕ, collatz^[t] i = 1 then 1 else 0)
    (hs : ∀ n, S n = ∑ i ∈ range n, f i)
    (n m a : ℕ) (pos : 0 < n) (ε : ℝ)
    (he : (∑ i ∈ Ico (m*n) ((m+1)*n),
      if ∃ t : ℕ, collatz^[t] i = a then (0:ℝ) else 1) ≤ ε*n) :
    |(S ((m+1)*n) - S (m*n)) / n - f a| ≤ ε := by
  have b : m*n ≤ (m+1)*n := Nat.mul_le_mul_right _ (Nat.le_succ m)
  have hc : (∑ i ∈ Ico (m*n) ((m+1)*n), f a) = n*f a := by
    simp [Nat.succ_mul]
  have z : |∑ i ∈ Ico (m*n) ((m+1)*n), (f i-f a)| ≤ ε*n := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ he
    apply sum_le_sum
    intro i _
    split_ifs with hit
    · obtain ⟨k,e⟩ := hit
      rw [← shared f hf i k,e,sub_self,abs_zero]
    · rw [hf,hf a]
      split_ifs <;> norm_num
  rw [sum_sub_distrib,hc] at z
  have pos' : (0:ℝ)<n := by exact_mod_cast pos
  rw [hs,hs,← sum_range_add_sum_Ico f b,add_sub_cancel_left,div_sub' pos'.ne',
    abs_div,abs_of_pos pos',div_le_iff₀ pos']
  exact z

theorem reaches_one (pre : H1) (neighbors : H2) (concentration : H3) (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, collatz^[t] n = 1 := by
  let f (i : ℕ) : ℝ := if ∃ t : ℕ, collatz^[t] i = 1 then 1 else 0
  let S (b : ℕ) := ∑ i ∈ range b, f i
  let V (b : ℕ) := ∑ i ∈ range b, |f (i+1)-f i|
  have rng (i : ℕ) : 0 ≤ f i ∧ f i ≤ 1 := by
    unfold f
    split_ifs <;> norm_num
  have inv := color_eq f (fun _ => rfl)
  have two (i : ℕ) : f (2*i) = f i := by
    have e : collatz (2*i) = i := by simp [collatz]
    exact (inv _).symm.trans (congrArg f e)
  have six (i : ℕ) : f (6*i+4) = f (2*i+1) := by
    have e : collatz (2*i+1) = 6*i+4 := by unfold collatz; split <;> omega
    rw [← e,inv]
  by_contra miss
  obtain ⟨a,ha,ha2,ha3,eq⟩ := unit_color f inv n hn
  have zero : f a = 0 := eq.trans (if_neg miss)
  obtain ⟨c,hc,mix⟩ := mixed pre f S (fun _ => rfl) (fun _ => rfl) a ha ha2 ha3 zero
  have tol : 0 < c/3 := by positivity
  obtain ⟨m,hm,samples⟩ := concentration (c/3) tol
  have hsmall := small_variation neighbors f V (fun _ => rfl) (fun _ => rfl)
  have hlim : Tendsto (fun b : ℕ => (S ((m+1)*b)-S (m*b))/b-S b/b) atTop (𝓝 0) :=
    (Filter.tendsto_iff_ultrafilter _ _ _).mpr (fun l hl =>
      window f S V rng (fun _ => rfl) (fun _ => rfl) hsmall two six l hl m hm)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((mix.and (Metric.tendsto_nhds.1 hlim (c/3) tol)).and (eventually_gt_atTop 0))
  obtain ⟨N,hN,b,hit⟩ := samples L
  obtain ⟨⟨⟨low,high⟩,diff⟩,pos⟩ := hL N hN
  rw [Real.dist_eq,sub_zero,abs_lt] at diff
  have prox := abs_le.mp (close_to_target f S (fun _ => rfl) (fun _ => rfl) N m b pos (c/3) hit)
  have colors : f b = 0 ∨ f b = 1 := by unfold f; split <;> simp
  rcases colors with h|h <;> linarith only [diff.1,diff.2,low,high,hc,h,prox.1,prox.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/proofs/oeis-a002450.R1.H1.lean (via LTS Wiki)
private theorem entrance : ∀ n s : ℕ, 0 < n → (¬ ∃ e : ℕ, n = 2 ^ e) →
    (∃ e : ℕ, collatz^[s] n = 2 ^ e) →
    ∃ m k : ℕ, m < s ∧ 2 ≤ k ∧ collatz^[m] n = (4 ^ k - 1) / 3 := by
  intro n s _ j hs
  classical
  have b : ∃ t, ∃ e : ℕ, collatz^[t] n = 2 ^ e := ⟨s, hs⟩
  have a := Nat.find_spec b
  have o : Nat.find b ≤ s := Nat.find_min' b hs
  have d : Nat.find b ≠ 0 := by
    intro h0
    rw [h0] at a
    obtain ⟨e, q⟩ := a
    exact j ⟨e, by simpa using q⟩
  obtain ⟨m, k⟩ : ∃ m, Nat.find b = m + 1 := ⟨Nat.find b - 1, by omega⟩
  have c : ¬ ∃ e : ℕ, collatz^[m] n = 2 ^ e := Nat.find_min b (by omega)
  rw [k] at a o
  obtain ⟨e, q⟩ := a
  rw [Function.iterate_succ_apply'] at q
  set x := collatz^[m] n with hx
  unfold collatz at q
  split_ifs at q with p
  · exfalso
    exact c ⟨e + 1, by rw [pow_succ]; omega⟩
  · -- `x` is odd and `3x + 1 = 2^e`
    have f : x ≠ 1 := fun h => c ⟨0, by rw [h]; rfl⟩
    have g : 4 ≤ e := by
      by_contra i
      push Not at i
      interval_cases e <;> omega
    rcases Nat.even_or_odd e with ⟨k, l⟩ | ⟨k, l⟩
    · refine ⟨m, k, by omega, by omega, ?_⟩
      have : 4 ^ k = 2 ^ e := by rw [l, ← two_mul, pow_mul]; norm_num
      omega
    · exfalso
      have m : 2 ^ e % 3 = 2 := by
        rw [l, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a002450.main := by
  intro pre neighbors concentration n hn nonpower
  obtain ⟨s,hs⟩ := reaches_one pre neighbors concentration n hn
  obtain ⟨m,k,_,hk,h⟩ := entrance n s hn nonpower ⟨0,by simpa using hs⟩
  exact ⟨m,k,hk,h⟩

end OMA.R_oeis_a002450_R3

