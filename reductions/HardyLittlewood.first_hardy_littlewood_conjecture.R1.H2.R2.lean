import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1

-- Reduction HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R2 of step HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2
-- Credit: @para1lel

/-!
This reduces the nested limit to a dyadic von Mangoldt correlation and
two auxiliary estimates. The ancillary limits do not require any prime tuple
distribution conjecture. For H1 one can sandwich the integral on the last
half between endpoint values. For H2 a union bound over the shifts reduces
the error to a Chebyshev ψ − θ estimate times powers of log. H3 is open.

After removing prime powers, weights at prime tuples are squeezed uniformly
between two logarithmic powers. The dyadic count ratio thus has the desired
limit. The lemma telescope then handles all earlier intervals, even when
the initial values of the normalizing sequence have arbitrary signs.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2
open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology

/-- The integral grows unboundedly and its mass on a half interval is
asymptotic to n/(2 log(bn)^d) for any fixed b > 0. -/
def H1 : Prop :=
  ∀ d : ℕ, let I := fun n : ℕ => ∫ t in (2:ℝ)..n, 1 / t.log ^ d
    Tendsto I atTop atTop ∧ ∀ b : ℝ, 0 < b →
      Tendsto (fun n : ℕ => (I n - I (n/2)) * Real.log (b*n) ^ d / n)
        atTop (𝓝 (1/2))

/-- Negligible proper-prime-power terms. No admissibility, distinctness
or distribution hypothesis on the shifts is needed here. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ),
    Tendsto (fun n : ℕ => (∑ p ∈ (Ioc (n/2) n).filter
        (fun p => ¬∀ i, (p+m i).Prime), ∏ i, vonMangoldt (p+m i)) / (n:ℝ))
      atTop (𝓝 0)

/-- The open correlation estimate. Only a single moving dyadic
interval is needed, with no integrals and no finite-set limit. -/
def H3 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    Tendsto (fun n : ℕ =>
      (∑ p ∈ Ioc (n/2) n, ∏ i, vonMangoldt (p+m i)) / (n:ℝ)) atTop
      (𝓝 ((2 ^ k * ∏' q : {q : ℕ // q.Prime ∧ 3 ≤ q},
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) / 2))

/-- Dyadic increments determine the full asymptotic. A single constant
pays for the entire initial segment, independently of the number of splits. -/
theorem telescope (P I : ℕ → ℝ) (C : ℝ) (grow : Tendsto I atTop atTop)
    (inc : ∀ᶠ n in atTop, 0 < I n - I (n/2))
    (localLim : Tendsto (fun n => (P n-P (n/2))/(I n-I (n/2))) atTop (𝓝 C)) :
    Tendsto (fun n => P n/I n) atTop (𝓝 C) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((inc.and (Metric.tendsto_nhds.mp localLim (ε/2) (by positivity))).and
      (eventually_ge_atTop 1))
  let E := fun n => P n - C * I n
  let B := ∑ j ∈ range N, (|E j| + |ε/2 * I j|)
  have bound (n : ℕ) : |E n| ≤ ε/2 * I n + B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : n < N
      · have b : |E n| + |ε/2*I n| ≤ B :=
          single_le_sum (f := fun j => |E j| + |ε/2 * I j|) (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_range.mpr e)
        -- I may have either sign on the initial segment.
        linarith [neg_le_abs (ε/2 * I n)]
      obtain ⟨⟨pos,near⟩,one⟩ := hN n (le_of_not_gt e)
      rw [Real.dist_eq,div_sub' pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos] at near
      have dif : |E n-E (n/2)| < ε/2*(I n-I (n/2)) := by
        rw [show E n-E (n/2) = P n-P (n/2)-(I n-I (n/2))*C by unfold E; ring]
        exact near
      have prev := ih (n/2) (by omega)
      linarith [abs_sub_abs_le_abs_sub (E n) (E (n/2))]
  filter_upwards [grow.eventually (eventually_gt_atTop 0),
    grow.eventually (eventually_gt_atTop (B/(ε/2)))] with n pos wide
  have b := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp wide
  rw [Real.dist_eq,div_sub' pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  have := bound n
  unfold E at this
  rw [mul_comm (I n) C]
  linarith

private theorem admissible {k : ℕ} {m : Fin k.succ → ℕ} (hz : m 0 = 0)
    (he : ∀ i ≠ 0, Even (m i)) (inj : Function.Injective m)
    (avoid : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q)))
    (p : ℕ) :
    IsAdmissiblePrimeConstellation m p ↔ ∀ i, (p+m i).Prime := by
  refine ⟨fun h => h.1.2.2,fun primes => ⟨⟨hz,?_,primes⟩,?_⟩⟩
  · intro i hi
    exact ⟨Nat.pos_of_ne_zero (fun h => hi (inj (h.trans hz.symm))),he i hi⟩
  intro q hq cover
  have allres : Function.Surjective (fun i => (m i : ZMod q)) := by
    intro a
    obtain ⟨i,hi⟩ := cover ((p:ZMod q)+a)
    exact ⟨i,add_left_cancel hi⟩
  by_cases big : 3 ≤ q
  · exact avoid ⟨q,hq,big⟩ allres
  have := hq.two_le
  have eq : q = 2 := by omega
  subst q
  obtain ⟨i,hi⟩ := allres 1
  have ev : Even (m i) := by
    by_cases h : i = 0
    · rw [h,hz]; exact Even.zero
    · exact he i h
  have zero := (ZMod.natCast_eq_zero_iff (m i) 2).mpr (even_iff_two_dvd.mp ev)
  exact zero_ne_one (zero.symm.trans hi)

private theorem countDiff {k : ℕ} (m : Fin k.succ → ℕ)
    (ok : ∀ p, IsAdmissiblePrimeConstellation m p ↔ ∀ i, (p+m i).Prime) (n : ℕ) :
    (Nat.primeTupleCounting m n : ℝ) - (Nat.primeTupleCounting m (n/2) : ℝ) =
      (((Ioc (n/2) n).filter fun p => ∀ i, (p+m i).Prime).card : ℝ) := by
  classical
  have eq : range (n+1) = range (n/2+1) ∪ Ioc (n/2) n := by
    ext x
    simp only [mem_range,mem_union,mem_Ioc]
    omega
  have dis : Disjoint (range (n/2+1)) (Ioc (n/2) n) := by
    simp only [disjoint_left,mem_range,mem_Ioc]
    intros; omega
  unfold Nat.primeTupleCounting
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,eq,filter_union,
    card_union_of_disjoint ((dis.mono_left (filter_subset _ _)).mono_right (filter_subset _ _))]
  have a : ((Ioc (n/2) n).filter (IsAdmissiblePrimeConstellation m)) =
      ((Ioc (n/2) n).filter fun p => ∀ i, (p+m i).Prime) :=
    filter_congr fun p _ => ok p
  rw [a,Nat.cast_add]
  ring

private theorem window {k : ℕ} (m : Fin k.succ → ℕ)
    (ok : ∀ p, IsAdmissiblePrimeConstellation m p ↔ ∀ i, (p+m i).Prime) :
    ∀ᶠ n : ℕ in atTop,
      let A := (Ioc (n/2) n).filter fun p => ∀ i, (p+m i).Prime
      let W : ℝ := ∑ p ∈ A, ∏ i, vonMangoldt (p+m i)
      let D := (Nat.primeTupleCounting m n : ℝ) - (Nat.primeTupleCounting m (n/2) : ℝ)
      D * Real.log ((1/2:ℝ)*n)^k.succ ≤ W ∧ W ≤ D * Real.log (2*(n:ℝ))^k.succ := by
  classical
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (univ.sup m)] with n hn hsup
  intro A W D
  have size : D = A.card := countDiff m ok n
  let l := Real.log ((1/2:ℝ)*n)
  let u := Real.log (2*(n:ℝ))
  have hn₄ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have nl : 0 ≤ l := Real.log_nonneg (by linarith)
  have inside (p) (hp : p ∈ A) (i : Fin k.succ) :
      l ≤ vonMangoldt (p+m i) ∧ vonMangoldt (p+m i) ≤ u := by
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    obtain ⟨left,right⟩ := mem_Ioc.mp hs
    have mi : m i ≤ n := le_trans (le_sup (f := m) (mem_univ i)) hsup
    rw [vonMangoldt_apply_prime (hp' i)]
    have h₁ : (n:ℝ) ≤ 2*((p+m i:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(p+m i) by omega)
    have h₂ : ((p+m i:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (show p+m i ≤ 2*n by omega)
    exact ⟨Real.log_le_log (by positivity) (by linarith), Real.log_le_log (by exact_mod_cast (hp' i).pos) h₂⟩
  change D*l^k.succ ≤ W ∧ W ≤ D*u^k.succ
  rw [size]
  constructor
  · calc
      _ = ∑ _p ∈ A, ∏ _i : Fin k.succ, l := by simp
      _ ≤ W := sum_le_sum fun p hp => prod_le_prod (fun _ _ => nl) (fun i _ => (inside p hp i).1)
  · calc
      W ≤ ∑ _p ∈ A, ∏ _i : Fin k.succ, u :=
        sum_le_sum fun p hp => prod_le_prod (fun _ _ => vonMangoldt_nonneg)
          (fun i _ => (inside p hp i).2)
      _ = _ := by simp

private theorem normalize (P I W L U : ℕ → ℝ) (C : ℝ) (grow : Tendsto I atTop atTop)
    (low : Tendsto (fun n => (I n-I (n/2))*L n/(n:ℝ)) atTop (𝓝 (1/2)))
    (high : Tendsto (fun n => (I n-I (n/2))*U n/(n:ℝ)) atTop (𝓝 (1/2)))
    (lp : ∀ᶠ n in atTop, 0 < L n)
    (mass : Tendsto (fun n => W n/(n:ℝ)) atTop (𝓝 (C/2)))
    (bound : ∀ᶠ n in atTop, (P n-P (n/2))*L n ≤ W n ∧ W n ≤ (P n-P (n/2))*U n) :
    Tendsto (fun n => P n/I n) atTop (𝓝 C) := by
  have pl := low.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have pu := high.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have pn : ∀ᶠ n : ℕ in atTop, (0:ℝ)<n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact_mod_cast hn
  have inc : ∀ᶠ n in atTop, 0 < I n-I (n/2) := by
    filter_upwards [pl,lp,pn] with n hn l p
    have pos := (div_pos_iff_of_pos_right p).mp hn
    exact pos_of_mul_pos_left pos l.le
  apply telescope P I C grow inc
  have lower := mass.div high (by norm_num : (1/2:ℝ)≠0)
  have upper := mass.div low (by norm_num : (1/2:ℝ)≠0)
  rw [show C/2/(1/2:ℝ)=C by ring] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [pu,pn,inc,bound] with n u p i b
    simp only [Pi.div_apply]
    rw [div_le_div_iff₀ u i]
    calc
      _ ≤ ((P n-P (n/2))* U n/(n:ℝ))*(I n-I (n/2)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b.2 p.le) i.le
      _ = _ := by ring
  · filter_upwards [pl,pn,inc,bound] with n l p i b
    simp only [Pi.div_apply]
    rw [div_le_div_iff₀ i l]
    calc
      _ = ((P n-P (n/2))* L n/(n:ℝ))*(I n-I (n/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b.1 p.le) i.le

theorem main :
    H1 → H2 → H3 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1.H2 := by
  classical
  intro an err corr k m hz he inj avoid ε hε
  obtain ⟨L,_,hp⟩ := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1.euler_product m inj avoid
  let f := fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} =>
    (1-(Nat.numResidues q m:ℝ)/q)/(1-1/q)^k.succ
  let C := (2:ℝ)^k * L
  have prods : Tendsto (fun s : Finset _ => ∏ q ∈ s, f q) atTop (𝓝 L) := hp
  let A := fun n : ℕ => (Ioc (n/2) n).filter (fun p => ∀ i, (p+m i).Prime)
  let W := fun n : ℕ => ∑ p ∈ A n, ∏ i, vonMangoldt (p+m i)
  have mass : Tendsto (fun n => W n/(n:ℝ)) atTop (𝓝 (C/2)) := by
    have t := (corr m hz he inj avoid).sub (err m)
    rw [sub_zero,hp.tprod_eq] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [W,A]
    rw [← sub_div]
    congr 1
    rw [sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  let I := fun n : ℕ => ∫ t in (2:ℝ)..n, 1/t.log^k.succ
  let P := fun n : ℕ => (Nat.primeTupleCounting m n:ℝ)
  have lp : ∀ᶠ n : ℕ in atTop, 0 < Real.log ((1/2:ℝ)*n)^k.succ := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn₄ : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact pow_pos (Real.log_pos (by linarith)) _
  have normed := normalize P I W (fun n => Real.log ((1/2:ℝ)*n)^k.succ)
    (fun n => Real.log (2*(n:ℝ))^k.succ) C (an k.succ).1
    ((an k.succ).2 (1/2) (by norm_num)) ((an k.succ).2 2 (by norm_num))
    lp mass (window m (admissible hz he inj avoid))
  filter_upwards [Metric.tendsto_nhds.mp (prods.const_mul ((2:ℝ)^k)) (ε/2)
    (by positivity)] with s hs
  filter_upwards [Metric.tendsto_nhds.mp normed (ε/2) (by positivity)] with n hn
  have d := dist_triangle (P n/I n) C ((2:ℝ)^k * ∏ q ∈ s, f q)
  have hs' : dist C ((2:ℝ)^k * ∏ q ∈ s, f q) < ε/2 := by rw [dist_comm]; exact hs
  exact d.trans_lt ((add_lt_add hn hs').trans_eq (by ring))
end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2
