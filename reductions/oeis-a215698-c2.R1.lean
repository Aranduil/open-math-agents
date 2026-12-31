import OMAStatements.S_oeis_a215698_c2

-- Reduction oeis-a215698-c2.R1 of A215698: Number of primes of the form 1 + b^256 for 1 < b < 10^n.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a215698_c2_R1

open OMA.S_oeis_a215698_c2
open Filter Topology Finset Asymptotics

private lemma unit_root {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    (u : ZMod p) ^ 256 + 1 = 0 ↔ orderOf u = 512 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
  constructor
  · intro h
    have he : (u : ZMod p) ^ 256 = -1 := eq_neg_of_add_eq_zero_left h
    apply orderOf_eq_prime_pow (p := 2) (n := 8)
    · intro h1
      have h' : (u : ZMod p) ^ 256 = 1 := by
        change u ^ 256 = 1 at h1
        rw [← Units.val_pow_eq_pow_val, h1]; rfl
      exact h2 (by linear_combination h - h')
    · apply Units.ext
      change (u : ZMod p) ^ 512 = 1
      rw [show 512 = 256 * 2 by decide, pow_mul, he]
      norm_num
  · intro h
    have he : ((u : ZMod p) ^ 256) ^ 2 = 1 := by
      rw [← pow_mul]
      have h' := pow_orderOf_eq_one u
      rw [h] at h'
      change u ^ (256 * 2) = 1 at h'
      rw [← Units.val_pow_eq_pow_val, h']; rfl
    rcases sq_eq_one_iff.mp he with h1 | h1
    · have hu : u ^ 256 = 1 := Units.ext (by simpa using h1)
      have hh := orderOf_dvd_of_pow_eq_one hu
      rw [h] at hh
      exact absurd hh (by decide)
    · simp [h1]

private lemma roots_explicit {p : ℕ} (hp : p.Prime) :
    rootCount p = if p = 2 then 1 else if 512 ∣ p - 1 then 256 else 0 := by
  by_cases h2 : p = 2
  · subst p
    decide
  rw [if_neg h2]
  let : Fact p.Prime := ⟨hp⟩
  let S := (Finset.univ : Finset (ZMod p)ˣ).filter (fun u => orderOf u = 512)
  have hcard : S.card = rootCount p := by
    unfold rootCount
    refine Finset.card_bij (fun u _ => (u : ZMod p).val) ?_ ?_ ?_
    · intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
        ZMod.natCast_zmod_val]
      exact (unit_root h2 u).mpr (Finset.mem_filter.mp hu).2
    · intro u _ v _ huv
      exact Units.ext (ZMod.val_injective p huv)
    · intro b hb
      obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hb
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
      have hn : (b : ZMod p) ≠ 0 := by
        intro hz
        simp [hz] at hd
      let u := Units.mk0 (b : ZMod p) hn
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (unit_root h2 u).mp hd⟩,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
  rw [← hcard]
  split_ifs with hd
  · rw [← ZMod.card_units p] at hd
    unfold S
    rw [IsCyclic.card_orderOf_eq_totient hd, show 512 = 2 ^ 9 by decide,
      Nat.totient_prime_pow Nat.prime_two (by decide)]
    decide
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h := orderOf_dvd_card (x := u)
    rw [(Finset.mem_filter.mp hu).2, ZMod.card_units] at h
    exact hd h

private lemma deriv_li {x : ℝ} (hx : 2 < x) : HasDerivAt li (1 / Real.log x) x := by
  have h : ∀ t ∈ Set.Ioi (1 : ℝ), ContinuousAt (fun u => 1 / Real.log u) t := by
    intro t ht
    have h1 : 1 < t := ht
    exact continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos h1).ne'
  have hi : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx.le]
    exact fun t ht => (h t (show 1 < t by linarith [ht.1])).continuousWithinAt
  have hx' : x ∈ Set.Ioi (1 : ℝ) := show 1 < x by linarith
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi h x hx') (h x hx')

private lemma deriv_scale {x : ℝ} (hx : 2 < x) :
    HasDerivAt (fun t : ℝ => t / Real.log t) ((1 - 1 / Real.log x) / Real.log x) x := by
  have h0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have h := (hasDerivAt_id' x).div (Real.hasDerivAt_log h0.ne') hl.ne'
  have h' : (1 - 1 / Real.log x) / Real.log x =
      (1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2 := by field_simp
  rw [h']
  exact h

private lemma scale_top : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (by linarith)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h

private lemma eventually_bounded_below (f : ℝ → ℝ)
    (h : ∀ᶠ x in atTop, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    ∃ B, ∀ᶠ x in atTop, B ≤ f x := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 h
  have hmono : MonotoneOn f (Set.Ici t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      obtain ⟨_, hd, _⟩ := ht x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_, hd, _⟩ := ht x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_, hd, hpos⟩ := ht x (interior_subset hx)
      rwa [hd.deriv]
  refine ⟨f t, ?_⟩
  filter_upwards [eventually_ge_atTop t] with x hx
  exact hmono (show t ≤ t from le_rfl) hx hx

private lemma li_scale : li ~[atTop] (fun x => x / Real.log x) := by
  have pos := scale_top.eventually (eventually_gt_atTop 0)
  refine (isEquivalent_iff_tendsto_one (pos.mono fun _ hx => hx.ne')).mpr ?_
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨B, hB⟩ := eventually_bounded_below (fun x => li x - x / Real.log x) (by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hl : 0 < Real.log x := Real.log_pos (by linarith)
      refine ⟨_, (deriv_li hx).sub (deriv_scale hx), sub_nonneg.mpr ?_⟩
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hl.le)
    have ht := (tendsto_const_nhds (x := B)).div_atTop scale_top
    filter_upwards [hB, pos, ht.eventually_const_lt (show a - 1 < 0 by linarith)] with x hx hp he
    change a < li x / (x / Real.log x)
    apply (lt_div_iff₀ hp).2
    have ht' := (lt_div_iff₀ hp).1 he
    linarith
  · intro a ha
    let c := (1 + a) / 2
    have hc : 1 < c := by unfold c; linarith
    have hlim := (tendsto_const_nhds (x := c)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop))
    obtain ⟨B, hB⟩ := eventually_bounded_below (fun x => c * (x / Real.log x) - li x) (by
      filter_upwards [eventually_gt_atTop (2 : ℝ),
        hlim.eventually_const_lt (show 1 < c * (1 - 0) by simpa)] with x hx hcx
      have hl : 0 < Real.log x := Real.log_pos (by linarith)
      refine ⟨_, ((deriv_scale hx).const_mul c).sub (deriv_li hx), sub_nonneg.mpr ?_⟩
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcx.le hl.le)
    have ht := (tendsto_const_nhds (x := B)).div_atTop scale_top
    filter_upwards [hB, pos, ht.eventually_const_lt (show c - a < 0 by unfold c; linarith)]
      with x hx hp he
    change li x / (x / Real.log x) < a
    apply (div_lt_iff₀ hp).2
    have ht' := (lt_div_iff₀ hp).1 he
    linarith

private lemma log_error {y : ℝ} (hy : 0 ≤ y) (h : y ≤ 1 / 2) :
    |Real.log (1 - y) + y| ≤ 2 * y ^ 2 := by
  have he := Real.abs_log_sub_add_sum_range_le (x := y)
    (by rw [abs_of_nonneg hy]; linarith) 1
  rw [abs_of_nonneg hy] at he
  simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at he
  rw [add_comm]
  norm_num at he
  refine he.trans ((div_le_iff₀ (by linarith : 0 < 1 - y)).2 ?_)
  nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1 / 2 - y by linarith)]

private lemma root_lt {p : ℕ} (hp : p.Prime) : rootCount p < p := by
  rw [roots_explicit hp]
  have := hp.two_le
  split_ifs <;> omega

private lemma product_error :
    Summable (fun p : ℕ => if p.Prime then
      (Real.log (1 - (rootCount p : ℝ) / p) + (rootCount p : ℝ) / p) -
      (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else (0 : ℝ)) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (131074 : ℝ)
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (512 : ℕ)] with p hp
  have hp' : (512 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  simp only [Real.norm_eq_abs]
  split_ifs with h
  · have hr : (rootCount p : ℝ) ≤ 256 := by
      exact_mod_cast (show rootCount p ≤ 256 by rw [roots_explicit h]; split_ifs <;> omega)
    have hr' : (rootCount p : ℝ) / p ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
    have ho : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
    refine (abs_sub _ _).trans ((add_le_add (log_error (by positivity) hr')
      (log_error (by positivity) ho)).trans ?_)
    have hr2 : (rootCount p : ℝ) ^ 2 ≤ 256 ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
    field_simp
    linarith
  · rw [abs_zero]
    positivity

private lemma product_limit (h : ∃ L : ℝ, Tendsto (fun N : ℕ =>
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if p = 2 then 0 else if 512 ∣ p - 1 then (-255 : ℝ) else 1) / p)
    atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ Tendsto partialConst atTop (𝓝 C) := by
  obtain ⟨L, hL⟩ := h
  have he := product_error.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have ht := (Real.continuous_exp.tendsto _).comp (hL.add he)
  generalize hE : (∑' i : ℕ, if i.Prime then
    Real.log (1 - (rootCount i : ℝ) / i) + (rootCount i : ℝ) / i -
    (Real.log (1 - 1 / (i : ℝ)) + 1 / (i : ℝ)) else 0) = E at ht
  refine ⟨1 / 256 * Real.exp (L + E), by positivity, ?_⟩
  apply ((tendsto_const_nhds (x := (1 : ℝ) / 256)).mul ht).congr'
  filter_upwards with N
  unfold partialConst
  simp only [Function.comp_apply, ← Finset.sum_filter, ← Finset.sum_add_distrib, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hpri := (Finset.mem_filter.mp hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpri.pos
  have hr : 0 < 1 - (rootCount p : ℝ) / p := by
    exact sub_pos.mpr ((div_lt_one hp0).mpr (by exact_mod_cast root_lt hpri))
  have ho : 0 < 1 - 1 / (p : ℝ) := by
    exact sub_pos.mpr ((div_lt_one hp0).mpr (by exact_mod_cast hpri.one_lt))
  have ha : (if p = 2 then 0 else if 512 ∣ p - 1 then (-255 : ℝ) else 1) =
      1 - (rootCount p : ℝ) := by
    rw [roots_explicit hpri]
    split_ifs <;> norm_num
  rw [ha, show (1 - (rootCount p : ℝ)) / p +
      (Real.log (1 - (rootCount p : ℝ) / p) + (rootCount p : ℝ) / p -
      (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) =
      Real.log (1 - (rootCount p : ℝ) / p) - Real.log (1 - 1 / (p : ℝ)) by ring,
    Real.exp_sub, Real.exp_log hr, Real.exp_log ho]

/- We use Lebesgue's x² + 1 argument with a doubling induction in the Gaussian integers.
   Related proof references in the LTS library
   https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/OeisA219791.conjecture_2.R2.H2.lean#L154
   https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a255134.lean#L336 -/

private lemma gaussian_even (r : ℤ) (m : ℕ) :
    ∃ a u v : ℤ, (m ≠ 0 → a ≠ 0) ∧ Odd u ∧
      ((⟨1, 2*r⟩ : GaussianInt) ^ (2*m)).re = 1 + 4*a*r^2*u ∧
      ((⟨1, 2*r⟩ : GaussianInt) ^ (2*m)).im = 4*a*r*v := by
  let z : GaussianInt := ⟨1, 2*r⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨0, 1, 0, by simp, by decide, by simp, by simp⟩
    let k := m / 2
    have hk : k < m := by unfold k; omega
    obtain ⟨a,u,v,ha,hu,hr,hi⟩ := ih k hk
    let U := u + 2 * (a*r^2*u^2 - a*v^2)
    let V := (1 + 4*a*r^2*u)*v
    have hU : Odd U := by
      obtain ⟨s,hs⟩ := hu
      exact ⟨s + (a*r^2*u^2 - a*v^2), by unfold U; linear_combination hs⟩
    have hw : z ^ (2*(2*k)) = (⟨1 + 8*a*r^2*U, 8*a*r*V⟩ : GaussianInt) := by
      rw [show 2*(2*k) = 2*k*2 by omega, pow_mul, sq]
      apply Zsqrtd.ext
      · simp only [z, Zsqrtd.re_mul, hr, hi, U]
        ring
      · simp only [z, Zsqrtd.im_mul, hr, hi, V]
        ring
    rcases (show m = 2*k ∨ m = 2*k+1 by unfold k; omega) with h | h
    · refine ⟨2*a, U, V, fun _ => mul_ne_zero (by decide) (ha (by omega)), hU, ?_, ?_⟩
      · change (z ^ (2*m)).re = _
        rw [h, hw]
        dsimp; ring
      · change (z ^ (2*m)).im = _
        rw [h, hw]
        dsimp; ring
    · have hz : z ^ (2*m) = (⟨1 + 8*a*r^2*U, 8*a*r*V⟩ : GaussianInt) * (z*z) := by
        rw [h, mul_add, mul_one, pow_add, hw, sq z]
      refine ⟨1, 2*(a*U - 4*a*r^2*U - 4*a*V) - 1,
        1 + 8*a*r^2*U + 2*a*V*(1-4*r^2), fun _ => one_ne_zero,
        ⟨a*U - 4*a*r^2*U - 4*a*V - 1, by ring⟩, ?_, ?_⟩
      · change (z ^ (2*m)).re = _
        rw [hz]
        simp only [z, Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      · change (z ^ (2*m)).im = _
        rw [hz]
        simp only [z, Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring

private lemma gaussian_dvd (z : GaussianInt) (m : ℕ) :
    z.re ∣ (z ^ (2*m)).im ∧ z.re ∣ (z ^ (2*m+1)).re := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    have hi : z.re ∣ (z ^ (2*m+1+1)).im := by
      rw [pow_succ, Zsqrtd.im_mul]
      exact dvd_add (ih.2.mul_right _) (dvd_mul_left _ _)
    refine ⟨hi, ?_⟩
    rw [pow_succ, Zsqrtd.re_mul]
    exact dvd_add (dvd_mul_left _ _) ((hi.mul_left _).mul_right _)

private lemma gaussian_re (r : ℤ) {m : ℕ} (hm : m ≠ 0)
    (h : ((⟨1, 2*r⟩ : GaussianInt) ^ (2*m+1)).re = 1 ∨
      ((⟨1, 2*r⟩ : GaussianInt) ^ (2*m+1)).re = -1) : r = 0 := by
  obtain ⟨a,u,v,ha,hu,hr,hi⟩ := gaussian_even r m
  rw [pow_succ, Zsqrtd.re_mul, hr, hi] at h
  have he : 1 + 4*(a*r^2*(u-2*v)) = 1 ∨ 1 + 4*(a*r^2*(u-2*v)) = -1 := by
    rcases h with h | h
    · left; dsimp at h; linear_combination h
    · right; dsimp at h; linear_combination h
  have hv : u - 2*v ≠ 0 := by rw [Int.odd_iff] at hu; omega
  by_contra hn
  have hne := mul_ne_zero (mul_ne_zero (ha hm) (pow_ne_zero 2 hn)) hv
  omega

private lemma gaussian_unit (u : GaussianIntˣ) : (u : GaussianInt)^4 = 1 := by
  have h := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  have h' := GaussianInt.norm_nonneg u
  have h1 : (u : GaussianInt).norm = 1 := by omega
  rw [Zsqrtd.norm_def] at h1
  let z : GaussianInt := u
  have he : z.re^2 + z.im^2 = 1 := by dsimp [z]; linear_combination h1
  have hx : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by
    have : z.re^2 ≤ 1 := by nlinarith [sq_nonneg z.im]
    have : -1 ≤ z.re ∧ z.re ≤ 1 := by constructor <;> nlinarith
    omega
  have hy : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
    have : z.im^2 ≤ 1 := by nlinarith [sq_nonneg z.re]
    have : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith
    omega
  change z^4 = 1
  have h4 : z^4 = z*z*(z*z) := by ring
  apply Zsqrtd.ext <;> rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;>
    norm_num [hx, hy] at he <;> norm_num [h4, Zsqrtd.re_mul, Zsqrtd.im_mul, hx, hy]

private lemma gaussian_no_power (z : GaussianInt) {m : ℕ} (hm : m ≠ 0)
    (hr : (z ^ (2*m+1)).re = 1) (hi : Even (z ^ (2*m+1)).im) :
    (z ^ (2*m+1)).im = 0 := by
  have hd := (gaussian_dvd z m).2
  rw [hr] at hd
  have he := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hd)
  have hn : ¬Even (z.norm ^ (2*m+1)) := by
    have hp : z.norm ^ (2*m+1) = (z ^ (2*m+1)).norm :=
      (map_pow Zsqrtd.normMonoidHom z _).symm
    rw [hp, Zsqrtd.norm_def, hr]
    have ht := hi.mul_right (z ^ (2*m+1)).im
    rw [Int.even_iff] at ht ⊢
    simp only [one_mul, neg_mul, sub_neg_eq_add]
    omega
  have hi' : Even z.im := by
    rw [Int.even_pow] at hn
    have hnn : ¬Even z.norm := fun h => hn ⟨h, by omega⟩
    have hnr : z.norm = 1 + z.im*z.im := by
      rw [Zsqrtd.norm_def]; rcases he with h|h <;> rw [h] <;> ring
    rw [hnr, Int.even_add, Int.even_mul] at hnn
    simp at hnn
    exact hnn
  obtain ⟨t,ht⟩ := hi'
  rcases he with h|h
  · have hz : z = (⟨1, 2*t⟩ : GaussianInt) := Zsqrtd.ext h (by dsimp; omega)
    rw [hz] at hr ⊢
    have ht0 := gaussian_re t hm (Or.inl hr)
    rw [ht0, mul_zero, show (⟨1,0⟩ : GaussianInt) = 1 from rfl, one_pow]
    rfl
  · have hz : z = -(⟨1, 2*(-t)⟩ : GaussianInt) := by
      apply Zsqrtd.ext <;> simp <;> omega
    rw [hz, (show Odd (2*m+1) from ⟨m,rfl⟩).neg_pow] at hr ⊢
    rw [Zsqrtd.re_neg] at hr
    have ht0 := gaussian_re (-t) hm (Or.inr (by linarith))
    rw [ht0, mul_zero, show (⟨1,0⟩ : GaussianInt) = 1 from rfl, one_pow]
    rfl

private lemma no_odd_power {x y m : ℕ} (hx : 0 < x) (he : Even x) (hm : m ≠ 0)
    (h : y ^ (2*m+1) = 1 + x ^ 2) : False := by
  let A : GaussianInt := ⟨1, x⟩
  let B : GaussianInt := ⟨1, -(x : ℤ)⟩
  have hc : IsCoprime A B := by
    obtain ⟨t,ht⟩ := he
    refine ⟨⟨1, -(t : ℤ)⟩, ⟨0, -(t : ℤ)⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [A, B, Zsqrtd.re_mul, Zsqrtd.im_mul, ht]
    ring
  have hp : A * B = (y : GaussianInt) ^ (2*m+1) := by
    rw [← Nat.cast_pow, h, Zsqrtd.natCast_val]
    apply Zsqrtd.ext <;> simp [A, B, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc hp
  let z := d * (u : GaussianInt) ^ (2*m+1)
  have hz : z ^ (2*m+1) = A := by
    unfold z
    rw [mul_pow, ← pow_mul, show (2*m+1)*(2*m+1) = 4*(m*m+m)+1 by ring,
      pow_succ (u : GaussianInt), pow_mul (u : GaussianInt), gaussian_unit, one_pow, one_mul, hu]
  have hi := gaussian_no_power z hm (by rw [hz])
    (by rw [hz]; change Even (x : ℤ); exact_mod_cast he)
  rw [hz] at hi
  change (x : ℤ) = 0 at hi
  omega

private lemma only_prime {b : ℕ} (hb : 2 ≤ b) (h : IsPrimePow (1 + b^256)) :
    Nat.Prime (1 + b^256) := by
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff _).mp h
  by_cases hk1 : k = 1
  · rw [hk1, pow_one] at hpk
    rwa [← hpk]
  let x := b ^ 128
  have hx : 0 < x := pow_pos (by omega) _
  have he : p^k = 1 + x^2 := by
    dsimp [x]
    rw [← pow_mul]
    exact hpk
  exfalso
  rcases Nat.even_or_odd k with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [hm, pow_add] at he
    rcases lt_or_ge x (p^m) with hlt | hge
    · nlinarith [Nat.mul_self_le_mul_self (show x+1 ≤ p^m by omega)]
    · nlinarith [Nat.mul_self_le_mul_self hge]
  rw [hm] at he
  rcases Nat.even_or_odd x with hxe | hxo
  · exact no_odd_power hx hxe (by omega) he
  · have hdiv : 2 ∣ p^(2*m+1) := by
      rw [he, ← even_iff_two_dvd]
      exact Odd.add_odd (by decide) hxo.pow
    have hp2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hdiv
    have h4 : 4 ∣ p^(2*m+1) :=
      dvd_trans (show 4 ∣ p^2 from pow_dvd_pow_of_dvd hp2 2) (pow_dvd_pow p (by omega))
    rw [he] at h4
    obtain ⟨t, ht⟩ := hxo
    rw [ht, show 1 + (2*t+1)^2 = 4*(t^2+t)+2 by ring] at h4
    omega

open ArithmeticFunction

/- Selberg's second logarithmic weight.  Dirichlet convolution with μ removes ζ
   after differentiating Λ * ζ = log. -/
private lemma selberg (N : ℕ) :
    (∑ d ∈ N.divisorsAntidiagonal,
      (moebius d.1 : ℝ) * Real.log (d.2 : ℝ) ^ 2) =
    vonMangoldt N * Real.log N + (vonMangoldt * vonMangoldt) N := by
  let L : ArithmeticFunction ℝ := ⟨fun n => (Real.log n)^2, by simp⟩
  let W : ArithmeticFunction ℝ := ⟨fun n => vonMangoldt n * Real.log n, by simp⟩
  let Z : ArithmeticFunction ℝ := (zeta : ArithmeticFunction ℝ)
  let M : ArithmeticFunction ℝ := (moebius : ArithmeticFunction ℝ)
  have hL : L = W * Z + vonMangoldt * ArithmeticFunction.log := by
    apply ArithmeticFunction.ext
    intro n
    have he : Real.log n = (vonMangoldt * Z) n := by
      rw [show vonMangoldt * Z = ArithmeticFunction.log from vonMangoldt_mul_zeta, log_apply]
    change Real.log n ^ 2 = (W * Z) n + (vonMangoldt * ArithmeticFunction.log) n
    rw [sq]
    calc
      _ = (vonMangoldt * Z) n * Real.log n := by rw [← he]
      _ = _ := by
        simp only [ArithmeticFunction.mul_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro d hd
        obtain ⟨heq,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
        have hne : d.1 ≠ 0 ∧ d.2 ≠ 0 := mul_ne_zero_iff.mp (heq ▸ hn : d.1*d.2 ≠ 0)
        have hZ : Z d.2 = 1 := by simp [Z, ArithmeticFunction.natCoe_apply, hne.2]
        rw [hZ, log_apply, ← heq, Nat.cast_mul,
          Real.log_mul (by exact_mod_cast hne.1) (by exact_mod_cast hne.2)]
        change vonMangoldt d.1 * 1 * _ =
          vonMangoldt d.1 * Real.log d.1 * 1 + vonMangoldt d.1 * Real.log d.2
        ring
  have hc : M * L = W + vonMangoldt * vonMangoldt := by
    rw [hL, mul_add, mul_left_comm M W, mul_left_comm M vonMangoldt,
      show M * Z = 1 from coe_moebius_mul_coe_zeta,
      show M * ArithmeticFunction.log = vonMangoldt from moebius_mul_log_eq_vonMangoldt,
      mul_one]
  have he := congrArg (fun f : ArithmeticFunction ℝ => f N) hc
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.add_apply, M,
    ArithmeticFunction.intCoe_apply] at he
  rw [ArithmeticFunction.mul_apply]
  exact he

/- Every divisor pair of 1 + b^256 has exactly one member at most b^128.
   The factor 1 has von Mangoldt weight zero. -/
private lemma pair_split (b : ℕ) (hb : 2 ≤ b) :
    let F : ℕ := 1 + b^256
    (vonMangoldt * vonMangoldt) F =
      2 * ∑ d ∈ F.divisorsAntidiagonal.filter (fun d => 2 ≤ d.1 ∧ d.1 ≤ b^128),
        vonMangoldt d.1 * vonMangoldt d.2 := by
  intro F
  let S := F.divisorsAntidiagonal
  let w : ℕ × ℕ → ℝ := fun d => vonMangoldt d.1 * vonMangoldt d.2
  have hs : ∀ d ∈ S, ¬d.1 ≤ b^128 ↔ d.2 ≤ b^128 := by
    intro d hd
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have ht : d.1*d.2 = 1 + (b^128)*(b^128) := by
      rw [he, ← pow_add]
    have hp : 0 < b^128 := pow_pos (by omega) _
    constructor
    · intro h
      by_contra hn
      have hl := Nat.mul_le_mul (show b^128+1 ≤ d.1 by omega) (show b^128+1 ≤ d.2 by omega)
      nlinarith
    · intro h hn
      have := Nat.mul_le_mul hn h
      omega
  have hx : (∑ d ∈ S.filter (fun d => ¬d.1 ≤ b^128), w d) =
      ∑ d ∈ S.filter (fun d => d.1 ≤ b^128), w d := by
    apply Finset.sum_bij (fun d _ => d.swap)
    · intro d hd
      obtain ⟨hd, ht⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hd, (hs d hd).mp ht⟩
    · intro d _ e _ h
      simpa using congrArg Prod.swap h
    · intro d hd
      obtain ⟨hd, ht⟩ := Finset.mem_filter.mp hd
      have hd' : d.swap ∈ S := Nat.swap_mem_divisorsAntidiagonal.mpr hd
      exact ⟨d.swap, Finset.mem_filter.mpr ⟨hd', (hs d.swap hd').mpr ht⟩, rfl⟩
    · intro d _
      exact mul_comm _ _
  have he : (∑ d ∈ S.filter (fun d => d.1 ≤ b^128), w d) =
      ∑ d ∈ S.filter (fun d => 2 ≤ d.1 ∧ d.1 ≤ b^128), w d := by
    symm
    apply Finset.sum_subset
    · intro d hd
      obtain ⟨hd, _, ht⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hd, ht⟩
    · intro d hd h
      obtain ⟨hd, ht⟩ := Finset.mem_filter.mp hd
      have hn := (Nat.mem_divisorsAntidiagonal.mp hd)
      have hpos : d.1 ≠ 0 := by
        intro hz
        exact hn.2 (by rw [← hn.1, hz, zero_mul])
      have hlt : ¬2 ≤ d.1 := fun h2 => h (Finset.mem_filter.mpr ⟨hd,h2,ht⟩)
      have h1 : d.1 = 1 := by omega
      simp [w, h1]
  rw [ArithmeticFunction.mul_apply]
  change (∑ d ∈ S, w d) = 2 * ∑ d ∈ S.filter (fun d => 2 ≤ d.1 ∧ d.1 ≤ b^128), w d
  rw [← Finset.sum_filter_add_sum_filter_not S (fun d => d.1 ≤ b^128) w, hx, he, two_mul]

private lemma detect (b : ℕ) (hb : 2 ≤ b) :
    let F : ℕ := 1 + b^256
    (∑ d ∈ F.divisorsAntidiagonal, (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)^2) /
      Real.log F ^ 2 - (vonMangoldt * vonMangoldt) F / Real.log F ^ 2 =
      if F.Prime then (1 : ℝ) else 0 := by
  intro F
  rw [← sub_div, selberg F, add_sub_cancel_right]
  split_ifs with hp
  · have hf : 1 < (F : ℝ) := by
      exact_mod_cast hp.one_lt
    rw [vonMangoldt_apply_prime hp, ← sq, div_self (pow_ne_zero 2 (Real.log_pos hf).ne')]
  · have hnp : ¬IsPrimePow F := fun h => hp (only_prime hb h)
    rw [vonMangoldt_apply, if_neg hnp, zero_mul, zero_div]

private lemma detect_sum (n : ℕ) :
    (∑ b ∈ Finset.Icc 2 (10^n - 1 : ℕ),
      let F : ℕ := 1 + b^256
      (∑ d ∈ F.divisorsAntidiagonal, (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)^2) /
        Real.log F ^ 2) -
    (∑ b ∈ Finset.Icc 2 (10^n - 1 : ℕ),
      let F : ℕ := 1 + b^256
      (2 * ∑ d ∈ F.divisorsAntidiagonal.filter (fun d => 2 ≤ d.1 ∧ d.1 ≤ b^128),
        vonMangoldt d.1 * vonMangoldt d.2) / Real.log F ^ 2) = (a n : ℝ) := by
  unfold a
  rw [← Finset.sum_sub_distrib, ← Finset.sum_boole]
  refine Finset.sum_congr rfl ?_
  intro b hb
  have h := (Finset.mem_Icc.mp hb).1
  have hv := detect b h
  dsimp only at hv ⊢
  rw [pair_split b h] at hv
  exact hv

/- The linear part of the logarithm of the Euler product. The residue computation
   and all summable errors are handled below. -/
def H1 : Prop := ∃ L : ℝ, Tendsto (fun N : ℕ =>
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if p = 2 then 0 else if 512 ∣ p - 1 then (-255 : ℝ) else 1) / p)
    atTop (𝓝 L)

/- Selberg's second logarithmic weight, averaged over the bases. This sum tests
   divisibility and includes both prime and two-prime contributions. -/
def H2 : Prop := Tendsto (fun n : ℕ =>
    (∑ b ∈ Finset.Icc 2 (10^n - 1 : ℕ),
      let F : ℕ := 1 + b^256
      (∑ d ∈ F.divisorsAntidiagonal,
        (ArithmeticFunction.moebius d.1 : ℝ) * Real.log (d.2 : ℝ)^2) / Real.log F ^ 2) /
      ((10 : ℝ)^n / Real.log ((10 : ℝ)^n)) - 2 * partialConst (10^n))
    atTop (𝓝 0)

/- Bilinear estimate over proper factor pairs only. The smaller factor is between
   2 and b^128. The factor 2 accounts for the two possible orders of the pair. -/
def H3 : Prop := Tendsto (fun n : ℕ =>
    (∑ b ∈ Finset.Icc 2 (10^n - 1 : ℕ),
      let F : ℕ := 1 + b^256
      (2 * ∑ d ∈ F.divisorsAntidiagonal.filter (fun d => 2 ≤ d.1 ∧ d.1 ≤ b^128),
        ArithmeticFunction.vonMangoldt d.1 * ArithmeticFunction.vonMangoldt d.2) /
        Real.log F ^ 2) / ((10 : ℝ)^n / Real.log ((10 : ℝ)^n)) - partialConst (10^n))
    atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a215698_c2.main := by
  intro h1 h2 h3
  obtain ⟨C, hC, hP⟩ := product_limit h1
  refine ⟨C, hP, ?_⟩
  have hn : Tendsto (fun n : ℕ => (10 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hr : Tendsto (fun n : ℕ => (10 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  unfold H2 at h2
  unfold H3 at h3
  have hlim : Tendsto (fun n : ℕ => (a n : ℝ) / ((10 : ℝ)^n / Real.log ((10 : ℝ)^n)))
      atTop (𝓝 C) := by
    have hl := (h2.sub h3).add (hP.comp hn)
    rw [sub_zero, zero_add] at hl
    apply hl.congr'
    filter_upwards with n
    rw [← detect_sum n, sub_div]
    simp only [Function.comp_apply]
    ring
  have hscale : (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n => C * ((10 : ℝ)^n / Real.log ((10 : ℝ)^n))) := by
    have hp := (scale_top.comp hr).eventually (eventually_gt_atTop 0)
    apply (isEquivalent_iff_tendsto_one (hp.mono fun _ h => mul_ne_zero hC.ne' h.ne')).mpr
    have hdiv := hlim.div (tendsto_const_nhds (x := C)) hC.ne'
    rw [div_self hC.ne'] at hdiv
    apply hdiv.congr'
    filter_upwards with n
    change (a n : ℝ) / ((10 : ℝ)^n / Real.log ((10 : ℝ)^n)) / C =
      (a n : ℝ) / (C * ((10 : ℝ)^n / Real.log ((10 : ℝ)^n)))
    ring
  exact hscale.trans ((IsEquivalent.refl (u := fun _ : ℕ => C)).mul
    (li_scale.comp_tendsto hr).symm)

end OMA.R_oeis_a215698_c2_R1

