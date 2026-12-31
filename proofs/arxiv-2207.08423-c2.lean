import OMAStatements.S_arxiv_2207_08423_c2
-- Credit: @pankajarm
-- The mathematics of the stability criterion is due to Mathieu Bajodek,
-- Alexandre Seuret and Frederic Gouaisbaut, On the necessity of sufficient
-- LMI conditions for time-delay systems arising from Legendre approximation,
-- arXiv:2207.08423v1 (2022), Theorem 2, Lemma 2 and Theorem 4.
-- Their Theorem 5 gives an order estimate. Here the estimate uses the
-- Bernstein variance and the same Lyapunov boundary problem. The authors
-- credit Seuret and Gouaisbaut for sufficiency and Kharitonov, Time-Delay
-- Systems (2013), Theorem 2.11, for the complete functional derivative.
-- This proof derives the derivative and existence of the matrix directly.
-- The parent statement by @unbowedgod (#140021, 2026-11-30), proof by
-- @DanielZagaynov (#203067, 2026-12-06), shorter proof by @markbentzjr
-- (#307223, 2026-12-17) and review by @CydeWeys (#197463, 2026-12-05)
-- concern the reflected Legendre symmetry. No upstream proof or reduction
-- is used. Only this Lean proof is claimed.

namespace OMA.S_arxiv_2207_08423_c2
open Set

variable {X Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]

open MeasureTheory Filter

-- Includes L01_Moving and L02_Steps.
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- Continuous parameter dependence, including both endpoints.
omit [CompleteSpace E] in
theorem param_cont {D : Type} [TopologicalSpace D] [FirstCountableTopology D]
    [LocallyCompactSpace D] {f : D → ℝ → E} {a b : D → ℝ}
    (hf : Continuous (Function.uncurry f)) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => ∫ s in a t..b t, f t s) := by
  let g : D → ℝ → E := fun t s => f t ((b t - a t) * s + a t)
  have hg : Continuous (Function.uncurry g) := hf.comp (f := fun p : D × ℝ => (p.1, (b p.1 - a p.1) * p.2 + a p.1)) (by fun_prop)
  have hi : Continuous (fun t => ∫ s in (0 : ℝ)..1, g t s) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous hg isCompact_Icc
  convert (hb.sub ha).smul hi using 1
  funext t
  change _ = (b t - a t) • ∫ s in (0 : ℝ)..1, f t ((b t - a t) * s + a t)
  rw [intervalIntegral.smul_integral_comp_mul_add]
  simp

theorem fixed_integral {f g : ℝ → ℝ → E} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ t s, HasDerivAt (fun u => f u s) (g t s) t) (a b t : ℝ) :
    HasDerivAt (fun u => ∫ s in a..b, f u s) (∫ s in a..b, g t s) t := by
  have hc : Continuous (fun u => ∫ s in a..b, g u s) :=
    param_cont hg continuous_const continuous_const
  have eq (u : ℝ) : (∫ s in a..b, f u s) =
      (∫ s in a..b, f t s) + ∫ v in t..u, ∫ s in a..b, g v s := by
    rw [intervalIntegral_intervalIntegral_swap]
    · simp_rw [fun s => intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => hd v s) ((show Continuous (fun v => g v s) from
          hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t u)]
      rw [intervalIntegral.integral_sub
        ((show Continuous (f u) from hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
        ((show Continuous (f t) from hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)]
      abel
    · exact (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [funext eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

theorem endpoint {f : ℝ → ℝ → E} (hf : Continuous (Function.uncurry f)) (c t : ℝ) :
    HasDerivAt (fun u => ∫ s in t+c..u+c, f u s) (f t (t+c)) t := by
  let g : ℝ → ℝ → E := fun u s => f u ((u-t)*s+(t+c))
  have hg : Continuous (Function.uncurry g) := hf.comp (f := fun p : ℝ × ℝ => (p.1, (p.1-t)*p.2+(t+c))) (by fun_prop)
  have hi : Continuous (fun u => ∫ s in (0 : ℝ)..1, g u s) :=
    param_cont hg continuous_const continuous_const
  have eq (u : ℝ) : (∫ s in t+c..u+c, f u s) = (u-t) • ∫ s in (0 : ℝ)..1, g u s := by
    unfold g
    rw [intervalIntegral.smul_integral_comp_mul_add]
    rw [mul_zero, zero_add, mul_one, show u-t+(t+c) = u+c by ring]
  rw [hasDerivAt_iff_tendsto_slope]
  have hs : slope (fun u => ∫ s in t+c..u+c, f u s) t =ᶠ[nhdsWithin t {t}ᶜ]
      fun u => ∫ s in (0 : ℝ)..1, g u s := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hne : u - t ≠ 0 := sub_ne_zero.mpr hu
    rw [slope_def_module, eq, intervalIntegral.integral_same, sub_zero, inv_smul_smul₀ hne]
  apply Tendsto.congr' hs.symm
  simpa [g, intervalIntegral.integral_const] using (hi.continuousAt (x := t)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {t}ᶜ))

theorem moving_ends {f g : ℝ → ℝ → E} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ t s, HasDerivAt (fun u => f u s) (g t s) t) (h t : ℝ) :
    HasDerivAt (fun u => ∫ s in u-h..u, f u s)
      (f t t - f t (t-h) + ∫ s in t-h..t, g t s) t := by
  have d1 := endpoint hf 0 t
  have d2 := endpoint hf (-h) t
  simp only [add_zero, ← sub_eq_add_neg] at d1 d2
  apply ((d1.sub d2).add (fixed_integral hf hg hd (t-h) t t)).congr_of_eventuallyEq
  filter_upwards with u
  have hc : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable (u-h) (t-h)) (hc.intervalIntegrable (t-h) t)
  rw [intervalIntegral.integral_symm (t-h) (u-h)] at e2
  have e3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable (u-h) t) (hc.intervalIntegrable t u)
  change (∫ s in u-h..u, f u s) = ((∫ s in t..u, f u s) - (∫ s in t-h..u-h, f u s)) + ∫ s in t-h..t, f u s
  rw [← e3, ← e2]
  abel
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem extend_deriv {h : ℝ} (hh : 0 < h) {f g : ℝ → F}
    (hf : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (g s) (Icc 0 h) s)
    (hg : ContinuousOn g (Icc 0 h)) :
    ∃ (p q : ℝ → F), Continuous p ∧ Continuous q ∧ (∀ s, HasDerivAt p (q s) s) ∧
      EqOn p f (Icc 0 h) ∧ EqOn q g (Icc 0 h) := by
  let q : ℝ → F := fun s => g (projIcc 0 h hh.le s)
  have cq : Continuous q := hg.domRestrict.comp continuous_projIcc
  have eq : EqOn q g (Icc 0 h) := fun s hs => by simp [q, projIcc_of_mem _ hs]
  let p : ℝ → F := fun s => f 0 + ∫ x in (0 : ℝ)..s, q x
  have dp (s : ℝ) : HasDerivAt p (q s) s :=
    (intervalIntegral.integral_hasDerivAt_right (cq.intervalIntegrable 0 s)
      cq.aestronglyMeasurable.stronglyMeasurableAtFilter cq.continuousAt).const_add _
  refine ⟨p, q, continuous_iff_continuousAt.mpr (fun s => (dp s).continuousAt), cq, dp, ?_, eq⟩
  intro s hs
  have sub : Icc 0 s ⊆ Icc 0 h := Icc_subset_Icc le_rfl hs.2
  have cf : ContinuousOn f (Icc 0 s) := fun x hx =>
    ((hf x (sub hx)).mono sub).continuousWithinAt
  have itr : (∫ x in (0 : ℝ)..s, q x) = f s - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 cf _ (cq.intervalIntegrable _ _)
    intro x hx
    have hx' : x ∈ Ioo 0 h := ⟨hx.1,hx.2.trans_le hs.2⟩
    rw [eq (Ioo_subset_Icc_self hx')]
    exact (hf x (Ioo_subset_Icc_self hx')).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)
  dsimp [p]
  rw [itr]
  abel

theorem moving {h : ℝ} (hh : 0 < h) (z : ℝ → E) (f g : ℝ → E →L[ℝ] F)
    (hz : Continuous z) (hf : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (g s) (Icc 0 h) s)
    (hg : ContinuousOn g (Icc 0 h)) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..h, f s (z (t - h + s)))
      (f h (z t) - f 0 (z (t - h)) - ∫ s in (0 : ℝ)..h, g s (z (t - h + s))) t := by
  obtain ⟨p,q,cp,cq,dp,ep,eq⟩ := extend_deriv hh hf hg
  let K := fun u s => p (s - (u-h)) (z s)
  let J := fun u s => -q (s - (u-h)) (z s)
  have d : ∀ u s, HasDerivAt (fun v => K v s) (J u s) u := by
    intro u s
    have ds := (hasDerivAt_const u s).sub ((hasDerivAt_id' u).sub_const h)
    simpa [K, J, Function.comp_def] using
      (((dp _).scomp u ds).clm_apply (hasDerivAt_const u (z s)))
  have hd := moving_ends (f := K) (g := J) (by unfold K Function.uncurry; fun_prop)
    (by unfold J Function.uncurry; fun_prop) d h t
  have shift (a : ℝ → E →L[ℝ] F) (u : ℝ) :
      (∫ s in (0 : ℝ)..h, a s (z (u-h+s))) =
        ∫ s in u-h..u, a (s-(u-h)) (z s) := by
    have e := intervalIntegral.integral_comp_add_left
      (fun s => a (s-(u-h)) (z s)) (a := 0) (b := h) (u-h)
    simpa [sub_add_cancel, add_sub_cancel_left] using e
  have conv (a b : ℝ → E →L[ℝ] F) (e : EqOn a b (Icc 0 h)) (u : ℝ) :
      (∫ s in (0 : ℝ)..h, a s (z (u-h+s))) = ∫ s in (0 : ℝ)..h, b s (z (u-h+s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    exact fun s hs => by simp only [e hs]
  unfold K J at hd
  rw [intervalIntegral.integral_neg, ← shift q, conv q g eq, sub_sub_cancel, sub_self,
    ep (right_mem_Icc.mpr hh.le), ep (left_mem_Icc.mpr hh.le), ← sub_eq_add_neg] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with u
  rw [← shift p, conv p f ep]
end

omit [FiniteDimensional ℝ Z] in
theorem triangle {h : ℝ} (_hh : 0 < h) (z : ℝ → Z) (G : ℝ → Z →L[ℝ] Z)
    (hz : Continuous z) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..h, ∫ r in s..h,
      inner ℝ (z (t-h+s)) (G (r-s) (z (t-h+r))))
      ((∫ s in (0 : ℝ)..h, inner ℝ (z (t-h+s)) (G (h-s) (z t))) -
       ∫ s in (0 : ℝ)..h, inner ℝ (z (t-h)) (G s (z (t-h+s)))) t := by
  let F := fun s r => inner ℝ (z s) (G (r-s) (z r))
  let K := fun u s => ∫ r in s..u, F s r
  have cF : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have cK : Continuous (Function.uncurry K) := by
    apply param_cont (f := fun p : ℝ × ℝ => F p.2) (a := Prod.snd) (b := Prod.fst)
    · exact cF.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)) (by fun_prop)
    · exact continuous_snd
    · exact continuous_fst
  have dk (u s : ℝ) : HasDerivAt (fun v => K v s) (F s u) u := by
    have cf : Continuous (F s) := cF.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable s u)
      cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have hd := moving_ends (g := fun u s => F s u) cK (cF.comp continuous_swap) dk h t
  have shift (u : ℝ) (f : ℝ → ℝ) :
      (∫ s in (0 : ℝ)..h, f (u-h+s)) = ∫ s in u-h..u, f s := by
    rw [intervalIntegral.integral_comp_add_left, add_zero, sub_add_cancel]
  have eq (u : ℝ) : (∫ s in (0 : ℝ)..h, ∫ r in s..h,
      inner ℝ (z (u-h+s)) (G (r-s) (z (u-h+r)))) = ∫ s in u-h..u, K u s := by
    rw [← shift]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [K]
    have e := intervalIntegral.integral_comp_add_left (F (u-h+s)) (a := s) (b := h) (u-h)
    rw [sub_add_cancel] at e
    rw [← e]
    simp [F]
  rw [funext eq]
  unfold K at hd
  rw [intervalIntegral.integral_same, zero_sub, neg_add_eq_sub] at hd
  rw [← shift t (fun s => F s t), ← shift t (F (t-h))] at hd
  simpa [F, K, show ∀ s, t - (t-h+s) = h-s from fun s => by ring] using hd

-- A global solution of the forced linear ODE, then the method of steps.
variable {h : ℝ} {A : X →L[ℝ] X} {B : Z →L[ℝ] X} {C : X →L[ℝ] Z}
  {φ x : ℝ → X}

theorem forced (A : X →L[ℝ] X) (f : ℝ → X) (cf : Continuous f) (a : ℝ) (v : X) :
    ∃ w : ℝ → X, w a = v ∧ ∀ t, HasDerivAt w (A (w t) + f t) t := by
  let : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  let E : ℝ → (X →L[ℝ] X) := fun t : ℝ => NormedSpace.exp (t • A)
  let g := fun t => E (-t) (f t)
  have ce : Continuous E := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const A t).continuousAt
  have cg : Continuous g := by unfold g; fun_prop
  have ee (t : ℝ) (x : X) : E t (E (-t) x) = x := by
    change (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) x = x
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right (-t))]
    simp
  refine ⟨fun t => E t (E (-a) v + ∫ s in a..t, g s), by simp [ee], ?_⟩
  intro t
  have dg := (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable a t)
    cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).const_add (E (-a) v)
  have de : HasDerivAt E (A * E t) t := hasDerivAt_exp_smul_const' A t
  change HasDerivAt _ (A (E t (E (-a) v + ∫ s in a..t, g s)) + f t) t
  have d := de.clm_apply dg
  change HasDerivAt _ (A (E t (E (-a) v + ∫ s in a..t, g s)) + E t (g t)) t at d
  simpa only [g, ee] using d

omit [FiniteDimensional ℝ Z] in
theorem step_deriv (hx : Solution h A B C φ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (A (x t) + B (C (x (t-h)))) t := by
  have c := hx.1
  let f := fun s => A (x s) + B (C (x (s-h)))
  have cf : Continuous f := by unfold f; fun_prop
  apply ((intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).const_add
    (x 0)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact hx.2.2 u (le_of_lt hu)

theorem exists_solution (hh : 0 < h) (φ : ℝ → X) (hφ : Continuous φ) :
    ∃ x, Solution h A B C φ x := by
  let b := fun n : ℕ => (n : ℝ) * h
  let step := fun (n : ℕ) (x : ℝ → X) => Continuous x ∧ EqOn x φ (Iic 0) ∧
    ∀ t ∈ Icc 0 (b n), x t = x 0 + ∫ s in (0 : ℝ)..t, (A (x s) + B (C (x (s-h))))
  have extend (n : ℕ) (x : ℝ → X) (hx : step n x) :
      ∃ y, step (n+1) y ∧ EqOn y x (Iic (b n)) := by
    let a := b n
    have ha : 0 ≤ a := by unfold a b; positivity
    have hb : b (n+1) = a + h := by simp [a, b, add_mul]
    have cx := hx.1
    obtain ⟨w, wa, dw⟩ := forced A (fun t => B (C (x (t-h)))) (by fun_prop) a (x a)
    have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
    let y := (Iic a).piecewise x w
    have cy : Continuous y := cx.piecewise (by simpa [frontier_Iic] using wa.symm) cw
    have eq : EqOn y x (Iic a) := fun s hs => if_pos hs
    have ey : y 0 = x 0 := eq ha
    let F := fun s => A (y s) + B (C (y (s-h)))
    have cF : Continuous F := by unfold F; fun_prop
    have early (t : ℝ) (ht : 0 ≤ t) (hta : t ≤ a) :
        y t = y 0 + ∫ s in (0 : ℝ)..t, F s := by
      rw [eq hta, ey, hx.2.2 t ⟨ht,hta⟩]
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro s hs
      have hsa := hs.2.trans hta
      unfold F
      rw [eq hsa, eq (show s-h ≤ a by linarith)]
    refine ⟨y, ⟨cy, fun s hs => (eq (le_trans hs ha)).trans (hx.2.1 hs), ?_⟩, eq⟩
    intro t ht
    rcases le_total t a with ht'|ht'
    · exact early t ht.1 ht'
    have val : (∫ s in a..t, F s) = w t - w a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht' cw.continuousOn _
        (cF.intervalIntegrable a t)
      intro s hs
      have hs' : s-h ≤ a := by linarith [hs.2, ht.2]
      have ey' : y s = w s := if_neg (not_le.mpr hs.1)
      unfold F
      rw [ey', eq hs']
      exact dw s
    have e : y t = w t := by
      rcases ht'.eq_or_lt with rfl|hlt
      · exact (eq (mem_Iic.mpr (le_refl a))).trans wa.symm
      · exact if_neg (not_le.mpr hlt)
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals
      (cF.intervalIntegrable 0 a) (cF.intervalIntegrable a t), val, ← add_assoc,
      ← early a ha le_rfl, eq (mem_Iic.mpr (le_refl a)), wa]
    abel
  have initial : step 0 φ := by
    refine ⟨hφ, fun _ _ => rfl, ?_⟩
    intro t ht
    have : t = 0 := le_antisymm (by simpa [b] using ht.2) ht.1
    simp [this]
  let next : ∀ n, {x // step n x} → {x // step (n+1) x} :=
    fun n x => ⟨(extend n x.val x.property).choose, (extend n x.val x.property).choose_spec.1⟩
  let u : ∀ n, {x // step n x} := Nat.rec ⟨φ, initial⟩ next
  have co (n m : ℕ) (hn : n ≤ m) : EqOn (u m).val (u n).val (Iic (b n)) := by
    induction m, hn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m h ih =>
      intro s hs
      have hm : b n ≤ b m := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hh.le
      exact ((extend m _ (u m).property).choose_spec.2 (le_trans hs hm)).trans (ih hs)
  have ex (s : ℝ) : ∃ n, s < b n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (s / h)
    exact ⟨n, (div_lt_iff₀ hh).mp hn⟩
  let v := fun s => (u (ex s).choose).val s
  have agree (n : ℕ) : EqOn v (u n).val (Iic (b n)) := by
    intro s hs
    rcases le_total n (ex s).choose with hnm|hmn
    · exact co n _ hnm hs
    · exact (co _ n hmn (ex s).choose_spec.le).symm
  refine ⟨v, continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩
  · intro s
    exact (u (ex s).choose).property.1.continuousAt.congr (by
      filter_upwards [Iio_mem_nhds (ex s).choose_spec] with t ht
      exact (agree _ (mem_Iic.mpr (le_of_lt (mem_Iio.mp ht)))).symm)
  · intro s hs
    exact (u (ex s).choose).property.2.1 hs.2
  · intro t ht
    obtain ⟨n, hn⟩ := ex t
    rw [agree n hn.le, agree n (ht.trans hn.le), (u n).property.2.2 t ⟨ht,hn.le⟩]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    have hsb := hs.2.trans hn.le
    simp only [agree n hsb, agree n (show s-h ≤ b n by linarith)]

open ContinuousLinearMap

noncomputable def energy (h : ℝ) (B : Z →L[ℝ] X) (U : ℝ → X →L[ℝ] X)
    (x : X) (z : ℝ → Z) : ℝ :=
  inner ℝ x (U 0 x) + 2 * inner ℝ x (∫ s in (0 : ℝ)..h, U s (B (z s))) +
    2 * ∫ s in (0 : ℝ)..h, ∫ r in s..h, inner ℝ (z s) (B.adjoint (U (r-s) (B (z r))))

noncomputable def rate (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (U : ℝ → X →L[ℝ] X) (s : ℝ) : X →L[ℝ] X :=
  A.adjoint.comp (U s) + (B.comp C).adjoint.comp (U (h-s)).adjoint

def Equation (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (U : ℝ → X →L[ℝ] X) (W : X →L[ℝ] X) : Prop :=
  (U 0).adjoint = U 0 ∧
    A.adjoint.comp (U 0) + (U 0).comp A + (B.comp C).adjoint.comp (U h).adjoint +
      (U h).comp (B.comp C) = -W ∧
    ∀ s ∈ Icc 0 h, HasDerivWithinAt U (rate h A B C U s) (Icc 0 h) s

variable {U : ℝ → X →L[ℝ] X} {W : X →L[ℝ] X}

omit [FiniteDimensional ℝ Z] in
theorem boundary_scalar (hu : Equation h A B C U W) (v y : X) :
    inner ℝ v (U 0 (A v + y)) + inner ℝ (A v + y) (U 0 v) +
      2 * inner ℝ v (U h (B (C v)) - U 0 y) = -inner ℝ v (W v) := by
  have e := congrArg (fun D : X →L[ℝ] X => inner ℝ v (D v)) hu.2.1
  simp only [add_apply, comp_apply, neg_apply, inner_add_right, inner_neg_right,
    adjoint_inner_right] at e
  rw [real_inner_comm v (U h (B (C v)))] at e
  have e' : inner ℝ y (U 0 v) = inner ℝ v (U 0 y) := by
    nth_rw 1 [← hu.1]
    rw [adjoint_inner_right, real_inner_comm]
  rw [map_add, inner_add_left, inner_add_right, inner_sub_right, e']
  linarith

theorem rate_scalar (s : ℝ) (v : X) (w y : Z) :
    inner ℝ (A v + B y) (U s (B w)) - inner ℝ v (rate h A B C U s (B w)) +
      inner ℝ w (B.adjoint (U (h-s) (B (C v)))) -
      inner ℝ y (B.adjoint (U s (B w))) = 0 := by
  simp only [rate, add_apply, comp_apply, inner_add_left, inner_add_right, adjoint_inner_right]
  rw [real_inner_comm (U (h-s) _) (B w)]
  abel

set_option maxHeartbeats 800000 in
theorem energy_deriv (hh : 0 < h) (hu : Equation h A B C U W)
    (hx : Solution h A B C φ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => energy h B U (x t) (fun s => C (x (t-h+s))))
      (-inner ℝ (x t) (W (x t))) t := by
  have cx := hx.1
  let z := fun t => C (x t)
  have cz : Continuous z := by unfold z; fun_prop
  let f := fun s => (U s).comp B
  let g := fun s => (rate h A B C U s).comp B
  let G := fun s => B.adjoint.comp (f s)
  have cU : ContinuousOn U (Icc 0 h) := fun s hs => (hu.2.2 s hs).continuousWithinAt
  have cu : Continuous (fun s => U (projIcc 0 h hh.le s)) :=
    cU.domRestrict.comp continuous_projIcc
  have er : EqOn (fun s => U (projIcc 0 h hh.le s)) U (Icc 0 h) :=
    fun s hs => by simp [projIcc_of_mem _ hs]
  have cg : ContinuousOn g (Icc 0 h) := by
    have cr : ContinuousOn (fun s => U (h-s)) (Icc 0 h) :=
      cU.comp (by fun_prop) (fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩)
    exact ((continuousOn_const.clm_comp cU).add
      (continuousOn_const.clm_comp (adjoint.continuous.comp_continuousOn cr))).clm_comp continuousOn_const
  have cf : ContinuousOn f (Icc 0 h) := by unfold f; fun_prop
  have df : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (g s) (Icc 0 h) s := by
    intro s hs
    simpa [f,g] using (hu.2.2 s hs).clm_comp (hasDerivWithinAt_const s (Icc 0 h) B)
  let H := fun s => B.adjoint.comp ((U (projIcc 0 h hh.le s)).comp B)
  have ch : Continuous H := continuous_const.clm_comp (cu.clm_comp continuous_const)
  have dh := triangle hh z H cz ch t
  have dm := moving hh z f g cz df cg t
  have dx := step_deriv hx ht
  have dq := dx.inner ℝ ((hasDerivAt_const t (U 0)).clm_apply dx)
  simp only [zero_apply, zero_add] at dq
  have d := (dq.add ((dx.inner ℝ dm).const_mul 2)).add (dh.const_mul 2)
  let w := fun s => z (t-h+s)
  have cw : Continuous w := by unfold w; fun_prop
  let v := x t
  let y := z (t-h)
  let p := A v + B y
  have es : (∫ s in (0 : ℝ)..h, inner ℝ (w s) (H (h-s) (z t))) =
      ∫ s in (0 : ℝ)..h, inner ℝ (w s) (G (h-s) (C v)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    intro s hs
    simp only [H, G, f, z, v, er (show h-s ∈ Icc 0 h from
      ⟨sub_nonneg.mpr hs.2, sub_le_self h hs.1⟩)]
  have ee : (∫ s in (0 : ℝ)..h, inner ℝ y (H s (w s))) =
      ∫ s in (0 : ℝ)..h, inner ℝ y (G s (w s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    intro s hs
    simp only [H, G, f, er hs]
  have i₁ := (cf.clm_apply cw.continuousOn).intervalIntegrable_of_Icc (μ := volume) hh.le
  have i₂ := (cg.clm_apply cw.continuousOn).intervalIntegrable_of_Icc (μ := volume) hh.le
  have i₃ : IntervalIntegrable (fun s => inner ℝ (w s) (G (h-s) (C v))) volume 0 h := by
    apply ContinuousOn.intervalIntegrable_of_Icc hh.le
    have cr : ContinuousOn (fun s => f (h-s)) (Icc 0 h) :=
      cf.comp (by fun_prop) (fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩)
    have cc : ContinuousOn (fun s => f (h-s) (C v)) (Icc 0 h) := cr.clm_apply continuousOn_const
    exact cw.continuousOn.inner (B.adjoint.continuous.comp_continuousOn cc)
  have i₄ : IntervalIntegrable (fun s => inner ℝ y (G s (w s))) volume 0 h := by
    apply ContinuousOn.intervalIntegrable_of_Icc hh.le
    have cc : ContinuousOn (fun s => f s (w s)) (Icc 0 h) := cf.clm_apply cw.continuousOn
    exact continuousOn_const.inner (B.adjoint.continuous.comp_continuousOn cc)
  have cancel : inner ℝ p (∫ s in (0 : ℝ)..h, f s (w s)) -
      inner ℝ v (∫ s in (0 : ℝ)..h, g s (w s)) +
      (∫ s in (0 : ℝ)..h, inner ℝ (w s) (G (h-s) (C v))) -
      (∫ s in (0 : ℝ)..h, inner ℝ y (G s (w s))) = 0 := by
    change (innerSL ℝ p) _ - (innerSL ℝ v) _ + _ - _ = _
    have j₁ : IntervalIntegrable (fun s => innerSL ℝ p (f s (w s))) volume 0 h :=
      ((innerSL ℝ p).continuous.comp_continuousOn (cf.clm_apply cw.continuousOn)).intervalIntegrable_of_Icc hh.le
    have j₂ : IntervalIntegrable (fun s => innerSL ℝ v (g s (w s))) volume 0 h :=
      ((innerSL ℝ v).continuous.comp_continuousOn (cg.clm_apply cw.continuousOn)).intervalIntegrable_of_Icc hh.le
    rw [← intervalIntegral_comp_comm _ i₁, ← intervalIntegral_comp_comm _ i₂,
      ← intervalIntegral.integral_sub j₁ j₂,
      ← intervalIntegral.integral_add (j₁.sub j₂) i₃,
      ← intervalIntegral.integral_sub ((j₁.sub j₂).add i₃) i₄]
    simp_rw [show ∀ s, innerSL ℝ p (f s (w s)) - innerSL ℝ v (g s (w s)) +
      inner ℝ (w s) (G (h-s) (C v)) - inner ℝ y (G s (w s)) = 0 from
      fun s => rate_scalar (A := A) (U := U) (B := B) (C := C) (h := h) s v (w s) y]
    simp
  have bd := boundary_scalar hu v (B y)
  rw [← es, ← ee] at cancel
  have eqd : -inner ℝ v (W v) =
      (inner ℝ v (U 0 p) + inner ℝ p (U 0 v)) +
        2 * (inner ℝ v (f h (z t) - f 0 y - ∫ s in (0 : ℝ)..h, g s (w s)) +
          inner ℝ p (∫ s in (0 : ℝ)..h, f s (w s))) +
        2 * ((∫ s in (0 : ℝ)..h, inner ℝ (w s) (H (h-s) (z t))) -
          ∫ s in (0 : ℝ)..h, inner ℝ y (H s (w s))) := by
    rw [inner_sub_right]
    change inner ℝ v (U 0 p) + inner ℝ p (U 0 v) +
      2 * inner ℝ v (f h (z t) - f 0 y) = _ at bd
    linarith
  rw [eqd]
  apply d.congr_of_eventuallyEq
  filter_upwards with u
  unfold energy
  congr 1
  apply congrArg (fun a : ℝ => 2 * a)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hh.le]
  intro s hs
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.2]
  intro r hr
  simp only [H, er (show r-s ∈ Icc 0 h from
    ⟨sub_nonneg.mpr hr.1, (sub_le_self _ hs.1).trans hr.2⟩), comp_apply, z]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem bound_on {f : ℝ → E} (cf : ContinuousOn f (Icc 0 h)) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M := by
  obtain ⟨M, hm, hb⟩ := (isCompact_Icc.image_of_continuousOn cf).isBounded.exists_pos_norm_le
  exact ⟨M, hm, fun s hs => hb _ (mem_image_of_mem f hs)⟩

theorem limit_int {a b : ℝ} {F : ℝ → ℝ → E} {f : ℝ → E} {l : Filter ℝ}
    [l.IsCountablyGenerated] (hab : a ≤ b) (c : ∀ t, ContinuousOn (F t) (Icc a b))
    (M : ℝ) (bound : ∀ᶠ t in l, ∀ s ∈ Icc a b, ‖F t s‖ ≤ M)
    (lim : ∀ s ∈ Ico a b, Tendsto (fun t => F t s) l (nhds (f s))) :
    Tendsto (fun t => ∫ s in a..b, F t s) l (nhds (∫ s in a..b, f s)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards with t
    rw [uIoc_of_le hab]
    exact ((c t).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [bound] with t ht
    filter_upwards with s hs
    rw [uIoc_of_le hab] at hs
    exact ht s (Ioc_subset_Icc_self hs)
  · exact intervalIntegrable_const
  · filter_upwards [volume.ae_ne b] with s hs hm
    rw [uIoc_of_le hab] at hm
    exact lim s ⟨hm.1.le, lt_of_le_of_ne hm.2 hs⟩
end

theorem energy_limit (hh : 0 < h) (cu : ContinuousOn U (Icc 0 h))
    {l : Filter ℝ} [l.IsCountablyGenerated] {v : ℝ → X} {x₀ : X}
    {w : ℝ → ℝ → Z} {z : ℝ → Z} (cw : ∀ t, Continuous (w t))
    (m : ℝ) (hm : 0 < m) (hb : ∀ᶠ t in l, ∀ s ∈ Icc 0 h, ‖w t s‖ ≤ m)
    (vx : Tendsto v l (nhds x₀))
    (wz : ∀ s ∈ Ico 0 h, Tendsto (fun t => w t s) l (nhds (z s))) :
    Tendsto (fun t => energy h B U (v t) (w t)) l (nhds (energy h B U x₀ z)) := by
  obtain ⟨K,hK,hKU⟩ := bound_on cu
  let R := K * (‖B‖ * m)
  have hr : 0 ≤ R := by unfold R; positivity
  have ubd (s : ℝ) (hs : s ∈ Icc 0 h) (y : Z) (hy : ‖y‖ ≤ m) :
      ‖U s (B y)‖ ≤ R :=
    (U s).le_opNorm _ |>.trans (mul_le_mul (hKU s hs)
      ((B.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg B)))
      (norm_nonneg _) hK.le)
  have a : Tendsto (fun t => ∫ s in (0 : ℝ)..h, U s (B (w t s))) l
      (nhds (∫ s in (0 : ℝ)..h, U s (B (z s)))) := by
    apply limit_int hh.le (fun t => cu.clm_apply (B.continuous.comp (cw t)).continuousOn) R
    · filter_upwards [hb] with t ht s hs
      exact ubd s hs _ (ht s hs)
    · exact fun s hs => ((U s).continuous.comp B.continuous).continuousAt.tendsto.comp (wz s hs)
  let k := fun (y : ℝ → Z) s r => inner ℝ (y s) (B.adjoint (U (r-s) (B (y r))))
  let M := m * (‖B.adjoint‖ * R)
  have hm' : 0 ≤ M := by unfold M; positivity
  have kb (t s r : ℝ) (ht : ∀ s ∈ Icc 0 h, ‖w t s‖ ≤ m) (hs : s ∈ Icc 0 h)
      (hts : r ∈ Icc s h) : ‖k (w t) s r‖ ≤ M := by
    have hr' : r ∈ Icc 0 h := ⟨hs.1.trans hts.1, hts.2⟩
    have hrs : r-s ∈ Icc 0 h := ⟨sub_nonneg.mpr hts.1, (sub_le_self _ hs.1).trans hts.2⟩
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (ht s hs)
      ((B.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (ubd _ hrs _ (ht r hr')) (norm_nonneg _))) (norm_nonneg _) hm.le)
  have kc (t s : ℝ) (hs : s ∈ Icc 0 h) : ContinuousOn (k (w t) s) (Icc s h) := by
    have ur : ContinuousOn (fun r => U (r-s)) (Icc s h) :=
      cu.comp (by fun_prop) (fun r hr' =>
        ⟨sub_nonneg.mpr hr'.1, (sub_le_self _ hs.1).trans hr'.2⟩)
    exact continuousOn_const.inner (B.adjoint.continuous.comp_continuousOn
      (ur.clm_apply (B.continuous.comp (cw t)).continuousOn))
  have ki (t : ℝ) : ContinuousOn (fun s => ∫ r in s..h, k (w t) s r) (Icc 0 h) := by
    let p := fun r => U (projIcc 0 h hh.le r)
    have cp : Continuous p := cu.domRestrict.comp continuous_projIcc
    have ct := cw t
    let K := fun s r => inner ℝ (w t s) (B.adjoint (p (r-s) (B (w t r))))
    have cK : Continuous (Function.uncurry K) := by unfold K Function.uncurry; fun_prop
    apply (param_cont cK continuous_id continuous_const).continuousOn.congr
    intro s hs
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.2]
    intro r hr'
    have hrs : r-s ∈ Icc 0 h := ⟨sub_nonneg.mpr hr'.1, (sub_le_self _ hs.1).trans hr'.2⟩
    simp [k, K, p, projIcc_of_mem _ hrs]
  have b : Tendsto (fun t => ∫ s in (0 : ℝ)..h, ∫ r in s..h, k (w t) s r) l
      (nhds (∫ s in (0 : ℝ)..h, ∫ r in s..h, k z s r)) := by
    apply limit_int hh.le ki (M*h)
    · filter_upwards [hb] with t ht s hs
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
      · rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hm'
      · rw [uIoc_of_le hs.2]
        exact fun r hr' => kb t s r ht hs (Ioc_subset_Icc_self hr')
    · intro s hs
      have hs' := Ico_subset_Icc_self hs
      apply limit_int hs'.2 (fun t => kc t s hs') M
      · filter_upwards [hb] with t ht r hr'
        exact kb t s r ht hs' hr'
      · intro r hr'
        have hr'' : r ∈ Ico 0 h := ⟨hs.1.trans hr'.1, hr'.2⟩
        exact (wz s hs).inner (((B.adjoint.comp (U (r-s))).comp B).continuous.continuousAt.tendsto.comp (wz r hr''))
  exact ((vx.inner ((U 0).continuous.continuousAt.tendsto.comp vx)).add
    (tendsto_const_nhds.mul (vx.inner a))).add (tendsto_const_nhds.mul b)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem decay_window (_hh : 0 < h) (hs : Stable h A B C) (hφ : Continuous φ)
    (hx : Solution h A B C φ x) :
    (∀ s : ℝ, Tendsto (fun t => x (t-h+s)) atTop (nhds 0)) ∧
    ∀ᶠ t in atTop, ∀ s ∈ Icc 0 h, ‖C (x (t-h+s))‖ ≤ 1 := by
  obtain ⟨k,μ,hk,hμ,hs⟩ := hs
  obtain ⟨M,hM,hb⟩ := bound_on (h := h) (f := fun s => φ (s-h)) (by fun_prop)
  have hb' : ∀ s ∈ Icc (-h) 0, ‖φ s‖ ≤ M := by
    intro s hs
    simpa using hb (s+h) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have decay : Tendsto (fun t => k * Real.exp (-μ*t) * M) atTop (nhds 0) := by
    have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hμ).mpr tendsto_id)
    simpa [Function.comp_def] using (e.const_mul k).mul_const M
  have shift (s : ℝ) : Tendsto (fun t : ℝ => t-h+s) atTop atTop :=
    tendsto_atTop.2 (fun a => (eventually_ge_atTop (a+h-s)).mono fun t ht => by linarith)
  refine ⟨fun s => ?_, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (decay.comp (shift s))
    · exact Eventually.of_forall fun t => norm_nonneg _
    · filter_upwards [(shift s).eventually (eventually_ge_atTop 0)] with t ht
      exact hs φ x hφ hx M hb' (t-h+s) ht
  · have eb := (decay.comp (shift 0)).const_mul ‖C‖
    filter_upwards [eventually_ge_atTop h, eb.eventually (gt_mem_nhds (by simp : ‖C‖ * 0 < 1))]
      with t ht he s hs'
    apply (C.le_opNorm _).trans
    apply le_trans _ (le_of_lt he)
    have hh' := hs φ x hφ hx M hb' (t-h+s) (by linarith [hs'.1])
    apply mul_le_mul_of_nonneg_left (hh'.trans _) (norm_nonneg C)
    apply mul_le_mul_of_nonneg_right _ hM.le
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by linarith)
    nlinarith [hs'.1]

theorem energy_along (hh : 0 < h) (hs : Stable h A B C)
    (hu : Equation h A B C U W) (hw : ∀ x, 0 ≤ inner ℝ x (W x))
    (hφ : Continuous φ) (hx : Solution h A B C φ x) :
    0 ≤ energy h B U (x 0) (fun s => C (x (0-h+s))) := by
  let V := fun t => energy h B U (x t) (fun s => C (x (t-h+s)))
  have cu : ContinuousOn U (Icc 0 h) := fun s hs' => (hu.2.2 s hs').continuousWithinAt
  have cx := hx.1
  have cw : ∀ t, Continuous (fun s => C (x (t-h+s))) := by intro t; fun_prop
  have cv : Continuous V := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨M,hM,hb⟩ := bound_on (h := h+2)
      (f := fun s => C (x (t-h-1+s))) (by fun_prop)
    apply energy_limit hh cu cw M hM _ cx.continuousAt.tendsto
      (fun s _ => (show Continuous (fun u => C (x (u-h+s))) by fun_prop).continuousAt.tendsto)
    filter_upwards [Ioo_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)]
      with u hu' s hs'
    simpa [show t-h-1+(u-t+1+s) = u-h+s by ring] using hb (u-t+1+s)
      ⟨by linarith [hu'.1,hs'.1], by linarith [hu'.2,hs'.2]⟩
  have d (t : ℝ) (ht : 0 < t) := energy_deriv hh hu hx ht
  have mono : AntitoneOn V (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) cv.continuousOn
    · rw [interior_Ici]
      exact fun t ht => (d t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      exact (d t ht).deriv.trans_le (neg_nonpos.mpr (hw _))
  obtain ⟨dx,dw⟩ := decay_window hh hs hφ hx
  have hv : Tendsto V atTop (nhds 0) := by
    have dt : Tendsto x atTop (nhds 0) := by simpa using dx h
    have dz : ∀ s ∈ Ico 0 h, Tendsto (fun t => C (x (t-h+s))) atTop (nhds 0) :=
      fun s _ => by simpa [Function.comp_def] using C.continuous.continuousAt.tendsto.comp (dx s)
    simpa [V, energy] using energy_limit (B := B) hh cu cw 1 zero_lt_one dw dt
      (z := fun _ => 0) dz
  exact le_of_tendsto hv ((eventually_ge_atTop 0).mono fun t ht => mono (mem_Ici.mpr (le_refl 0)) ht ht)

theorem energy_nonneg (hh : 0 < h) (hc : Function.Surjective C) (hs : Stable h A B C)
    (hu : Equation h A B C U W) (hw : ∀ x, 0 ≤ inner ℝ x (W x))
    (v : X) (z : ℝ → Z) (hz : Continuous z) : 0 ≤ energy h B U v z := by
  obtain ⟨q,hq⟩ := C.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hc)
  have qz (w : Z) : C (q w) = w := LinearMap.congr_fun hq w
  have cq := q.continuous_of_finiteDimensional
  let r := fun t s : ℝ => max 0 (min 1 (1+t*(s-h)))
  let φ := fun t s => q (z (s+h)) + r t (s+h) • (v - q (z h))
  let w := fun t s => z s + r t s • (C v - z h)
  have cφ : ∀ t, Continuous (φ t) := by intro t; unfold φ r; fun_prop
  have cw : ∀ t, Continuous (w t) := by intro t; unfold w r; fun_prop
  have hn (t : ℝ) : 0 ≤ energy h B U v (w t) := by
    obtain ⟨x,hx⟩ := exists_solution (A := A) (B := B) (C := C) hh (φ t) (cφ t)
    have ex : x 0 = v := by
      rw [hx.2.1 (right_mem_Icc.mpr (by linarith : -h ≤ 0))]
      simp [φ, r]
    have e := energy_along hh hs hu hw (cφ t) hx
    rw [ex] at e
    have eq : EqOn (fun s => C (x (0-h+s))) (w t) (Icc 0 h) := by
      intro s hs'
      have m : 0-h+s ∈ Icc (-h) 0 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      dsimp only
      rw [hx.2.1 m]
      simp [φ, w, qz]
    unfold energy at e ⊢
    apply le_trans e
    apply le_of_eq
    congr 1
    · apply congrArg (fun a => inner ℝ v (U 0 v) + 2 * inner ℝ v a)
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hh.le]
      exact fun s hs' => by simp only [eq hs']
    · apply congrArg (fun a : ℝ => 2 * a)
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hh.le]
      intro s hs'
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs'.2]
      intro a ha
      have ma : a ∈ Icc 0 h := ⟨hs'.1.trans ha.1,ha.2⟩
      simp only [eq hs', eq ma]
  have cu : ContinuousOn U (Icc 0 h) := fun s hs' => (hu.2.2 s hs').continuousWithinAt
  obtain ⟨M,hM,hm⟩ := bound_on (h := h) hz.continuousOn
  have hb : ∀ᶠ t in atTop, ∀ s ∈ Icc 0 h, ‖w t s‖ ≤ M + ‖C v - z h‖ := by
    filter_upwards with t s hs'
    have hr : ‖r t s‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    refine (norm_add_le _ _).trans (add_le_add (hm s hs') ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hr
  have hwz : ∀ s ∈ Ico 0 h, Tendsto (fun t => w t s) atTop (nhds (z s)) := by
    intro s hs'
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1/(h-s))] with t ht
    have hr : 1 + t*(s-h) ≤ 0 := by
      have e := (div_le_iff₀ (sub_pos.mpr hs'.2)).mp ht
      linarith
    simp [w, r, max_eq_left (le_trans (min_le_right _ _) hr)]
  exact ge_of_tendsto (energy_limit (B := B) hh cu cw _ (by positivity) hb
    (tendsto_const_nhds (x := v)) hwz) (Eventually.of_forall hn)

theorem homogeneous (hh : 0 < h) (hc : Function.Surjective C) (hs : Stable h A B C)
    (hu : Equation h A B C U 0) : ∀ s ∈ Icc 0 h, U s = 0 := by
  have neg : Equation h A B C (-U) 0 := by
    refine ⟨by simp [hu.1], ?_, ?_⟩
    · have e := hu.2.1
      simp only [Pi.neg_apply, map_neg, comp_neg, neg_comp, neg_zero] at e ⊢
      rw [← neg_add, ← neg_add, ← neg_add, e, neg_zero]
    · intro s h₁
      simpa [rate, neg_add, add_comm] using (hu.2.2 s h₁).neg
  have val (v : X) (z : ℝ → Z) (hz : Continuous z) : energy h B U v z = 0 := by
    have hn := energy_nonneg hh hc hs neg (by simp) v z hz
    have hp := energy_nonneg hh hc hs hu (by simp) v z hz
    simp only [energy, Pi.neg_apply, neg_apply, map_neg, inner_neg_right, intervalIntegral.integral_neg] at hn
    unfold energy at hp ⊢
    linarith
  have qu (v : X) : inner ℝ v (U 0 v) = 0 := by simpa [energy] using val v (fun _ => 0) continuous_const
  have t0 : U 0 = 0 := by
    ext v
    have e := qu (v + U 0 v)
    have a : inner ℝ v (U 0 (U 0 v)) = inner ℝ (U 0 v) (U 0 v) :=
      by nth_rw 1 [← hu.1]; rw [adjoint_inner_right]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, qu, qu, a] at e
    exact real_inner_self_nonpos.mp (by linarith)
  have cu : ContinuousOn U (Icc 0 h) := fun s hs' => (hu.2.2 s hs').continuousWithinAt
  have ub (s : ℝ) (hs' : s ∈ Icc 0 h) : (U s).comp B = 0 := by
    ext w
    let v := U s (B w)
    let z := fun r => B.adjoint ((U (projIcc 0 h hh.le r)).adjoint v)
    have c : Continuous (fun r => U (projIcc 0 h hh.le r)) :=
      cu.domRestrict.comp continuous_projIcc
    have cz : Continuous z := B.adjoint.continuous.comp
      ((adjoint.continuous.comp c).clm_apply continuous_const)
    have a := val v z cz
    have b := val (-v) z cz
    simp only [energy, t0, zero_apply, inner_zero_right, inner_neg_left] at a b
    have e : inner ℝ v (∫ r in (0 : ℝ)..h, U r (B (z r))) = 0 := by linarith
    have cc : ContinuousOn (fun r => U r (B (z r))) (Icc 0 h) :=
      cu.clm_apply (B.continuous.comp cz).continuousOn
    have ci := cc.intervalIntegrable_of_Icc (μ := volume) hh.le
    change (innerSL ℝ v) _ = 0 at e
    rw [← intervalIntegral_comp_comm _ ci] at e
    have k (r : ℝ) (hr : r ∈ Icc 0 h) :
        innerSL ℝ v (U r (B (z r))) = inner ℝ (z r) (z r) := by
      simp only [innerSL_apply_apply, ← adjoint_inner_left, z, projIcc_of_mem _ hr]
    have q : z s = 0 := by
      by_contra n
      have p := intervalIntegral.integral_pos hh
        ((innerSL ℝ v).continuous.comp_continuousOn cc)
        (fun r hr => by simp only [Function.comp_apply, k r (Ioc_subset_Icc_self hr)]; exact real_inner_self_nonneg)
        ⟨s, hs', by simp only [Function.comp_apply, k s hs']; exact real_inner_self_pos.mpr n⟩
      exact (ne_of_gt p) e
    have p : inner ℝ v v = 0 := by
      change inner ℝ v (U s (B w)) = 0
      rw [← adjoint_inner_left, ← adjoint_inner_left]
      have : B.adjoint ((U s).adjoint v) = 0 := by simpa [z, projIcc_of_mem _ hs'] using q
      rw [this, inner_zero_left]
    exact real_inner_self_nonpos.mp p.le
  have d (s : ℝ) (hs' : s ∈ Icc 0 h) :
      HasDerivWithinAt U (A.adjoint.comp (U s)) (Icc 0 h) s := by
    have p := hu.2.2 s hs'
    have q : h-s ∈ Icc 0 h := ⟨sub_nonneg.mpr hs'.2, sub_le_self h hs'.1⟩
    have e : (B.comp C).adjoint.comp (U (h-s)).adjoint = 0 := by
      rw [← adjoint_comp, ← comp_assoc, ub _ q, zero_comp, map_zero]
    simpa only [rate, e, add_zero] using p
  intro s hs'
  let E := fun t : ℝ => NormedSpace.exp ((-t) • A.adjoint)
  have de (t : ℝ) : HasDerivAt E (-(E t * A.adjoint)) t := by
    simpa [E, Function.comp_def] using
      (hasDerivAt_exp_smul_const A.adjoint (-t)).scomp t (hasDerivAt_id' t).neg
  let p := fun t => (E t).comp (U t)
  have dp (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivWithinAt p 0 (Icc 0 h) t := by
    have e := (de t).hasDerivWithinAt.clm_comp (d t ht)
    convert e using 1
    ext v
    simp
  have c : ContinuousOn p (Icc 0 s) := fun t ht =>
    ((dp t (Icc_subset_Icc le_rfl hs'.2 ht)).mono (Icc_subset_Icc le_rfl hs'.2)).continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs'.1 c
    (f' := fun _ => 0) (fun t ht => (dp t ⟨ht.1.le,ht.2.le.trans hs'.2⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hs'.2))) intervalIntegrable_const
  have z : p s = 0 := by simpa [p,t0] using e.symm
  let : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have id : NormedSpace.exp (s • A.adjoint) * E s = 1 := by
    unfold E
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl A.adjoint).smul_left s).smul_right (-s))]
    simp
  have y := congrArg (fun T => NormedSpace.exp (s • A.adjoint) * T) z
  change NormedSpace.exp (s • A.adjoint) * (E s * U s) = _ at y
  rwa [← mul_assoc, id, one_mul, mul_zero] at y


-- Includes L03_Energy with its dependencies.
-- Paired finite-dimensional ODE for the two reflected pieces of the kernel.
noncomputable def pairMap (A D : X →L[ℝ] X) :
    ((X →L[ℝ] X) × (X →L[ℝ] X)) →L[ℝ] ((X →L[ℝ] X) × (X →L[ℝ] X)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (A.adjoint.comp p.1 + D.adjoint.comp p.2,
      -(p.2.comp A + p.1.comp D))
    map_add' := by intros; ext <;> simp [add_comp, comp_add] <;> abel
    map_smul' := by intros; ext <;> simp [smul_comp, smul_add] }

noncomputable def mirrorMap : ((X →L[ℝ] X) × (X →L[ℝ] X)) →L[ℝ] ((X →L[ℝ] X) × (X →L[ℝ] X)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (p.2.adjoint, p.1.adjoint)
    map_add' := by intros; simp
    map_smul' := by intros; simp }

noncomputable def startMap : (X →L[ℝ] X) →L[ℝ] ((X →L[ℝ] X) × (X →L[ℝ] X)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => (T, T.adjoint)
    map_add' := by intros; simp
    map_smul' := by intros; simp }

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

noncomputable def transition (M : Y →L[ℝ] Y) (t : ℝ) : Y →L[ℝ] Y :=
  NormedSpace.exp (t • M)

omit [CompleteSpace Y] in
theorem transition_zero (M : Y →L[ℝ] Y) : transition M 0 = 1 := by
  simp [transition]

theorem transition_deriv (M : Y →L[ℝ] Y) (v : Y) (a s : ℝ) :
    HasDerivAt (fun r => transition M (r-a) v) (M (transition M (s-a) v)) s := by
  have e := (hasDerivAt_exp_smul_const' M (s-a)).scomp s ((hasDerivAt_id' s).sub_const a)
  have d := e.clm_apply (hasDerivAt_const s v)
  simpa [transition, Function.comp_def] using d
end

noncomputable def pathMap (h : ℝ) (A D : X →L[ℝ] X) (s : ℝ) :
    (X →L[ℝ] X) →L[ℝ] ((X →L[ℝ] X) × (X →L[ℝ] X)) :=
  (transition (pairMap A D) (s-h/2)).comp startMap

set_option maxHeartbeats 600000 in
theorem path_deriv (h : ℝ) (A D T : X →L[ℝ] X) (s : ℝ) :
    HasDerivAt (fun r => pathMap h A D r T) (pairMap A D (pathMap h A D s T)) s := by
  exact transition_deriv (pairMap A D) (startMap T) (h/2) s

theorem path_flip (h : ℝ) (A D T : X →L[ℝ] X) (s : ℝ) :
    mirrorMap (pathMap h A D (h-s) T) = pathMap h A D s T := by
  let M := pairMap A D
  let f := fun t => pathMap h A D t T
  let g := fun t => mirrorMap (f (h-t))
  have e : ∀ p, mirrorMap (-(M p)) = M (mirrorMap p) := by
    intro p
    change ((-(-(p.2.comp A + p.1.comp D))).adjoint,
        (-(A.adjoint.comp p.1 + D.adjoint.comp p.2)).adjoint) =
      (A.adjoint.comp p.2.adjoint + D.adjoint.comp p.1.adjoint,
        -(p.1.adjoint.comp A + p.2.adjoint.comp D))
    simp
  have df (t : ℝ) : HasDerivAt f (M (f t)) t := path_deriv h A D T t
  have dg (t : ℝ) : HasDerivAt g (M (g t)) t := by
    have d := (df (h-t)).scomp t ((hasDerivAt_id' t).const_sub h)
    have a := (hasDerivAt_const t (mirrorMap (X := X))).clm_apply d
    simpa [g, Function.comp_def, e] using a
  have eg : g (h/2) = f (h/2) := by
    dsimp [g, f, pathMap]
    rw [show h-h/2 = h/2 by ring]
    rw [sub_self, transition_zero]
    change (T.adjoint.adjoint,T.adjoint) = (T,T.adjoint)
    simp
  have eq : g = f := ODE_solution_unique_univ (t₀ := h/2)
    (v := fun _ => M) (s := fun _ => univ) (fun _ => M.lipschitz.lipschitzOnWith)
    (fun t => ⟨dg t, mem_univ _⟩) (fun t => ⟨df t, mem_univ _⟩) eg
  exact congrFun eq s

noncomputable def candidate (h : ℝ) (A D T : X →L[ℝ] X) (s : ℝ) :=
  (pathMap h A D s T).1

omit [FiniteDimensional ℝ Z] in
theorem candidate_deriv (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X)
    (C : X →L[ℝ] Z) (T : X →L[ℝ] X) (s : ℝ) :
    HasDerivAt (candidate h A (B.comp C) T)
      (rate h A B C (candidate h A (B.comp C) T) s) s := by
  let D := B.comp C
  have e := path_flip h A D T s
  have e' : (pathMap h A D s T).2 = (pathMap h A D (h-s) T).1.adjoint :=
    (congrArg Prod.snd e).symm
  let p := ContinuousLinearMap.fst ℝ (X →L[ℝ] X) (X →L[ℝ] X)
  have d := (hasDerivAt_const s p).clm_apply (path_deriv h A D T s)
  simp only [zero_apply, zero_add] at d
  change HasDerivAt (candidate h A D T) (A.adjoint.comp (pathMap h A D s T).1 +
    D.adjoint.comp (pathMap h A D s T).2) s at d
  rw [e'] at d
  exact d

noncomputable def residual (A D U V : X →L[ℝ] X) : X →L[ℝ] X :=
  A.adjoint.comp U + U.adjoint.comp A + D.adjoint.comp V.adjoint + V.comp D

noncomputable def boundary (h : ℝ) (A D : X →L[ℝ] X) : (X →L[ℝ] X) →ₗ[ℝ] (X →L[ℝ] X) where
  toFun T := let U := candidate h A D T
    U 0 - (U 0).adjoint + residual A D (U 0) (U h)
  map_add' := by
    intros
    simp only [candidate, map_add, Prod.fst_add, residual, comp_add, add_comp]
    abel
  map_smul' := by
    intros
    simp [candidate, residual, smul_comp, smul_add, smul_sub]

theorem boundary_split (h : ℝ) (A D T W : X →L[ℝ] X) (hw : W.adjoint = W)
    (e : boundary h A D T = -W) :
    let U := candidate h A D T
    (U 0).adjoint = U 0 ∧ residual A D (U 0) (U h) = -W := by
  let U := candidate h A D T
  let R := residual A D (U 0) (U h)
  have hr : R.adjoint = R := by
    simp only [R, residual, map_add, adjoint_comp, adjoint_adjoint]
    abel
  change U 0 - (U 0).adjoint + R = -W at e
  have e' := congrArg (fun M : X →L[ℝ] X => M.adjoint) e
  simp only [map_add, map_sub, adjoint_adjoint, hr, map_neg, hw] at e'
  have a : (2:ℝ) • ((U 0).adjoint - U 0) = 0 := by
    rw [two_smul]
    calc
      _ = ((U 0).adjoint - U 0 + R) - (U 0 - (U 0).adjoint + R) := by abel
      _ = 0 := by rw [e', e, sub_self]
  have b : (U 0).adjoint = U 0 :=
    sub_eq_zero.mp ((smul_eq_zero.mp a).resolve_left (by norm_num))
  rw [b, sub_self, zero_add] at e
  exact ⟨b, e⟩

theorem boundary_surj (hh : 0 < h) (hc : Function.Surjective C) (hs : Stable h A B C) :
    Function.Surjective (boundary h A (B.comp C)) := by
  apply LinearMap.injective_iff_surjective.mp
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro T ht
  let D := B.comp C
  have eq := boundary_split h A D T 0 (map_zero _) (by rw [neg_zero]; exact ht)
  have he : Equation h A B C (candidate h A D T) 0 :=
    ⟨eq.1, by simpa only [residual, eq.1] using eq.2, fun s _ => (candidate_deriv h A B C T s).hasDerivWithinAt⟩
  have v := homogeneous hh hc hs he (h/2) ⟨by linarith, by linarith⟩
  simpa [candidate, pathMap, startMap, transition_zero] using v

theorem kernel_exists (hh : 0 < h) (hc : Function.Surjective C) (hs : Stable h A B C) :
    ∃ U L, Kernel h A B C U L := by
  let W := ContinuousLinearMap.id ℝ X + (h+1) • C.adjoint.comp C
  have hw : W.adjoint = W := by simp [W, adjoint_id]
  obtain ⟨T, ht⟩ := boundary_surj hh hc hs (-W)
  let U := candidate h A (B.comp C) T
  have e := boundary_split h A (B.comp C) T W hw ht
  have d : ∀ s, HasDerivAt U (rate h A B C U s) s := candidate_deriv h A B C T
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  have cr : Continuous (rate h A B C U) :=
    (continuous_const.clm_comp cU).add
      (continuous_const.clm_comp (adjoint.continuous.comp (cU.comp (continuous_const.sub continuous_id))))
  obtain ⟨M, hm, hM⟩ := bound_on (h := h) cr.continuousOn
  let D := B.comp C
  let L := M + (‖A.adjoint‖ + ‖D.adjoint‖) * M
  have lm : M ≤ L := le_add_of_nonneg_right (by positivity)
  have lu (s : ℝ) (hs' : s ∈ Icc 0 h) (t : ℝ) (ht' : t ∈ Icc 0 h) :
      ‖U s - U t‖ ≤ M * |s-t| := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (d x).hasDerivWithinAt) hM (convex_Icc _ _) ht' hs'
  refine ⟨U,L,e.1,?_,fun s _ => (d s).hasDerivWithinAt, hm.le.trans lm, ?_⟩
  · simpa only [residual, W, e.1, neg_add, sub_eq_add_neg] using e.2
  intro s hs' t ht'
  refine ⟨(lu s hs' t ht').trans (mul_le_mul_of_nonneg_right lm (abs_nonneg _)), ?_⟩
  change ‖rate h A B C U s - rate h A B C U t‖ ≤ _
  have u := lu (h-s) ⟨sub_nonneg.mpr hs'.2,sub_le_self _ hs'.1⟩
    (h-t) ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht'.1⟩
  rw [show h-s-(h-t) = -(s-t) by ring, abs_neg] at u
  unfold rate
  rw [add_sub_add_comm, ← comp_sub, ← comp_sub, ← map_sub]
  apply (norm_add_le _ _).trans
  apply (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)).trans
  simp only [LinearIsometryEquiv.norm_map]
  apply (add_le_add (mul_le_mul_of_nonneg_left (lu s hs' t ht') (norm_nonneg _))
    (mul_le_mul_of_nonneg_left u (norm_nonneg _))).trans
  change ‖A‖ * (M * |s-t|) + ‖D‖ * (M * |s-t|) ≤ L * |s-t|
  unfold L
  simp only [LinearIsometryEquiv.norm_map]
  nlinarith [mul_nonneg hm.le (abs_nonneg (s-t))]


-- Includes L04_Boundary (with L01-L03), L05_Bernstein and L06_Legendre.
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- A vector polynomial of degree strictly below n.
def Poly (n : ℕ) (f : ℝ → E) : Prop :=
  ∃ a : ℕ → E, ∀ t, f t = ∑ i ∈ Finset.range n, t ^ i • a i

variable {n m : ℕ} {f g : ℝ → E}

omit [CompleteSpace E] in
theorem Poly.cont (hf : Poly n f) : Continuous f := by
  obtain ⟨a,ha⟩ := hf
  rw [funext ha]
  fun_prop

omit [CompleteSpace E] in
theorem Poly.mono (hf : Poly m f) (hm : m ≤ n) : Poly n f := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun i => if i < m then a i else 0, fun t => ?_⟩
  rw [ha]
  symm
  rw [← Finset.sum_subset (Finset.range_mono hm) (f := fun i => t ^ i • (if i < m then a i else 0))]
  · exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  · intro i _ hi
    simp [show ¬ i < m from fun h => hi (Finset.mem_range.mpr h)]

omit [CompleteSpace E] in
theorem Poly.add (hf : Poly n f) (hg : Poly n g) : Poly n (fun t => f t + g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun i => a i + b i, fun t => by simp [ha, hb, smul_add, Finset.sum_add_distrib]⟩

omit [CompleteSpace E] in
theorem Poly.smul (hf : Poly n f) (c : ℝ) : Poly n (fun t => c • f t) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨fun i => c • a i, fun t => by simp [ha, Finset.smul_sum, smul_smul, mul_comm]⟩

omit [CompleteSpace E] in
theorem Poly.sum {ι : Type} (s : Finset ι) (v : ι → ℝ → E)
    (hv : ∀ i ∈ s, Poly n (v i)) : Poly n (fun t => ∑ i ∈ s, v i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self i s)).add (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj)))

omit [CompleteSpace E] in
theorem poly_eval (p : Polynomial ℝ) (hp : p.natDegree < n) (v : E) :
    Poly n (fun t => p.eval t • v) := by
  refine ⟨fun i => p.coeff i • v, fun t => ?_⟩
  dsimp only
  rw [Polynomial.eval_eq_sum_range' hp, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun i _ => by rw [smul_smul, mul_comm])

omit [CompleteSpace E] in
theorem Poly.affine (hf : Poly n f) (a b : ℝ) : Poly n (fun t => f (a*t+b)) := by
  obtain ⟨v,hv⟩ := hf
  simp_rw [hv]
  apply Poly.sum
  intro i hi
  let p := Polynomial.C a * Polynomial.X + Polynomial.C b
  have d : p.natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have e : (p^i).natDegree < n := by
    apply lt_of_le_of_lt (Polynomial.natDegree_pow_le)
    exact (Nat.mul_le_mul_left i d).trans_lt (by simpa using Finset.mem_range.mp hi)
  simpa [p] using poly_eval (p^i) e (v i)

omit [CompleteSpace E] in
theorem Poly.map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : Poly n f) (T : E →L[ℝ] F) : Poly n (fun t => T (f t)) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨fun i => T (a i), fun t => by simp [ha, map_sum]⟩

omit [CompleteSpace E] in
theorem Poly.primitive (hf : Poly n f) (u : E) :
    ∃ p, Poly (n+1) p ∧ p 0 = u ∧ ∀ s, HasDerivAt p (f s) s := by
  obtain ⟨a,ha⟩ := hf
  let p := fun t : ℝ => u + ∑ i ∈ Finset.range n, (t^(i+1) / (i+1 : ℝ)) • a i
  refine ⟨p, ⟨fun i => Nat.casesOn i u (fun j => (j+1 : ℝ)⁻¹ • a j), ?_⟩, ?_, ?_⟩
  · intro t
    simp [p, Finset.sum_range_succ', div_eq_mul_inv, smul_smul, add_comm]
  · simp [p]
  · intro s
    rw [ha]
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro i _
    have d := ((hasDerivAt_pow (i+1) s).div_const (i+1:ℝ)).smul_const (a i)
    simpa [Nat.cast_add, mul_div_cancel_left₀ _ (by positivity : (i:ℝ)+1 ≠ 0)] using d
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {L : ℝ}

theorem bernstein_dist (hm : 0 < m) (x : Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin (m+1), |(x : ℝ) - (bernstein.z i : ℝ)| * bernstein m i x)
      ≤ 1 / Real.sqrt m := by
  let a := fun i : Fin (m+1) => (x : ℝ) - (bernstein.z i : ℝ)
  have q := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => |a i| * bernstein m i x) (f := fun i => a i ^ 2 * bernstein m i x)
    (g := fun i => bernstein m i x) Finset.univ
    (fun i _ => mul_nonneg (sq_nonneg _) bernstein_nonneg)
    (fun _ _ => bernstein_nonneg) (fun i _ => by rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
  unfold a at q
  rw [bernstein.probability, mul_one, bernstein.variance hm.ne'] at q
  have hmn : 0 < (m:ℝ) := by exact_mod_cast hm
  have e : (x : ℝ) * (1 - x) ≤ 1 :=
    (mul_le_of_le_one_right x.2.1 (by linarith [x.2.1])).trans x.2.2
  have k : (1 / Real.sqrt m)^2 = 1 / (m:ℝ) := by rw [div_pow, Real.sq_sqrt hmn.le, one_pow]
  apply le_of_sq_le_sq _ (by positivity)
  rw [k]
  exact q.trans (div_le_div_of_nonneg_right e hmn.le)

theorem bernstein_bound {h : ℝ} (hh : 0 < h) (hm : 0 < m) (f : ℝ → E)
    (hL : 0 ≤ L) (hl : ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, ‖f s - f t‖ ≤ L * |s-t|) :
    ∃ p, Poly (m+1) p ∧ ∀ s ∈ Icc 0 h, ‖p s - f s‖ ≤ L*h / Real.sqrt m := by
  let a := fun i : Fin (m+1) => f (h * (bernstein.z i : ℝ))
  let p := fun s : ℝ => ∑ i : Fin (m+1), (bernsteinPolynomial ℝ m i).eval (s/h) • a i
  refine ⟨p, ?_, ?_⟩
  · apply Poly.sum
    intro i _
    have d : (bernsteinPolynomial ℝ m i).natDegree < m+1 := by
      unfold bernsteinPolynomial
      apply lt_of_le_of_lt (Polynomial.natDegree_mul_le)
      apply lt_of_le_of_lt (add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le)
      have v : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_sub_le (p := (1 : Polynomial ℝ)) (q := Polynomial.X)
      simp only [Polynomial.natDegree_natCast, Polynomial.natDegree_X_pow, zero_add]
      exact lt_of_le_of_lt (add_le_add le_rfl (Nat.mul_le_mul_left _ v)) (by rw [mul_one]; omega)
    simpa [div_eq_mul_inv, mul_comm] using (poly_eval _ d (a i)).affine h⁻¹ 0
  intro s hs
  let x : Icc (0:ℝ) 1 := ⟨s/h, div_nonneg hs.1 hh.le, div_le_one_of_le₀ hs.2 hh.le⟩
  have ex : h * (x:ℝ) = s := by dsimp [x]; field_simp
  have eq : p s - f s = ∑ i : Fin (m+1), bernstein m i x • (a i - f s) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, bernstein.probability, one_smul]
    rfl
  rw [eq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin (m+1), L*h * (|(x:ℝ) - (bernstein.z i:ℝ)| * bernstein m i x) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : h * (bernstein.z i:ℝ) ∈ Icc 0 h :=
        ⟨mul_nonneg hh.le (bernstein.z i).2.1, mul_le_of_le_one_right hh.le (bernstein.z i).2.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bernstein_nonneg]
      have w := hl _ hi s hs
      rw [← ex, ← mul_sub, abs_mul, abs_of_pos hh, abs_sub_comm] at w
      rw [← ex]
      apply le_trans (mul_le_mul_of_nonneg_left w (bernstein_nonneg (n := m) (ν := i) (x := x)))
      exact le_of_eq (by ring)
    _ ≤ L*h / Real.sqrt m := by
      rw [← Finset.mul_sum, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (bernstein_dist hm x) (mul_nonneg hL hh.le)
end

open ContinuousLinearMap
variable {h L : ℝ} {A : X →L[ℝ] X} {B : Z →L[ℝ] X} {C : X →L[ℝ] Z}
  {U : ℝ → X →L[ℝ] X}

noncomputable def scale (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z) :=
  1 + h + ‖A‖ + ‖B‖ + ‖C‖

noncomputable def err (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z) :=
  1 / (100 * scale h A B C ^ 6)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem order_bound (hh : 0 < h) (hl : 0 ≤ L) {m : ℕ}
    (hm : cutoff h A B C L ≤ m+2) :
    0 < m ∧ L * (2*h) / Real.sqrt m ≤ err h A B C ∧
      h * (L * h / Real.sqrt m) ≤ err h A B C := by
  let M := scale h A B C
  have hm1 : 1 ≤ M := by unfold M scale; linarith [norm_nonneg A,norm_nonneg B,norm_nonneg C]
  have hmh : h ≤ M := by unfold M scale; linarith [norm_nonneg A,norm_nonneg B,norm_nonneg C]
  have hmp : 0 < M := by linarith
  let c := 1000 * M^10 * (1+L)
  have hc : 0 < c := by unfold c; positivity
  have hce : ⌈c^2⌉₊ ≤ m := by unfold cutoff at hm; exact (by omega : 2 + ⌈c^2⌉₊ ≤ m+2 → ⌈c^2⌉₊ ≤ m) hm
  have hsq : c^2 ≤ (m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hce)
  have hcs : c ≤ Real.sqrt m := by rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_le_sqrt hsq
  have hp : 0 < Real.sqrt m := hc.trans_le hcs
  have hp' : 0 < m := by exact_mod_cast Real.sqrt_pos.mp hp
  have hpow : M^8 ≤ M^10 := pow_le_pow_right₀ hm1 (by norm_num)
  have hsq' : h^2 ≤ M^2 := pow_le_pow_left₀ hh.le hmh 2
  have h1 : h ≤ M^2 := hmh.trans (le_self_pow₀ hm1 (by norm_num))
  have h2 : L * (2*h) * (100*M^6) ≤ c := by
    unfold c
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hl (pow_nonneg hmp.le 6)),
      mul_nonneg (sub_nonneg.mpr hpow) (add_nonneg zero_le_one hl), pow_nonneg hmp.le 8]
  have h3 : h * (L*h) * (100*M^6) ≤ c := by
    unfold c
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq') (mul_nonneg hl (pow_nonneg hmp.le 6)),
      mul_nonneg (sub_nonneg.mpr hpow) (add_nonneg zero_le_one hl), pow_nonneg hmp.le 8]
  refine ⟨hp', ?_, ?_⟩
  · rw [err, div_le_div_iff₀ hp (by change 0 < 100*M^6; positivity), one_mul]
    exact h2.trans hcs
  · rw [← mul_div_assoc, err, div_le_div_iff₀ hp (by change 0 < 100*M^6; positivity), one_mul]
    exact h3.trans hcs

theorem approx (hh : 0 < h) (hu : Kernel h A B C U L) {n : ℕ} (hn : cutoff h A B C L ≤ n) :
    ∃ p q r, Poly n p ∧ Poly n q ∧ Poly n r ∧
      (∀ s, HasDerivAt p (r s) s) ∧ (∀ s, q (-s) = (q s).adjoint) ∧
      ∀ s ∈ Icc 0 h, ‖p s - U s‖ ≤ err h A B C ∧ ‖q s - U s‖ ≤ err h A B C ∧
        ‖r s - (A.adjoint.comp (U s) + (B.comp C).adjoint.comp (U (h-s)).adjoint)‖ ≤ err h A B C := by
  let V := fun s => A.adjoint.comp (U s) + (B.comp C).adjoint.comp (U (h-s)).adjoint
  let m := n-2
  have mn : m+2 = n := by unfold cutoff at hn; unfold m; omega
  obtain ⟨sym0, _, du, hl, lip⟩ := hu
  obtain ⟨hm,e₂,e₁⟩ := order_bound hh hl (mn.symm ▸ hn)
  have eh : L*h / Real.sqrt m ≤ err h A B C :=
    le_trans (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hl hh.le]) (Real.sqrt_nonneg _)) e₂
  obtain ⟨r,hr,vr⟩ := bernstein_bound hh hm V hl (fun s hs t ht => (lip s hs t ht).2)
  obtain ⟨p,hp,p0,dp⟩ := hr.primitive (U 0)
  let F := fun s => if 0 ≤ s then U s else (U (-s)).adjoint
  have sym (s : ℝ) : F (-s) = (F s).adjoint := by
    rcases lt_trichotomy s 0 with lt|eq|gt
    · simp [F, lt.not_ge, neg_nonneg.mpr lt.le]
    · simp [F, eq, sym0]
    · simp [F, gt.le, neg_nonneg.not.mpr gt.not_ge]
  have flu (s : ℝ) (hs : s ∈ Icc (-h) h) (t : ℝ) (ht : t ∈ Icc (-h) h) :
      ‖F s - F t‖ ≤ L * |s-t| := by
    by_cases ps : 0 ≤ s <;> by_cases pt : 0 ≤ t
    · simpa [F, ps, pt] using (lip s ⟨ps,hs.2⟩ t ⟨pt,ht.2⟩).1
    · have u := (lip s ⟨ps,hs.2⟩ 0 (left_mem_Icc.mpr hh.le)).1
      have v := (lip 0 (left_mem_Icc.mpr hh.le) (-t) ⟨by linarith, by linarith [ht.1]⟩).1
      rw [← adjoint.norm_map, map_sub, sym0] at v
      dsimp [F]
      rw [if_pos ps, if_neg pt]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (U 0) _).trans
      apply (add_le_add u v).trans
      rw [abs_of_nonneg (by linarith : 0 ≤ s-0), abs_of_nonpos (by linarith : 0- -t ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ s-t)]
      exact le_of_eq (by ring)
    · have u := (lip (-s) ⟨by linarith, by linarith [hs.1]⟩ 0 (left_mem_Icc.mpr hh.le)).1
      have v := (lip 0 (left_mem_Icc.mpr hh.le) t ⟨pt,ht.2⟩).1
      rw [← adjoint.norm_map, map_sub, sym0] at u
      dsimp [F]
      rw [if_neg ps, if_pos pt]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (U 0) _).trans
      apply (add_le_add u v).trans
      rw [abs_of_nonneg (by linarith : 0 ≤ -s-0), abs_of_nonpos (by linarith : 0-t ≤ 0),
        abs_of_nonpos (by linarith : s-t ≤ 0)]
      exact le_of_eq (by ring)
    · dsimp [F]
      rw [if_neg ps, if_neg pt, ← map_sub, LinearIsometryEquiv.norm_map]
      have u := (lip (-s) ⟨by linarith,by linarith [hs.1]⟩ (-t)
        ⟨by linarith,by linarith [ht.1]⟩).1
      rw [show -s- -t = -(s-t) by ring, abs_neg] at u
      exact u
  obtain ⟨b,hb,eb⟩ := bernstein_bound (show 0 < 2*h by positivity) hm (fun s => F (s-h)) hl (by
    intro s hs t ht
    simpa using flu (s-h) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (t-h)
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  let q := fun s => (1/2:ℝ) • (b (s+h) + (b (-s+h)).adjoint)
  have qb : Poly (m+1) q := by
    have a := hb.affine 1 h
    have b' := hb.affine (-1) h
    have d : Poly (m+1) (fun s => (b (-s+h)).adjoint) := by
      obtain ⟨v,hv⟩ := b'
      refine ⟨fun i => (v i).adjoint, fun s => ?_⟩
      simpa [map_sum] using congrArg (fun M : X →L[ℝ] X => M.adjoint) (hv s)
    simpa [q] using (a.add d).smul (1/2)
  refine ⟨p,q,r,hp.mono (by omega),qb.mono (by omega),hr.mono (by omega),dp,
    fun s => by simp [q, add_comm], ?_⟩
  intro s hs
  refine ⟨?_,?_,(vr s hs).trans eh⟩
  · have sub : Icc 0 s ⊆ Icc 0 h := Icc_subset_Icc le_rfl hs.2
    have cf : ContinuousOn U (Icc 0 s) := fun t ht =>
      ((du t (sub ht)).mono sub).continuousWithinAt
    have cv : ContinuousOn V (Icc 0 s) := by
      have cul : ContinuousOn U (Icc 0 h) := fun t ht => (du t ht).continuousWithinAt
      have cur : ContinuousOn (fun t => U (h-t)) (Icc 0 s) :=
        cul.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.2,hs.2], by linarith [ht.1]⟩)
      exact (continuousOn_const.clm_comp cf).add
        (continuousOn_const.clm_comp (adjoint.continuous.comp_continuousOn cur))
    have f : (∫ t in (0:ℝ)..s, r t - V t) = p s - U s := by
      rw [intervalIntegral.integral_sub (hr.cont.intervalIntegrable 0 s)
        (cv.intervalIntegrable_of_Icc hs.1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dp t)
          (hr.cont.intervalIntegrable 0 s),
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 cf
          (fun t ht => (du t ⟨ht.1.le,ht.2.le.trans hs.2⟩).hasDerivAt
            (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))) (cv.intervalIntegrable_of_Icc hs.1),p0]
      abel
    rw [← f]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := L*h / Real.sqrt m) ?_).trans
    · rw [sub_zero, abs_of_nonneg hs.1, mul_comm]
      exact (mul_le_mul_of_nonneg_right hs.2 (by positivity)).trans e₁
    · rw [uIoc_of_le hs.1]
      exact fun t ht => vr t (sub (Ioc_subset_Icc_self ht))
  · have a := eb (s+h) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have c := eb (-s+h) ⟨by linarith [hs.2],by linarith [hs.1]⟩
    rw [add_sub_cancel_right, sym, ← adjoint.norm_map, map_sub, adjoint_adjoint] at c
    rw [add_sub_cancel_right] at a
    rw [show F s = U s by simp [F,hs.1]] at a c
    rw [show q s - U s = (1/2:ℝ) • ((b (s+h)-U s) + ((b (-s+h)).adjoint-U s)) by
      unfold q; module, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a c)) (by norm_num)).trans
      (by linarith)

open Polynomial

noncomputable def leg (h : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  aeval (1 - s/h) (shiftedLegendre i)

theorem choose_step (n k : ℕ) (hk : k ≤ n+1) :
    ((n+2).choose (k+1) : ℤ) * (n+k+3).choose (n+2) * (k+1) -
      (n.choose (k+1) : ℤ) * (n+k+1).choose n * (k+1) =
    2 * (2*n+3) * (((n+1).choose k : ℤ) * (n+k+1).choose (n+1)) := by
  apply mul_right_cancel₀ (show (k:ℤ)+1 ≠ 0 by positivity)
  have a : (n+2).choose (k+1) * (k+1) = (n+2) * (n+1).choose k :=
    (Nat.add_one_mul_choose_eq (n+1) k).symm
  have b : (n+k+3).choose (n+2) * (n+2) = (n+k+3) * (n+k+2).choose (n+1) :=
    (Nat.add_one_mul_choose_eq (n+k+2) (n+1)).symm
  have c : (n+k+2).choose (n+1) * (k+1) = (n+k+2) * (n+k+1).choose (n+1) := by
    have d := Nat.choose_mul_succ_eq (n+k+1) (n+1)
    rw [show n+k+1+1-(n+1) = k+1 by omega] at d
    exact d.symm.trans (Nat.mul_comm _ _)
  have d : (n+k+1).choose n * (k+1) = (n+k+1).choose (n+1) * (n+1) := by
    have e := Nat.choose_succ_right_eq (n+k+1) n
    rw [show n+k+1-n = k+1 by omega] at e
    exact e.symm
  have e := Nat.choose_mul_succ_eq n k
  have f := Nat.choose_succ_right_eq n k
  have g : (n.choose (k+1) : ℤ) * (k+1) =
      (n.choose k : ℤ) * ((n:ℤ)-k) := by
    rcases le_or_gt k n with h|h
    · exact_mod_cast (show (n.choose (k+1) : ℤ) * (k+1) =
        (n.choose k : ℤ) * ((n:ℤ)-k) by rw [← Nat.cast_sub h]; exact_mod_cast f)
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]
      simp
  have p : (n.choose k : ℤ) * (n+1) =
      ((n+1).choose k : ℤ) * ((n:ℤ)+1-k) := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub hk]
    exact_mod_cast e
  have a₁ := congrArg (Nat.cast : ℕ → ℤ) a
  have b₁ := congrArg (Nat.cast : ℕ → ℤ) b
  have c₁ := congrArg (Nat.cast : ℕ → ℤ) c
  have d₁ := congrArg (Nat.cast : ℕ → ℤ) d
  push_cast at a₁ b₁ c₁ d₁
  calc
    _ = ((n+2).choose (k+1) : ℤ) * (k+1) * ((n+k+3).choose (n+2) * (k+1):ℤ) -
      (n.choose (k+1) : ℤ) * (k+1) * ((n+k+1).choose n * (k+1):ℤ) := by ring
    _ = (n+k+3) * (n+k+2) * (((n+1).choose k : ℤ) * (n+k+1).choose (n+1)) -
      ((n:ℤ)-k) * ((n:ℤ)+1-k) * (((n+1).choose k : ℤ) * (n+k+1).choose (n+1)) := by
      rw [a₁, d₁, g]
      rw [show ((n:ℤ)+2) * (n+1).choose k * ((n+k+3).choose (n+2) * (k+1):ℤ) =
        ((n+k+3).choose (n+2) * (n+2):ℤ) * (k+1) * (n+1).choose k by ring, b₁,
        show ((n:ℤ)+k+3) * (n+k+2).choose (n+1) * (k+1) =
          ((n:ℤ)+k+3)*((n+k+2).choose (n+1) * (k+1):ℤ) by ring, c₁]
      rw [show (n.choose k : ℤ) * ((n:ℤ)-k) * ((n+k+1).choose (n+1) * (n+1):ℤ) =
        (n.choose k : ℤ) * (n+1) * ((n+k+1).choose (n+1) * ((n:ℤ)-k):ℤ) by ring, p]
      ring
    _ = _ := by ring

theorem leg_diff_poly (n : ℕ) :
    derivative (shiftedLegendre (n+2)) - derivative (shiftedLegendre n) =
      -((2:ℤ)*(2*n+3)) • shiftedLegendre (n+1) := by
  ext k
  simp only [coeff_sub, coeff_derivative, coeff_shiftedLegendre, coeff_smul, smul_eq_mul,
    pow_succ]
  have e : (((n+2).choose (k+1) : ℤ) * ((n+2+(k+1)).choose (n+2)) * (k+1) -
       (n.choose (k+1) : ℤ) * ((n+(k+1)).choose n) * (k+1)) =
       2*(2*n+3)*(((n+1).choose k : ℤ)*((n+1+k).choose (n+1))) := by
    rw [show n+2+(k+1) = n+k+3 by omega, show n+(k+1) = n+k+1 by omega,
      show n+1+k = n+k+1 by omega]
    rcases le_or_gt k (n+1) with h|h
    · exact choose_step n k h
    · rw [Nat.choose_eq_zero_of_lt (show n+2 < k+1 by omega),
        Nat.choose_eq_zero_of_lt (show n < k+1 by omega), Nat.choose_eq_zero_of_lt h]
      simp
  linear_combination -((-1:ℤ)^k) * e

variable {h : ℝ}

theorem leg_h (hh : 0 < h) (i : ℕ) : leg h i h = 1 := by
  rw [leg, div_self hh.ne', sub_self, ← coeff_zero_eq_aeval_zero']
  simp [coeff_shiftedLegendre]

theorem leg_0 (i : ℕ) : leg h i 0 = (-1:ℝ)^i := by
  rw [leg, zero_div, sub_zero, shiftedLegendre_eval_symm, sub_self, ← coeff_zero_eq_aeval_zero']
  simp [coeff_shiftedLegendre]

theorem leg_zero (s : ℝ) : leg h 0 s = 1 := by simp [leg, shiftedLegendre]

theorem leg_cont (i : ℕ) : Continuous (leg h i) := by
  unfold leg
  exact (shiftedLegendre i).continuous_aeval.comp (by fun_prop)

noncomputable def legD (h : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  (-1/h) * aeval (1-s/h) (derivative (shiftedLegendre i))

theorem legD_cont (i : ℕ) : Continuous (legD h i) := by
  unfold legD
  exact continuous_const.mul ((derivative (shiftedLegendre i)).continuous_aeval.comp (by fun_prop))

theorem legD_deriv (i : ℕ) (s : ℝ) : HasDerivAt (leg h i) (legD h i s) s := by
  have d := ((hasDerivAt_id' s).div_const h).const_sub 1
  have e := ((shiftedLegendre i).hasDerivAt_aeval (1-s/h)).comp s d
  have val : legD h i s = aeval (1-s/h) (derivative (shiftedLegendre i)) * -(1/h) := by
    unfold legD; ring
  rw [val]
  exact e

theorem legD_diff (i : ℕ) (s : ℝ) :
    legD h (i+2) s - legD h i s = 2*(2*(i:ℝ)+3)/h * leg h (i+1) s := by
  unfold legD leg
  rw [← mul_sub, ← map_sub, leg_diff_poly, map_smul, zsmul_eq_mul]
  push_cast
  ring

theorem legD_zero (s : ℝ) : legD h 0 s = 0 := by simp [legD, shiftedLegendre]
theorem legD_one (s : ℝ) : legD h 1 s = 2/h := by
  simp [legD, shiftedLegendre, Finset.sum_range_succ]
  ring

noncomputable def factor (h : ℝ) (i j : ℕ) : ℝ :=
  (2*(j:ℝ)+1) * (1-(-1:ℝ)^(i+j)) / h

theorem legD_sum (i : ℕ) (s : ℝ) :
    legD h i s = ∑ j ∈ Finset.range i, factor h i j * leg h j s := by
  induction i using Nat.twoStepInduction with
  | zero => simp [legD_zero]
  | one => simp [legD_one, factor, leg_zero]; ring
  | more i ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e : ∀ j, factor h (i+2) j = factor h i j := by
      intro j
      unfold factor
      rw [show i+2+j = i+j+2 by omega, pow_add]
      norm_num
    simp_rw [e, ← ih]
    have p : factor h i i = 0 := by
      unfold factor
      rw [show i+i = 2*i by omega, pow_mul]
      norm_num
    have q : factor h i (i+1) = 2*(2*(i:ℝ)+3)/h := by
      unfold factor
      rw [show i + (i+1) = 2*i+1 by omega, pow_succ, pow_mul]
      norm_num
      ring
    rw [p, zero_mul, add_zero, q, ← legD_diff]
    abel

theorem leg_deriv (i : ℕ) (s : ℝ) :
    HasDerivAt (leg h i) (∑ j ∈ Finset.range i, factor h i j * leg h j s) s := by
  rw [← legD_sum]
  exact legD_deriv _ _

noncomputable def gramVal (h : ℝ) (i j : ℕ) : ℝ :=
  ∫ s in (0:ℝ)..h, leg h i s * leg h j s

theorem gram_symm (i j : ℕ) : gramVal h i j = gramVal h j i := by simp [gramVal,mul_comm]

theorem gram_ibp (hh : 0 < h) (i j : ℕ) :
    (∫ s in (0:ℝ)..h, legD h i s * leg h j s) =
    1 - (-1:ℝ)^(i+j) - ∑ k ∈ Finset.range j, factor h j k * gramVal h i k := by
  have e := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := 0) (b := h) (leg_cont (h := h) i).continuousOn (leg_cont (h := h) j).continuousOn
    (fun s _ => legD_deriv (h := h) i s) (fun s _ => legD_deriv (h := h) j s)
    ((legD_cont (h := h) i).intervalIntegrable _ _) ((legD_cont (h := h) j).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f := fun s => legD h i s * leg h j s) (g := fun s => leg h i s * legD h j s) ((legD_cont (h := h) i).mul (leg_cont (h := h) j) |>.intervalIntegrable (μ := volume) 0 h)
    ((leg_cont (h := h) i).mul (legD_cont (h := h) j) |>.intervalIntegrable (μ := volume) 0 h), leg_h hh, leg_h hh, leg_0, leg_0,
    one_mul, ← pow_add] at e
  rw [eq_sub_of_add_eq e]
  congr 1
  simp_rw [legD_sum j, Finset.mul_sum, mul_left_comm (leg h i _) (factor h j _)]
  rw [intervalIntegral.integral_finsetSum]
  · simp [gramVal, intervalIntegral.integral_const_mul, mul_assoc]
  · intro k _
    exact (continuous_const.mul ((leg_cont (h := h) i).mul (leg_cont (h := h) k))).intervalIntegrable _ _

theorem gram_deriv (_hh : 0 < h) (i j : ℕ) :
    (∫ s in (0:ℝ)..h, legD h i s * leg h j s) =
      ∑ k ∈ Finset.range i, factor h i k * gramVal h k j := by
  simp_rw [legD_sum, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · simp [gramVal, intervalIntegral.integral_const_mul]
  · intro k _
    exact (continuous_const.mul ((leg_cont (h := h) k).mul (leg_cont (h := h) j))).intervalIntegrable _ _

theorem gram_combine (_hh : 0 < h) (i j : ℕ) :
    2*(2*(i:ℝ)+3)/h * gramVal h (i+1) j =
      (∫ s in (0:ℝ)..h, legD h (i+2) s * leg h j s) -
      ∫ s in (0:ℝ)..h, legD h i s * leg h j s := by
  rw [← intervalIntegral.integral_sub (f := fun s => legD h (i+2) s * leg h j s) (g := fun s => legD h i s * leg h j s) ((legD_cont (h := h) (i+2)).mul (leg_cont (h := h) j) |>.intervalIntegrable (μ := volume) 0 h)
    ((legD_cont (h := h) i).mul (leg_cont (h := h) j) |>.intervalIntegrable (μ := volume) 0 h)]
  unfold gramVal
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← sub_mul, legD_diff, mul_assoc]

theorem gram_off (hh : 0 < h) (j i : ℕ) (hij : i < j) : gramVal h j i = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    have e := gram_combine hh k i
    rw [gram_ibp hh, gram_ibp hh] at e
    have f (l : ℕ) (hl : i ≤ l) :
        (∑ m ∈ Finset.range i, factor h i m * gramVal h l m) = 0 :=
      Finset.sum_eq_zero (fun m hm => by rw [ih m (Finset.mem_range.mp hm) l ((Finset.mem_range.mp hm).trans_le hl), mul_zero])
    rw [f (k+2) (by omega), f k (by omega), show k+2+i=k+i+2 by omega, pow_add] at e
    rw [show (-1 : ℝ)^2 = 1 by norm_num, mul_one, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem gram_diag (hh : 0 < h) (i : ℕ) : gramVal h i i = h/(2*(i:ℝ)+1) := by
  cases i with
  | zero => simp [gramVal,leg_zero]
  | succ i =>
    have e := gram_combine hh i (i+1)
    rw [gram_ibp hh, gram_deriv hh] at e
    have p : (∑ m ∈ Finset.range (i+1), factor h (i+1) m * gramVal h (i+2) m) = 0 :=
      Finset.sum_eq_zero (fun m hm => by rw [gram_off hh _ _ (by have := Finset.mem_range.mp hm; omega), mul_zero])
    have q : (∑ m ∈ Finset.range i, factor h i m * gramVal h m (i+1)) = 0 :=
      Finset.sum_eq_zero (fun m hm => by rw [gram_symm, gram_off hh _ _ (by have := Finset.mem_range.mp hm; omega), mul_zero])
    rw [p,q,show i+2+(i+1) = 2*(i+1)+1 by omega, pow_succ,pow_mul] at e
    norm_num at e
    rw [Nat.cast_succ, eq_div_iff (by positivity)]
    field_simp at e
    linarith

theorem gram (hh : 0 < h) (i j : ℕ) :
    gramVal h i j = if i=j then h / (2*i+1) else 0 := by
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [gram_symm, gram_off hh _ _ lt, if_neg lt.ne]
  · rw [eq, if_pos rfl, gram_diag hh]
  · rw [gram_off hh _ _ gt, if_neg gt.ne']

variable {n : ℕ}

noncomputable def moments (h : ℝ) (z : ℝ → Z) : Fin n → Z :=
  fun i => ∫ s in (0:ℝ)..h, leg h i.val s • z s

noncomputable def reconstruct (h : ℝ) (z : Fin n → Z) (s : ℝ) : Z :=
  ∑ i : Fin n, ((2*(i.val:ℝ)+1) / h * leg h i.val s) • z i

omit [FiniteDimensional ℝ Z] in
theorem reconstruct_cont (z : Fin n → Z) : Continuous (reconstruct h z) := by
  unfold reconstruct
  have c : ∀ i, Continuous (leg h i) := leg_cont
  fun_prop

theorem reconstruct_moments (hh : 0 < h) (z : Fin n → Z) :
    moments h (reconstruct h z) = z := by
  funext i
  unfold moments reconstruct
  simp_rw [Finset.smul_sum, smul_smul, mul_left_comm (leg h i.val _) (_ / h)]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
    change ∑ j : Fin n, ((2*(j.val:ℝ)+1)/h * gramVal h i.val j.val) • z j = _
    rw [Finset.sum_eq_single i]
    · rw [gram_diag hh, div_mul_div_cancel₀ hh.ne', div_self (by positivity : 2*(i.val:ℝ)+1 ≠ 0), one_smul]
    · intro j _ hj
      rw [gram hh, if_neg (fun e => hj (Fin.ext e.symm)), mul_zero, zero_smul]
    · simp
  · intro j _
    exact (continuous_const.mul ((leg_cont i.val).mul (leg_cont j.val)) |>.smul
      continuous_const).intervalIntegrable _ _

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem bilin_cont (S : LinearMap.BilinForm ℝ E) {u v : ℝ → E}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun s => S (u s) (v s)) := by
  let F : E →ₗ[ℝ] (E →L[ℝ] ℝ) := {
    toFun := fun x => (S x).toContinuousLinearMap
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  exact (F.continuous_of_finiteDimensional.comp hu).clm_apply hv

theorem bilin_int (S : LinearMap.BilinForm ℝ E) (v : E) {u : ℝ → E}
    (hu : Continuous u) : (∫ s in (0:ℝ)..h, S v (u s)) = S v (∫ s in (0:ℝ)..h, u s) :=
  (S v).toContinuousLinearMap.intervalIntegral_comp_comm (hu.intervalIntegrable _ _)
end

theorem weight_pair (S : LinearMap.BilinForm ℝ Z) (z : Fin n → Z) {u : ℝ → Z}
    (hu : Continuous u) :
    (∫ s in (0:ℝ)..h, S (reconstruct h z s) (u s)) =
    ∑ i : Fin n, (2*(i.val:ℝ)+1)/h * S (z i) (moments h u i) := by
  unfold reconstruct moments
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, ← bilin_int (h := h) (u := fun s => leg h i.val s • u s) S (z i) ((leg_cont (h := h) i.val).smul hu)]
    simp [smul_eq_mul]
  · intro i _
    exact (continuous_const.mul ((leg_cont i.val).mul (bilin_cont S continuous_const hu))).intervalIntegrable _ _

theorem weight_exact (hh : 0 < h) (S : LinearMap.BilinForm ℝ Z) (z : Fin n → Z) :
    (∫ s in (0:ℝ)..h, S (reconstruct h z s) (reconstruct h z s)) = weight h S z := by
  rw [weight_pair S z (reconstruct_cont z), reconstruct_moments hh]
  rfl

theorem bessel (hh : 0 < h) {z : ℝ → Z} (hz : Continuous z)
    {S : LinearMap.BilinForm ℝ Z} (hs : Positive S) :
    weight h S (moments (n := n) h z) ≤ ∫ s in (0:ℝ)..h, S (z s) (z s) := by
  let v := moments (n := n) h z
  let u := reconstruct h v
  have cu := reconstruct_cont (h := h) v
  have e : 0 ≤ ∫ s in (0:ℝ)..h, S (z s - u s) (z s - u s) := by
    apply intervalIntegral.integral_nonneg hh.le
    intro s _
    by_cases h' : z s - u s = 0
    · simp [h']
    · exact (hs.2 _ h').le
  have q : (∫ s in (0:ℝ)..h, S (z s) (u s)) = weight h S v := by
    simp_rw [hs.1 (z _) (u _)]
    exact weight_pair S v hz
  have p : (∫ s in (0:ℝ)..h, S (u s) (z s)) = weight h S v := weight_pair S v hz
  have a := (bilin_cont S hz hz).intervalIntegrable (μ := volume) 0 h
  have b := (bilin_cont S hz cu).intervalIntegrable (μ := volume) 0 h
  have c := (bilin_cont S cu hz).intervalIntegrable (μ := volume) 0 h
  have d := (bilin_cont S cu cu).intervalIntegrable (μ := volume) 0 h
  simp only [map_sub, LinearMap.sub_apply] at e
  rw [intervalIntegral.integral_sub (a.sub c) (b.sub d), intervalIntegral.integral_sub a c,
    intervalIntegral.integral_sub b d, p, q, weight_exact hh S v] at e
  exact sub_nonneg.mp (by linarith : 0 ≤ (∫ s in (0:ℝ)..h, S (z s) (z s)) - weight h S v)

-- The triangular integral is half the square for symmetric integrands.
theorem triangle_swap {F : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry F)) (h : ℝ) :
    (∫ s in (0:ℝ)..h, ∫ r in s..h, F s r) =
      ∫ r in (0:ℝ)..h, ∫ s in (0:ℝ)..r, F s r := by
  let K := fun u s => ∫ r in s..u, F s r
  have cK : Continuous (Function.uncurry K) :=
    param_cont (f := fun p : ℝ × ℝ => F p.2)
      (c.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2,p.2)) (by fun_prop))
      continuous_snd continuous_fst
  have dk (u s : ℝ) : HasDerivAt (fun v => K v s) (F s u) u := by
    have cf : Continuous (F s) := c.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  let v := fun t => ∫ s in (0:ℝ)..t, K t s
  let g := fun t => ∫ s in (0:ℝ)..t, F s t
  have cg : Continuous g := param_cont (f := fun u s => F s u)
    (c.comp continuous_swap) continuous_const continuous_id
  have d (t : ℝ) : HasDerivAt v (g t) t := by
    have a := fixed_integral cK (g := fun u s => F s u) (c.comp continuous_swap) dk 0 t t
    have b := endpoint cK 0 t
    simp only [add_zero, show K t t = 0 by simp [K]] at b
    have d := a.add b
    rw [add_zero] at d
    apply d.congr_of_eventuallyEq
    filter_upwards with u
    have cu : Continuous (K u) := cK.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_add_adjacent_intervals (cu.intervalIntegrable 0 t)
      (cu.intervalIntegrable t u)).symm
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (cg.intervalIntegrable 0 h)
  simpa [g,v,K] using e.symm

theorem triangle_double {F : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry F))
    (sym : ∀ s r, F s r = F r s) (h : ℝ) :
    2 * (∫ s in (0:ℝ)..h, ∫ r in s..h, F s r) =
      ∫ s in (0:ℝ)..h, ∫ r in (0:ℝ)..h, F s r := by
  have p := triangle_swap c h
  have q : (∫ s in (0:ℝ)..h, ∫ r in s..h, F s r) =
      ∫ s in (0:ℝ)..h, ∫ r in (0:ℝ)..s, F s r := by
    rw [p]
    exact intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun r _ => sym r s
  have a : Continuous (fun s => ∫ r in (0:ℝ)..s, F s r) :=
    param_cont c continuous_const continuous_id
  have b : Continuous (fun s => ∫ r in s..h, F s r) :=
    param_cont c continuous_id continuous_const
  rw [two_mul]
  conv_lhs => lhs; rw [q]
  rw [← intervalIntegral.integral_add (a.intervalIntegrable (μ := volume) 0 h) (b.intervalIntegrable (μ := volume) 0 h)]
  apply intervalIntegral.integral_congr
  intro s _
  have cf : Continuous (F s) := c.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _)

-- Legendre coordinates for vector polynomials and integrals against them.
theorem leg_span (hh : 0 < h) {n : ℕ} (p : Polynomial ℝ) (hp : p.natDegree < n) :
    ∃ a : ℕ → ℝ, ∀ t, p.eval t = ∑ i ∈ Finset.range n, a i * leg h i t := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    let q := (shiftedLegendre n).map (Int.castRingHom ℝ)
    let s := (1 - Polynomial.C h⁻¹ * Polynomial.X : Polynomial ℝ)
    let l := q.comp s
    have deg : l.natDegree = n := by
      have dq : q.natDegree = n := by
        unfold q
        rw [natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℝ)),
          natDegree_shiftedLegendre]
      have ds : s.natDegree = 1 := by
        rw [natDegree_eq_one]
        exact ⟨-h⁻¹, neg_ne_zero.mpr (inv_ne_zero hh.ne'), 1, by simp [s, sub_eq_add_neg, add_comm]⟩
      unfold l
      rw [natDegree_comp, dq, ds, mul_one]
    have lev (t : ℝ) : l.eval t = leg h n t := by
      unfold l q s leg
      rw [eval_comp,eval_map, aeval_def]
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_mul_inv, mul_comm h⁻¹]
      rfl
    let b := p.coeff n / l.leadingCoeff
    let r := p - Polynomial.C b * l
    have dd : r.natDegree ≤ n :=
      (natDegree_sub_le_of_le (Nat.le_of_lt_succ hp) ((natDegree_C_mul_le b l).trans deg.le)).trans (max_self _).le
    have z : r.coeff n = 0 := by
      have ne : l.leadingCoeff ≠ 0 := by
        rw [leadingCoeff_ne_zero]
        intro e
        have k := lev h
        rw [e, eval_zero, leg_h hh] at k
        exact zero_ne_one k
      simp only [r, coeff_sub, coeff_C_mul, b]
      rw [show l.coeff n = l.leadingCoeff by rw [← deg, coeff_natDegree], div_mul_cancel₀ _ ne, sub_self]
    by_cases h0 : n = 0
    · refine ⟨fun _ => b, fun t => ?_⟩
      have e : r = 0 := by
        ext i
        by_cases eq : i = 0
        · simpa [eq,h0] using z
        · rw [coeff_eq_zero_of_natDegree_lt (dd.trans_lt (by omega)), coeff_zero]
      have f := congrArg (fun w : Polynomial ℝ => w.eval t) e
      simp [r,lev] at f
      simpa [h0] using sub_eq_zero.mp f
    have lt : r.natDegree < n := by
      by_contra e
      have dr := le_antisymm dd (le_of_not_gt e)
      rw [← dr, coeff_natDegree] at z
      rw [leadingCoeff_eq_zero] at z
      simp [z] at dr
      exact h0 dr.symm
    obtain ⟨c,hc⟩ := ih r lt
    refine ⟨fun i => if i=n then b else c i, fun t => ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [if_pos rfl]
    have eq : (∑ i ∈ Finset.range n, (if i=n then b else c i) * leg h i t) = r.eval t := by
      rw [hc]
      exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_range.mp hi).ne]
    rw [eq]
    simp [r,lev]

open ContinuousLinearMap

theorem poly_span {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hh : 0 < h) (hf : Poly n f) : ∃ a : Fin n → E, ∀ t, f t = ∑ i : Fin n, leg h i.val t • a i := by
  obtain ⟨a,ha⟩ := hf
  have s (i : Fin n) : ∃ b : ℕ → ℝ, ∀ t, t ^ i.val = ∑ j ∈ Finset.range n, b j * leg h j t := by
    obtain ⟨b,hb⟩ := leg_span (n := n) hh (Polynomial.X ^ i.val) (by simpa using i.isLt)
    exact ⟨b,fun t => by simpa using hb t⟩
  choose b hb using s
  refine ⟨fun j => ∑ i : Fin n, b i j.val • a i.val, fun t => ?_⟩
  rw [ha, ← Fin.sum_univ_eq_sum_range]
  simp_rw [hb, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  simp [mul_comm]

theorem poly_pair (hh : 0 < h) {f : ℝ → Z} (hf : Poly n f)
    {z w : ℝ → Z} (cz : Continuous z) (cw : Continuous w)
    (e : moments (n := n) h z = moments h w) :
    (∫ s in (0:ℝ)..h, inner ℝ (f s) (z s)) = ∫ s in (0:ℝ)..h, inner ℝ (f s) (w s) := by
  obtain ⟨a,ha⟩ := poly_span hh hf
  have p (u : ℝ → Z) (cu : Continuous u) :
      (∫ s in (0:ℝ)..h, inner ℝ (f s) (u s)) =
        ∑ i : Fin n, inner ℝ (a i) (moments h u i) := by
    simp_rw [ha, sum_inner, real_inner_smul_left]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => by
        change _ = (innerSL ℝ (a i)) _
        unfold moments
        rw [← intervalIntegral_comp_comm _ (f := fun s => leg h i.val s • u s) ((leg_cont i.val).smul cu |>.intervalIntegrable _ _)]
        simp)
    · exact fun i _ => ((leg_cont i.val).mul ((continuous_const (y := a i)).inner cu)).intervalIntegrable _ _
  rw [p z cz, p w cw, e]

theorem poly_adjoint {f : ℝ → X →L[ℝ] X} (hf : Poly n f) (v : X) (B : Z →L[ℝ] X) :
    Poly n (fun t => B.adjoint ((f t).adjoint v)) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨fun i => B.adjoint ((a i).adjoint v), fun t => by
    simp [ha, map_sum, sum_apply, smul_apply]⟩

theorem poly_apply {f : ℝ → X →L[ℝ] X} (hf : Poly n f) (v : X) (B : Z →L[ℝ] X) :
    Poly n (fun t => B.adjoint (f t v)) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨fun i => B.adjoint (a i v), fun t => by simp [ha, map_sum, sum_apply, smul_apply]⟩

variable {B : Z →L[ℝ] X} {T : X →L[ℝ] X} {p q : ℝ → X →L[ℝ] X}

noncomputable def data (h : ℝ) (B : Z →L[ℝ] X) (T : X →L[ℝ] X)
    (p q : ℝ → X →L[ℝ] X) (x : X) (z : ℝ → Z) : ℝ :=
  inner ℝ x (T x) + 2 * inner ℝ x (∫ s in (0:ℝ)..h, p s (B (z s))) +
    2 * ∫ s in (0:ℝ)..h, ∫ r in s..h, inner ℝ (z s) (B.adjoint (q (r-s) (B (z r))))

theorem data_eq (hh : 0 < h) (hp : Poly n p) (hq : Poly n q)
    (sym : ∀ s, q (-s) = (q s).adjoint) (x : X) {z w : ℝ → Z}
    (cz : Continuous z) (cw : Continuous w)
    (eq : moments (n := n) h z = moments h w) :
    data h B T p q x z = data h B T p q x w := by
  let F := fun (a b : ℝ → Z) s r => inner ℝ (a s) (B.adjoint (q (r-s) (B (b r))))
  have cp := hp.cont
  have cq := hq.cont
  have c (a b : ℝ → Z) (ca : Continuous a) (cb : Continuous b) :
      Continuous (Function.uncurry (F a b)) := by
    unfold F Function.uncurry
    have cB := B.adjoint.continuous
    exact (ca.comp continuous_fst).inner (cB.comp (by fun_prop))
  have sy (a : ℝ → Z) (s r : ℝ) : F a a s r = F a a r s := by
    unfold F
    rw [adjoint_inner_right, adjoint_inner_right, ← neg_sub r s, sym, adjoint_inner_right, real_inner_comm]
  have cr := poly_pair hh (poly_adjoint hp x B) cz cw eq
  have u (a : ℝ → Z) (ca : Continuous a) :
      inner ℝ x (∫ s in (0:ℝ)..h, p s (B (a s))) =
        ∫ s in (0:ℝ)..h, inner ℝ (B.adjoint ((p s).adjoint x)) (a s) := by
    change (innerSL ℝ x) _ = _
    rw [← intervalIntegral_comp_comm _ (f := fun s => p s (B (a s))) ((cp.clm_apply (B.continuous.comp ca)).intervalIntegrable _ _)]
    simp [adjoint_inner_left]
  unfold data
  rw [u z cz, u w cw, cr, triangle_double (c z z cz cz) (sy z), triangle_double (c w w cw cw) (sy w)]
  congr 1
  calc
    _ = ∫ s in (0:ℝ)..h, ∫ r in (0:ℝ)..h, F z w s r := by
      apply intervalIntegral.integral_congr
      intro s _
      have e := poly_pair hh (poly_adjoint (hq.affine 1 (-s)) (B (z s)) B) cz cw eq
      simpa [F,adjoint_inner_left, adjoint_inner_right, sub_eq_add_neg] using e
    _ = _ := by
      rw [intervalIntegral_intervalIntegral_swap (F := F z w), intervalIntegral_intervalIntegral_swap (F := F w w)]
      · apply intervalIntegral.integral_congr
        intro r _
        have e := poly_pair hh (poly_apply (hq.affine (-1) r) (B (w r)) B) cz cw eq
        simpa [F, real_inner_comm, sub_eq_add_neg, add_comm] using e
      · exact ((c w w cw cw).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
      · exact ((c z w cz cw).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

-- Integrating a bilinear form in both variables. The pointwise forms need
-- only have continuous evaluations, which holds for polynomial kernels.
section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

noncomputable def integrateForm (h : ℝ) (F : ℝ → LinearMap.BilinForm ℝ E)
    (c : ∀ v w, Continuous (fun s => F s v w)) : LinearMap.BilinForm ℝ E where
  toFun v := {
    toFun := fun w => ∫ s in (0:ℝ)..h, F s v w
    map_add' := by
      intros
      simp only [map_add]
      exact intervalIntegral.integral_add ((c _ _).intervalIntegrable _ _) ((c _ _).intervalIntegrable _ _)
    map_smul' := by
      intros
      simp [intervalIntegral.integral_const_mul] }
  map_add' := by
    intros
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    exact intervalIntegral.integral_add ((c _ _).intervalIntegrable _ _) ((c _ _).intervalIntegrable _ _)
  map_smul' := by
    intros
    ext w
    simp [intervalIntegral.integral_const_mul]
end

noncomputable def evalSignal (h : ℝ) (B : Z →L[ℝ] X) (n : ℕ) (s : ℝ) :
    (X × (Fin n → Z)) →ₗ[ℝ] X where
  toFun v := B (reconstruct h v.2 s)
  map_add' := by
    intro v w
    change B (reconstruct h (v.2+w.2) s) = B (reconstruct h v.2 s) + B (reconstruct h w.2 s)
    simp [reconstruct, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    change B (reconstruct h (c • v.2) s) = c • B (reconstruct h v.2 s)
    simp only [reconstruct, Pi.smul_apply, Finset.smul_sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

noncomputable def pairForm {E : Type} [AddCommGroup E] [Module ℝ E]
    (u v : E →ₗ[ℝ] X) (D : X →L[ℝ] X) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y => inner ℝ (u x) (D (v y)))
    (by intros; simp [inner_add_left]) (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right]) (by intros; simp [real_inner_smul_right])

theorem single_form (hp : Poly n p) :
    ∃ P : LinearMap.BilinForm ℝ (X × (Fin n → Z)), ∀ x z,
      P (x,z) (x,z) = ∫ s in (0:ℝ)..h, inner ℝ x (p s (B (reconstruct h z s))) := by
  let a := LinearMap.fst ℝ X (Fin n → Z)
  let b := evalSignal h B n
  let F := fun s => pairForm a (b s) (p s)
  have cF : ∀ v w, Continuous (fun s => F s v w) := by
    intro v w
    change Continuous (fun s => inner ℝ v.1 (p s (B (reconstruct h w.2 s))))
    exact continuous_const.inner (hp.cont.clm_apply (B.continuous.comp (reconstruct_cont _)))
  refine ⟨integrateForm h F cF, fun x z => ?_⟩
  simp only [integrateForm, F, pairForm, evalSignal, a, b, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.mk₂_apply, LinearMap.fst_apply]

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem int_apply (F : ℝ → LinearMap.BilinForm ℝ E)
    (c : ∀ v w, Continuous (fun s => F s v w)) (v w : E) :
    integrateForm h F c v w = ∫ s in (0:ℝ)..h, F s v w := rfl

theorem integrate_twice (G : ℝ → ℝ → LinearMap.BilinForm ℝ E)
    (c : ∀ v w, Continuous (Function.uncurry (fun s r => G s r v w))) :
    ∃ H : LinearMap.BilinForm ℝ E, ∀ v w,
      H v w = ∫ s in (0:ℝ)..h, ∫ r in (0:ℝ)..h, G s r v w := by
  let F := fun s => integrateForm h (G s) (fun v w =>
    (c v w).comp (continuous_const.prodMk continuous_id))
  have e (v w : E) (s : ℝ) : F s v w = ∫ r in (0:ℝ)..h, G s r v w :=
    int_apply _ _ v w
  have cf (v w : E) : Continuous (fun s => F s v w) := by
    simp_rw [e]
    exact param_cont (c v w) continuous_const continuous_const
  refine ⟨integrateForm h F cf, fun v w => ?_⟩
  rw [int_apply]
  simp_rw [e]
end

theorem double_form (hq : Poly n q) :
    ∃ P : LinearMap.BilinForm ℝ (X × (Fin n → Z)), ∀ x z,
      P (x,z) (x,z) = ∫ s in (0:ℝ)..h, ∫ r in (0:ℝ)..h,
          inner ℝ (B (reconstruct h z s)) (q (r-s) (B (reconstruct h z r))) := by
  let b := evalSignal h B n
  let G := fun s r => pairForm (b s) (b r) (q (r-s))
  have cG (v w : X × (Fin n → Z)) : Continuous (Function.uncurry (fun s r => G s r v w)) := by
    change Continuous (fun p : ℝ × ℝ => inner ℝ (B (reconstruct h v.2 p.1))
      (q (p.2-p.1) (B (reconstruct h w.2 p.2))))
    have cp := hq.cont
    have cv := reconstruct_cont (h := h) v.2
    have cw := reconstruct_cont (h := h) w.2
    fun_prop
  obtain ⟨J,hJ⟩ := integrate_twice (h := h) G cG
  refine ⟨J, fun x z => ?_⟩
  rw [hJ]
  simp only [G, b, pairForm, evalSignal, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]

theorem make_form (hp : Poly n p) (hq : Poly n q) :
    ∃ P : LinearMap.BilinForm ℝ (X × (Fin n → Z)), ∀ x z,
      P (x,z) (x,z) = inner ℝ x (T x) +
        2 * (∫ s in (0:ℝ)..h, inner ℝ x (p s (B (reconstruct h z s)))) +
        (∫ s in (0:ℝ)..h, ∫ r in (0:ℝ)..h,
          inner ℝ (B (reconstruct h z s)) (q (r-s) (B (reconstruct h z r)))) := by
  obtain ⟨I,i⟩ := single_form (h := h) (B := B) hp
  obtain ⟨J,j⟩ := double_form (h := h) (B := B) hq
  let a := LinearMap.fst ℝ X (Fin n → Z)
  refine ⟨pairForm a a T + (2:ℝ) • I + J, fun x z => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, i, j]
  rfl

set_option maxHeartbeats 1000000 in
theorem compress (hh : 0 < h) (hp : Poly n p) (hq : Poly n q)
    (sy : ∀ s, q (-s) = (q s).adjoint) :
    ∃ P : LinearMap.BilinForm ℝ (X × (Fin n → Z)), (∀ v w, P v w = P w v) ∧
      ∀ x z, Continuous z → P (x, moments h z) (x, moments h z) = data h B T p q x z := by
  obtain ⟨P,hP⟩ := make_form (h := h) (T := T) (B := B) hp hq
  refine ⟨(1/2:ℝ) • (P + P.flip), fun v w => by simp [add_comm], ?_⟩
  intro x z hz
  let u := reconstruct h (moments (n := n) h z)
  have cu : Continuous u := reconstruct_cont _
  have eu : moments h u = moments (n := n) h z := reconstruct_moments hh _
  rw [← data_eq hh hp hq sy x cu hz eu]
  let F := fun s r => inner ℝ (u s) (B.adjoint (q (r-s) (B (u r))))
  have symm (s r : ℝ) : F s r = F r s := by
    unfold F
    rw [adjoint_inner_right, adjoint_inner_right, ← neg_sub r s, sy, adjoint_inner_right, real_inner_comm]
  have c : Continuous (Function.uncurry F) := by
    have cq := hq.cont
    unfold F Function.uncurry
    exact (cu.comp continuous_fst).inner (B.adjoint.continuous.comp (by fun_prop))
  unfold data
  rw [triangle_double c symm]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  change 1/2 * (P (x,moments h z) (x,moments h z) + P (x,moments h z) (x,moments h z)) = _
  rw [show ∀ y : ℝ, 1/2*(y+y)=y by intro; ring]
  rw [hP]
  change inner ℝ x (T x) + 2 * (∫ s in (0:ℝ)..h, inner ℝ x (p s (B (u s)))) +
    (∫ s in (0:ℝ)..h, ∫ r in (0:ℝ)..h, inner ℝ (B (u s)) (q (r-s) (B (u r)))) = _
  unfold F
  simp_rw [adjoint_inner_right]
  rw [show (∫ s in (0:ℝ)..h, inner ℝ x (p s (B (u s)))) =
    inner ℝ x (∫ s in (0:ℝ)..h, p s (B (u s))) from
      (innerSL ℝ x).intervalIntegral_comp_comm (f := fun s => p s (B (u s))) ((hp.cont.clm_apply (B.continuous.comp cu)).intervalIntegrable _ _)]


-- Includes L07_Compress with its dependencies.
-- Prescribe the left endpoint, right endpoint and all n moments independently.
theorem present (hh : 0 < h) (z : Fin n → Z) (y v : Z) :
    ∃ w : ℝ → Z, Continuous w ∧ moments h w = z ∧ w 0 = y ∧ w h = v := by
  let u := reconstruct h z
  let a := (1/2:ℝ) • (v - u h + (-1:ℝ)^n • (y-u 0))
  let b := (1/2:ℝ) • (v - u h - (-1:ℝ)^n • (y-u 0))
  let w := fun s => u s + leg h n s • a + leg h (n+1) s • b
  have cu : Continuous u := reconstruct_cont z
  have cw : Continuous w := (cu.add ((leg_cont _).smul continuous_const)).add
    ((leg_cont _).smul continuous_const)
  refine ⟨w,cw,?_,?_,?_⟩
  · funext i
    let f := fun s => leg h i.val s • u s
    let g := fun s => (leg h i.val s * leg h n s) • a
    let k := fun s => (leg h i.val s * leg h (n+1) s) • b
    have cf := (leg_cont (h := h) i.val).smul cu
    have cg := ((leg_cont (h := h) i.val).mul (leg_cont (h := h) n)).smul (continuous_const (y := a))
    have ck := ((leg_cont (h := h) i.val).mul (leg_cont (h := h) (n+1))).smul (continuous_const (y := b))
    unfold moments w
    simp only [smul_add, smul_smul]
    change (∫ s in (0:ℝ)..h, f s + g s + k s) = _
    rw [intervalIntegral.integral_add (f := fun s => f s + g s) (g := k) ((cf.add cg).intervalIntegrable 0 h) (ck.intervalIntegrable 0 h),
      intervalIntegral.integral_add (f := f) (g := g) (cf.intervalIntegrable 0 h) (cg.intervalIntegrable 0 h),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
    change moments h u i + gramVal h i.val n • a + gramVal h i.val (n+1) • b = z i
    rw [gram hh, gram hh, if_neg i.isLt.ne, if_neg (by omega : i.val ≠ n+1),
      zero_smul,zero_smul, add_zero,add_zero, show moments h u = z from reconstruct_moments hh z]
  · dsimp [w,a,b]
    rw [leg_0,leg_0,pow_succ]
    have e : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [show (-1:ℝ)^n * (-1) = -((-1:ℝ)^n) by ring]
    have e₁ : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← sq,e]
    simp only [smul_add, smul_sub, smul_smul]
    have e₂ : (-1:ℝ)^n * (1/2 * (-1:ℝ)^n) = 1/2 := by nlinarith
    rw [e₂]
    match_scalars <;> ring_nf
    all_goals rw [pow_mul,e] <;> norm_num
  · dsimp [w,a,b]
    rw [leg_h hh,leg_h hh]
    module

theorem moment_deriv (hh : 0 < h) {w : ℝ → Z} (cw : Continuous w) (t : ℝ) :
    HasDerivAt (fun u => moments (n := n) h (fun s => w (u-h+s)))
      (fun i => w t - (-1:ℝ)^i.val • w (t-h) -
        ∑ j : Fin n, (if j.val < i.val then factor h i.val j.val else 0) •
          moments h (fun s => w (t-h+s)) j) t := by
  rw [hasDerivAt_pi]
  intro i
  let f := fun s => leg h i.val s • ContinuousLinearMap.id ℝ Z
  let g := fun s => legD h i.val s • ContinuousLinearMap.id ℝ Z
  have df : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (g s) (Icc 0 h) s :=
    fun s _ => ((legD_deriv (h := h) i.val s).smul_const (ContinuousLinearMap.id ℝ Z)).hasDerivWithinAt
  have cg : Continuous g := (legD_cont (h := h) i.val).smul continuous_const
  have d := moving hh w f g cw df cg.continuousOn t
  have e : (∫ s in (0:ℝ)..h, legD h i.val s • w (t-h+s)) =
        ∑ j : Fin n, (if j.val < i.val then factor h i.val j.val else 0) •
          moments h (fun s => w (t-h+s)) j := by
    simp_rw [legD_sum, Finset.sum_smul, mul_smul]
    rw [intervalIntegral.integral_finsetSum]
    · unfold moments
      rw [Fin.sum_univ_eq_sum_range (fun j => (if j < i.val then factor h i.val j else 0) • ∫ s in (0:ℝ)..h, leg h j s • w (t-h+s))]
      simp_rw [intervalIntegral.integral_smul]
      rw [← Finset.sum_subset (Finset.range_mono i.isLt.le) (f := fun j =>
        (if j < i.val then factor h i.val j else 0) •
          ∫ s in (0:ℝ)..h, leg h j s • w (t-h+s))]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (Finset.mem_range.mp hj)]
      · intro j _ hj
        simp [show ¬j < i.val from fun q => hj (Finset.mem_range.mpr q)]
    · intro j _
      have ce := leg_cont (h := h) j
      exact (continuous_const.smul (ce.smul (cw.comp (by fun_prop)))).intervalIntegrable _ _
  simp only [f, g, smul_apply, id_apply, leg_h hh, leg_0, one_smul, e] at d
  exact d

-- An arbitrary variation of the current state and the moments
-- along a translating history, with values fixed at the two ends.
theorem quadratic_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : ℝ → E} {v : E} {t : ℝ}
    (P : LinearMap.BilinForm ℝ E) (hs : ∀ x y, P x y = P y x)
    (du : HasDerivAt u v t) : HasDerivAt (fun s => P (u s) (u s)) (2 * P (u t) v) t := by
  let S : E →L[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap {
    toFun := fun x => (P x).toContinuousLinearMap
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have d := ((hasDerivAt_const t S).clm_apply du).clm_apply du
  simp only [zero_apply,zero_add] at d
  change HasDerivAt _ (P v (u t) + P (u t) v) t at d
  rw [hs v, ← two_mul] at d
  exact d

variable {A : X →L[ℝ] X} {C : X →L[ℝ] Z} {r : ℝ → X →L[ℝ] X}

noncomputable def variation (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (T : X →L[ℝ] X) (p q r : ℝ → X →L[ℝ] X) (x : X) (y : Z) (z : ℝ → Z) : ℝ :=
  inner ℝ x (T (A x + B y)) + inner ℝ (A x + B y) (T x) +
    2 * inner ℝ x (p h (B (C x)) - p 0 (B y)) +
    2 * ∫ s in (0:ℝ)..h, (inner ℝ (A x + B y) (p s (B (z s))) -
      inner ℝ x (r s (B (z s))) + inner ℝ (z s) (B.adjoint (q (h-s) (B (C x)))) -
      inner ℝ y (B.adjoint (q s (B (z s)))))

theorem variation_eq (hh : 0 < h) (hp : Poly n p) (hq : Poly n q) (hr : Poly n r)
    (x : X) (y : Z) {z w : ℝ → Z} (cz : Continuous z) (cw : Continuous w)
    (e : moments (n := n) h z = moments h w) :
    variation h A B C T p q r x y z = variation h A B C T p q r x y w := by
  let F := fun s => B.adjoint ((p s).adjoint (A x+B y)) -
    B.adjoint ((r s).adjoint x) + B.adjoint (q (h-s) (B (C x))) -
    B.adjoint ((q s).adjoint (B y))
  have cm : Poly n F := by
    have u := poly_adjoint hp (A x + B y) B
    have v := poly_adjoint hr x B
    have a := poly_apply (hq.affine (-1) h) (B (C x)) B
    have b := poly_adjoint hq (B y) B
    simpa [F,sub_eq_add_neg,add_comm] using ((u.add (v.smul (-1))).add a).add (b.smul (-1))
  unfold variation
  have conv (v : ℝ → Z) : (∫ s in (0:ℝ)..h, inner ℝ (F s) (v s)) =
      ∫ s in (0:ℝ)..h, (inner ℝ (A x+B y) (p s (B (v s))) - inner ℝ x (r s (B (v s))) +
        inner ℝ (v s) (B.adjoint (q (h-s) (B (C x)))) - inner ℝ y (B.adjoint (q s (B (v s)))) ) := by
    apply intervalIntegral.integral_congr
    intro s _
    simp only [F, inner_add_left, inner_sub_left, adjoint_inner_left, adjoint_inner_right]
    rw [real_inner_comm (B (v s)) (q (h-s) (B (C x)))]
  rw [← conv z, ← conv w]
  rw [poly_pair hh cm cz cw e]

theorem variation_deriv (hh : 0 < h) (cp : Continuous p) (cq : Continuous q)
    (cr : Continuous r) (dp : ∀ s, HasDerivAt p (r s) s)
    {v : ℝ → X} {w : ℝ → Z} (cw : Continuous w)
    {t : ℝ} (dv : HasDerivAt v (A (v t) + B (w (t-h))) t) (ew : w t = C (v t)) :
    HasDerivAt (fun u => data h B T p q (v u) (fun s => w (u-h+s)))
      (variation h A B C T p q r (v t) (w (t-h)) (fun s => w (t-h+s))) t := by
  let F := fun s => (p s).comp B
  let G := fun s => (r s).comp B
  let K := fun s => B.adjoint.comp ((q s).comp B)
  have df (s : ℝ) (hs : s ∈ Icc 0 h) : HasDerivWithinAt F (G s) (Icc 0 h) s := by
    simpa [F,G] using (dp s).hasDerivWithinAt.clm_comp (hasDerivWithinAt_const s (Icc 0 h) B)
  have cg : Continuous G := cr.clm_comp continuous_const
  have ck : Continuous K := continuous_const.clm_comp (cq.clm_comp continuous_const)
  have dm := moving hh w F G cw df cg.continuousOn t
  have dt := triangle hh w K cw ck t
  have d := dv.inner ℝ ((hasDerivAt_const t T).clm_apply dv)
  simp only [zero_apply, zero_add] at d
  have e := (d.add ((dv.inner ℝ dm).const_mul 2)).add (dt.const_mul 2)
  let x := v t
  let y := w (t-h)
  let z := fun s => w (t-h+s)
  let a := A x + B y
  have cz : Continuous z := by unfold z; fun_prop
  have i₁ := (cp.clm_apply (B.continuous.comp cz)).intervalIntegrable (μ := volume) 0 h
  have i₂ := (cr.clm_apply (B.continuous.comp cz)).intervalIntegrable (μ := volume) 0 h
  have j₁ : IntervalIntegrable (fun s => inner ℝ a (F s (z s))) volume 0 h :=
    ((continuous_const (y := a)).inner (cp.clm_apply (B.continuous.comp cz))).intervalIntegrable 0 h
  have j₂ : IntervalIntegrable (fun s => inner ℝ x (G s (z s))) volume 0 h :=
    ((continuous_const (y := x)).inner (cr.clm_apply (B.continuous.comp cz))).intervalIntegrable 0 h
  have j₃ : IntervalIntegrable (fun s => inner ℝ (z s) (K (h-s) (C x))) volume 0 h := (cz.inner (ck.comp (continuous_const.sub continuous_id) |>.clm_apply
    (continuous_const (y := C x)))).intervalIntegrable (μ := volume) 0 h
  have j₄ : IntervalIntegrable (fun s => inner ℝ y (K s (z s))) volume 0 h :=
    ((continuous_const (y := y)).inner (ck.clm_apply cz)).intervalIntegrable 0 h
  have ex : variation h A B C T p q r (v t) (w (t-h)) (fun s => w (t-h+s)) =
      inner ℝ x (T a) + inner ℝ a (T x) + 2 *
        (inner ℝ x (F h (w t) - F 0 y - ∫ s in (0:ℝ)..h, G s (z s)) +
          inner ℝ a (∫ s in (0:ℝ)..h, F s (z s))) +
      2 * ((∫ s in (0:ℝ)..h, inner ℝ (z s) (K (h-s) (w t))) -
        ∫ s in (0:ℝ)..h, inner ℝ y (K s (z s))) := by
    unfold variation
    change inner ℝ x (T a) + inner ℝ a (T x) + 2 * inner ℝ x (F h (C x) - F 0 y) +
      2 * (∫ s in (0:ℝ)..h, inner ℝ a (F s (z s)) - inner ℝ x (G s (z s)) +
        inner ℝ (z s) (K (h-s) (C x)) - inner ℝ y (K s (z s))) = _
    rw [intervalIntegral.integral_sub ((j₁.sub j₂).add j₃) j₄,
        intervalIntegral.integral_add (j₁.sub j₂) j₃, intervalIntegral.integral_sub j₁ j₂]
    rw [ew, inner_sub_right x (F h (C x) - F 0 y)]
    change _ + 2 * (((∫ s in (0:ℝ)..h, innerSL ℝ a (F s (z s))) -
      (∫ s in (0:ℝ)..h, innerSL ℝ x (G s (z s)))) + _ - _) = _
    rw [intervalIntegral_comp_comm (innerSL ℝ a) (f := fun s => F s (z s)) i₁,
      intervalIntegral_comp_comm (innerSL ℝ x) (f := fun s => G s (z s)) i₂]
    dsimp only [x]
    simp only [innerSL_apply_apply]
    ring
  rw [ex]
  exact e

theorem variation_flow (hh : 0 < h) (hp : Poly n p) (hq : Poly n q) (hr : Poly n r)
    (dp : ∀ s, HasDerivAt p (r s) s) (P : LinearMap.BilinForm ℝ (X × (Fin n → Z)))
    (sym : ∀ v w, P v w = P w v)
    (eq : ∀ x z, Continuous z → P (x, moments h z) (x, moments h z) = data h B T p q x z)
    (x : X) (z : Fin n → Z) (y : Z) :
    2 * P (x,z) (flow h A B C x z y) = variation h A B C T p q r x y (reconstruct h z) := by
  obtain ⟨u,cu,eu,lu,ru⟩ := present hh z y (C x)
  let v := fun s : ℝ => x + s • (A x + B y)
  let w := fun s => u (s+h)
  have cw : Continuous w := by unfold w; fun_prop
  have v0 : v 0 = x := by simp [v]
  have w0 : w 0 = C x := by simp [w,ru]
  have wh : w (0-h) = y := by simp [w,lu]
  have a : (fun s => w (0-h+s)) = u := by funext s; simp [w]
  have dv : HasDerivAt v (A (v 0) + B (w (0-h))) 0 := by
    rw [v0,wh]
    simpa [v] using ((hasDerivAt_id' (0:ℝ)).smul_const (A x+B y)).const_add x
  have d := variation_deriv (T := T) hh hp.cont hq.cont hr.cont dp cw dv (w0.trans (congrArg C v0.symm))
  have dm := moment_deriv (n := n) hh cw 0
  have e := quadratic_deriv P sym (dv.prodMk dm)
  have e₀ : (fun t => data h B T p q (v t) (fun s => w (t-h+s))) =ᶠ[nhds 0]
      (fun t => P (v t, moments h (fun s => w (t-h+s))) (v t, moments h (fun s => w (t-h+s)))) := by
    filter_upwards with t
    exact (eq _ _ (cw.comp (by fun_prop))).symm
  have q := (e.congr_of_eventuallyEq e₀).unique d
  rw [v0, wh, w0, a, eu] at q
  change 2 * P (x,z) (A x + B y, fun i => C x - (-1:ℝ)^i.val • y -
    ∑ j, (if j.val < i.val then factor h i.val j.val else 0) • z j) = _
  rw [q]
  exact variation_eq hh hp hq hr x y cu (reconstruct_cont z) (eu.trans (reconstruct_moments hh z).symm)

-- Elementary scalar margins for the two quadratic tests.
theorem form_bound {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F) (y : E) (T : E →L[ℝ] F)
    {c : ℝ} (hc : ‖T‖ ≤ c) :
    |inner ℝ x (T y)| ≤ c * (‖x‖^2 + ‖y‖^2) := by
  have hc' := (norm_nonneg _).trans hc
  rw [← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left ((T.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg y))) (norm_nonneg x)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]) hc'

theorem product_bound {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : F →L[ℝ] G) (V : E →L[ℝ] F) {a b : ℝ} (ha : ‖U‖ ≤ a) (hb : ‖V‖ ≤ b) :
    ‖U.comp V‖ ≤ a*b :=
  (opNorm_comp_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem margin {M : ℝ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h) (hb : h ≤ M) :
    let c := 1 / (100*M^6)
    0 < c ∧ (M^3*c)*(1+h) ≤ 1/20 ∧ (M^3*c)*h*M ≤ 1/50 := by
  intro c
  have hm : 0 < M := by linarith
  refine ⟨by unfold c; positivity, ?_, ?_⟩
  · unfold c
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : M^4 ≤ M^6 := pow_le_pow_right₀ hM (by norm_num)
    have f : M^3 ≤ M^4 := pow_le_pow_right₀ hM (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hb (pow_nonneg hm.le 3), pow_nonneg hm.le 4]

  · unfold c
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : M^5 ≤ M^6 := pow_le_pow_right₀ hM (by norm_num)
    have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (pow_nonneg hm.le 3)) hm.le
    nlinarith [pow_nonneg hm.le 5]

noncomputable def sizeInt (h : ℝ) (z : ℝ → Z) : ℝ :=
  ∫ s in (0:ℝ)..h, ‖z s‖^2

theorem size_pos (hh : 0 < h) {z : ℝ → Z} (cz : Continuous z) (nz : ∃ s ∈ Icc 0 h, z s ≠ 0) :
    0 < sizeInt h z := by
  obtain ⟨s,hs,hn⟩ := nz
  exact intervalIntegral.integral_pos hh (cz.norm.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨s,hs,pow_pos (norm_pos_iff.mpr hn) _⟩

theorem size_nn (hh : 0 < h) (z : ℝ → Z) : 0 ≤ sizeInt h z :=
  intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _

theorem data_lower {c : ℝ} (hh : 0 < h) (hp : Continuous p) (hq : Continuous q)
    (cu : ContinuousOn U (Icc 0 h)) (x : X) {z : ℝ → Z} (cz : Continuous z)
    (h₁ : ∀ s ∈ Icc 0 h, ‖(p s - U s).comp B‖ ≤ c)
    (h₂ : ∀ s ∈ Icc 0 h, ‖B.adjoint.comp ((q s - U s).comp B)‖ ≤ c) :
    energy h B U x z - data h B (U 0) p q x z ≤
      2*c*(h*‖x‖^2 + sizeInt h z) + 4*c*h*sizeInt h z := by
  let K := fun s => U (projIcc 0 h hh.le s)
  have cK : Continuous K := cu.domRestrict.comp continuous_projIcc
  have eK : EqOn K U (Icc 0 h) := fun s hs => by simp [K, projIcc_of_mem _ hs]
  let F := fun (u : ℝ → X →L[ℝ] X) s => u s (B (z s))
  let G := fun (u : ℝ → X →L[ℝ] X) s r => inner ℝ (z s) (B.adjoint (u (r-s) (B (z r))))
  have cf (u : ℝ → X →L[ℝ] X) (c : Continuous u) : Continuous (F u) :=
    c.clm_apply (B.continuous.comp cz)
  have cg (u : ℝ → X →L[ℝ] X) (c : Continuous u) : Continuous (Function.uncurry (G u)) := by
    unfold G Function.uncurry
    exact (cz.comp continuous_fst).inner (B.adjoint.continuous.comp (by fun_prop))
  have a : (∫ s in (0:ℝ)..h, F U s) = ∫ s in (0:ℝ)..h, F K s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    exact fun s hs => by simp [F,eK hs]
  have b : (∫ s in (0:ℝ)..h, ∫ r in s..h, G U s r) =
      ∫ s in (0:ℝ)..h, ∫ r in s..h, G K s r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    intro s hs
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.2]
    intro r hr
    simp [G,eK (show r-s ∈ Icc 0 h from ⟨sub_nonneg.mpr hr.1,(sub_le_self _ hs.1).trans hr.2⟩)]
  have f : inner ℝ x (∫ s in (0:ℝ)..h, F K s) - inner ℝ x (∫ s in (0:ℝ)..h, F p s)
      ≤ c*(h*‖x‖^2 + sizeInt h z) := by
    have i₁ : IntervalIntegrable (fun s => innerSL ℝ x (F K s)) volume 0 h :=
      ((innerSL ℝ x).continuous.comp (cf K cK)).intervalIntegrable 0 h
    have i₂ : IntervalIntegrable (fun s => innerSL ℝ x (F p s)) volume 0 h :=
      ((innerSL ℝ x).continuous.comp (cf p hp)).intervalIntegrable 0 h
    change (innerSL ℝ x) _ - (innerSL ℝ x) _ ≤ _
    rw [← intervalIntegral_comp_comm _ ((cf K cK).intervalIntegrable _ _),
      ← intervalIntegral_comp_comm _ ((cf p hp).intervalIntegrable _ _),
      ← intervalIntegral.integral_sub i₁ i₂]
    have zi := (cz.norm.pow 2).intervalIntegrable (μ := volume) 0 h
    have g : (∫ s in (0:ℝ)..h, c*(‖x‖^2 + ‖z s‖^2)) = c*(h*‖x‖^2 + sizeInt h z) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f := fun _ => ‖x‖^2)
        (g := fun s => ‖z s‖^2) intervalIntegrable_const zi]
      simp [sizeInt]
    rw [← g]
    apply intervalIntegral.integral_mono_on hh.le (i₁.sub i₂)
      ((continuous_const.mul (continuous_const.add (cz.norm.pow 2))).intervalIntegrable _ _)
    intro s hs
    have w := form_bound x (z s) ((p s-U s).comp B) (h₁ s hs)
    simp only [F, eK hs, Function.comp_apply, innerSL_apply_apply,comp_apply, sub_apply,inner_sub_right, Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at w ⊢
    linarith [neg_le_abs (inner ℝ x (p s (B (z s))) - inner ℝ x (U s (B (z s))))]
  have g : (∫ s in (0:ℝ)..h, ∫ r in s..h, G K s r) -
      (∫ s in (0:ℝ)..h, ∫ r in s..h, G q s r) ≤ 2*c*h*sizeInt h z := by
    have c₁ := param_cont (cg K cK) continuous_id (continuous_const (y := h))
    have c₂ := param_cont (cg q hq) continuous_id (continuous_const (y := h))
    have cn : 0 ≤ c := (norm_nonneg _).trans (h₁ 0 (left_mem_Icc.mpr hh.le))
    have zi := (cz.norm.pow 2).intervalIntegrable (μ := volume) 0 h
    rw [← intervalIntegral.integral_sub (f := fun s => ∫ r in s..h, G K s r)
      (g := fun s => ∫ r in s..h, G q s r) (c₁.intervalIntegrable 0 h) (c₂.intervalIntegrable 0 h)]
    have e : (∫ s in (0:ℝ)..h, c*(h*‖z s‖^2 + sizeInt h z)) = 2*c*h*sizeInt h z := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        (f := fun s => h*‖z s‖^2) (g := fun _ => sizeInt h z)
        (continuous_const.mul (cz.norm.pow 2) |>.intervalIntegrable 0 h) intervalIntegrable_const,
        intervalIntegral.integral_const_mul]
      simp [sizeInt]
      ring
    rw [← e]
    apply intervalIntegral.integral_mono_on hh.le ((c₁.sub c₂).intervalIntegrable _ _)
      ((continuous_const.mul ((continuous_const.mul (cz.norm.pow 2)).add continuous_const)).intervalIntegrable _ _)
    intro s hs
    have ik : Continuous (G K s) := (cg K cK).comp (continuous_const.prodMk continuous_id)
    have iq : Continuous (G q s) := (cg q hq).comp (continuous_const.prodMk continuous_id)
    change (∫ r in s..h, G K s r) - (∫ r in s..h, G q s r) ≤ c*(h*‖z s‖^2 + sizeInt h z)
    rw [← intervalIntegral.integral_sub (ik.intervalIntegrable s h) (iq.intervalIntegrable s h)]
    have e' : (∫ r in s..h, c*(‖z s‖^2+‖z r‖^2)) ≤ c*(h*‖z s‖^2 + sizeInt h z) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f := fun _ => ‖z s‖^2)
        (g := fun r => ‖z r‖^2) intervalIntegrable_const
        ((cz.norm.pow 2).intervalIntegrable s h),intervalIntegral.integral_const,smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ cn
      refine add_le_add (mul_le_mul_of_nonneg_right (by linarith [hs.1]) (sq_nonneg _)) ?_
      exact intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl (Eventually.of_forall fun _ => sq_nonneg _) zi
    apply le_trans _ e'
    apply intervalIntegral.integral_mono_on hs.2 ((ik.sub iq).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.add (cz.norm.pow 2))).intervalIntegrable _ _)
    intro r hr
    have hs' : r-s ∈ Icc 0 h := ⟨sub_nonneg.mpr hr.1,(sub_le_self _ hs.1).trans hr.2⟩
    have v := form_bound (z s) (z r) (B.adjoint.comp ((q (r-s) - U (r-s)).comp B)) (h₂ _ hs')
    simp only [Pi.sub_apply, G, eK hs', comp_apply, sub_apply, map_sub, inner_sub_right, Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at v ⊢
    linarith [neg_le_abs (inner ℝ (z s) (B.adjoint (q (r-s) (B (z r)))) -
      inner ℝ (z s) (B.adjoint (U (r-s) (B (z r)))))]
  unfold energy data
  unfold F at a f
  unfold G at b g
  rw [a,b]
  linarith

theorem variation_upper (hh : 0 < h) (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) (hu : Equation h A B C U W) (x : X) (y : Z)
    {z : ℝ → Z} (cz : Continuous z) {c : ℝ} (hc : 0 ≤ c)
    (b₀ : ‖(p 0 - U 0).comp B‖ ≤ c)
    (b₁ : ‖((p h - U h).comp B).comp C‖ ≤ c)
    (b₂ : ∀ s ∈ Icc 0 h, ‖A.adjoint.comp ((p s - U s).comp B)‖ ≤ c)
    (b₃ : ∀ s ∈ Icc 0 h, ‖B.adjoint.comp ((p s - U s).comp B)‖ ≤ c)
    (b₄ : ∀ s ∈ Icc 0 h, ‖(r s - rate h A B C U s).comp B‖ ≤ c)
    (b₅ : ∀ s ∈ Icc 0 h, ‖(B.adjoint.comp ((q s - U s).comp B)).comp C‖ ≤ c)
    (b₆ : ∀ s ∈ Icc 0 h, ‖B.adjoint.comp ((q s - U s).comp B)‖ ≤ c) :
    variation h A B C (U 0) p q r x y z ≤ -inner ℝ x (W x) +
      6*c*‖x‖^2 + 2*c*‖y‖^2 + 6*c*h*(‖x‖^2 + ‖y‖^2) + 10*c*sizeInt h z := by
  let F := fun s => inner ℝ (A x + B y) (p s (B (z s))) -
      inner ℝ x (r s (B (z s))) + inner ℝ (z s) (B.adjoint (q (h-s) (B (C x)))) -
      inner ℝ y (B.adjoint (q s (B (z s))))
  let E := fun s => c*(3*(‖x‖^2+‖y‖^2)+5*‖z s‖^2)
  have cf : Continuous F := by
    have cB := B.adjoint.continuous
    unfold F
    exact (((continuous_const.inner (hp.clm_apply (B.continuous.comp cz))).sub
      (continuous_const.inner (hr.clm_apply (B.continuous.comp cz)))).add
      (cz.inner (cB.comp ((hq.comp (continuous_const.sub continuous_id)).clm_apply continuous_const)))).sub
      (continuous_const.inner (cB.comp (hq.clm_apply (B.continuous.comp cz))))
  have ce : Continuous E := by unfold E; fun_prop
  have b : (∫ s in (0:ℝ)..h, F s) ≤ ∫ s in (0:ℝ)..h, E s := by
    apply intervalIntegral.integral_mono_on hh.le (cf.intervalIntegrable _ _) (ce.intervalIntegrable _ _)
    intro s hs
    have a := rate_scalar (A := A) (B := B) (C := C) (U := U) (h := h) s x (z s) y
    have d := le_abs_self (inner ℝ x (A.adjoint ((p s-U s) (B (z s)))))
    have f := le_abs_self (inner ℝ y (B.adjoint ((p s-U s) (B (z s)))))
    have g := neg_le_abs (inner ℝ x ((r s-rate h A B C U s) (B (z s))))
    have j := le_abs_self (inner ℝ (z s) (B.adjoint ((q (h-s)-U (h-s)) (B (C x)))))
    have k := neg_le_abs (inner ℝ y (B.adjoint ((q s-U s) (B (z s)))))
    have d' := form_bound x (z s) _ (b₂ s hs)
    have f' := form_bound y (z s) _ (b₃ s hs)
    have g' := form_bound x (z s) _ (b₄ s hs)
    have j' := form_bound (z s) x _ (b₅ (h-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
    have k' := form_bound y (z s) _ (b₆ s hs)
    simp only [comp_apply,sub_apply,map_sub,inner_sub_right,adjoint_inner_right] at d f g j k d' f' g' j' k'
    unfold F E
    rw [inner_add_left] at a ⊢
    simp only [adjoint_inner_right] at a ⊢
    linarith [mul_nonneg hc (sq_nonneg ‖y‖)]
  have f : (∫ s in (0:ℝ)..h, E s) = c*(h*(3*(‖x‖^2+‖y‖^2))+5*sizeInt h z) := by
    unfold E sizeInt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (f := fun _ => 3*(‖x‖^2+‖y‖^2)) (g := fun s => 5*‖z s‖^2)
        intervalIntegrable_const ((continuous_const.mul (cz.norm.pow 2)).intervalIntegrable 0 h),
      intervalIntegral.integral_const_mul (r := 5)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [f] at b
  have a := boundary_scalar hu x (B y)
  have c₀ := form_bound x y _ b₀
  have c₁ := form_bound x x _ b₁
  simp only [comp_apply,sub_apply,inner_sub_right] at c₀ c₁
  unfold F at b
  unfold variation
  rw [inner_sub_right] at a ⊢
  linarith [neg_le_abs (inner ℝ x (p 0 (B y)) - inner ℝ x (U 0 (B y))),
    le_abs_self (inner ℝ x (p h (B (C x))) - inner ℝ x (U h (B (C x))))]

noncomputable def unitForm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (inner ℝ)
      (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
      (fun _ _ _ => inner_add_right _ _ _) (fun _ _ _ => real_inner_smul_right _ _ _)

theorem unit_pos {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Positive (unitForm (E := E)) :=
  ⟨fun x y => real_inner_comm y x, fun _ h => real_inner_self_pos.mpr h⟩

theorem active (hh : 0 < h) (z : Fin n → Z) (hz : z ≠ 0) :
    0 < sizeInt h (reconstruct h z) := by
  apply size_pos hh (reconstruct_cont _)
  by_contra hn
  have a : ∀ s ∈ Icc 0 h, reconstruct h z s = 0 := by
    intro s hs
    by_contra he
    exact hn ⟨s, hs, he⟩
  apply hz
  rw [← reconstruct_moments hh z]
  funext i
  unfold moments
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · rw [uIcc_of_le hh.le]
    exact fun s hs => by simp [a s hs]

theorem necessary (hh : 0 < h) (hc : Function.Surjective C) (hs : Stable h A B C)
    (hu : Kernel h A B C U L) (hn : cutoff h A B C L ≤ n) : Feasible h A B C n := by
  obtain ⟨p,q,r,hp,hq,hr,dp,sy,er⟩ := approx hh hu hn
  let W := ContinuousLinearMap.id ℝ X + (h+1) • C.adjoint.comp C
  have eqn : Equation h A B C U W := ⟨hu.1, by simpa [W, sub_eq_add_neg, neg_add, add_comm] using hu.2.1, hu.2.2.1⟩
  have wx (x : X) : inner ℝ x (W x) = ‖x‖^2 + (h+1)*‖C x‖^2 := by
    simp [W,inner_add_right,real_inner_smul_right,adjoint_inner_right,real_inner_self_eq_norm_sq]
  have hw : ∀ x, 0 ≤ inner ℝ x (W x) := by intro x; rw [wx]; positivity
  have cu : ContinuousOn U (Icc 0 h) := fun s h₁ => (eqn.2.2 s h₁).continuousWithinAt
  let M := scale h A B C
  let e := err h A B C
  let c := M^3*e
  have hm : 1 ≤ M := by unfold M scale; linarith [norm_nonneg A,norm_nonneg B,norm_nonneg C]
  have m₀ : 0 < M := by linarith
  have mh : h ≤ M := by unfold M scale; linarith [norm_nonneg A,norm_nonneg B,norm_nonneg C]
  have ma : ‖A.adjoint‖ ≤ M := by
    rw [adjoint.norm_map]; unfold M scale; linarith [norm_nonneg B,norm_nonneg C]
  have mb : ‖B‖ ≤ M := by unfold M scale; linarith [norm_nonneg A,norm_nonneg C]
  have mb' : ‖B.adjoint‖ ≤ M := by rw [adjoint.norm_map]; exact mb
  have mc : ‖C‖ ≤ M := by unfold M scale; linarith [norm_nonneg A,norm_nonneg B]
  have m₁ : 0 < e ∧ c*(1+h) ≤ 1/20 ∧ c*h*M ≤ 1/50 := margin hm hh mh
  have ep := m₁.1
  have c₀ : 0 < c := by unfold c; positivity
  have a₁ : e*M ≤ c := by
    unfold c; rw [mul_comm e]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by norm_num)) ep.le
  have a₂ : M*(e*M) ≤ c := by
    unfold c; rw [show M*(e*M) = M^2*e by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by norm_num)) ep.le
  have a₃ : M*(e*M)*M ≤ c := by unfold c; exact le_of_eq (by ring)
  have b₁ (s : ℝ) (h₁ : s ∈ Icc 0 h) : ‖(p s - U s).comp B‖ ≤ c :=
    (product_bound _ _ (er s h₁).1 mb).trans a₁
  have b₂ (s : ℝ) (h₁ : s ∈ Icc 0 h) : ‖B.adjoint.comp ((q s - U s).comp B)‖ ≤ c :=
    (product_bound _ _ mb' (product_bound _ _ (er s h₁).2.1 mb)).trans a₂
  obtain ⟨P,sym,eq⟩ := compress (B := B) (T := U 0) hh hp hq sy
  let Q : LinearMap.BilinForm ℝ (X × (Fin n → Z)) := LinearMap.mk₂ ℝ
    (fun v w => inner ℝ v.1 w.1) (by intros; simp [inner_add_left])
    (by intros; simp [real_inner_smul_left]) (by intros; simp [inner_add_right])
    (by intros; simp [real_inner_smul_right])
  refine ⟨by unfold cutoff at hn; omega, P + (3*c*h) • Q, unitForm, unitForm,
    fun v w => ?_, unit_pos, unit_pos, ?_, ?_⟩
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,sym v w]
    change _ + (3*c*h) * inner ℝ v.1 w.1 = _ + (3*c*h) * inner ℝ w.1 v.1
    rw [real_inner_comm v.1 w.1]
  · intro x z nz
    let u := reconstruct h z
    have cz := reconstruct_cont (h := h) z
    have a := data_lower hh hp.cont hq.cont cu x cz b₁ b₂
    have f := energy_nonneg hh hc hs eqn hw x u cz
    have g : 0 < ‖x‖^2 + sizeInt h u := by
      by_cases ex : x = 0
      · have nn : z ≠ 0 := fun w => nz (by simp [ex,w])
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (active hh z nn)
      · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr ex) _) (size_nn hh u)
    have r₀ := size_nn hh u
    have c₁ := m₁.2.1
    have c₂ := mul_nonneg c₀.le hh.le
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [← weight_exact hh, ← reconstruct_moments hh z, eq x u cz, reconstruct_moments hh z]
    change 0 < data h B (U 0) p q x u + 3*c*h * inner ℝ x x + ∫ s in (0:ℝ)..h, inner ℝ (u s) (u s)
    simp_rw [real_inner_self_eq_norm_sq]
    change 0 < data h B (U 0) p q x u + 3*c*h * ‖x‖^2 + sizeInt h u
    change energy h B U x u - data h B (U 0) p q x u ≤ 2*c*(h*‖x‖^2 + sizeInt h u) + 4*c*h*sizeInt h u at a
    linarith [mul_pos (mul_pos c₀ hh) g, mul_le_mul_of_nonneg_right c₁ (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right c₁ r₀, mul_nonneg c₀.le (sq_nonneg ‖x‖),
      mul_nonneg c₂ r₀, mul_nonneg c₀.le r₀, mul_nonneg c₂ (sq_nonneg ‖x‖)]
  · intro x z y nz
    let u := reconstruct h z
    have cz := reconstruct_cont (h := h) z
    have a₂' : e*M*M ≤ c := by rw [mul_comm]; exact a₂
    have a := variation_upper hh hp.cont hq.cont hr.cont eqn x y cz c₀.le
      (b₁ 0 (left_mem_Icc.mpr hh.le))
      ((product_bound _ _ (product_bound _ _ (er h (right_mem_Icc.mpr hh.le)).1 mb) mc).trans a₂')
      (fun s hs' => (product_bound _ _ ma (product_bound _ _ (er s hs').1 mb)).trans a₂)
      (fun s hs' => (product_bound _ _ mb' (product_bound _ _ (er s hs').1 mb)).trans a₂)
      (fun s hs' => (product_bound _ _ (er s hs').2.2 mb).trans a₁)
      (fun s hs' => (product_bound _ _ (product_bound _ _ mb' (product_bound _ _ (er s hs').2.1 mb)) mc).trans a₃)
      b₂
    have g : 0 < ‖x‖^2 + sizeInt h u + ‖y‖^2 := by
      by_cases ex : x = 0
      · by_cases ey : y = 0
        · have nn : z ≠ 0 := fun w => nz (by simp [ex,w,ey])
          exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (active hh z nn)) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (size_nn hh u)) (pow_pos (norm_pos_iff.mpr ey) _)
      · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr ex) _) (size_nn hh u)) (sq_nonneg _)
    have r₀ := size_nn hh u
    have c₁ := m₁.2.1
    have c₂ := mul_nonneg c₀.le hh.le
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,mul_add]
    rw [variation_flow hh hp hq hr dp P sym eq, ← weight_exact hh]
    change variation h A B C (U 0) p q r x y u + 2 * (3*c*h * inner ℝ x (A x+B y)) + h * inner ℝ (C x) (C x) +
      inner ℝ (C x) (C x) - (∫ s in (0:ℝ)..h, inner ℝ (u s) (u s)) - inner ℝ y y < 0
    simp_rw [real_inner_self_eq_norm_sq]
    change variation h A B C (U 0) p q r x y u + 2 * (3*c*h * inner ℝ x (A x+B y)) + h * ‖C x‖^2 +
      ‖C x‖^2 - sizeInt h u - ‖y‖^2 < 0
    have aa : ‖A‖ ≤ M := by rw [← adjoint.norm_map]; exact ma
    have d := (le_abs_self _).trans (form_bound x x A aa)
    have f := (le_abs_self _).trans (form_bound x y B mb)
    have e₀ := mul_le_mul_of_nonneg_left (add_le_add d f) c₂
    rw [inner_add_right]
    have e₁ := m₁.2.2
    rw [wx] at a
    change variation h A B C (U 0) p q r x y u ≤ -(‖x‖^2+(h+1)*‖C x‖^2) +
      6*c*‖x‖^2 + 2*c*‖y‖^2 + 6*c*h*(‖x‖^2+‖y‖^2) + 10*c*sizeInt h u at a
    linarith [mul_le_mul_of_nonneg_right e₁ (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right e₁ (sq_nonneg ‖y‖),
      mul_le_mul_of_nonneg_right c₁ (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right c₁ (sq_nonneg ‖y‖),
      mul_le_mul_of_nonneg_right c₁ r₀, mul_nonneg c₀.le (sq_nonneg ‖x‖),
      mul_nonneg c₀.le (sq_nonneg ‖y‖), mul_nonneg c₂ (sq_nonneg ‖y‖), mul_nonneg c₂ r₀, mul_nonneg c₀.le r₀, mul_nonneg c₂ (sq_nonneg ‖x‖)]


-- Includes L08_Variation with its dependencies.
theorem projection_weight (hh : 0 < h) {m : ℕ} (hm : n ≤ m)
    (S : LinearMap.BilinForm ℝ Z) (hs : Positive S) (z : Fin m → Z) :
    let w := fun i : Fin n => z (Fin.castLE hm i)
    weight h S w ≤ weight h S z ∧ (weight h S w = weight h S z → w = 0 → z = 0) := by
  intro w
  let f := fun i : Fin m => (2*(i.val:ℝ)+1)/h * S (z i) (z i)
  have nn (i : Fin m) : 0 ≤ f i := by
    by_cases e : z i = 0
    · simp [f,e]
    · exact mul_nonneg (by positivity) (hs.2 _ e).le
  have ef : weight h S w = ∑ i ∈ Finset.univ.image (Fin.castLE hm), f i :=
    (Finset.sum_image (s := Finset.univ) (f := f) (Fin.castLE_injective hm).injOn).symm
  rw [ef]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => nn i), ?_⟩
  intro e hw
  have all : (∑ i : Fin m, f i) = 0 := by
    change weight h S z = 0
    rw [← e, ← ef, hw]
    simp [weight]
  funext i
  by_contra nz
  have p := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp all i (Finset.mem_univ _)
  exact (ne_of_gt (mul_pos (by positivity) (hs.2 _ nz))) p

theorem hierarchy (hh : 0 < h) {m : ℕ} (hm : n ≤ m) (hf : Feasible h A B C n) :
    Feasible h A B C m := by
  obtain ⟨hn,P,R,S,sym,hr,hs,hp,hq⟩ := hf
  let a : (X × (Fin m → Z)) →ₗ[ℝ] (X × (Fin n → Z)) := {
    toFun := fun v => (v.1, fun i => v.2 (Fin.castLE hm i))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let Q := LinearMap.mk₂ ℝ (fun x y => P (a x) (a y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  refine ⟨hn.trans_le hm, Q,R,S,fun v w => sym (a v) (a w),hr,hs,?_⟩
  constructor
  · intro x z nz
    let w := fun i : Fin n => z (Fin.castLE hm i)
    have f := projection_weight hh hm S hs z
    change 0 < P (x,w) (x,w) + weight h S z
    by_cases hzero : (x,w) = 0
    · have e : x = 0 ∧ w = 0 := Prod.mk_eq_zero.mp hzero
      have ne : weight h S w ≠ weight h S z := fun eq =>
        nz (by simp [e.1,f.2 eq e.2])
      rw [hzero]
      have d := lt_of_le_of_ne f.1 ne
      change weight h S w < weight h S z at d
      rw [e.2] at d
      simpa [weight] using d
    · exact (hp _ _ hzero).trans_le (add_le_add le_rfl f.1)
  · intro x z y nz
    let w := fun i : Fin n => z (Fin.castLE hm i)
    have f := projection_weight hh hm R hr z
    have act : a (flow h A B C x z y) = flow h A B C x w y := by
      apply Prod.ext
      · rfl
      · funext i
        simp only [a,flow,w,LinearMap.coe_mk,AddHom.coe_mk,Fin.val_castLE]
        have e : ∑ j : Fin m, (if j.val < i.val then factor h i.val j.val else 0) • z j =
            ∑ j : Fin n, (if j.val < i.val then factor h i.val j.val else 0) • w j := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm))),
            Finset.sum_image (Fin.castLE_injective hm).injOn]
          · rfl
          · intro j _ hj
            have h' : ¬ j.val < i.val := fun l => hj (Finset.mem_image.mpr
              ⟨⟨j.val,l.trans i.isLt⟩,Finset.mem_univ _,Fin.ext rfl⟩)
            simp [h']
        unfold factor at e
        rw [← e]
    change 2 * P (x,w) (a (flow h A B C x z y)) + h * R (C x) (C x) +
      S (C x) (C x) - weight h R z - S y y < 0
    rw [act]
    by_cases hzero : ((x,w),y) = 0
    · obtain ⟨p,q⟩ := Prod.mk_eq_zero.mp hzero
      obtain ⟨a₁,a₂⟩ := Prod.mk_eq_zero.mp p
      have ne : weight h R w ≠ weight h R z := fun eq =>
        nz (by simp [a₁,f.2 eq a₂,q])
      have e := lt_of_le_of_ne f.1 ne
      change weight h R w < weight h R z at e
      rw [a₂] at e
      rw [p]
      simpa [a₁,q,weight] using e
    · linarith [hq x w y hzero,f.1]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem finite_margin (f : E → ℝ) (cf : Continuous f)
    (hom : ∀ (a : ℝ) (v : E), f (a • v) = a^2 * f v)
    (pos : ∀ v, v ≠ 0 → 0 < f v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ f v := by
  have f0 : f 0 = 0 := by simpa using hom 0 0
  let s := Metric.sphere (0:E) 1
  by_cases h : s.Nonempty
  · obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn h cf.continuousOn
    have hu' : u ≠ 0 := norm_ne_zero_iff.mp ((show ‖u‖ = 1 by
      simpa [Metric.mem_sphere,dist_eq_norm] using hu).trans_ne one_ne_zero)
    refine ⟨f u,pos u hu',fun v => ?_⟩
    by_cases hv : v=0
    · simp [hv,f0]
    have vn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have a : ‖v‖⁻¹ • v ∈ s := by
      simp [s,norm_smul,vn]
    have b : f u ≤ f (‖v‖⁻¹ • v) := hm a
    rw [hom, inv_pow, inv_mul_eq_div] at b
    exact (le_div_iff₀ (by positivity)).mp b
  · refine ⟨1,one_pos,fun v => ?_⟩
    by_cases hv : v=0
    · simp [hv,f0]
    have vn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    exact (h ⟨‖v‖⁻¹ • v, by
      simp [s,norm_smul,vn]⟩).elim

theorem finite_upper (P : LinearMap.BilinForm ℝ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, P v v ≤ c * ‖v‖^2 := by
  let S : E →L[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap {
    toFun := fun v => (P v).toContinuousLinearMap
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  refine ⟨1+‖S‖,by positivity,fun v => ?_⟩
  have q : P v v ≤ ‖S v v‖ := le_abs_self _
  apply q.trans
  apply ((S v).le_opNorm v).trans
  apply (mul_le_mul_of_nonneg_right (S.le_opNorm v) (norm_nonneg _)).trans
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem cont_quad (P : LinearMap.BilinForm ℝ E) : Continuous (fun v => P v v) := by
  let S : E →ₗ[ℝ] (E →L[ℝ] ℝ) := {
    toFun := fun v => (P v).toContinuousLinearMap
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  exact S.continuous_of_finiteDimensional.clm_apply continuous_id
end

theorem weight_cont (S : LinearMap.BilinForm ℝ Z) :
    Continuous (fun z : Fin n → Z => weight h S z) := by
  unfold weight
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((cont_quad S).comp (continuous_apply i))

theorem weight_scale (S : LinearMap.BilinForm ℝ Z) (a : ℝ) (z : Fin n → Z) :
    weight h S (a • z) = a^2 * weight h S z := by
  simp only [weight,Pi.smul_apply,map_smul, LinearMap.smul_apply,smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem flow_cont (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z) :
    Continuous (fun v : (X × (Fin n → Z)) × Z => flow h A B C v.1.1 v.1.2 v.2) := by
  unfold flow
  apply Continuous.prodMk
  · fun_prop
  · apply continuous_pi
    intro i
    fun_prop

theorem flow_scale (h : ℝ) (A : X →L[ℝ] X) (B : Z →L[ℝ] X) (C : X →L[ℝ] Z)
    (a : ℝ) (x : X) (z : Fin n → Z) (y : Z) :
    flow h A B C (a • x) (a • z) (a • y) = a • flow h A B C x z y := by
  apply Prod.ext
  · simp [flow,smul_add]
  · funext i
    simp only [flow,Prod.smul_mk,Pi.smul_apply,map_smul,smul_sub,Finset.smul_sum]
    rw [smul_comm a _ y]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem margins (hf : Feasible h A B C n) :
    ∃ (P : LinearMap.BilinForm ℝ (X × (Fin n → Z))) (R S : LinearMap.BilinForm ℝ Z)
        (d l : ℝ), 0 < d ∧ 0 < l ∧ (∀ v w, P v w = P w v) ∧ Positive R ∧ Positive S ∧
      (∀ x z, l * ‖x‖^2 ≤ P (x,z) (x,z) + weight h S z) ∧
      ∀ x z y, 2*P (x,z) (flow h A B C x z y) + h*R (C x) (C x) +
        S (C x) (C x) - weight h R z - S y y ≤ -d*‖(x,z)‖^2 := by
  obtain ⟨_,P,R,S,sym,hr,hs,hp,hq⟩ := hf
  let f := fun v : X × (Fin n → Z) => P v v + weight h S v.2
  let g := fun v : (X × (Fin n → Z)) × Z =>
    -(2*P v.1 (flow h A B C v.1.1 v.1.2 v.2) + h*R (C v.1.1) (C v.1.1) +
      S (C v.1.1) (C v.1.1) - weight h R v.1.2 - S v.2 v.2)
  have cf : Continuous f := (cont_quad P).add ((weight_cont S).comp continuous_snd)
  have cg : Continuous g := by
    let T : (X × (Fin n → Z)) →ₗ[ℝ] ((X × (Fin n → Z)) →L[ℝ] ℝ) := {
      toFun := fun x => (P x).toContinuousLinearMap
      map_add' := by intro v w; apply ContinuousLinearMap.ext; intro z; simp
      map_smul' := by intro a v; apply ContinuousLinearMap.ext; intro z; simp }
    have p := (T.continuous_of_finiteDimensional.comp continuous_fst).clm_apply (flow_cont h A B C)
    have u : Continuous (fun v : (X × (Fin n → Z)) × Z => C v.1.1) := by fun_prop
    have a := (cont_quad R).comp u
    have b := (cont_quad S).comp u
    have c : Continuous (fun v : (X × (Fin n → Z)) × Z => weight h R v.1.2) :=
      (weight_cont (h := h) R).comp (continuous_snd.comp continuous_fst)
    have d : Continuous (fun v : (X × (Fin n → Z)) × Z => S v.2 v.2) := (cont_quad S).comp continuous_snd
    exact (((((continuous_const (y := (2:ℝ)) |>.mul p).add ((continuous_const (y := h)).mul a)).add b).sub c).sub d).neg
  obtain ⟨l,hl,L⟩ := finite_margin f cf (by
    intro a v
    simp [f,weight_scale,LinearMap.smul_apply,smul_eq_mul]
    ring) (fun v h' => hp _ _ h')
  obtain ⟨d,hd,D⟩ := finite_margin g cg (by
    rintro a ⟨⟨x,z⟩,y⟩
    simp only [g,Prod.smul_mk,flow_scale,map_smul,LinearMap.smul_apply,smul_eq_mul,weight_scale]
    rw [← Prod.smul_mk, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring) (fun v h' => neg_pos.mpr (hq _ _ _ h'))
  refine ⟨P,R,S,d,l,hd,hl,sym,hr,hs,?_,?_⟩
  · intro x z
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x)
      (norm_fst_le (x,z)) _) hl.le).trans (L (x,z))
  · intro x z y
    have p := norm_fst_le ((x,z),y)
    have e := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (x,z)) p 2) hd.le).trans (D ((x,z),y))
    unfold g at e
    linarith

noncomputable def storage (h : ℝ) (P : LinearMap.BilinForm ℝ (X × (Fin n → Z)))
    (R S : LinearMap.BilinForm ℝ Z) (x : X) (z : ℝ → Z) : ℝ :=
  P (x,moments h z) (x,moments h z) +
    ∫ s in (0:ℝ)..h, (s * R (z s) (z s) + S (z s) (z s))

theorem storage_deriv (hh : 0 < h) (P : LinearMap.BilinForm ℝ (X × (Fin n → Z)))
    (R S : LinearMap.BilinForm ℝ Z) (sym : ∀ v w, P v w = P w v)
    (hx : Solution h A B C φ x) {t : ℝ} (ht : 0 < t) :
    let z := fun s => C (x (t-h+s))
    let y := C (x (t-h))
    HasDerivAt (fun t => storage h P R S (x t) (fun s => C (x (t-h+s))))
      (2*P (x t, moments h z) (flow h A B C (x t) (moments h z) y) +
       h*R (C (x t)) (C (x t)) + S (C (x t)) (C (x t)) - S y y -
       ∫ s in (0:ℝ)..h, R (z s) (z s)) t := by
  let w := fun t => C (x t)
  let z := fun s => w (t-h+s)
  let f := fun s : ℝ => s • ContinuousLinearMap.id ℝ ℝ
  let g := fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ
  have cx := hx.1
  have cw : Continuous w := by unfold w; fun_prop
  have cr := bilin_cont R cw cw
  have cs := bilin_cont S cw cw
  have dx := step_deriv hx ht
  have dm := moment_deriv (n := n) hh cw t
  have dp := quadratic_deriv P sym (dx.prodMk dm)
  have d₁ := moving hh _ f g cr
    (fun s _ => by simpa [f,g] using ((hasDerivAt_id' s).smul_const
      (ContinuousLinearMap.id ℝ ℝ)).hasDerivWithinAt (s := Icc 0 h)) continuousOn_const t
  have d₂ := moving hh _ g (fun _ => 0) cs
    (fun s _ => hasDerivWithinAt_const s _ _) continuousOn_const t
  have d := dp.add (d₁.add d₂)
  have cz : Continuous z := by unfold z; fun_prop
  simp only [f,g,smul_apply,id_apply,smul_eq_mul,zero_apply,zero_mul,sub_zero,intervalIntegral.integral_zero] at d
  have eq : (fun u => storage h P R S (x u) (fun s => C (x (u-h+s)))) =
    fun u => P (x u, moments h (fun s => w (u-h+s))) (x u, moments h (fun s => w (u-h+s))) +
      ((∫ s in (0:ℝ)..h, s*R (w (u-h+s)) (w (u-h+s))) +
        ∫ s in (0:ℝ)..h, S (w (u-h+s)) (w (u-h+s))) := by
    funext u
    have c : Continuous (fun s => w (u-h+s)) := by fun_prop
    unfold storage
    rw [intervalIntegral.integral_add (f := fun s => s*R (w (u-h+s)) (w (u-h+s)))
      (g := fun s => S (w (u-h+s)) (w (u-h+s))) (continuous_id.mul (bilin_cont R c c) |>.intervalIntegrable _ _)
      ((bilin_cont S c c).intervalIntegrable _ _)]
  rw [eq]
  apply d.congr_deriv
  dsimp [flow,factor,w]
  ring

theorem residual_bound (hh : 0 < h) (R : LinearMap.BilinForm ℝ Z) (hr : Positive R)
    : ∃ k : ℝ, 0 < k ∧ ∀ (z : ℝ → Z), Continuous z →
      k * (sizeInt h z - weight h unitForm (moments (n := n) h z)) ≤
        (∫ s in (0:ℝ)..h, R (z s) (z s)) - weight h R (moments (n := n) h z) := by
  obtain ⟨k,hk,a⟩ := finite_margin (fun x => R x x) (cont_quad R)
    (by intro t v; simp [LinearMap.smul_apply,smul_eq_mul]; ring) hr.2
  let S := R - (k/2) • unitForm
  have ps : Positive S := by
    constructor
    · intro x y
      simp [S,LinearMap.sub_apply,LinearMap.smul_apply,hr.1 x y,(unit_pos (E := Z)).1 x y]
    · intro x hx
      change 0 < R x x - (k/2) * inner ℝ x x
      rw [real_inner_self_eq_norm_sq]
      nlinarith [a x,mul_pos hk (pow_pos (norm_pos_iff.mpr hx) 2)]
  refine ⟨k/2,by positivity,fun z cz => ?_⟩
  have eq : (∫ s in (0:ℝ)..h, unitForm (z s) (z s)) = sizeInt h z := by
    change (∫ s in (0:ℝ)..h, inner ℝ (z s) (z s)) = _
    simp_rw [real_inner_self_eq_norm_sq]
    rfl
  have j := (bilin_cont R cz cz).intervalIntegrable (μ := volume) 0 h
  have b := (bilin_cont unitForm cz cz).intervalIntegrable (μ := volume) 0 h
  have w (v : Fin n → Z) : weight h S v = weight h R v - k/2 * weight h unitForm v := by
    unfold weight
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ * (R (v i) (v i) - k/2 * unitForm (v i) (v i)) = _
    ring
  have e' := bessel (n := n) hh cz ps
  rw [w] at e'
  change _ ≤ ∫ s in (0:ℝ)..h, R (z s) (z s) - k/2 * unitForm (z s) (z s) at e'
  rw [intervalIntegral.integral_sub (f := fun t => R (z t) (z t))
    (g := fun t => k/2 * unitForm (z t) (z t)) j (b.const_mul _), intervalIntegral.integral_const_mul,eq] at e'
  linarith

theorem storage_bounds (hh : 0 < h) (P : LinearMap.BilinForm ℝ (X × (Fin n → Z)))
    (R S : LinearMap.BilinForm ℝ Z) (hr : Positive R) (hs : Positive S)
    (l : ℝ) (hl : 0 < l) (hp : ∀ x z, l * ‖x‖^2 ≤ P (x,z) (x,z) + weight h S z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : X) (z : ℝ → Z), Continuous z →
      l * ‖x‖^2 ≤ storage h P R S x z ∧
      storage h P R S x z ≤ K * (‖(x,moments (n := n) h z)‖^2 + sizeInt h z) := by
  obtain ⟨p,ep,bp⟩ := finite_upper P
  obtain ⟨r,er,br⟩ := finite_upper R
  obtain ⟨s,es,bs⟩ := finite_upper S
  refine ⟨p+h*r+s, by positivity, fun x z cz => ?_⟩
  let f := fun t => t*R (z t) (z t) + S (z t) (z t)
  have cf : Continuous f := (continuous_id.mul (bilin_cont R cz cz)).add (bilin_cont S cz cz)
  have si := (bilin_cont S cz cz).intervalIntegrable (μ := volume) 0 h
  have zi := (cz.norm.pow 2).intervalIntegrable (μ := volume) 0 h
  constructor
  · apply (hp x (moments h z)).trans
    apply add_le_add le_rfl
    apply (bessel hh cz hs).trans
    apply intervalIntegral.integral_mono_on hh.le si (cf.intervalIntegrable _ _)
    intro t ht
    apply le_add_of_nonneg_left
    apply mul_nonneg ht.1
    by_cases e : z t = 0
    · simp [e]
    · exact (hr.2 _ e).le
  · have bound : (∫ t in (0:ℝ)..h, f t) ≤ (h*r+s)*sizeInt h z := by
      unfold sizeInt
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hh.le (cf.intervalIntegrable _ _) (zi.const_mul _)
      intro t ht
      have a := mul_le_mul_of_nonneg_left (br (z t)) ht.1
      have b := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg er.le (sq_nonneg ‖z t‖))
      change t*R (z t) (z t) + S (z t) (z t) ≤ (h*r+s)*‖z t‖^2
      nlinarith [bs (z t)]
    unfold storage
    change P (x,moments h z) (x,moments h z) + (∫ t in (0:ℝ)..h, f t) ≤ _
    nlinarith [bp (x,moments h z),mul_nonneg ep.le (size_nn hh z),
      mul_nonneg (show 0 ≤ h*r+s by positivity) (sq_nonneg ‖(x,moments (n := n) h z)‖)]

theorem weight_upper (hh : 0 < h) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Fin n → Z, weight h unitForm z ≤ K * ‖z‖^2 := by
  let w := fun i : Fin n => (2*(i.val:ℝ)+1)/h
  refine ⟨1+∑ i, w i, by unfold w; positivity, fun z => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change w i * inner ℝ (z i) (z i) ≤ _
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2)
    (by unfold w; positivity)

theorem sufficient (hh : 0 < h) (hf : Feasible h A B C n) : Stable h A B C := by
  obtain ⟨P,R,S,d,l,hd,hl,sym,hr,hs,hp,hq⟩ := margins hf
  obtain ⟨K,hK,bound⟩ := storage_bounds hh P R S hr hs l hl hp
  obtain ⟨w,hw,wb⟩ := weight_upper (Z := Z) hh n
  obtain ⟨b,hb,br⟩ := residual_bound (n := n) hh R hr
  let α := min (d/(K*(1+w))) (b/K)
  have ha : 0 < α := by unfold α; positivity
  have ad : α * K * (1+w) ≤ d := by
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have ab : α * K ≤ b := (le_div_iff₀ hK).mp (min_le_right _ _)
  let N := K*(1+h*(1+h)*‖C‖^2)
  have hN : 0 < N := by unfold N; positivity
  let k := 1 + Real.sqrt (N/l)
  have hk : 1 ≤ k := by unfold k; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have sq : N ≤ l*k^2 := by
    have e := Real.sq_sqrt (div_nonneg hN.le hl.le)
    have r := (eq_div_iff hl.ne').mp e
    unfold k
    nlinarith [mul_nonneg hl.le (Real.sqrt_nonneg (N/l))]
  refine ⟨k,α/2,hk,by positivity,?_⟩
  intro φ x cφ hx M hbM t ht
  have hM := (norm_nonneg _).trans (hbM 0 (right_mem_Icc.mpr (by linarith)))
  have cx := hx.1
  let z := fun t s => C (x (t-h+s))
  let V := fun t => storage h P R S (x t) (z t)
  have cz : ∀ t, Continuous (z t) := by intro t; unfold z; fun_prop
  have cv : Continuous V := by
    have cm : Continuous (fun t => moments (n := n) h (z t)) := by
      apply continuous_pi
      intro i
      exact param_cont (f := fun t s => leg h i.val s • z t s)
        (by have a := leg_cont (h := h) i.val; unfold z Function.uncurry; fun_prop)
        continuous_const continuous_const
    have cR := cont_quad R
    have cS := cont_quad S
    have g₁ : Continuous (fun t => ∫ s in (0:ℝ)..h, s*R (z t s) (z t s) + S (z t s) (z t s)) := by
      apply param_cont _ continuous_const continuous_const
      unfold Function.uncurry z
      exact (continuous_snd.mul (cR.comp (by fun_prop))).add (cS.comp (by fun_prop))
    exact ((cont_quad P).comp (cx.prodMk cm)).add g₁
  have dif (u : ℝ) (hu : 0 < u) : deriv V u + α * V u ≤ 0 := by
    have dv := storage_deriv hh P R S sym hx hu
    let y := C (x (u-h))
    let m := moments (n := n) h (z u)
    have b₁ := hq (x u) m y
    have b₂ := br (z u) (cz u)
    have b₃ := (bound (x u) (z u) (cz u)).2
    have b₄ := wb m
    have b₅ : 0 ≤ sizeInt h (z u) - weight h unitForm m := by
      rw [sub_nonneg]
      have e := bessel (n := n) hh (cz u) (unit_pos (E := Z))
      change weight h unitForm m ≤ ∫ s in (0:ℝ)..h, inner ℝ (z u s) (z u s) at e
      simpa [real_inner_self_eq_norm_sq,sizeInt] using e
    rw [dv.deriv]
    change _ + α * storage h P R S (x u) (z u) ≤ 0
    have wm := pow_le_pow_left₀ (norm_nonneg m) (norm_snd_le (x u,m)) 2
    have wq := mul_le_mul_of_nonneg_left wm hw.le
    have z₁ := mul_le_mul_of_nonneg_right ad (sq_nonneg ‖(x u,m)‖)
    have z₂ := mul_le_mul_of_nonneg_right ab b₅
    have z₃ := mul_le_mul_of_nonneg_left b₃ ha.le
    have z₄ := mul_le_mul_of_nonneg_left (b₄.trans wq) (mul_nonneg ha.le hK.le)
    dsimp only [m,y,z] at b₁ b₂ b₃ b₄ z₁ z₂ z₃ z₄ ⊢
    linarith
  have mono : AntitoneOn (fun t => Real.exp (α*t) * V t) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop)
    · rw [interior_Ici]
      intro u hu
      exact ((by fun_prop : DifferentiableAt ℝ (fun t => Real.exp (α*t)) u).mul
        (storage_deriv hh P R S sym hx hu).differentiableAt).differentiableWithinAt
    · rw [interior_Ici]
      intro u hu
      have f := ((hasDerivAt_id' u).const_mul α).exp.mul (storage_deriv hh P R S sym hx hu)
      change deriv ((fun t => Real.exp (α*t)) * (fun t => storage h P R S (x t) (fun s => C (x (t-h+s))))) u ≤ 0
      rw [f.deriv]
      have a := dif u hu
      rw [(storage_deriv hh P R S sym hx hu).deriv] at a
      apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (α*u)).le a)
      dsimp [V,z]
      ring_nf
      exact le_rfl
  have init : V 0 ≤ N*M^2 := by
    let v := z 0
    have bv (s : ℝ) (hs' : s ∈ Icc 0 h) : ‖v s‖ ≤ ‖C‖*M := by
      have hs'' : 0-h+s ∈ Icc (-h) 0 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      change ‖C (x (0-h+s))‖ ≤ _
      rw [hx.2.1 hs'']
      exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbM _ hs'') (norm_nonneg _))
    have q : sizeInt h v ≤ h*(‖C‖*M)^2 := by
      unfold sizeInt
      simpa using intervalIntegral.integral_mono_on (μ := volume) hh.le ((cz 0).norm.pow 2 |>.intervalIntegrable _ _)
        (intervalIntegrable_const (c := (‖C‖*M)^2)) (fun s hs' =>
          pow_le_pow_left₀ (norm_nonneg _) (bv s hs') 2)
    let m := moments (n := n) h v
    have dm : ‖m‖^2 ≤ h*sizeInt h v := by
      have e := bessel (n := n) hh (cz 0) (unit_pos (E := Z))
      change weight h unitForm m ≤ ∫ s in (0:ℝ)..h, inner ℝ (v s) (v s) at e
      simp_rw [real_inner_self_eq_norm_sq] at e
      have fa : ∀ i, ‖m i‖^2 ≤ h * sizeInt h v := by
        intro i
        have a : (2*(i.val:ℝ)+1)/h * ‖m i‖^2 ≤ weight h unitForm m := by
          rw [← real_inner_self_eq_norm_sq]
          apply Finset.single_le_sum (f := fun j : Fin n => (2*(j.val:ℝ)+1)/h * unitForm (m j) (m j))
          · intro j _
            change 0 ≤ _ * inner ℝ (m j) (m j)
            rw [real_inner_self_eq_norm_sq]
            positivity
          · exact Finset.mem_univ _
        have b := a.trans e
        rw [div_mul_eq_mul_div, div_le_iff₀ hh] at b
        unfold sizeInt
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) (sq_nonneg ‖m i‖)]
      have p : ‖m‖ ≤ Real.sqrt (h * sizeInt h v) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun i =>
          Real.le_sqrt_of_sq_le (fa i))
      exact (pow_le_pow_left₀ (norm_nonneg _) p 2).trans
        (Real.sq_sqrt (mul_nonneg hh.le (size_nn hh v))).le
    have b₀ : ‖x 0‖ ≤ M := by
      rw [hx.2.1 (right_mem_Icc.mpr (by linarith : -h ≤ 0))]
      exact hbM _ (right_mem_Icc.mpr (by linarith))
    have s : ‖(x 0,m)‖^2 ≤ M^2 + h*sizeInt h v := by
      rw [Prod.norm_mk,max_def]
      split
      · exact dm.trans (le_add_of_nonneg_left (sq_nonneg _))
      · exact (pow_le_pow_left₀ (norm_nonneg _) b₀ 2).trans
          (le_add_of_nonneg_right (mul_nonneg hh.le (size_nn hh v)))
    apply (bound (x 0) v (cz 0)).2.trans
    change K * (‖(x 0,m)‖^2 + sizeInt h v) ≤ N * M^2
    have p := mul_le_mul_of_nonneg_left q hh.le
    unfold N
    have w₀ := mul_le_mul_of_nonneg_left (add_le_add s q) hK.le
    have w₁ := mul_le_mul_of_nonneg_left p hK.le
    linarith
  have e := mono (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht) ht
  simp only [mul_zero,Real.exp_zero,one_mul] at e
  have f := (mul_le_mul_of_nonneg_left (bound (x t) (z t) (cz t)).1
    (Real.exp_pos (α*t)).le).trans (e.trans init)
  apply le_of_sq_le_sq _ (by positivity)
  have r : Real.exp (α*t) * Real.exp (- (α/2)*t)^2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    rw [show α*t + (-(α/2)*t + -(α/2)*t) = 0 by ring, Real.exp_zero]
  apply le_of_mul_le_mul_left _ (mul_pos (Real.exp_pos (α*t)) hl)
  calc
    _ ≤ N*M^2 := by linarith
    _ ≤ l*k^2*M^2 := mul_le_mul_of_nonneg_right sq (sq_nonneg _)
    _ = _ := by rw [← one_mul (l*k^2*M^2), ← r]; ring


end OMA.S_arxiv_2207_08423_c2

open OMA.S_arxiv_2207_08423_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423_c2.main := by
  intro X Z _ _ _ _ _ _ h A B C hh _ hc _
  refine ⟨exists_solution hh, ⟨?_,?_⟩,fun _ _ hn hf => hierarchy hh hn hf,?_⟩
  · intro hs
    obtain ⟨U,L,hu⟩ := kernel_exists hh hc hs
    exact ⟨_,necessary hh hc hs hu le_rfl⟩
  · rintro ⟨n,hf⟩
    exact sufficient hh hf
  · intro hs
    exact ⟨kernel_exists hh hc hs,fun U L hu n hn => necessary hh hc hs hu hn⟩

