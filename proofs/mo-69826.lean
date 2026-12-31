import OMAStatements.S_mo_69826
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disproof of MathOverflow 69826 — Non-existence of a second analytic first integral for Arnold's example

We prove `¬ OMA.S_mo_69826.main`: Arnold's autonomous 3-degree-of-freedom Hamiltonian
$$\tilde{H}_{\varepsilon,\mu}(I_1, I_2, I_3, \theta_1, \theta_2, \theta_3)
  = \frac{I_1^2}{2} + \frac{I_2^2}{2} + I_3
    + \varepsilon (1 - \cos\theta_2)\bigl(1 + \mu(\sin\theta_1 + \sin\theta_3)\bigr)$$
admits no second real-analytic first integral family $F(\varepsilon, \mu, I, \theta)$
defined on $(-\varepsilon_0, \varepsilon_0) \times (-\mu_0, \mu_0) \times \mathbb{R}^6$
and $2\pi$-periodic in $(\theta_1, \theta_2, \theta_3)$.
-/

open OMA.S_mo_69826
open scoped Topology

namespace OMA.Mo69826Proof

/-! ## Section 1: Analyticity, Partial Derivatives, and Identity Theorem Helpers -/

private lemma AnalyticOnNhd.contDiff_univ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ) :
    ContDiff ℝ ⊤ f :=
  (contDiffOn_univ.mp (hf.contDiffOn uniqueDiffOn_univ)).of_le le_top

private lemma contDiff_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (deriv f) := by
  have heq : deriv f = fun x => fderiv ℝ f x 1 := by
    ext x
    exact ((hf.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
    (contDiffOn_univ.mp (hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)))

private lemma analyticOnNhd_eq_zero_of_iteratedDeriv_eq_zero {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : AnalyticOnNhd ℝ g (Set.Ioo (-r) r)) (hderiv : ∀ n, iteratedDeriv n g 0 = 0) :
    ∀ t ∈ Set.Ioo (-r) r, g t = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
  have hfps : HasFPowerSeriesAt g (0 : FormalMultilinearSeries ℝ ℝ ℝ) 0 := by
    have h := (hg 0 h0).hasFPowerSeriesAt
    have h0eq : (FormalMultilinearSeries.ofScalars ℝ fun n =>
        iteratedDeriv n g 0 / (n.factorial : ℝ)) = 0 := by
      ext n
      simp [FormalMultilinearSeries.ofScalars, hderiv n]
    rwa [h0eq] at h
  have hev : g =ᶠ[𝓝 0] 0 := by
    filter_upwards [hfps.eventually_hasSum] with x hx
    have h0' : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
    have hx' : HasSum (fun _ : ℕ => (0 : ℝ)) (g x) := by
      simpa using hx
    exact hx'.unique h0'
  exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0 hev

private lemma analyticOnNhd_eq_zero_of_neg_div_nat {g : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hg : AnalyticOnNhd ℝ g Set.univ) (hzero : ∀ m : ℕ, 1 ≤ m → g (-ω / (m : ℝ)) = 0) :
    ∀ t : ℝ, g t = 0 := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℝ), g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rw [Metric.mem_nhds_iff] at hV
    rcases hV with ⟨δ, hδ, hball⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (|ω| / δ)
    set m : ℕ := N + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le N)
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hne : -ω / (m : ℝ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hω) hmpos.ne'
    have hdist : dist (-ω / (m : ℝ)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos hmpos]
      rw [div_lt_iff₀ hmpos]
      have h1 : |ω| / δ < (m : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
      have := (div_lt_iff₀ hδ).mp h1
      linarith
    exact ⟨-ω / (m : ℝ), hVU ⟨hball hdist, hne⟩, hzero m hm1⟩
  intro t
  exact hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
    hfreq (Set.mem_univ t)

private lemma eq_zero_of_mul_linear_eq_zero {g : ℝ → ℂ} (hg : Continuous g)
    {c d : ℝ} (hc : c ≠ 0) (hmul : ∀ x : ℝ, ((c : ℂ) * (x : ℂ) + (d : ℂ)) * g x = 0) :
    ∀ x : ℝ, g x = 0 := by
  have hne : ∀ x : ℝ, c * x + d ≠ 0 → g x = 0 := by
    intro x hx
    have hxC : (c : ℂ) * (x : ℂ) + (d : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hx this
    exact (mul_eq_zero.mp (hmul x)).resolve_left hxC
  intro x
  by_cases hx : c * x + d = 0
  · have htend : Filter.Tendsto (fun n : ℕ => x + 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 x) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.add h0
    have hgt : Filter.Tendsto (fun n : ℕ => g (x + 1 / ((n + 1 : ℕ) : ℝ))) Filter.atTop (𝓝 (g x)) :=
      hg.continuousAt.tendsto.comp htend
    have hzero : (fun n : ℕ => g (x + 1 / ((n + 1 : ℕ) : ℝ))) = fun _ => 0 := by
      ext n
      apply hne
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : c * (x + 1 / ((n + 1 : ℕ) : ℝ)) + d = c * (1 / ((n + 1 : ℕ) : ℝ)) := by linarith
      rw [h1]
      exact mul_ne_zero hc hpos.ne'
    rw [hzero] at hgt
    exact tendsto_nhds_unique hgt tendsto_const_nhds
  · exact hne x hx

private lemma hasDerivAt_update (x : Phase) (i : Fin 6) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  have hpi : HasFDerivAt (fun s : ℝ => Function.update x i s)
      (ContinuousLinearMap.pi fun j : Fin 6 =>
        if j = i then ContinuousLinearMap.id ℝ ℝ else 0) t := by
    rw [hasFDerivAt_pi]
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, ↓reduceIte]
      exact hasFDerivAt_id t
    · simp only [Function.update_of_ne hj, hj, ↓reduceIte]
      exact hasFDerivAt_const (x j) t
  have heq : (ContinuousLinearMap.pi fun j : Fin 6 =>
      if j = i then ContinuousLinearMap.id ℝ ℝ else 0) 1 = Pi.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simpa [heq] using hpi.hasDerivAt

private lemma pderiv_eq_fderiv {f : Phase → ℝ} {i : Fin 6} {x : Phase}
    (hf : DifferentiableAt ℝ f x) :
    pderiv f i x = fderiv ℝ f x (Pi.single i 1) := by
  unfold pderiv
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (Function.update x i t))
      (fderiv ℝ f x (Pi.single i 1)) (x i) :=
    hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  exact hcomp.deriv

private lemma contDiff_pderiv {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f) (i : Fin 6) :
    ContDiff ℝ ⊤ (pderiv f i) := by
  have heq : pderiv f i = fun x => fderiv ℝ f x (Pi.single i 1) :=
    funext fun x => pderiv_eq_fderiv (hf.differentiable (by simp) x)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (by simp))

private lemma pderiv_comm {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f) {i j : Fin 6} {x : Phase} :
    pderiv (pderiv f j) i x = pderiv (pderiv f i) j x := by
  have h1 : ∀ k l : Fin 6, pderiv (pderiv f k) l x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single l 1) (Pi.single k 1) := by
    intro k l
    have hdk : pderiv f k = fun y => fderiv ℝ f y (Pi.single k 1) :=
      funext fun y => pderiv_eq_fderiv (hf.differentiable (by simp) y)
    have hfd_cd : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hdiff : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single k 1)) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).contDiff.comp hfd_cd).differentiable (by simp) x
    rw [hdk, pderiv_eq_fderiv hdiff]
    have hfd : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single k 1))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).hasFDerivAt.comp x
          (hfd_cd.differentiable (by simp) x).hasFDerivAt
    rw [hfd.fderiv]; rfl
  rw [h1 j i, h1 i j]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma pderiv_add {f g : Phase → ℝ} {i : Fin 6} {x : Phase}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun y => f y + g y) i x = pderiv f i x + pderiv g i x := by
  rw [pderiv_eq_fderiv (hf.fun_add hg), pderiv_eq_fderiv hf, pderiv_eq_fderiv hg,
    fderiv_fun_add hf hg, add_apply]

private lemma pderiv_sub {f g : Phase → ℝ} {i : Fin 6} {x : Phase}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun y => f y - g y) i x = pderiv f i x - pderiv g i x := by
  rw [pderiv_eq_fderiv (hf.fun_sub hg), pderiv_eq_fderiv hf, pderiv_eq_fderiv hg,
    fderiv_fun_sub hf hg, sub_apply]

private lemma pderiv_const_mul {f : Phase → ℝ} (c : ℝ) {i : Fin 6} {x : Phase}
    (hf : DifferentiableAt ℝ f x) :
    pderiv (fun y => c * f y) i x = c * pderiv f i x := by
  rw [pderiv_eq_fderiv (hf.const_mul c), pderiv_eq_fderiv hf,
    fderiv_const_mul hf, smul_apply, smul_eq_mul]

private lemma pderiv_comp_scalar {φ : ℝ → ℝ} {h : Phase → ℝ} {i : Fin 6} {x : Phase}
    (hφ : DifferentiableAt ℝ φ (h x)) (hh : DifferentiableAt ℝ h x) :
    pderiv (fun y => φ (h y)) i x = deriv φ (h x) * pderiv h i x := by
  have h1 : HasDerivAt (fun t : ℝ => h (Function.update x i t)) (pderiv h i x) (x i) := by
    have hf' : HasFDerivAt h (fderiv ℝ h x) (Function.update x i (x i)) := by
      simpa [Function.update_eq_self] using hh.hasFDerivAt
    have hcomp := hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
    rwa [← pderiv_eq_fderiv hh] at hcomp
  have h2 : HasDerivAt φ (deriv φ (h (Function.update x i (x i)))) (h (Function.update x i (x i))) := by
    simpa [Function.update_eq_self] using hφ.hasDerivAt
  have h3 := h2.comp (x i) h1
  unfold pderiv
  simpa [pderiv, Function.comp_def, Function.update_eq_self] using h3.deriv

/-- Commutation of `deriv` in a scalar parameter with `pderiv` in `Phase`. -/
private lemma pderiv_deriv_param {H : ℝ × Phase → ℝ} {r : ℝ} (hr : 0 < r)
    (hH : ContDiffOn ℝ ⊤ H {p | |p.1| < r}) (i : Fin 6) {t : ℝ} (ht : |t| < r) (x : Phase) :
    pderiv (fun y => deriv (fun s => H (s, y)) t) i x =
      deriv (fun s => pderiv (fun y => H (s, y)) i x) t := by
  have hopen : IsOpen ({p : ℝ × Phase | |p.1| < r}) :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hcd : ∀ s y, |s| < r → ContDiffAt ℝ ⊤ H (s, y) := fun s y hs =>
    hH.contDiffAt (hopen.mem_nhds hs)
  have hderiv_eq : ∀ s y, |s| < r →
      deriv (fun u => H (u, y)) s = fderiv ℝ H (s, y) (1, 0) := by
    intro s y hs
    have hd : HasDerivAt (fun u : ℝ => (u, y)) ((1 : ℝ), (0 : Phase)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    exact (((hcd s y hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd).deriv
  have hpderiv_eq : ∀ s y, |s| < r →
      pderiv (fun z => H (s, z)) i y = fderiv ℝ H (s, y) (0, Pi.single i 1) := by
    intro s y hs
    unfold pderiv
    have hd : HasDerivAt (fun u : ℝ => (s, Function.update y i u))
        ((0 : ℝ), Pi.single i (1 : ℝ)) (y i) :=
      (hasDerivAt_const (y i) s).prodMk (hasDerivAt_update y i (y i))
    have hfd : HasFDerivAt H (fderiv ℝ H (s, y)) (s, Function.update y i (y i)) := by
      simpa [Function.update_eq_self] using ((hcd s y hs).differentiableAt (by simp)).hasFDerivAt
    exact (hfd.comp_hasDerivAt (y i) hd).deriv
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ H) (t, x) :=
    ((hcd t x ht).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hLHS : pderiv (fun y => deriv (fun s => H (s, y)) t) i x =
      fderiv ℝ (fderiv ℝ H) (t, x) (0, Pi.single i 1) (1, 0) := by
    have heq : (fun y => deriv (fun s => H (s, y)) t) =
        fun y => fderiv ℝ H (t, y) (1, 0) := funext fun y => hderiv_eq t y ht
    rw [heq]
    unfold pderiv
    have hd : HasDerivAt (fun u : ℝ => (t, Function.update x i u))
        ((0 : ℝ), Pi.single i (1 : ℝ)) (x i) :=
      (hasDerivAt_const (x i) t).prodMk (hasDerivAt_update x i (x i))
    have hcomp1 : HasFDerivAt (fun p : ℝ × Phase => fderiv ℝ H p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Phase))).comp
          (fderiv ℝ (fderiv ℝ H) (t, x))) (t, Function.update x i (x i)) := by
      have h := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Phase))).hasFDerivAt.comp (t, x)
        hfd2.hasFDerivAt
      simpa [Function.comp_def, Function.update_eq_self] using h
    exact (hcomp1.comp_hasDerivAt (x i) hd).deriv
  have hRHS : deriv (fun s => pderiv (fun y => H (s, y)) i x) t =
      fderiv ℝ (fderiv ℝ H) (t, x) (1, 0) (0, Pi.single i 1) := by
    have hev : (fun s => pderiv (fun y => H (s, y)) i x) =ᶠ[𝓝 t]
        fun s => fderiv ℝ H (s, x) (0, Pi.single i 1) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
      exact hpderiv_eq s x hs
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun u : ℝ => (u, x)) ((1 : ℝ), (0 : Phase)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hcomp1 : HasFDerivAt (fun p : ℝ × Phase => fderiv ℝ H p (0, Pi.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ H) (t, x))) (t, x) := by
      have h := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).hasFDerivAt.comp
        (t, x) hfd2.hasFDerivAt
      simpa [Function.comp_def] using h
    exact (hcomp1.comp_hasDerivAt t hd).deriv
  rw [hLHS, hRHS]
  exact ((hcd t x ht).isSymmSndFDerivAt (by simp)).eq (0, Pi.single i 1) (1, 0)

/-- Iterated parameter derivative `iteratedDeriv n` is `ContDiffOn ℝ ⊤` on `{p | |p.1| < r}`. -/
private lemma contDiffOn_iteratedDeriv_param {H : ℝ × Phase → ℝ} {r : ℝ}
    (hH : ContDiffOn ℝ ⊤ H {p | |p.1| < r}) :
    ∀ n : ℕ, ContDiffOn ℝ ⊤ (fun p : ℝ × Phase => iteratedDeriv n (fun s => H (s, p.2)) p.1)
      {p | |p.1| < r} := by
  have hopen : IsOpen ({p : ℝ × Phase | |p.1| < r}) :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  intro n
  induction n with
  | zero => simpa using hH
  | succ n ih =>
    have heq : Set.EqOn
        (fun p : ℝ × Phase => iteratedDeriv (n + 1) (fun s => H (s, p.2)) p.1)
        (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase =>
          iteratedDeriv n (fun s => H (s, q.2)) q.1) p (1, 0))
        {p | |p.1| < r} := by
      intro ⟨t, x⟩ ht
      dsimp only
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (fun u : ℝ => (u, x)) ((1 : ℝ), (0 : Phase)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hfd := ((ih.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
      exact (hfd.comp_hasDerivAt t hd).deriv
    have hcd : ContDiffOn ℝ ⊤
        (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase =>
          iteratedDeriv n (fun s => H (s, q.2)) q.1) p (1, 0))
        {p | |p.1| < r} :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Phase))).contDiff.comp_contDiffOn
        (ih.fderiv_of_isOpen hopen (by simp))
    exact hcd.congr heq

/-- Iterated parameter derivative `iteratedDeriv n` is `AnalyticOnNhd ℝ` on `{p | |p.1| < r}`. -/
private lemma analyticOnNhd_iteratedDeriv_param {H : ℝ × Phase → ℝ} {r : ℝ}
    (hH : AnalyticOnNhd ℝ H {p | |p.1| < r}) :
    ∀ n : ℕ, AnalyticOnNhd ℝ (fun p : ℝ × Phase => iteratedDeriv n (fun s => H (s, p.2)) p.1)
      {p | |p.1| < r} := by
  have hopen : IsOpen ({p : ℝ × Phase | |p.1| < r}) :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  intro n
  induction n with
  | zero => simpa using hH
  | succ n ih =>
    have heq : Set.EqOn
        (fun p : ℝ × Phase => iteratedDeriv (n + 1) (fun s => H (s, p.2)) p.1)
        (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase =>
          iteratedDeriv n (fun s => H (s, q.2)) q.1) p (1, 0))
        {p | |p.1| < r} := by
      intro ⟨t, x⟩ ht
      dsimp only
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (fun u : ℝ => (u, x)) ((1 : ℝ), (0 : Phase)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hfd := ((ih (t, x) ht).differentiableAt).hasFDerivAt
      exact (hfd.comp_hasDerivAt t hd).deriv
    have han : AnalyticOnNhd ℝ
        (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase =>
          iteratedDeriv n (fun s => H (s, q.2)) q.1) p (1, 0))
        {p | |p.1| < r} :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Phase))).analyticOnNhd Set.univ |>.comp
        ih.fderiv (Set.mapsTo_univ _ _)
    intro p hp
    exact (han p hp).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hp) (fun q hq => (heq hq).symm))

/-- Commutation of `iteratedDeriv n` in a scalar parameter with `pderiv` in `Phase`. -/
private lemma pderiv_iteratedDeriv_param {H : ℝ × Phase → ℝ} {r : ℝ} (hr : 0 < r)
    (hH : ContDiffOn ℝ ⊤ H {p | |p.1| < r}) (i : Fin 6) :
    ∀ (n : ℕ) {t : ℝ}, |t| < r → ∀ x : Phase,
      pderiv (fun y => iteratedDeriv n (fun s => H (s, y)) t) i x =
        iteratedDeriv n (fun s => pderiv (fun y => H (s, y)) i x) t := by
  intro n
  induction n with
  | zero => intro t _ x; simp
  | succ n ih =>
    intro t ht x
    have hcd := contDiffOn_iteratedDeriv_param hH n
    have hstep := pderiv_deriv_param hr hcd i ht x
    have hL : (fun y => iteratedDeriv (n + 1) (fun s => H (s, y)) t) =
        fun y => deriv (fun s => iteratedDeriv n (fun u => H (u, y)) s) t := by
      ext y; rw [iteratedDeriv_succ]
    rw [hL, hstep, iteratedDeriv_succ]
    have hev : (fun s => pderiv (fun y => iteratedDeriv n (fun u => H (u, y)) s) i x) =ᶠ[𝓝 t]
        fun s => iteratedDeriv n (fun u => pderiv (fun y => H (u, y)) i x) s := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
      exact ih hs x
    exact hev.deriv_eq

/-- Leibniz rule for `iteratedDeriv n (fun s => s * h s) 0`. -/
private lemma iteratedDeriv_id_mul_zero {h : ℝ → ℝ} (hh : ContDiffAt ℝ ⊤ h 0) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => s * h s) 0 =
      if n = 0 then 0 else (n : ℝ) * iteratedDeriv (n - 1) h 0 := by
  have h1 : ContDiffAt ℝ (n : ℕ) (fun s : ℝ => s) 0 := contDiffAt_id
  have h2 : ContDiffAt ℝ (n : ℕ) h 0 := hh.of_le (by simp)
  change iteratedDeriv n ((fun s : ℝ => s) * h) 0 = _
  rw [iteratedDeriv_mul h1 h2]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hterm : ∀ i ∈ Finset.range (m + 2),
        ((m + 1).choose i : ℝ) * iteratedDeriv i (fun s : ℝ => s) 0 *
          iteratedDeriv (m + 1 - i) h 0 =
        if i = 1 then ((m + 1 : ℕ) : ℝ) * iteratedDeriv m h 0 else 0 := by
      intro i _
      rcases i with _ | _ | k
      · simp
      · simp [iteratedDeriv_one]
      · have h0 : iteratedDeriv (k + 2) (fun s : ℝ => s) 0 = 0 := by
          have : deriv (fun s : ℝ => s) = fun _ => (1 : ℝ) := deriv_id''
          rw [iteratedDeriv_succ', this, iteratedDeriv_const]
          simp
        simp [h0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp

/-! ## Section 2: Universal Pole Lemma via Complete Monotonicity -/

private lemma neg_one_div_le_neg_one_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    -(1 : ℝ) / (a : ℝ) ≤ -(1 : ℝ) / (b : ℝ) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by positivity
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hinv : (1 : ℝ) / (b : ℝ) ≤ (1 : ℝ) / (a : ℝ) := one_div_le_one_div_of_le ha' hab'
  rw [neg_div, neg_div]
  linarith

private lemma neg_one_div_lt_neg_one_div {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    -(1 : ℝ) / (a : ℝ) < -(1 : ℝ) / (b : ℝ) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by positivity
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hinv : (1 : ℝ) / (b : ℝ) < (1 : ℝ) / (a : ℝ) := one_div_lt_one_div_of_lt ha' hab'
  rw [neg_div, neg_div]
  linarith

private def CompletelyMonotoneOn (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ContDiffOn ℝ ⊤ f (Set.Ioi a) ∧
  ∀ (k : ℕ) (u : ℝ), a < u → 0 < (-1 : ℝ) ^ k * iteratedDeriv k f u

private lemma completelyMonotoneOn_inv_linear {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    CompletelyMonotoneOn (fun u : ℝ => 1 / (c * ((m : ℝ) * u + 1))) (-(1 : ℝ) / m) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpos : ∀ u : ℝ, -(1 : ℝ) / m < u → 0 < (m : ℝ) * u + 1 := by
    intro u hu
    have h1 := (div_lt_iff₀ hmpos).mp hu
    linarith
  have hcd : ContDiffOn ℝ ⊤ (fun u : ℝ => 1 / (c * ((m : ℝ) * u + 1))) (Set.Ioi (-(1 : ℝ) / m)) := by
    apply ContDiffOn.div contDiffOn_const
    · exact contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const)
    · intro u hu
      exact mul_ne_zero hc.ne' (hpos u hu).ne'
  refine ⟨hcd, ?_⟩
  have hform : ∀ (k : ℕ) (u : ℝ), -(1 : ℝ) / m < u →
      iteratedDeriv k (fun x : ℝ => 1 / (c * ((m : ℝ) * x + 1))) u =
        (-1 : ℝ) ^ k * (k.factorial : ℝ) * (m : ℝ) ^ k / (c * ((m : ℝ) * u + 1) ^ (k + 1)) := by
    intro k
    induction k with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k (fun x : ℝ => 1 / (c * ((m : ℝ) * x + 1))) =ᶠ[𝓝 u]
          fun x => (-1 : ℝ) ^ k * (k.factorial : ℝ) * (m : ℝ) ^ k /
            (c * ((m : ℝ) * x + 1) ^ (k + 1)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
        exact ih x hx
      rw [hev.deriv_eq]
      have hne : (m : ℝ) * u + 1 ≠ 0 := (hpos u hu).ne'
      have hd1 : HasDerivAt (fun x : ℝ => (m : ℝ) * x + 1) (m : ℝ) u := by
        simpa using ((hasDerivAt_id u).const_mul (m : ℝ)).add_const (1 : ℝ)
      have hd2 : HasDerivAt (fun x : ℝ => ((m : ℝ) * x + 1) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * u + 1) ^ k * (m : ℝ)) u :=
        hd1.pow (k + 1)
      have hd3 : HasDerivAt (fun x : ℝ => c * ((m : ℝ) * x + 1) ^ (k + 1))
          (c * (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * u + 1) ^ k * (m : ℝ))) u :=
        hd2.const_mul c
      have hd4 := (hasDerivAt_const u ((-1 : ℝ) ^ k * (k.factorial : ℝ) * (m : ℝ) ^ k)).fun_div
        hd3 (mul_ne_zero hc.ne' (pow_ne_zero (k + 1) hne))
      rw [hd4.deriv]
      have hcne : c ≠ 0 := hc.ne'
      rw [Nat.factorial_succ]
      push_cast
      field_simp [hcne, hne]
      ring
  intro k u hu
  rw [hform k u hu]
  have h1 : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (k.factorial : ℝ) * (m : ℝ) ^ k /
      (c * ((m : ℝ) * u + 1) ^ (k + 1))) =
      (k.factorial : ℝ) * (m : ℝ) ^ k / (c * ((m : ℝ) * u + 1) ^ (k + 1)) := by
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (k.factorial : ℝ) * (m : ℝ) ^ k /
            (c * ((m : ℝ) * u + 1) ^ (k + 1)))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((k.factorial : ℝ) * (m : ℝ) ^ k) /
            (c * ((m : ℝ) * u + 1) ^ (k + 1)) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [h1]
  have hmu := hpos u hu
  positivity

private lemma CompletelyMonotoneOn.neg_deriv {f : ℝ → ℝ} {a : ℝ} (hf : CompletelyMonotoneOn f a) :
    CompletelyMonotoneOn (fun u => -deriv f u) a := by
  refine ⟨(hf.1.deriv_of_isOpen isOpen_Ioi (by simp)).neg, ?_⟩
  intro k u hu
  change 0 < (-1 : ℝ) ^ k * iteratedDeriv k (-deriv f) u
  rw [iteratedDeriv_neg]
  have hstep : iteratedDeriv k (deriv f) u = iteratedDeriv (k + 1) f u := by
    rw [iteratedDeriv_succ']
  rw [hstep]
  have h := hf.2 (k + 1) u hu
  simpa [pow_succ, mul_neg, neg_mul] using h

private lemma CompletelyMonotoneOn.mul {f g : ℝ → ℝ} {a : ℝ}
    (hf : CompletelyMonotoneOn f a) (hg : CompletelyMonotoneOn g a) :
    CompletelyMonotoneOn (fun u => f u * g u) a := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro k u hu
  have hcf : ContDiffAt ℝ k f u := (hf.1.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by simp)
  have hcg : ContDiffAt ℝ k g u := (hg.1.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by simp)
  change 0 < (-1 : ℝ) ^ k * iteratedDeriv k (f * g) u
  rw [iteratedDeriv_mul hcf hcg, Finset.mul_sum]
  apply Finset.sum_pos
  · intro i hi
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have h1 := hf.2 i u hu
    have h2 := hg.2 (k - i) u hu
    have hch : (0 : ℝ) < (k.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hle
    calc 0 < (k.choose i : ℝ) * ((-1 : ℝ) ^ i * iteratedDeriv i f u) *
              ((-1 : ℝ) ^ (k - i) * iteratedDeriv (k - i) g u) := by positivity
      _ = (-1 : ℝ) ^ k * ((k.choose i : ℝ) * iteratedDeriv i f u *
              iteratedDeriv (k - i) g u) := by rw [hpow]; ring
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private lemma CompletelyMonotoneOn.mono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : CompletelyMonotoneOn f a) : CompletelyMonotoneOn f b :=
  ⟨hf.1.mono (Set.Ioi_subset_Ioi hab), fun k u hu => hf.2 k u (lt_of_le_of_lt hab hu)⟩

private noncomputable def univB : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun u => 1 / (4 * (u + 1))
  | j + 2 => fun u => (1 / (2 * (((j + 2 : ℕ) : ℝ) * u + 1))) * (-deriv (univB (j + 1)) u)

private lemma univB_completelyMonotone : ∀ j : ℕ, 1 ≤ j →
    CompletelyMonotoneOn (univB j) (-(1 : ℝ) / j)
  | 0, h => absurd h (by omega)
  | 1, _ => by
    simpa [univB] using completelyMonotoneOn_inv_linear (c := 4) (by norm_num) (m := 1) le_rfl
  | j + 2, _ => by
    have hprev := univB_completelyMonotone (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
    have hle := neg_one_div_le_neg_one_div (a := j + 1) (b := j + 2) (by omega) (by omega)
    have hlin := completelyMonotoneOn_inv_linear (c := 2) (by norm_num)
      (m := j + 2) (by omega)
    exact hlin.mul (hprev.neg_deriv.mono hle)

private noncomputable def univA (j : ℕ) (u : ℝ) : ℂ :=
  Complex.I * (univB j u : ℂ)

private lemma univA_eq_1 (u : ℝ) (hu : -(1 : ℝ) < u) :
    Complex.I * ((u : ℂ) + 1) * univA 1 u = -(1 : ℂ) / 4 := by
  have hne : (u : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  simp only [univA, univB]
  push_cast
  field_simp [hne]
  ring_nf
  rw [Complex.I_sq]

private lemma univA_recurrence (j : ℕ) (hj : 1 ≤ j) (u : ℝ) (hu : -(1 : ℝ) / (j + 1 : ℕ) < u) :
    Complex.I * (((j + 1 : ℕ) : ℂ) * (u : ℂ) + 1) * univA (j + 1) u +
      (Complex.I / 2) * deriv (univA j) u = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hcm := univB_completelyMonotone (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  have hle : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) < u :=
    lt_of_le_of_lt (neg_one_div_le_neg_one_div (by omega) (by omega)) hu
  have hdB : HasDerivAt (univB (m + 1)) (deriv (univB (m + 1)) u) u :=
    ((hcm.1.contDiffAt (isOpen_Ioi.mem_nhds hle)).differentiableAt (by simp)).hasDerivAt
  have hdA : HasDerivAt (univA (m + 1))
      (Complex.I * ((deriv (univB (m + 1)) u : ℝ) : ℂ)) u := by
    have h1 : HasDerivAt (fun x : ℝ => (univB (m + 1) x : ℂ))
        ((deriv (univB (m + 1)) u : ℝ) : ℂ) u :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hdB
    exact h1.const_mul Complex.I
  rw [hdA.deriv]
  have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * u + 1 := by
    have hmpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have h1 := (div_lt_iff₀ hmpos).mp hu
    linarith
  have hne : ((m + 2 : ℕ) : ℂ) * (u : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; push_cast at hpos; linarith
  simp only [univA, univB]
  push_cast
  have hne' : (u : ℂ) * ((m : ℂ) + 2) + 1 ≠ 0 := by
    convert hne using 1; push_cast; ring
  field_simp [hne']
  ring

private theorem universal_pole_vanishing
    {w c : ℕ → ℝ → ℂ}
    (hw_diff : ∀ k, ContDiff ℝ 1 (w k))
    (hc_diff : ∀ m, ContDiff ℝ 1 (c m))
    (hw_rec : ∀ k : ℕ, 1 ≤ k → ∀ u : ℝ,
      ((k : ℂ) * (u : ℂ)) * w k u + (1 / 2 : ℂ) * deriv (w (k - 1)) u = 0)
    (hc0 : ∀ u : ℝ, c 0 u = 0)
    (hc_rec : ∀ m : ℕ, 1 ≤ m → ∀ u : ℝ,
      Complex.I * ((m : ℂ) * (u : ℂ) + 1) * c m u + (Complex.I / 2) * deriv (c (m - 1)) u =
        -(1 / 4 : ℂ) * w (m - 1) u) :
    ∀ m : ℕ, 1 ≤ m → w 0 (-(1 : ℝ) / m) = 0 := by
  have hformula : ∀ m : ℕ, 1 ≤ m → ∀ u : ℝ, -(1 : ℝ) / m < u →
      c m u = ∑ j ∈ Finset.Icc 1 m, w (m - j) u * univA j u := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        intro u hu
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
        have hrec := hc_rec 1 le_rfl u
        have hc0d : deriv (c 0) u = 0 := by
          rw [show c 0 = fun _ => 0 from funext hc0]; simp
        rw [Nat.sub_self, hc0d, mul_zero, add_zero] at hrec
        have hne : Complex.I * ((u : ℂ) + 1) ≠ 0 := by
          apply mul_ne_zero Complex.I_ne_zero
          intro h; have := congrArg Complex.re h; simp at this; linarith
        apply mul_left_cancel₀ hne
        have hrec' : Complex.I * ((u : ℂ) + 1) * c 1 u = -(1 / 4 : ℂ) * w 0 u := by
          simpa using hrec
        rw [hrec', ← mul_assoc, mul_comm (Complex.I * ((u : ℂ) + 1)) (w 0 u), mul_assoc,
          univA_eq_1 u (by simpa using hu)]
        ring
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        intro u hu
        have hle : -(1 : ℝ) / m < u :=
          lt_of_le_of_lt (neg_one_div_le_neg_one_div hm1 (Nat.le_succ m)) hu
        have hev : c m =ᶠ[𝓝 u] fun x => ∑ j ∈ Finset.Icc 1 m, w (m - j) x * univA j x := by
          filter_upwards [isOpen_Ioi.mem_nhds hle] with x hx
          exact ih hm1 x hx
        have hderiv_cm : deriv (c m) u =
            ∑ j ∈ Finset.Icc 1 m, (deriv (w (m - j)) u * univA j u +
              w (m - j) u * deriv (univA j) u) := by
          rw [hev.deriv_eq]
          have hda : ∀ j ∈ Finset.Icc 1 m,
              HasDerivAt (fun x => w (m - j) x * univA j x)
                (deriv (w (m - j)) u * univA j u + w (m - j) u * deriv (univA j) u) u := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
            have hjlt : -(1 : ℝ) / j < u :=
              lt_of_le_of_lt (neg_one_div_le_neg_one_div hj1 hjm) hle
            have hdw : HasDerivAt (w (m - j)) (deriv (w (m - j)) u) u :=
              ((hw_diff (m - j)).differentiable (by norm_num) u).hasDerivAt
            have hdB : DifferentiableAt ℝ (univB j) u :=
              ((univB_completelyMonotone j hj1).1.contDiffAt
                (isOpen_Ioi.mem_nhds hjlt)).differentiableAt (by simp)
            have hdA : HasDerivAt (univA j) (deriv (univA j) u) u := by
              have hdA' : DifferentiableAt ℝ (univA j) u := by
                unfold univA
                exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hdB.hasDerivAt).const_mul
                  Complex.I).differentiableAt
              exact hdA'.hasDerivAt
            exact hdw.mul hdA
          exact (HasDerivAt.fun_sum hda).deriv
        have hsum_eq :
            Complex.I * (((m + 1 : ℕ) : ℂ) * (u : ℂ) + 1) *
              (∑ j ∈ Finset.Icc 1 (m + 1), w (m + 1 - j) u * univA j u) +
              (Complex.I / 2) * deriv (c m) u = -(1 / 4 : ℂ) * w m u := by
          rw [hderiv_cm, Finset.mul_sum, Finset.mul_sum]
          have hsum2 : ∑ x ∈ Finset.Icc 1 m,
              (Complex.I / 2) * (deriv (w (m - x)) u * univA x u + w (m - x) u * deriv (univA x) u) =
              (∑ x ∈ Finset.Icc 1 m, (Complex.I / 2) * (deriv (w (m - x)) u * univA x u)) +
              (∑ x ∈ Finset.Icc 1 m, (Complex.I / 2) * (w (m - x) u * deriv (univA x) u)) := by
            simp_rw [mul_add]; rw [Finset.sum_add_distrib]
          rw [hsum2]
          have hsplit : ∑ j ∈ Finset.Icc 1 (m + 1),
              Complex.I * (((m + 1 : ℕ) : ℂ) * (u : ℂ) + 1) * (w (m + 1 - j) u * univA j u) =
              (∑ j ∈ Finset.Icc 1 (m + 1),
                Complex.I * (((m + 1 - j : ℕ) : ℂ) * (u : ℂ)) * (w (m + 1 - j) u * univA j u)) +
              (∑ j ∈ Finset.Icc 1 (m + 1),
                Complex.I * ((j : ℂ) * (u : ℂ) + 1) * (w (m + 1 - j) u * univA j u)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            have hle' : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
            have hcast : ((m + 1 - j : ℕ) : ℂ) + (j : ℂ) = ((m + 1 : ℕ) : ℂ) := by
              exact_mod_cast Nat.sub_add_cancel hle'
            linear_combination Complex.I * (u : ℂ) * (w (m + 1 - j) u * univA j u) * (-hcast)
          rw [hsplit]
          have hpart1 : (∑ j ∈ Finset.Icc 1 (m + 1),
                Complex.I * (((m + 1 - j : ℕ) : ℂ) * (u : ℂ)) * (w (m + 1 - j) u * univA j u)) +
              (∑ j ∈ Finset.Icc 1 m,
                (Complex.I / 2) * (deriv (w (m - j)) u * univA j u)) = 0 := by
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self]
            simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_eq_zero
            intro j hj
            have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
            have hpos' : 1 ≤ m + 1 - j := by omega
            have hsub : m + 1 - j - 1 = m - j := by omega
            have hwr := hw_rec (m + 1 - j) hpos' u
            rw [hsub] at hwr
            linear_combination Complex.I * univA j u * hwr
          have hpart2 : (∑ j ∈ Finset.Icc 1 (m + 1),
                Complex.I * ((j : ℂ) * (u : ℂ) + 1) * (w (m + 1 - j) u * univA j u)) +
              (∑ j ∈ Finset.Icc 1 m,
                (Complex.I / 2) * (w (m - j) u * deriv (univA j) u)) = -(1 / 4 : ℂ) * w m u := by
            have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hfirst : Complex.I * ((1 : ℂ) * (u : ℂ) + 1) * (w (m + 1 - 1) u * univA 1 u) =
                -(1 / 4 : ℂ) * w m u := by
              rw [Nat.add_sub_cancel, one_mul]
              have hu1 : -(1 : ℝ) < u := by
                have h := neg_one_div_le_neg_one_div (a := 1) (b := m + 1) le_rfl (by omega)
                simp only [Nat.cast_one, div_one] at h
                exact lt_of_le_of_lt h hu
              calc Complex.I * ((u : ℂ) + 1) * (w m u * univA 1 u)
                  = w m u * (Complex.I * ((u : ℂ) + 1) * univA 1 u) := by ring
                _ = w m u * (-(1 : ℂ) / 4) := by rw [univA_eq_1 u hu1]
                _ = -(1 / 4 : ℂ) * w m u := by ring
            simp only [Nat.cast_one]
            rw [hfirst]
            have hshift : ∑ j ∈ Finset.Icc 2 (m + 1),
                Complex.I * ((j : ℂ) * (u : ℂ) + 1) * (w (m + 1 - j) u * univA j u) =
                ∑ j ∈ Finset.Icc 1 m,
                  Complex.I * (((j + 1 : ℕ) : ℂ) * (u : ℂ) + 1) *
                    (w (m - j) u * univA (j + 1) u) := by
              refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
              · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
              · intro x hx y hy hxy
                simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp only at hxy; omega
              · intro y hy
                simp only [Finset.mem_coe, Finset.mem_Icc] at hy
                exact ⟨y + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
              · intro x hx
                simp only [Finset.mem_Icc] at hx
                have h1 : x - 1 + 1 = x := by omega
                have h2 : m - (x - 1) = m + 1 - x := by omega
                rw [h1, h2]
            rw [hshift, add_assoc]
            have hrest : (∑ j ∈ Finset.Icc 1 m,
                  Complex.I * (((j + 1 : ℕ) : ℂ) * (u : ℂ) + 1) *
                    (w (m - j) u * univA (j + 1) u)) +
                (∑ j ∈ Finset.Icc 1 m,
                  (Complex.I / 2) * (w (m - j) u * deriv (univA j) u)) = 0 := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_eq_zero
              intro j hj
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
              have hjlt : -(1 : ℝ) / ((j + 1 : ℕ) : ℝ) < u :=
                lt_of_le_of_lt (neg_one_div_le_neg_one_div (by omega) (Nat.succ_le_succ hjm)) hu
              have har := univA_recurrence j hj1 u hjlt
              linear_combination w (m - j) u * har
            rw [hrest, add_zero]
          linear_combination hpart1 + hpart2
        have hrec := hc_rec (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) u
        rw [Nat.add_sub_cancel] at hrec
        have hne : Complex.I * (((m + 1 : ℕ) : ℂ) * (u : ℂ) + 1) ≠ 0 := by
          apply mul_ne_zero Complex.I_ne_zero
          intro h
          have := congrArg Complex.re h
          simp at this
          have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have h1 := (div_lt_iff₀ hmpos).mp hu
          push_cast at h1
          linarith
        apply mul_left_cancel₀ hne
        linear_combination hrec - hsum_eq
  intro m hm
  by_cases hm1 : m = 1
  · subst hm1
    have hrec := hc_rec 1 le_rfl (-1)
    have hc0d : deriv (c 0) (-1) = 0 := by
      rw [show c 0 = fun _ => 0 from funext hc0]; simp
    rw [Nat.sub_self, hc0d] at hrec
    simp only [Nat.cast_one, one_mul, Complex.ofReal_neg, Complex.ofReal_one,
      neg_add_cancel, mul_zero, add_zero] at hrec
    have : w 0 (-1) = 0 := by
      apply mul_left_cancel₀ (show (-(1 / 4 : ℂ)) ≠ 0 by norm_num)
      rw [zero_mul] at hrec
      rw [mul_zero]
      exact hrec.symm
    simpa using this
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hk1 : 1 ≤ k := by omega
    set x₀ : ℝ := -(1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hkposC : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hF_tendsto_zero : Filter.Tendsto
        (fun u : ℝ => (((k + 1 : ℕ) : ℂ) * (u : ℂ) + 1) * c (k + 1) u)
        (𝓝[>] x₀) (𝓝 0) := by
      have hcont : Continuous (fun u : ℝ => (((k + 1 : ℕ) : ℂ) * (u : ℂ) + 1) * c (k + 1) u) := by
        fun_prop (disch := exact (hc_diff (k + 1)).continuous)
      have hval : (((k + 1 : ℕ) : ℂ) * (x₀ : ℂ) + 1) * c (k + 1) x₀ = 0 := by
        simp only [x₀, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
          Complex.ofReal_natCast]
        field_simp [hkposC]; ring
      rw [← hval]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hF_tendsto_rhs : Filter.Tendsto
        (fun u : ℝ => (((k + 1 : ℕ) : ℂ) * (u : ℂ) + 1) * c (k + 1) u)
        (𝓝[>] x₀)
        (𝓝 (w 0 x₀ * (Complex.I * ((1 / 2 : ℝ) * (-deriv (univB k) x₀) : ℂ)))) := by
      have hev : (fun u : ℝ => (((k + 1 : ℕ) : ℂ) * (u : ℂ) + 1) * c (k + 1) u) =ᶠ[𝓝[>] x₀]
          fun u => (∑ j ∈ Finset.Icc 1 k, (((k + 1 : ℕ) : ℂ) * (u : ℂ) + 1) *
              (w (k + 1 - j) u * univA j u)) +
            w 0 u * (Complex.I * ((1 / 2 : ℝ) * (-deriv (univB k) u) : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with u (hu : x₀ < u)
        rw [hformula (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) u hu]
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, mul_add, Finset.mul_sum, add_comm]
        congr 1
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hpos : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) * u + 1 := by
          have h1 : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) := by positivity
          have h2 := (div_lt_iff₀ h1).mp hu
          linarith
        have hne : ((k' + 2 : ℕ) : ℂ) * (u : ℂ) + 1 ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; push_cast at hpos; linarith
        simp only [univA, univB]
        push_cast
        have hne' : (u : ℂ) * ((k' : ℂ) + 2) + 1 ≠ 0 := by
          convert hne using 1; push_cast; ring
        field_simp [hne']
        ring
      rw [Filter.tendsto_congr' hev]
      have hx₀_gt : ∀ j ∈ Finset.Icc 1 k, -(1 : ℝ) / j < x₀ := by
        intro j hj
        exact neg_one_div_lt_neg_one_div (Finset.mem_Icc.mp hj).1
          (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
      have hsum0 : Filter.Tendsto
          (fun u : ℝ => ∑ j ∈ Finset.Icc 1 k, (((k + 1 : ℕ) : ℂ) * (u : ℂ) + 1) *
            (w (k + 1 - j) u * univA j u))
          (𝓝[>] x₀) (𝓝 0) := by
        rw [show (0 : ℂ) = ∑ _j ∈ Finset.Icc 1 k, (0 : ℂ) by simp]
        apply tendsto_finsetSum
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hcontA : ContinuousAt (univA j) x₀ := by
          have hcm := univB_completelyMonotone j hj1
          have hcontB : ContinuousAt (univB j) x₀ :=
            hcm.1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (hx₀_gt j hj))
          unfold univA
          exact (Complex.continuous_ofReal.continuousAt.comp hcontB).const_mul _
        have hcontW : ContinuousAt (w (k + 1 - j)) x₀ := (hw_diff (k + 1 - j)).continuous.continuousAt
        have hcontLin : ContinuousAt (fun u : ℝ => ((k + 1 : ℕ) : ℂ) * (u : ℂ) + 1) x₀ := by
          fun_prop
        have hval : (((k + 1 : ℕ) : ℂ) * (x₀ : ℂ) + 1) * (w (k + 1 - j) x₀ * univA j x₀) = 0 := by
          simp only [x₀, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
            Complex.ofReal_natCast]
          field_simp [hkposC]; ring
        rw [← hval]
        exact (hcontLin.mul (hcontW.mul hcontA)).tendsto.mono_left nhdsWithin_le_nhds
      have hterm2 : Filter.Tendsto
          (fun u : ℝ => w 0 u * (Complex.I * ((1 / 2 : ℝ) * (-deriv (univB k) u) : ℂ)))
          (𝓝[>] x₀)
          (𝓝 (w 0 x₀ * (Complex.I * ((1 / 2 : ℝ) * (-deriv (univB k) x₀) : ℂ)))) := by
        have hcm := univB_completelyMonotone k hk1
        have hcontD : ContinuousAt (deriv (univB k)) x₀ :=
          (hcm.1.deriv_of_isOpen (m := 1) isOpen_Ioi (by simp)).continuousOn.continuousAt
            (isOpen_Ioi.mem_nhds (hx₀_gt k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)))
        have hcontW : ContinuousAt (w 0) x₀ := (hw_diff 0).continuous.continuousAt
        have hcontAll : ContinuousAt (fun u : ℝ => w 0 u * (Complex.I *
            ((1 / 2 : ℝ) * (-deriv (univB k) u) : ℂ))) x₀ := by
          refine hcontW.mul (ContinuousAt.mul continuousAt_const ?_)
          exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hcontD).neg
        exact hcontAll.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hsum0.add hterm2
    have heq := tendsto_nhds_unique hF_tendsto_rhs hF_tendsto_zero
    have hposD : 0 < -deriv (univB k) x₀ := by
      have hcm := univB_completelyMonotone k hk1
      have hx₀_gt_k := neg_one_div_lt_neg_one_div hk1 (Nat.lt_succ_self k)
      have h := hcm.2 1 x₀ hx₀_gt_k
      simpa [iteratedDeriv_one] using h
    have hfac_ne : Complex.I * ((1 / 2 : ℝ) * (-deriv (univB k) x₀) : ℂ) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hposD).ne'
    exact (mul_eq_zero.mp heq).resolve_right hfac_ne

private theorem universal_pole_vanishing_omega {ω : ℝ}
    {w c : ℕ → ℝ → ℂ}
    (hw_diff : ∀ k, ContDiff ℝ 1 (w k))
    (hc_diff : ∀ m, ContDiff ℝ 1 (c m))
    (hw_rec : ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ,
      ((k : ℂ) * (x : ℂ)) * w k x + (1 / 2 : ℂ) * deriv (w (k - 1)) x = 0)
    (hc0 : ∀ x : ℝ, c 0 x = 0)
    (hc_rec : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ,
      Complex.I * ((m : ℂ) * (x : ℂ) + (ω : ℂ)) * c m x + (Complex.I / 2) * deriv (c (m - 1)) x =
        -(1 / 4 : ℂ) * w (m - 1) x) :
    ∀ m : ℕ, 1 ≤ m → w 0 (-ω / m) = 0 := by
  let w' : ℕ → ℝ → ℂ := fun k u => ((ω : ℂ) ^ (2 * k)) * w k (ω * u)
  let c' : ℕ → ℝ → ℂ := fun m u => ((ω : ℂ) ^ (2 * m - 1)) * c m (ω * u)
  have h1 := universal_pole_vanishing (w := w') (c := c')
    (fun k => contDiff_const.mul ((hw_diff k).comp (contDiff_const.mul contDiff_id)))
    (fun m => contDiff_const.mul ((hc_diff m).comp (contDiff_const.mul contDiff_id)))
    (by
      intro k hk u
      have hd : HasDerivAt (w' (k - 1))
          (((ω : ℂ) ^ (2 * (k - 1))) * (deriv (w (k - 1)) (ω * u) * (ω : ℂ))) u := by
        have h1 : HasDerivAt (fun s : ℝ => ω * s) ω u := by
          simpa using (hasDerivAt_id u).const_mul ω
        have h2 : HasDerivAt (fun s : ℝ => w (k - 1) (ω * s))
            (deriv (w (k - 1)) (ω * u) * (ω : ℂ)) u := by
          have := (((hw_diff (k - 1)).differentiable (by norm_num) (ω * u)).hasDerivAt).scomp u h1
          simpa [Function.comp_def, Complex.real_smul, mul_comm] using this
        exact h2.const_mul _
      rw [hd.deriv]
      have hr := hw_rec k hk (ω * u)
      have hpow : (ω : ℂ) ^ (2 * (k - 1)) * (ω : ℂ) = (ω : ℂ) ^ (2 * k - 1) := by
        rw [← pow_succ]; congr 1; omega
      have hpow2 : (ω : ℂ) ^ (2 * k) = (ω : ℂ) ^ (2 * k - 1) * (ω : ℂ) := by
        rw [← pow_succ]; congr 1; omega
      simp only [w', Complex.ofReal_mul] at hr ⊢
      rw [hpow2]
      linear_combination (ω : ℂ) ^ (2 * k - 1) * hr +
        (1 / 2 : ℂ) * deriv (w (k - 1)) (ω * u) * hpow)
    (fun u => by simp [c', hc0])
    (by
      intro m hm u
      have hd : HasDerivAt (c' (m - 1))
          (((ω : ℂ) ^ (2 * (m - 1) - 1)) * (deriv (c (m - 1)) (ω * u) * (ω : ℂ))) u := by
        have h1 : HasDerivAt (fun s : ℝ => ω * s) ω u := by
          simpa using (hasDerivAt_id u).const_mul ω
        have h2 : HasDerivAt (fun s : ℝ => c (m - 1) (ω * s))
            (deriv (c (m - 1)) (ω * u) * (ω : ℂ)) u := by
          have := (((hc_diff (m - 1)).differentiable (by norm_num) (ω * u)).hasDerivAt).scomp u h1
          simpa [Function.comp_def, Complex.real_smul, mul_comm] using this
        exact h2.const_mul _
      rw [hd.deriv]
      have hr := hc_rec m hm (ω * u)
      simp only [c', w', Complex.ofReal_mul] at hr ⊢
      by_cases hm1 : m = 1
      · subst hm1
        have hc0d : deriv (c 0) (ω * u) = 0 := by
          rw [show c 0 = fun _ => 0 from funext hc0]; simp
        simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, hc0d, mul_zero, zero_mul, add_zero] at hr ⊢
        linear_combination hr
      · have hpow1 : (ω : ℂ) ^ (2 * m - 1) = (ω : ℂ) ^ (2 * (m - 1)) * (ω : ℂ) := by
          rw [← pow_succ]; congr 1; omega
        have hpow2 : (ω : ℂ) ^ (2 * (m - 1) - 1) * (ω : ℂ) = (ω : ℂ) ^ (2 * (m - 1)) := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow1]
        linear_combination (ω : ℂ) ^ (2 * (m - 1)) * hr +
          (Complex.I / 2) * deriv (c (m - 1)) (ω * u) * hpow2)
  intro m hm
  have h := h1 m hm
  simp only [w', mul_zero, pow_zero, one_mul] at h
  have hmul : ω * (-(1 : ℝ) / (m : ℝ)) = -ω / (m : ℝ) := by ring
  rwa [hmul] at h

/-! ## Section 3: Fourier Coefficients on `[0, 2π]` -/

private noncomputable def fcoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    f θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))

private lemma hasDerivAt_neg_I_mul_k (k : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => -(Complex.I * (k : ℂ) * (t : ℂ))) (-(Complex.I * (k : ℂ))) θ := by
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id θ)
  have h1 : HasDerivAt (fun t : ℝ => (Complex.I * (k : ℂ)) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
    simpa using hid.const_mul (Complex.I * (k : ℂ))
  exact h1.fun_neg

private lemma exp_neg_I_mul_k_two_pi (k : ℤ) :
    Complex.exp (-(Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
  rw [show -(Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-k)

private lemma real_sin_as_exp (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) /
        (2 * Complex.I) := by
  have h1 := Complex.exp_mul_I (θ : ℂ)
  have h2 := Complex.exp_mul_I (-(θ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  have h2' : Complex.exp (-((θ : ℂ) * Complex.I)) =
      Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    rw [show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring, h2]; ring
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [Complex.ofReal_sin]
  field_simp [hI]
  linear_combination -(h1 - h2')

private lemma real_cos_as_exp (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
  have h1 := Complex.exp_mul_I (θ : ℂ)
  have h2 := Complex.exp_mul_I (-(θ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  have h2' : Complex.exp (-((θ : ℂ) * Complex.I)) =
      Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    rw [show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring, h2]; ring
  rw [Complex.ofReal_cos]
  linear_combination -(h1 + h2') / 2

private lemma fcoeff_zero_fun (k : ℤ) : fcoeff (fun _ => 0) k = 0 := by
  simp [fcoeff]

private lemma fcoeff_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fcoeff (fun θ => f θ + g θ) k = fcoeff f k + fcoeff g k := by
  unfold fcoeff
  have h1 : IntervalIntegrable (fun θ => f θ * Complex.exp (-(Complex.I * ↑k * ↑θ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.mul (by fun_prop)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => g θ * Complex.exp (-(Complex.I * ↑k * ↑θ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hg.mul (by fun_prop)).intervalIntegrable _ _
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add h1 h2, mul_add]

private lemma fcoeff_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fcoeff (fun θ => f θ - g θ) k = fcoeff f k - fcoeff g k := by
  unfold fcoeff
  have h1 : IntervalIntegrable (fun θ => f θ * Complex.exp (-(Complex.I * ↑k * ↑θ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.mul (by fun_prop)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => g θ * Complex.exp (-(Complex.I * ↑k * ↑θ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hg.mul (by fun_prop)).intervalIntegrable _ _
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub h1 h2, mul_sub]

private lemma fcoeff_const_mul (c : ℂ) (f : ℝ → ℂ) (k : ℤ) :
    fcoeff (fun θ => c * f θ) k = c * fcoeff f k := by
  unfold fcoeff
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

private lemma fcoeff_neg (f : ℝ → ℂ) (k : ℤ) :
    fcoeff (fun θ => -f θ) k = -fcoeff f k := by
  simpa using fcoeff_const_mul (-1) f k

private lemma fcoeff_const (c : ℂ) (k : ℤ) :
    fcoeff (fun _ => c) k = if k = 0 then c else 0 := by
  unfold fcoeff
  by_cases hk : k = 0
  · subst hk
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ↓reduceIte]
    field_simp [hpi]
  · simp only [hk, ↓reduceIte]
    have hne : -(Complex.I * (k : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk))
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))) /
          (-(Complex.I * (k : ℂ))))
          (Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) θ := by
      intro θ _
      have h2 := (hasDerivAt_neg_I_mul_k k θ).cexp.div_const (-(Complex.I * (k : ℂ)))
      have heq : Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) * (-(Complex.I * (k : ℂ))) /
          (-(Complex.I * (k : ℂ))) = Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) :=
        mul_div_cancel_right₀ _ hne
      rwa [heq] at h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))))
        MeasureTheory.volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_const_mul, hval, exp_neg_I_mul_k_two_pi k]
    simp

private lemma fcoeff_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : f (2 * Real.pi) = f 0) (k : ℤ) :
    fcoeff (deriv f) k = (Complex.I * (k : ℂ)) * fcoeff f k := by
  unfold fcoeff
  have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))))
        (-(Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) θ := by
    intro θ _
    simpa [mul_comm] using (hasDerivAt_neg_I_mul_k k θ).cexp
  have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt f (deriv f θ) θ := fun θ _ =>
    (hf.differentiable (by norm_num) θ).hasDerivAt
  have hu' : IntervalIntegrable
      (fun θ : ℝ => -(Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))))
      MeasureTheory.volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hv' : IntervalIntegrable (deriv f) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.continuous_deriv le_rfl).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hcomm : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv f θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) * deriv f θ := by
    congr 1; ext θ; ring
  rw [hcomm, hibp, exp_neg_I_mul_k_two_pi k, hper]
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, sub_self, zero_sub]
  have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      -(Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) * f θ) =
      -(Complex.I * (k : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext θ; ring
  rw [hpull]
  ring

private lemma fcoeff_mul_sin {f : ℝ → ℂ} (hf : Continuous f) (k : ℤ) :
    fcoeff (fun θ => (Real.sin θ : ℂ) * f θ) k =
      (1 / (2 * Complex.I)) * (fcoeff f (k - 1) - fcoeff f (k + 1)) := by
  unfold fcoeff
  have h1 : IntervalIntegrable (fun θ : ℝ => f θ * Complex.exp (-(Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ))))
      MeasureTheory.volume 0 (2 * Real.pi) := (hf.mul (by fun_prop)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ => f θ * Complex.exp (-(Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ))))
      MeasureTheory.volume 0 (2 * Real.pi) := (hf.mul (by fun_prop)).intervalIntegrable _ _
  have hpt : ∀ θ : ℝ,
      (Real.sin θ : ℂ) * f θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
      (1 / (2 * Complex.I)) *
        (f θ * Complex.exp (-(Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ))) -
         f θ * Complex.exp (-(Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)))) := by
    intro θ
    rw [real_sin_as_exp]
    have he1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
        Complex.exp (-(Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
        Complex.exp (-(Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) /
            (2 * Complex.I) * f θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))
        = (1 / (2 * Complex.I)) * f θ *
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) -
             Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) := by ring
      _ = _ := by rw [he1, he2]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2]
  ring

private lemma fcoeff_mul_cos {f : ℝ → ℂ} (hf : Continuous f) (k : ℤ) :
    fcoeff (fun θ => (Real.cos θ : ℂ) * f θ) k =
      (1 / 2 : ℂ) * (fcoeff f (k - 1) + fcoeff f (k + 1)) := by
  unfold fcoeff
  have h1 : IntervalIntegrable (fun θ : ℝ => f θ * Complex.exp (-(Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ))))
      MeasureTheory.volume 0 (2 * Real.pi) := (hf.mul (by fun_prop)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ => f θ * Complex.exp (-(Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ))))
      MeasureTheory.volume 0 (2 * Real.pi) := (hf.mul (by fun_prop)).intervalIntegrable _ _
  have hpt : ∀ θ : ℝ,
      (Real.cos θ : ℂ) * f θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
      (1 / 2 : ℂ) *
        (f θ * Complex.exp (-(Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ))) +
         f θ * Complex.exp (-(Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)))) := by
    intro θ
    rw [real_cos_as_exp]
    have he1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
        Complex.exp (-(Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
        Complex.exp (-(Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 *
            f θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))
        = (1 / 2 : ℂ) * f θ *
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) +
             Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) := by ring
      _ = _ := by rw [he1, he2]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2]
  ring

private lemma fcoeff_mul_one_sub_cos {f : ℝ → ℂ} (hf : Continuous f) (k : ℤ) :
    fcoeff (fun θ => ((1 - Real.cos θ : ℝ) : ℂ) * f θ) k =
      fcoeff f k - (1 / 2 : ℂ) * (fcoeff f (k - 1) + fcoeff f (k + 1)) := by
  have h1 : (fun θ => ((1 - Real.cos θ : ℝ) : ℂ) * f θ) =
      fun θ => f θ - (Real.cos θ : ℂ) * f θ := by
    ext θ; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hc : Continuous (fun θ : ℝ => (Real.cos θ : ℂ) * f θ) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).mul hf
  rw [h1, fcoeff_sub hf hc, fcoeff_mul_cos hf]

private lemma fcoeff_sin_0 : fcoeff (fun θ => (Real.sin θ : ℂ)) 0 = 0 := by
  have h := fcoeff_mul_sin (f := fun _ => (1 : ℂ)) continuous_const 0
  simp only [mul_one, fcoeff_const] at h
  norm_num at h
  simpa using h

private lemma fcoeff_sin_1 : fcoeff (fun θ => (Real.sin θ : ℂ)) 1 = 1 / (2 * Complex.I) := by
  have h := fcoeff_mul_sin (f := fun _ => (1 : ℂ)) continuous_const 1
  simp only [mul_one, fcoeff_const] at h
  norm_num at h
  simpa using h

private lemma fcoeff_cos_0 : fcoeff (fun θ => (Real.cos θ : ℂ)) 0 = 0 := by
  have h := fcoeff_mul_cos (f := fun _ => (1 : ℂ)) continuous_const 0
  simp only [mul_one, fcoeff_const] at h
  norm_num at h
  simpa using h

private lemma fcoeff_cos_1 : fcoeff (fun θ => (Real.cos θ : ℂ)) 1 = 1 / 2 := by
  have h := fcoeff_mul_cos (f := fun _ => (1 : ℂ)) continuous_const 1
  simp only [mul_one, fcoeff_const] at h
  norm_num at h
  simpa using h

private lemma eq_const_of_fcoeff_eq_zero {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hzero : ∀ k : ℤ, k ≠ 0 → fcoeff f k = 0) :
    ∀ θ : ℝ, f θ = f 0 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) 0 f,
      AddCircle.liftIco_continuous (by simpa using (hper 0).symm) hf.continuousOn⟩
  have hfg : ∀ θ : ℝ, g (θ : AddCircle (2 * Real.pi)) = f θ := by
    intro θ
    set n : ℤ := ⌊θ / (2 * Real.pi)⌋
    set r : ℝ := θ - (n : ℝ) * (2 * Real.pi)
    have hr0 : 0 ≤ r := by
      have h1 : (n : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have h2 := (le_div_iff₀ h2pi).mp h1
      linarith
    have hr1 : r < 2 * Real.pi := by
      have h1 : θ / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ h2pi).mp h1
      linarith
    have hcoe : (θ : AddCircle (2 * Real.pi)) = (r : AddCircle (2 * Real.pi)) := by
      have : θ = r + (n : ℝ) * (2 * Real.pi) := by ring
      rw [this]
      have hper_coe : Function.Periodic (fun x : ℝ => (x : AddCircle (2 * Real.pi))) (2 * Real.pi) :=
        fun x => AddCircle.coe_add_period (2 * Real.pi) x
      exact hper_coe.int_mul n r
    have hper_r : f θ = f r := by
      have : θ = r + (n : ℝ) * (2 * Real.pi) := by ring
      rw [this]
      simp [hper.int_mul n r]
    rw [hcoe, hper_r]
    exact AddCircle.liftIco_coe_apply (by simp [hr0, hr1])
  have hfc_eq : ∀ k : ℤ, fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k = fcoeff f k := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral _ k 0]
    unfold fcoeff
    simp only [zero_add, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, one_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [smul_eq_mul, hfg θ, fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : 2 * ↑Real.pi * Complex.I * ↑(-k) * ↑θ / ↑(2 * Real.pi) =
        -(Complex.I * ↑k * ↑θ) := by
      push_cast
      field_simp [hpi]
    rw [hexp, mul_comm]
  have hsupp : ∀ k : ℤ, k ≠ 0 → fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k = 0 := by
    intro k hk; rw [hfc_eq k]; exact hzero k hk
  have hsum : Summable (fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ)) :=
    summable_of_ne_finset_zero (s := {0}) (fun k hk => hsupp k (Finset.notMem_singleton.mp hk))
  have hhas := hasSum_fourier_series_of_summable hsum
  have hhas_pt : ∀ x : AddCircle (2 * Real.pi),
      g x = fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) 0 := by
    intro x
    have h1 : HasSum (fun i : ℤ => (fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) i •
        fourier (T := 2 * Real.pi) i) x) (g x) :=
      (ContinuousMap.evalCLM ℂ x).hasSum hhas
    have h2 : HasSum (fun i : ℤ => (fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) i •
        fourier (T := 2 * Real.pi) i) x)
        ((fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) 0 • fourier (T := 2 * Real.pi) 0) x) :=
      hasSum_single 0 (fun i hi => by simp [hsupp i hi])
    simpa using h1.unique h2
  intro θ
  rw [← hfg θ, ← hfg 0, hhas_pt, hhas_pt]

private lemma continuous_fcoeff {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {F : α → ℝ → ℂ} (hF : Continuous (fun p : α × ℝ => F p.1 p.2)) (k : ℤ) :
    Continuous (fun a => fcoeff (F a) k) := by
  unfold fcoeff
  apply continuous_const.mul
  let G : α → ℝ → ℂ := fun a θ => F a θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))
  have hG : Continuous (Function.uncurry G) := hF.mul (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG 0 (2 * Real.pi)

private lemma hasDerivAt_fcoeff {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2))
    (k : ℤ) (s₀ : ℝ) :
    HasDerivAt (fun s => fcoeff (F s) k)
      (fcoeff (fun θ => deriv (fun s => F s θ) s₀) k) s₀ := by
  unfold fcoeff
  have hdiff : HasDerivAt
      (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F s θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))))
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t => F t θ) s₀ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) s₀ := by
    let G : ℝ → ℝ → ℂ := fun s θ => F s θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))
    let G' : ℝ → ℝ → ℂ := fun s θ =>
      deriv (fun t => F t θ) s * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))
    have hF_deriv_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => F t p.2) p.1) := by
      have hfd := hF.continuous_fderiv (by norm_num)
      have heq : (fun p : ℝ × ℝ => deriv (fun t => F t p.2) p.1) =
          fun p => fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) p (1, 0) := by
        ext ⟨s, θ⟩
        have hd : HasDerivAt (fun t : ℝ => (t, θ)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s θ)
        have hcomp := ((hF.differentiable (by norm_num) (s, θ)).hasFDerivAt).comp_hasDerivAt s hd
        exact hcomp.deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp hfd
    have hG'_cont : Continuous (Function.uncurry G') := hF_deriv_cont.mul (by fun_prop)
    have hcompact : IsCompact (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hG'_cont.continuousOn
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume)
      (s := Set.Ioo (s₀ - 1) (s₀ + 1)) (F := G) (F' := G') (bound := fun _ => M)
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      (Filter.Eventually.of_forall fun s =>
        (((hF.continuous.comp (continuous_const.prodMk continuous_id)).mul (by fun_prop)).aestronglyMeasurable))
      (((hF.continuous.comp (continuous_const.prodMk continuous_id)).mul (by fun_prop)).intervalIntegrable _ _)
      ((hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ hθ s hs => by
        have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          exact ⟨hθ.1.le, hθ.2⟩
        exact hM (s, θ) ⟨⟨hs.1.le, hs.2.le⟩, hθ'⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ s _ => by
        have hd : HasDerivAt (fun t : ℝ => F t θ) (deriv (fun t => F t θ) s) s :=
          ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) s).hasDerivAt
        exact hd.mul_const _)
    exact hmain.2
  exact hdiff.const_mul _

private lemma deriv_fcoeff {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2))
    (k : ℤ) (s₀ : ℝ) :
    deriv (fun s => fcoeff (F s) k) s₀ =
      fcoeff (fun θ => deriv (fun s => F s θ) s₀) k :=
  (hasDerivAt_fcoeff hF k s₀).deriv

private lemma contDiff_one_fcoeff {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2)) (k : ℤ) :
    ContDiff ℝ 1 (fun s => fcoeff (F s) k) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_fcoeff hF k s).differentiableAt, ?_⟩
  have heq : deriv (fun s => fcoeff (F s) k) =
      fun s => fcoeff (fun θ => deriv (fun t => F t θ) s) k :=
    funext (deriv_fcoeff hF k)
  rw [heq]
  have hF_deriv_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => F t p.2) p.1) := by
    have hfd := hF.continuous_fderiv (by norm_num)
    have heq' : (fun p : ℝ × ℝ => deriv (fun t => F t p.2) p.1) =
        fun p => fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) p (1, 0) := by
      ext ⟨s, θ⟩
      have hd : HasDerivAt (fun t : ℝ => (t, θ)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s θ)
      have hcomp := ((hF.differentiable (by norm_num) (s, θ)).hasFDerivAt).comp_hasDerivAt s hd
      exact hcomp.deriv
    rw [heq']
    exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp hfd
  exact continuous_fcoeff hF_deriv_cont k

private lemma fcoeff_swap {F : ℝ → ℝ → ℂ} (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (k₁ k₂ : ℤ) :
    fcoeff (fun x => fcoeff (fun y => F x y) k₂) k₁ =
      fcoeff (fun y => fcoeff (fun x => F x y) k₁) k₂ := by
  unfold fcoeff
  have h1 : ∀ x, (∫ y in (0 : ℝ)..(2 * Real.pi),
      F x y * Complex.exp (-(Complex.I * ↑k₂ * ↑y))) *
      Complex.exp (-(Complex.I * ↑k₁ * ↑x)) =
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        F x y * Complex.exp (-(Complex.I * ↑k₂ * ↑y)) *
          Complex.exp (-(Complex.I * ↑k₁ * ↑x)) := fun x =>
    (intervalIntegral.integral_mul_const _ _).symm
  have h2 : ∀ y, (∫ x in (0 : ℝ)..(2 * Real.pi),
      F x y * Complex.exp (-(Complex.I * ↑k₁ * ↑x))) *
      Complex.exp (-(Complex.I * ↑k₂ * ↑y)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        F x y * Complex.exp (-(Complex.I * ↑k₁ * ↑x)) *
          Complex.exp (-(Complex.I * ↑k₂ * ↑y)) := fun y =>
    (intervalIntegral.integral_mul_const _ _).symm
  rw [show (1 / (2 * ↑Real.pi : ℂ)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (1 / (2 * ↑Real.pi : ℂ)) *
            (∫ y in (0 : ℝ)..(2 * Real.pi), F x y * Complex.exp (-(Complex.I * ↑k₂ * ↑y))) *
              Complex.exp (-(Complex.I * ↑k₁ * ↑x)) =
      (1 / (2 * ↑Real.pi : ℂ)) * (1 / (2 * ↑Real.pi : ℂ)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            F x y * Complex.exp (-(Complex.I * ↑k₂ * ↑y)) *
              Complex.exp (-(Complex.I * ↑k₁ * ↑x)) by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, ← mul_assoc, h1]]
  rw [show (1 / (2 * ↑Real.pi : ℂ)) *
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          (1 / (2 * ↑Real.pi : ℂ)) *
            (∫ x in (0 : ℝ)..(2 * Real.pi), F x y * Complex.exp (-(Complex.I * ↑k₁ * ↑x))) *
              Complex.exp (-(Complex.I * ↑k₂ * ↑y)) =
      (1 / (2 * ↑Real.pi : ℂ)) * (1 / (2 * ↑Real.pi : ℂ)) *
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            F x y * Complex.exp (-(Complex.I * ↑k₂ * ↑y)) *
              Complex.exp (-(Complex.I * ↑k₁ * ↑x)) by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, ← mul_assoc, h2]
    congr 1; apply intervalIntegral.integral_congr; intro y _
    apply intervalIntegral.integral_congr; intro x _; ring]
  congr 1
  let G : ℝ → ℝ → ℂ := fun x y =>
    F x y * Complex.exp (-(Complex.I * ↑k₂ * ↑y)) * Complex.exp (-(Complex.I * ↑k₁ * ↑x))
  have hG : Continuous (Function.uncurry G) := (hF.mul (by fun_prop)).mul (by fun_prop)
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le hle]
  have hint : MeasureTheory.Integrable (Function.uncurry G)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hG.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-- General `HasFDerivAt` for parametric `fcoeff` over a normed space `E`. -/
private lemma hasFDerivAt_fcoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E]
    {F : E → ℝ → ℂ} (hF : ContDiff ℝ 1 (fun p : E × ℝ => F p.1 p.2)) (k : ℤ) (x₀ : E) :
    HasFDerivAt (fun x => fcoeff (F x) k)
      ((1 / (2 * Real.pi : ℂ)) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) •
            ((fderiv ℝ (fun p : E × ℝ => F p.1 p.2) (x₀, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ))) x₀ := by
  unfold fcoeff
  let L : E → ℝ → (E →L[ℝ] ℂ) := fun x θ =>
    Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) •
      ((fderiv ℝ (fun p : E × ℝ => F p.1 p.2) (x, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hL_cont : Continuous (Function.uncurry L) := by
    have h1 : Continuous (fun p : E × ℝ =>
        (fderiv ℝ (fun q : E × ℝ => F q.1 q.2) p).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℂ).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp (hF.continuous_fderiv (by norm_num))
    exact (by fun_prop : Continuous fun p : E × ℝ =>
      Complex.exp (-(Complex.I * (k : ℂ) * (p.2 : ℂ)))).smul h1
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hL_cont.continuousOn
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume)
    (s := Metric.ball x₀ 1)
    (F := fun x θ => F x θ * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))))
    (F' := L) (bound := fun _ => M)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (Filter.Eventually.of_forall fun x =>
      (((hF.continuous.comp (continuous_const.prodMk continuous_id)).mul (by fun_prop)).aestronglyMeasurable))
    (((hF.continuous.comp (continuous_const.prodMk continuous_id)).mul (by fun_prop)).intervalIntegrable _ _)
    ((hL_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ hθ x hx => by
      have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        exact ⟨hθ.1.le, hθ.2⟩
      exact hM (x, θ) ⟨Metric.ball_subset_closedBall hx, hθ'⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x _ => by
      have hfd : HasFDerivAt (fun y : E => F y θ)
          ((fderiv ℝ (fun p : E × ℝ => F p.1 p.2) (x, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
        have h1 : HasFDerivAt (fun y : E => (y, θ)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
        exact ((hF.differentiable (by norm_num) (x, θ)).hasFDerivAt).comp x h1
      simpa [L, mul_comm, smul_eq_mul] using hfd.mul_const (Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))))
  have hsm := hmain.const_smul (1 / (2 * Real.pi : ℂ))
  simpa only [Pi.smul_def, smul_eq_mul] using hsm

private lemma contDiff_one_fcoeff_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E]
    {F : E → ℝ → ℂ} (hF : ContDiff ℝ 1 (fun p : E × ℝ => F p.1 p.2)) (k : ℤ) :
    ContDiff ℝ 1 (fun x => fcoeff (F x) k) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_fcoeff hF k x).differentiableAt, ?_⟩
  have heq : fderiv ℝ (fun x => fcoeff (F x) k) =
      fun x => (1 / (2 * Real.pi : ℂ)) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) •
            ((fderiv ℝ (fun p : E × ℝ => F p.1 p.2) (x, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    funext fun x => (hasFDerivAt_fcoeff hF k x).fderiv
  rw [heq]
  let L : E → ℝ → (E →L[ℝ] ℂ) := fun x θ =>
    Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) •
      ((fderiv ℝ (fun p : E × ℝ => F p.1 p.2) (x, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hL_cont : Continuous (Function.uncurry L) :=
    (by fun_prop : Continuous fun p : E × ℝ =>
      Complex.exp (-(Complex.I * (k : ℂ) * (p.2 : ℂ)))).smul
      (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℂ).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp (hF.continuous_fderiv (by norm_num)))
  exact (continuous_const : Continuous fun _ : E => (1 / (2 * Real.pi : ℂ))).smul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hL_cont 0 (2 * Real.pi))

/-! ## Section 4: Arnold Hamiltonian Operators and 3D Fourier Analysis -/

private def mkPhase (I₁ I₂ I₃ θ₁ θ₂ θ₃ : ℝ) : Phase := ![I₁, I₂, I₃, θ₁, θ₂, θ₃]

private noncomputable def L0 (f : Phase → ℝ) (x : Phase) : ℝ :=
  x 0 * pderiv f 3 x + x 1 * pderiv f 4 x + pderiv f 5 x

private noncomputable def LA (f : Phase → ℝ) (x : Phase) : ℝ :=
  -(Real.sin (x 4) * pderiv f 1 x)

private noncomputable def LB (f : Phase → ℝ) (x : Phase) : ℝ :=
  -((1 - Real.cos (x 4)) * Real.cos (x 3) * pderiv f 0 x +
    Real.sin (x 4) * (Real.sin (x 3) + Real.sin (x 5)) * pderiv f 1 x +
    (1 - Real.cos (x 4)) * Real.cos (x 5) * pderiv f 2 x)

private lemma pderiv_arnoldH_0 (ε μ : ℝ) (x : Phase) : pderiv (arnoldH ε μ) 0 x = x 0 := by
  unfold pderiv arnoldH
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (x 0) (x 0) := by
    have h := ((hasDerivAt_id (x 0)).pow 2).div_const 2
    simpa [two_mul] using h
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 / 2 + x 1 ^ 2 / 2 + x 2 +
      ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5)))) (x 0) (x 0) := by
    simpa using ((h1.add_const (x 1 ^ 2 / 2)).add_const (x 2)).add_const
      (ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5))))
  simpa [Function.update] using hd.deriv

private lemma pderiv_arnoldH_1 (ε μ : ℝ) (x : Phase) : pderiv (arnoldH ε μ) 1 x = x 1 := by
  unfold pderiv arnoldH
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (x 1) (x 1) := by
    have h := ((hasDerivAt_id (x 1)).pow 2).div_const 2
    simpa [two_mul] using h
  have hd : HasDerivAt (fun t : ℝ => x 0 ^ 2 / 2 + t ^ 2 / 2 + x 2 +
      ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5)))) (x 1) (x 1) := by
    simpa using ((h1.const_add (x 0 ^ 2 / 2)).add_const (x 2)).add_const
      (ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5))))
  simpa [Function.update] using hd.deriv

private lemma pderiv_arnoldH_2 (ε μ : ℝ) (x : Phase) : pderiv (arnoldH ε μ) 2 x = 1 := by
  unfold pderiv arnoldH
  have hd : HasDerivAt (fun t : ℝ => x 0 ^ 2 / 2 + x 1 ^ 2 / 2 + t +
      ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5)))) 1 (x 2) := by
    simpa using ((hasDerivAt_id (x 2)).const_add (x 0 ^ 2 / 2 + x 1 ^ 2 / 2)).add_const
      (ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5))))
  simpa [Function.update] using hd.deriv

private lemma pderiv_arnoldH_3 (ε μ : ℝ) (x : Phase) :
    pderiv (arnoldH ε μ) 3 x = ε * (1 - Real.cos (x 4)) * (μ * Real.cos (x 3)) := by
  unfold pderiv arnoldH
  have h1 : HasDerivAt (fun t : ℝ => 1 + μ * (Real.sin t + Real.sin (x 5)))
      (μ * Real.cos (x 3)) (x 3) := by
    simpa using (((Real.hasDerivAt_sin (x 3)).add_const (Real.sin (x 5))).const_mul μ).const_add 1
  have hd : HasDerivAt (fun t : ℝ => x 0 ^ 2 / 2 + x 1 ^ 2 / 2 + x 2 +
      ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin t + Real.sin (x 5))))
      (ε * (1 - Real.cos (x 4)) * (μ * Real.cos (x 3))) (x 3) := by
    simpa using (h1.const_mul (ε * (1 - Real.cos (x 4)))).const_add (x 0 ^ 2 / 2 + x 1 ^ 2 / 2 + x 2)
  simpa [Function.update] using hd.deriv

private lemma pderiv_arnoldH_4 (ε μ : ℝ) (x : Phase) :
    pderiv (arnoldH ε μ) 4 x =
      ε * Real.sin (x 4) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5))) := by
  unfold pderiv arnoldH
  have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin (x 4)) (x 4) := by
    have h := (hasDerivAt_const (x 4) (1 : ℝ)).fun_sub (Real.hasDerivAt_cos (x 4))
    simpa [sub_neg_eq_add] using h
  have hd : HasDerivAt (fun t : ℝ => x 0 ^ 2 / 2 + x 1 ^ 2 / 2 + x 2 +
      ε * (1 - Real.cos t) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5))))
      (ε * Real.sin (x 4) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5)))) (x 4) := by
    simpa using ((h1.const_mul ε).mul_const (1 + μ * (Real.sin (x 3) + Real.sin (x 5)))).const_add
      (x 0 ^ 2 / 2 + x 1 ^ 2 / 2 + x 2)
  simpa [Function.update] using hd.deriv

private lemma pderiv_arnoldH_5 (ε μ : ℝ) (x : Phase) :
    pderiv (arnoldH ε μ) 5 x = ε * (1 - Real.cos (x 4)) * (μ * Real.cos (x 5)) := by
  unfold pderiv arnoldH
  have h1 : HasDerivAt (fun t : ℝ => 1 + μ * (Real.sin (x 3) + Real.sin t))
      (μ * Real.cos (x 5)) (x 5) := by
    simpa using (((Real.hasDerivAt_sin (x 5)).const_add (Real.sin (x 3))).const_mul μ).const_add 1
  have hd : HasDerivAt (fun t : ℝ => x 0 ^ 2 / 2 + x 1 ^ 2 / 2 + x 2 +
      ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin (x 3) + Real.sin t)))
      (ε * (1 - Real.cos (x 4)) * (μ * Real.cos (x 5))) (x 5) := by
    simpa using (h1.const_mul (ε * (1 - Real.cos (x 4)))).const_add (x 0 ^ 2 / 2 + x 1 ^ 2 / 2 + x 2)
  simpa [Function.update] using hd.deriv

private lemma poissonBracket_arnoldH (ε μ : ℝ) (f : Phase → ℝ) (x : Phase) :
    poissonBracket (arnoldH ε μ) f x = L0 f x + ε * LA f x + ε * μ * LB f x := by
  unfold poissonBracket L0 LA LB
  rw [pderiv_arnoldH_0, pderiv_arnoldH_1, pderiv_arnoldH_2,
    pderiv_arnoldH_3, pderiv_arnoldH_4, pderiv_arnoldH_5]
  ring

private lemma arnoldH_analytic :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => arnoldH p.1 p.2.1 p.2.2) Set.univ := by
  unfold arnoldH
  have hp1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => p.1) Set.univ := analyticOnNhd_fst
  have hp2 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => p.2.1) Set.univ :=
    analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hx : ∀ i : Fin 6, AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => p.2.2 i) Set.univ := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).analyticOnNhd Set.univ).comp
      (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
  have hcos4 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => Real.cos (p.2.2 4)) Set.univ :=
    Real.analyticOnNhd_cos.comp (hx 4) (Set.mapsTo_univ _ _)
  have hsin3 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => Real.sin (p.2.2 3)) Set.univ :=
    Real.analyticOnNhd_sin.comp (hx 3) (Set.mapsTo_univ _ _)
  have hsin5 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => Real.sin (p.2.2 5)) Set.univ :=
    Real.analyticOnNhd_sin.comp (hx 5) (Set.mapsTo_univ _ _)
  exact ((((hx 0).pow 2).div analyticOnNhd_const (fun _ _ => by norm_num)).add
    (((hx 1).pow 2).div analyticOnNhd_const (fun _ _ => by norm_num))).add (hx 2)
    |>.add ((hp1.mul (analyticOnNhd_const.sub hcos4)).mul
      (analyticOnNhd_const.add (hp2.mul (hsin3.add hsin5))))

private lemma arnoldH_contDiff (ε μ : ℝ) : ContDiff ℝ ⊤ (arnoldH ε μ) := by
  have h1 : AnalyticOnNhd ℝ (fun x : Phase => (ε, μ, x)) Set.univ :=
    analyticOnNhd_const.prod (analyticOnNhd_const.prod analyticOnNhd_id)
  exact AnalyticOnNhd.contDiff_univ (arnoldH_analytic.comp h1 (Set.mapsTo_univ _ _))

private lemma arnoldH_periodic (ε μ : ℝ) (x : Phase) :
    arnoldH ε μ (Function.update x 3 (x 3 + 2 * Real.pi)) = arnoldH ε μ x ∧
    arnoldH ε μ (Function.update x 4 (x 4 + 2 * Real.pi)) = arnoldH ε μ x ∧
    arnoldH ε μ (Function.update x 5 (x 5 + 2 * Real.pi)) = arnoldH ε μ x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [arnoldH, Function.update, Real.sin_add_two_pi, Real.cos_add_two_pi]

private def IsAnglePeriodic (f : Phase → ℝ) : Prop :=
  ∀ x : Phase,
    f (Function.update x 3 (x 3 + 2 * Real.pi)) = f x ∧
    f (Function.update x 4 (x 4 + 2 * Real.pi)) = f x ∧
    f (Function.update x 5 (x 5 + 2 * Real.pi)) = f x

private noncomputable def fcoeff3 (f : Phase → ℂ) (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ) : ℂ :=
  fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ => f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃) k₂) k₁

private lemma contDiff_mkPhase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f0 f1 f2 f3 f4 f5 : E → ℝ}
    (h0 : ContDiff ℝ n f0 := by fun_prop) (h1 : ContDiff ℝ n f1 := by fun_prop)
    (h2 : ContDiff ℝ n f2 := by fun_prop) (h3 : ContDiff ℝ n f3 := by fun_prop)
    (h4 : ContDiff ℝ n f4 := by fun_prop) (h5 : ContDiff ℝ n f5 := by fun_prop) :
    ContDiff ℝ n (fun x => mkPhase (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)) := by
  rw [contDiff_pi]; intro i; fin_cases i <;> simpa [mkPhase]

private lemma continuous_mkPhase {E : Type*} [TopologicalSpace E]
    {f0 f1 f2 f3 f4 f5 : E → ℝ}
    (h0 : Continuous f0 := by fun_prop) (h1 : Continuous f1 := by fun_prop)
    (h2 : Continuous f2 := by fun_prop) (h3 : Continuous f3 := by fun_prop)
    (h4 : Continuous f4 := by fun_prop) (h5 : Continuous f5 := by fun_prop) :
    Continuous (fun x => mkPhase (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)) := by
  rw [continuous_pi_iff]; intro i; fin_cases i <;> simpa [mkPhase]

private lemma analyticOnNhd_mkPhase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f0 f1 f2 f3 f4 f5 : E → ℝ}
    (h0 : AnalyticOnNhd ℝ f0 s) (h1 : AnalyticOnNhd ℝ f1 s) (h2 : AnalyticOnNhd ℝ f2 s)
    (h3 : AnalyticOnNhd ℝ f3 s) (h4 : AnalyticOnNhd ℝ f4 s) (h5 : AnalyticOnNhd ℝ f5 s) :
    AnalyticOnNhd ℝ (fun x => mkPhase (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)) s := by
  have heq : (fun x => mkPhase (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)) =
      fun x =>
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 (f0 x) +
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1 (f1 x) +
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2 (f2 x) +
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 3 (f3 x) +
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 4 (f4 x) +
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 5 (f5 x) := by
    ext x i; fin_cases i <;> simp [mkPhase, Pi.single_apply]
  rw [heq]
  have hs : ∀ (i : Fin 6) (f : E → ℝ), AnalyticOnNhd ℝ f s →
      AnalyticOnNhd ℝ (fun x => ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i (f x)) s :=
    fun i f hf => ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).analyticOnNhd Set.univ).comp
      hf (Set.mapsTo_univ _ _)
  exact (((((hs 0 f0 h0).add (hs 1 f1 h1)).add (hs 2 f2 h2)).add (hs 3 f3 h3)).add
    (hs 4 f4 h4)).add (hs 5 f5 h5)

private lemma contDiff_one_fcoeff3 {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f) (k₁ k₂ k₃ : ℤ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => fcoeff3 (fun x => (f x : ℂ)) p.1 p.2.1 p.2.2 k₁ k₂ k₃) := by
  have h0 : ContDiff ℝ 1 (fun p : ((((ℝ × ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      (f (mkPhase p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (hf.comp
      (contDiff_mkPhase
        (contDiff_fst.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)))
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))))
        (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))))
        (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
        (contDiff_snd.comp contDiff_fst)
        contDiff_snd))).of_le (by simp)
  have h1 := contDiff_one_fcoeff_prod (E := ((ℝ × ℝ × ℝ) × ℝ) × ℝ)
    (F := fun q θ₃ => (f (mkPhase q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2 θ₃) : ℂ)) h0 k₃
  have h2 := contDiff_one_fcoeff_prod (E := (ℝ × ℝ × ℝ) × ℝ)
    (F := fun q θ₂ => fcoeff (fun θ₃ => (f (mkPhase q.1.1 q.1.2.1 q.1.2.2 q.2 θ₂ θ₃) : ℂ)) k₃) h1 k₂
  exact contDiff_one_fcoeff_prod (E := ℝ × ℝ × ℝ)
    (F := fun p θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ => (f (mkPhase p.1 p.2.1 p.2.2 θ₁ θ₂ θ₃) : ℂ)) k₃) k₂) h2 k₁

private lemma contDiff_one_fcoeff3_I2 {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f)
    (I₁ I₃ : ℝ) (k₁ k₂ k₃ : ℤ) :
    ContDiff ℝ 1 (fun I₂ => fcoeff3 (fun x => (f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃) := by
  simpa only [Function.comp_def, id_eq] using
    (contDiff_one_fcoeff3 hf k₁ k₂ k₃).comp
      ((contDiff_const (c := I₁)).prodMk (contDiff_id.prodMk (contDiff_const (c := I₃))))

private lemma fcoeff_ofReal_pderiv_theta {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hper : IsAnglePeriodic f) :
    (∀ I₁ I₂ I₃ θ₁ θ₂ k₃,
      fcoeff (fun θ₃ => (pderiv f 5 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃ =
        (Complex.I * (k₃ : ℂ)) * fcoeff (fun θ₃ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) ∧
    (∀ I₁ I₂ I₃ θ₁ θ₃ k₂,
      fcoeff (fun θ₂ => (pderiv f 4 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₂ =
        (Complex.I * (k₂ : ℂ)) * fcoeff (fun θ₂ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₂) ∧
    (∀ I₁ I₂ I₃ θ₂ θ₃ k₁,
      fcoeff (fun θ₁ => (pderiv f 3 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₁ =
        (Complex.I * (k₁ : ℂ)) * fcoeff (fun θ₁ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I₁ I₂ I₃ θ₁ θ₂ k₃
    have hmk : ContDiff ℝ ⊤ (fun θ₃ : ℝ => mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) :=
      contDiff_mkPhase
    have hcd : ContDiff ℝ 1 (fun θ₃ : ℝ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hf.comp hmk)).of_le (by simp)
    have hderiv : deriv (fun θ₃ : ℝ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) =
        fun θ₃ => (pderiv f 5 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) := by
      ext θ₃
      have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 5 t =
          mkPhase I₁ I₂ I₃ θ₁ θ₂ t := fun t => by
        ext j; fin_cases j <;> simp [mkPhase, Function.update]
      have hdR : HasDerivAt (fun t => f (mkPhase I₁ I₂ I₃ θ₁ θ₂ t))
          (pderiv f 5 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) θ₃ := by
        have h := ((hf.comp hmk).differentiable (by simp) θ₃).hasDerivAt
        unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ₃ hdR).deriv
    have hper' : (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ (2 * Real.pi)) : ℂ) = (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ 0) : ℂ) := by
      congr 1
      have h := (hper (mkPhase I₁ I₂ I₃ θ₁ θ₂ 0)).2.2
      convert h using 2; ext j; fin_cases j <;> simp [mkPhase, Function.update]
    rw [← hderiv]; exact fcoeff_deriv hcd hper' k₃
  · intro I₁ I₂ I₃ θ₁ θ₃ k₂
    have hmk : ContDiff ℝ ⊤ (fun θ₂ : ℝ => mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) :=
      contDiff_mkPhase
    have hcd : ContDiff ℝ 1 (fun θ₂ : ℝ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hf.comp hmk)).of_le (by simp)
    have hderiv : deriv (fun θ₂ : ℝ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) =
        fun θ₂ => (pderiv f 4 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) := by
      ext θ₂
      have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 4 t =
          mkPhase I₁ I₂ I₃ θ₁ t θ₃ := fun t => by
        ext j; fin_cases j <;> simp [mkPhase, Function.update]
      have hdR : HasDerivAt (fun t => f (mkPhase I₁ I₂ I₃ θ₁ t θ₃))
          (pderiv f 4 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) θ₂ := by
        have h := ((hf.comp hmk).differentiable (by simp) θ₂).hasDerivAt
        unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ₂ hdR).deriv
    have hper' : (f (mkPhase I₁ I₂ I₃ θ₁ (2 * Real.pi) θ₃) : ℂ) = (f (mkPhase I₁ I₂ I₃ θ₁ 0 θ₃) : ℂ) := by
      congr 1
      have h := (hper (mkPhase I₁ I₂ I₃ θ₁ 0 θ₃)).2.1
      convert h using 2; ext j; fin_cases j <;> simp [mkPhase, Function.update]
    rw [← hderiv]; exact fcoeff_deriv hcd hper' k₂
  · intro I₁ I₂ I₃ θ₂ θ₃ k₁
    have hmk : ContDiff ℝ ⊤ (fun θ₁ : ℝ => mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) :=
      contDiff_mkPhase
    have hcd : ContDiff ℝ 1 (fun θ₁ : ℝ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hf.comp hmk)).of_le (by simp)
    have hderiv : deriv (fun θ₁ : ℝ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) =
        fun θ₁ => (pderiv f 3 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) := by
      ext θ₁
      have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 3 t =
          mkPhase I₁ I₂ I₃ t θ₂ θ₃ := fun t => by
        ext j; fin_cases j <;> simp [mkPhase, Function.update]
      have hdR : HasDerivAt (fun t => f (mkPhase I₁ I₂ I₃ t θ₂ θ₃))
          (pderiv f 3 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) θ₁ := by
        have h := ((hf.comp hmk).differentiable (by simp) θ₁).hasDerivAt
        unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ₁ hdR).deriv
    have hper' : (f (mkPhase I₁ I₂ I₃ (2 * Real.pi) θ₂ θ₃) : ℂ) = (f (mkPhase I₁ I₂ I₃ 0 θ₂ θ₃) : ℂ) := by
      congr 1
      have h := (hper (mkPhase I₁ I₂ I₃ 0 θ₂ θ₃)).1
      convert h using 2; ext j; fin_cases j <;> simp [mkPhase, Function.update]
    rw [← hderiv]; exact fcoeff_deriv hcd hper' k₁

private lemma fcoeff3_add {f g : Phase → ℂ} (hf : Continuous f) (hg : Continuous g)
    (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ) :
    fcoeff3 (fun x => f x + g x) I₁ I₂ I₃ k₁ k₂ k₃ =
      fcoeff3 f I₁ I₂ I₃ k₁ k₂ k₃ + fcoeff3 g I₁ I₂ I₃ k₁ k₂ k₃ := by
  have hmk : ∀ (h : Phase → ℂ), Continuous h →
      Continuous (fun p : ((ℝ × ℝ) × ℝ) => h (mkPhase I₁ I₂ I₃ p.1.1 p.1.2 p.2)) := fun h hh =>
    hh.comp (continuous_mkPhase)
  have hc1 := continuous_fcoeff (F := fun (q : ℝ × ℝ) θ₃ => f (mkPhase I₁ I₂ I₃ q.1 q.2 θ₃)) (hmk f hf) k₃
  have hc2 := continuous_fcoeff (F := fun (q : ℝ × ℝ) θ₃ => g (mkPhase I₁ I₂ I₃ q.1 q.2 θ₃)) (hmk g hg) k₃
  have hm1 := continuous_fcoeff (F := fun θ₁ θ₂ => fcoeff (fun θ₃ => f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃) hc1 k₂
  have hm2 := continuous_fcoeff (F := fun θ₁ θ₂ => fcoeff (fun θ₃ => g (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃) hc2 k₂
  unfold fcoeff3
  have hs1 : ∀ θ₁ θ₂, fcoeff (fun θ₃ => f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) + g (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃ =
      fcoeff (fun θ₃ => f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃ +
      fcoeff (fun θ₃ => g (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃ := fun θ₁ θ₂ =>
    fcoeff_add ((hmk f hf).comp ((continuous_const (y := (θ₁, θ₂))).prodMk continuous_id))
      ((hmk g hg).comp ((continuous_const (y := (θ₁, θ₂))).prodMk continuous_id)) k₃
  simp_rw [hs1]
  have hs2 : ∀ θ₁, fcoeff (fun θ₂ =>
      fcoeff (fun θ₃ => f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃ +
      fcoeff (fun θ₃ => g (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃) k₂ =
      fcoeff (fun θ₂ => fcoeff (fun θ₃ => f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃) k₂ +
      fcoeff (fun θ₂ => fcoeff (fun θ₃ => g (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) k₃) k₂ := fun θ₁ =>
    fcoeff_add (hc1.comp ((continuous_const (y := θ₁)).prodMk continuous_id))
      (hc2.comp ((continuous_const (y := θ₁)).prodMk continuous_id)) k₂
  simp_rw [hs2]
  exact fcoeff_add hm1 hm2 k₁

private lemma fcoeff3_const_mul (c : ℂ) (f : Phase → ℂ) (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ) :
    fcoeff3 (fun x => c * f x) I₁ I₂ I₃ k₁ k₂ k₃ = c * fcoeff3 f I₁ I₂ I₃ k₁ k₂ k₃ := by
  unfold fcoeff3
  simp_rw [fcoeff_const_mul]

private lemma fcoeff3_neg (f : Phase → ℂ) (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ) :
    fcoeff3 (fun x => -f x) I₁ I₂ I₃ k₁ k₂ k₃ = -fcoeff3 f I₁ I₂ I₃ k₁ k₂ k₃ := by
  simpa using fcoeff3_const_mul (-1) f I₁ I₂ I₃ k₁ k₂ k₃

private lemma fcoeff3_L0 {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f) (hper : IsAnglePeriodic f)
    (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ) :
    fcoeff3 (fun x => (L0 f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ =
      Complex.I * ((k₁ : ℂ) * (I₁ : ℂ) + (k₂ : ℂ) * (I₂ : ℂ) + (k₃ : ℂ)) *
        fcoeff3 (fun x => (f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ := by
  have hp3 := contDiff_pderiv hf 3
  have hp4 := contDiff_pderiv hf 4
  have hp5 := contDiff_pderiv hf 5
  have hθ := fcoeff_ofReal_pderiv_theta hf hper
  have hmk3 : ∀ (g : Phase → ℝ), ContDiff ℝ ⊤ g →
      Continuous (fun p : (ℝ × ℝ) × ℝ => (g (mkPhase I₁ I₂ I₃ p.1.1 p.1.2 p.2) : ℂ)) := fun g hg =>
    Complex.continuous_ofReal.comp (hg.continuous.comp (continuous_mkPhase))
  have hc_inner : ∀ (g : Phase → ℝ), ContDiff ℝ ⊤ g →
      Continuous (fun p : ℝ × ℝ => fcoeff (fun θ₃ => (g (mkPhase I₁ I₂ I₃ p.1 p.2 θ₃) : ℂ)) k₃) :=
    fun g hg => continuous_fcoeff (hmk3 g hg) k₃
  have hL0_eq : fcoeff3 (fun x => (L0 f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ =
      (I₁ : ℂ) * fcoeff3 (fun x => (pderiv f 3 x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ +
      (I₂ : ℂ) * fcoeff3 (fun x => (pderiv f 4 x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ +
      fcoeff3 (fun x => (pderiv f 5 x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ := by
    have hpt : ∀ θ₁ θ₂ θ₃,
        (L0 f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) =
          (I₁ : ℂ) * (pderiv f 3 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) +
          (I₂ : ℂ) * (pderiv f 4 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) +
          (pderiv f 5 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) := by
      intro θ₁ θ₂ θ₃; simp [L0, mkPhase]
    have h1 : fcoeff3 (fun x => (L0 f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ =
        fcoeff3 (fun x => (I₁ : ℂ) * (pderiv f 3 x : ℂ) + (I₂ : ℂ) * (pderiv f 4 x : ℂ) +
          (pderiv f 5 x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ := by
      unfold fcoeff3; simp_rw [hpt]
    have hc3 : Continuous (fun x : Phase => (I₁ : ℂ) * (pderiv f 3 x : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hp3.continuous)
    have hc4 : Continuous (fun x : Phase => (I₂ : ℂ) * (pderiv f 4 x : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hp4.continuous)
    have hc5 : Continuous (fun x : Phase => (pderiv f 5 x : ℂ)) :=
      Complex.continuous_ofReal.comp hp5.continuous
    rw [h1, fcoeff3_add (hc3.fun_add hc4) hc5, fcoeff3_add hc3 hc4,
      fcoeff3_const_mul, fcoeff3_const_mul]
  rw [hL0_eq]
  unfold fcoeff3
  have ht5 : fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
      (pderiv f 5 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂) k₁ =
      (Complex.I * (k₃ : ℂ)) * fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
        (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂) k₁ := by
    simp_rw [hθ.1, fcoeff_const_mul]
  have ht4 : fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
      (pderiv f 4 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂) k₁ =
      (Complex.I * (k₂ : ℂ)) * fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
        (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂) k₁ := by
    have hsw : ∀ θ₁, fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
        (pderiv f 4 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂ =
        (Complex.I * (k₂ : ℂ)) * fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
          (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂ := by
      intro θ₁
      have hc4 : Continuous (Function.uncurry fun θ₂ θ₃ =>
          (pderiv f 4 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) :=
        (hmk3 _ hp4).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
      have hcf : Continuous (Function.uncurry fun θ₂ θ₃ =>
          (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) :=
        (hmk3 _ hf).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
      rw [fcoeff_swap hc4, show (fun θ₃ => fcoeff (fun θ₂ => (pderiv f 4 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₂) =
          fun θ₃ => (Complex.I * (k₂ : ℂ)) * fcoeff (fun θ₂ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₂ from
        funext fun θ₃ => hθ.2.1 I₁ I₂ I₃ θ₁ θ₃ k₂, fcoeff_const_mul, ← fcoeff_swap hcf]
    simp_rw [hsw, fcoeff_const_mul]
  have ht3 : fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
      (pderiv f 3 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂) k₁ =
      (Complex.I * (k₁ : ℂ)) * fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
        (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂) k₁ := by
    rw [fcoeff_swap (hc_inner _ hp3)]
    have hsw : ∀ θ₂, fcoeff (fun θ₁ => fcoeff (fun θ₃ =>
        (pderiv f 3 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₁ =
        (Complex.I * (k₁ : ℂ)) * fcoeff (fun θ₁ => fcoeff (fun θ₃ =>
          (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₁ := by
      intro θ₂
      have hc3 : Continuous (Function.uncurry fun θ₁ θ₃ =>
          (pderiv f 3 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) :=
        (hmk3 _ hp3).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
      have hcf : Continuous (Function.uncurry fun θ₁ θ₃ =>
          (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) :=
        (hmk3 _ hf).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
      rw [fcoeff_swap hc3, show (fun θ₃ => fcoeff (fun θ₁ => (pderiv f 3 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₁) =
          fun θ₃ => (Complex.I * (k₁ : ℂ)) * fcoeff (fun θ₁ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₁ from
        funext fun θ₃ => hθ.2.2 I₁ I₂ I₃ θ₂ θ₃ k₁, fcoeff_const_mul, ← fcoeff_swap hcf]
    simp_rw [hsw, fcoeff_const_mul]
    rw [← fcoeff_swap (hc_inner _ hf)]
  rw [ht3, ht4, ht5]
  ring

private lemma deriv_fcoeff3_I2 {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f)
    (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ) :
    deriv (fun t => fcoeff3 (fun x => (f x : ℂ)) I₁ t I₃ k₁ k₂ k₃) I₂ =
      fcoeff3 (fun x => (pderiv f 1 x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ := by
  have h0 : ContDiff ℝ 1 (fun p : (((ℝ × ℝ) × ℝ) × ℝ) =>
      (f (mkPhase I₁ p.1.1.1 I₃ p.1.1.2 p.1.2 p.2) : ℂ)) := by
    have hmk : ContDiff ℝ ⊤ (fun p : (((ℝ × ℝ) × ℝ) × ℝ) =>
        mkPhase I₁ p.1.1.1 I₃ p.1.1.2 p.1.2 p.2) :=
      contDiff_mkPhase (contDiff_const (c := I₁))
        (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
        (contDiff_const (c := I₃))
        (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
        (contDiff_snd.comp contDiff_fst)
        contDiff_snd
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.contDiff.comp (hf.comp hmk)).of_le (by simp)
  have h1 := contDiff_one_fcoeff_prod (E := (ℝ × ℝ) × ℝ) (F := fun q θ₃ =>
    (f (mkPhase I₁ q.1.1 I₃ q.1.2 q.2 θ₃) : ℂ)) h0 k₃
  have h2 := contDiff_one_fcoeff_prod (E := ℝ × ℝ)
    (F := fun q θ₂ => fcoeff (fun θ₃ => (f (mkPhase I₁ q.1 I₃ q.2 θ₂ θ₃) : ℂ)) k₃) h1 k₂
  unfold fcoeff3
  rw [deriv_fcoeff (F := fun t θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ => (f (mkPhase I₁ t I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂) h2 k₁ I₂]
  congr 1; ext θ₁
  have h1' : ContDiff ℝ 1 (fun q : ℝ × ℝ =>
      fcoeff (fun θ₃ => (f (mkPhase I₁ q.1 I₃ θ₁ q.2 θ₃) : ℂ)) k₃) := by
    simpa only [Function.comp_def] using
      h1.comp ((contDiff_fst.prodMk (contDiff_const (c := θ₁))).prodMk contDiff_snd)
  rw [deriv_fcoeff (F := fun t θ₂ => fcoeff (fun θ₃ => (f (mkPhase I₁ t I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) h1' k₂ I₂]
  congr 1; ext θ₂
  have h0' : ContDiff ℝ 1 (fun q : ℝ × ℝ =>
      (f (mkPhase I₁ q.1 I₃ θ₁ θ₂ q.2) : ℂ)) := by
    simpa only [Function.comp_def] using
      h0.comp (((contDiff_fst.prodMk (contDiff_const (c := θ₁))).prodMk (contDiff_const (c := θ₂))).prodMk contDiff_snd)
  rw [deriv_fcoeff (F := fun t θ₃ => (f (mkPhase I₁ t I₃ θ₁ θ₂ θ₃) : ℂ)) h0' k₃ I₂]
  congr 1; ext θ₃
  have hmk : ContDiff ℝ ⊤ (fun t : ℝ => mkPhase I₁ t I₃ θ₁ θ₂ θ₃) :=
    contDiff_mkPhase (contDiff_const (c := I₁)) contDiff_id (contDiff_const (c := I₃))
      (contDiff_const (c := θ₁)) (contDiff_const (c := θ₂)) (contDiff_const (c := θ₃))
  have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 1 t =
      mkPhase I₁ t I₃ θ₁ θ₂ θ₃ := fun t => by
    ext j; fin_cases j <;> simp [mkPhase, Function.update]
  have hdR : HasDerivAt (fun t => f (mkPhase I₁ t I₃ θ₁ θ₂ θ₃))
      (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)) I₂ := by
    have h := ((hf.comp hmk).differentiable (by simp) I₂).hasDerivAt
    unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt I₂ hdR).deriv

private lemma fcoeff3_LA {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f)
    (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ) :
    fcoeff3 (fun x => (LA f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ =
      (Complex.I / 2) *
        (deriv (fun t => fcoeff3 (fun x => (f x : ℂ)) I₁ t I₃ k₁ (k₂ - 1) k₃) I₂ -
         deriv (fun t => fcoeff3 (fun x => (f x : ℂ)) I₁ t I₃ k₁ (k₂ + 1) k₃) I₂) := by
  have hp1 := contDiff_pderiv hf 1
  have hpt : ∀ θ₁ θ₂ θ₃,
      (LA f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) =
        -((Real.sin θ₂ : ℂ) * (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) := by
    intro θ₁ θ₂ θ₃; simp [LA, mkPhase]
  rw [deriv_fcoeff3_I2 hf, deriv_fcoeff3_I2 hf]
  unfold fcoeff3
  simp_rw [hpt, fcoeff_neg, fcoeff_const_mul]
  have hstep : ∀ θ₁,
      fcoeff (fun θ₂ => (Real.sin θ₂ : ℂ) *
        fcoeff (fun θ₃ => (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂ =
      (1 / (2 * Complex.I)) *
        (fcoeff (fun θ₂ => fcoeff (fun θ₃ => (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) (k₂ - 1) -
         fcoeff (fun θ₂ => fcoeff (fun θ₃ => (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) (k₂ + 1)) := by
    intro θ₁
    have hc : Continuous (fun θ₂ : ℝ =>
        fcoeff (fun θ₃ => (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) :=
      continuous_fcoeff (F := fun θ₂ θ₃ => (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ))
        (Complex.continuous_ofReal.comp
          (hp1.continuous.comp (continuous_mkPhase (f4 := fun p : ℝ × ℝ => p.1) (f5 := fun p : ℝ × ℝ => p.2)))) k₃
    exact fcoeff_mul_sin hc k₂
  simp_rw [hstep, fcoeff_const_mul]
  have hm : ∀ k : ℤ, Continuous (fun θ₁ : ℝ =>
      fcoeff (fun θ₂ => fcoeff (fun θ₃ => (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k) := by
    intro k
    have hc : Continuous (fun p : ℝ × ℝ =>
        fcoeff (fun θ₃ => (pderiv f 1 (mkPhase I₁ I₂ I₃ p.1 p.2 θ₃) : ℂ)) k₃) :=
      continuous_fcoeff (F := fun (p : ℝ × ℝ) θ₃ => (pderiv f 1 (mkPhase I₁ I₂ I₃ p.1 p.2 θ₃) : ℂ))
        (Complex.continuous_ofReal.comp
          (hp1.continuous.comp (continuous_mkPhase (f3 := fun p : (ℝ × ℝ) × ℝ => p.1.1)
            (f4 := fun p : (ℝ × ℝ) × ℝ => p.1.2) (f5 := fun p : (ℝ × ℝ) × ℝ => p.2)))) k₃
    exact continuous_fcoeff hc k
  rw [fcoeff_sub (hm (k₂ - 1)) (hm (k₂ + 1))]
  have hI : -(1 / (2 * Complex.I)) = Complex.I / 2 := by
    have hne : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hne]; rw [Complex.I_sq]
  linear_combination hI *
    (fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
        (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) (k₂ - 1)) k₁ -
     fcoeff (fun θ₁ => fcoeff (fun θ₂ => fcoeff (fun θ₃ =>
        (pderiv f 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) (k₂ + 1)) k₁)

/-- Uniqueness of 3D Fourier coefficients: if `fcoeff3` vanishes whenever `k₁ ≠ 0 ∨ k₃ ≠ 0`,
then `f` is independent of `(θ₁, θ₃)`. -/
private lemma indep_theta13_of_fcoeff3_eq_zero {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hper : IsAnglePeriodic f)
    (hzero : ∀ I₁ I₂ I₃ (k₁ k₂ k₃ : ℤ), (k₁ ≠ 0 ∨ k₃ ≠ 0) →
      fcoeff3 (fun x => (f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ = 0) :
    ∀ I₁ I₂ I₃ θ₁ θ₂ θ₃, f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = f (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
  intro I₁ I₂ I₃ θ₁ θ₂ θ₃
  have hmk3 : Continuous (fun p : (ℝ × ℝ) × ℝ => (f (mkPhase I₁ I₂ I₃ p.1.1 p.1.2 p.2) : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_mkPhase))
  -- First show for all k₃ ≠ 0 and all θ₁, θ₂: fcoeff (θ₃ ↦ f(I₁,I₂,I₃,θ₁,θ₂,θ₃)) k₃ = 0
  have hinner0 : ∀ k₃ : ℤ, k₃ ≠ 0 → ∀ θ₁ θ₂,
      fcoeff (fun θ₃ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃ = 0 := by
    intro k₃ hk₃
    have hmid0 : ∀ k₂ : ℤ, ∀ θ₁,
        fcoeff (fun θ₂ => fcoeff (fun θ₃ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂ = 0 := by
      intro k₂
      let h1 : ℝ → ℂ := fun θ₁ =>
        fcoeff (fun θ₂ => fcoeff (fun θ₃ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃) k₂
      have hc1 : Continuous h1 :=
        continuous_fcoeff (F := fun θ₁ θ₂ => fcoeff (fun θ₃ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃)
          (continuous_fcoeff (F := fun (q : ℝ × ℝ) θ₃ => (f (mkPhase I₁ I₂ I₃ q.1 q.2 θ₃) : ℂ)) hmk3 k₃) k₂
      have hp1 : Function.Periodic h1 (2 * Real.pi) := by
        intro θ₁
        simp only [h1]
        congr 1; ext θ₂; congr 1; ext θ₃; congr 1
        have h := (hper (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)).1
        convert h using 2; ext j; fin_cases j <;> simp [mkPhase, Function.update]
      have hconst := eq_const_of_fcoeff_eq_zero hc1 hp1 (fun k₁ _ => hzero I₁ I₂ I₃ k₁ k₂ k₃ (Or.inr hk₃))
      have hfc0 : fcoeff h1 0 = 0 := hzero I₁ I₂ I₃ 0 k₂ k₃ (Or.inr hk₃)
      intro θ₁
      change h1 θ₁ = 0
      have h10 : fcoeff (fun _ => h1 0) 0 = h1 0 := by simp [fcoeff_const]
      rw [hconst θ₁, ← h10]
      convert hfc0 using 1
      congr 1; ext t; exact (hconst t).symm
    intro θ₁
    let h2 : ℝ → ℂ := fun θ₂ => fcoeff (fun θ₃ => (f (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) k₃
    have hc2 : Continuous h2 := by
      simpa only [h2, Function.comp_def, id_eq] using
        (continuous_fcoeff (F := fun (q : ℝ × ℝ) θ₃ => (f (mkPhase I₁ I₂ I₃ q.1 q.2 θ₃) : ℂ)) hmk3 k₃).comp
          ((continuous_const (y := θ₁)).prodMk continuous_id)
    have hp2 : Function.Periodic h2 (2 * Real.pi) := by
      intro θ₂
      simp only [h2]; congr 1; ext θ₃; congr 1
      have h := (hper (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃)).2.1
      convert h using 2; ext j; fin_cases j <;> simp [mkPhase, Function.update]
    have hconst := eq_const_of_fcoeff_eq_zero hc2 hp2 (fun k₂ _ => hmid0 k₂ θ₁)
    have hfc0 : fcoeff h2 0 = 0 := hmid0 0 θ₁
    intro θ₂
    change h2 θ₂ = 0
    have h20 : fcoeff (fun _ => h2 0) 0 = h2 0 := by simp [fcoeff_const]
    rw [hconst θ₂, ← h20]
    convert hfc0 using 1
    congr 1; ext t; exact (hconst t).symm
  -- Hence f is independent of θ₃!
  have hindep3 : ∀ t₁ t₂ t₃, f (mkPhase I₁ I₂ I₃ t₁ t₂ t₃) = f (mkPhase I₁ I₂ I₃ t₁ t₂ 0) := by
    intro t₁ t₂ t₃
    have hc : Continuous (fun s : ℝ => (f (mkPhase I₁ I₂ I₃ t₁ t₂ s) : ℂ)) :=
      hmk3.comp ((continuous_const (y := (t₁, t₂))).prodMk continuous_id)
    have hp : Function.Periodic (fun s : ℝ => (f (mkPhase I₁ I₂ I₃ t₁ t₂ s) : ℂ)) (2 * Real.pi) := by
      intro s; apply congrArg Complex.ofReal
      have h := (hper (mkPhase I₁ I₂ I₃ t₁ t₂ s)).2.2
      rw [← h]; congr 1; ext j; fin_cases j <;> simp [mkPhase, Function.update]
    exact Complex.ofReal_injective (eq_const_of_fcoeff_eq_zero hc hp (fun k₃ hk₃ => hinner0 k₃ hk₃ t₁ t₂) t₃)
  -- Now show independence of θ₁ using k₁ ≠ 0, k₃ = 0
  have hindep1 : ∀ t₁ t₂, f (mkPhase I₁ I₂ I₃ t₁ t₂ 0) = f (mkPhase I₁ I₂ I₃ 0 t₂ 0) := by
    have hmid1 : ∀ k₁ : ℤ, k₁ ≠ 0 → ∀ t₂,
        fcoeff (fun t₁ => (f (mkPhase I₁ I₂ I₃ t₁ t₂ 0) : ℂ)) k₁ = 0 := by
      intro k₁ hk₁
      let h2 : ℝ → ℂ := fun t₂ => fcoeff (fun t₁ => (f (mkPhase I₁ I₂ I₃ t₁ t₂ 0) : ℂ)) k₁
      have hmk12 : Continuous (fun p : ℝ × ℝ => (f (mkPhase I₁ I₂ I₃ p.1 p.2 0) : ℂ)) :=
        hmk3.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
      have hc2 : Continuous h2 := continuous_fcoeff (F := fun t₂ t₁ => (f (mkPhase I₁ I₂ I₃ t₁ t₂ 0) : ℂ))
        (hmk12.comp continuous_swap) k₁
      have hp2 : Function.Periodic h2 (2 * Real.pi) := by
        intro t₂; simp only [h2]; congr 1; ext t₁; congr 1
        have h := (hper (mkPhase I₁ I₂ I₃ t₁ t₂ 0)).2.1
        convert h using 2; ext j; fin_cases j <;> simp [mkPhase, Function.update]
      have hfc_h2 : ∀ k₂ : ℤ, fcoeff h2 k₂ = 0 := by
        intro k₂
        have hswap := fcoeff_swap (F := fun t₂ t₁ => (f (mkPhase I₁ I₂ I₃ t₁ t₂ 0) : ℂ))
          (hmk12.comp continuous_swap) k₂ k₁
        rw [show fcoeff h2 k₂ = fcoeff (fun t₁ => fcoeff (fun t₂ =>
            (f (mkPhase I₁ I₂ I₃ t₁ t₂ 0) : ℂ)) k₂) k₁ from hswap]
        have h3eq : ∀ t₁ t₂, fcoeff (fun t₃ => (f (mkPhase I₁ I₂ I₃ t₁ t₂ t₃) : ℂ)) 0 =
            (f (mkPhase I₁ I₂ I₃ t₁ t₂ 0) : ℂ) := by
          intro t₁ t₂
          simp_rw [hindep3 t₁ t₂]
          simp [fcoeff_const]
        have hz := hzero I₁ I₂ I₃ k₁ k₂ 0 (Or.inl hk₁)
        unfold fcoeff3 at hz
        simpa [h3eq] using hz
      have hconst := eq_const_of_fcoeff_eq_zero hc2 hp2 (fun k₂ _ => hfc_h2 k₂)
      intro t₂
      change h2 t₂ = 0
      have h20 : fcoeff (fun _ => h2 0) 0 = h2 0 := by simp [fcoeff_const]
      rw [hconst t₂, ← h20]
      convert hfc_h2 0 using 1
      congr 1; ext t; exact (hconst t).symm
    intro t₁ t₂
    have hc : Continuous (fun s : ℝ => (f (mkPhase I₁ I₂ I₃ s t₂ 0) : ℂ)) :=
      hmk3.comp ((continuous_id.prodMk (continuous_const (y := t₂))).prodMk (continuous_const (y := (0 : ℝ))))
    have hp : Function.Periodic (fun s : ℝ => (f (mkPhase I₁ I₂ I₃ s t₂ 0) : ℂ)) (2 * Real.pi) := by
      intro s; apply congrArg Complex.ofReal
      have h := (hper (mkPhase I₁ I₂ I₃ s t₂ 0)).1
      rw [← h]; congr 1; ext j; fin_cases j <;> simp [mkPhase, Function.update]
    exact Complex.ofReal_injective (eq_const_of_fcoeff_eq_zero hc hp (fun k₁ hk₁ => hmid1 k₁ hk₁ t₂) t₁)
  rw [hindep3 θ₁ θ₂ θ₃, hindep1 θ₁ θ₂]

/-- If `a` is independent of `(θ₁, θ₃)` and `fcoeff (θ₂ ↦ a(..., θ₂, 0)) k₂ = 0` for all `k₂ ≠ 0`,
then `a` is independent of `(θ₁, θ₂, θ₃)`. -/
private lemma indep_theta2_of_fcoeff_eq_zero {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hper : IsAnglePeriodic f)
    (hzero : ∀ I₁ I₂ I₃ (k₂ : ℤ), k₂ ≠ 0 →
      fcoeff (fun θ₂ => (f (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) k₂ = 0) :
    ∀ I₁ I₂ I₃ θ₂, f (mkPhase I₁ I₂ I₃ 0 θ₂ 0) = f (mkPhase I₁ I₂ I₃ 0 0 0) := by
  intro I₁ I₂ I₃ θ₂
  have hc : Continuous (fun s : ℝ => (f (mkPhase I₁ I₂ I₃ 0 s 0) : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_mkPhase))
  have hp : Function.Periodic (fun s : ℝ => (f (mkPhase I₁ I₂ I₃ 0 s 0) : ℂ)) (2 * Real.pi) := by
    intro s; apply congrArg Complex.ofReal
    have h := (hper (mkPhase I₁ I₂ I₃ 0 s 0)).2.1
    rw [← h]; congr 1; ext j; fin_cases j <;> simp [mkPhase, Function.update]
  exact Complex.ofReal_injective (eq_const_of_fcoeff_eq_zero hc hp (hzero I₁ I₂ I₃) θ₂)

/-- `fcoeff3` of `LB a` at mode `(0, k₂, 1)` when `a` is independent of `(θ₁, θ₃)`. -/
private lemma fcoeff3_LB_mode3 {a : Phase → ℝ} (ha : ContDiff ℝ ⊤ a)
    (hind : ∀ I₁ I₂ I₃ θ₁ θ₂ θ₃, a (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = a (mkPhase I₁ I₂ I₃ 0 θ₂ 0))
    (I₁ I₂ I₃ : ℝ) (k₂ : ℤ) :
    fcoeff3 (fun x => (LB a x : ℂ)) I₁ I₂ I₃ 0 k₂ 1 =
      (1 / 4 : ℂ) *
        (fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ - 1) -
         fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ + 1)) -
      (1 / 2 : ℂ) *
        (fcoeff (fun θ₂ => (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) k₂ -
         (1 / 2 : ℂ) *
           (fcoeff (fun θ₂ => (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ - 1) +
            fcoeff (fun θ₂ => (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ + 1))) := by
  have hp0 := contDiff_pderiv ha 0
  have hp1 := contDiff_pderiv ha 1
  have hp2 := contDiff_pderiv ha 2
  have hp_ind0 : ∀ (θ₁ θ₂ θ₃ : ℝ),
      pderiv a 0 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
    intro θ₁ θ₂ θ₃; unfold pderiv
    have heq : (fun t => a (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t)) =
        fun t => a (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t) := by
      ext t
      have h1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t = mkPhase t I₂ I₃ θ₁ θ₂ θ₃ := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      have h2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t = mkPhase t I₂ I₃ 0 θ₂ 0 := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      rw [h1, h2, hind]
    rw [heq]; rfl
  have hp_ind1 : ∀ (θ₁ θ₂ θ₃ : ℝ),
      pderiv a 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
    intro θ₁ θ₂ θ₃; unfold pderiv
    have heq : (fun t => a (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 1 t)) =
        fun t => a (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 1 t) := by
      ext t
      have h1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 1 t = mkPhase I₁ t I₃ θ₁ θ₂ θ₃ := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      have h2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 1 t = mkPhase I₁ t I₃ 0 θ₂ 0 := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      rw [h1, h2, hind]
    rw [heq]; rfl
  have hp_ind2 : ∀ (θ₁ θ₂ θ₃ : ℝ),
      pderiv a 2 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
    intro θ₁ θ₂ θ₃; unfold pderiv
    have heq : (fun t => a (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t)) =
        fun t => a (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t) := by
      ext t
      have h1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t = mkPhase I₁ I₂ t θ₁ θ₂ θ₃ := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      have h2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t = mkPhase I₁ I₂ t 0 θ₂ 0 := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      rw [h1, h2, hind]
    rw [heq]; rfl
  -- Evaluate the inner θ₃-Fourier integral at k₃ = 1!
  have hinner : ∀ θ₁ θ₂,
      fcoeff (fun θ₃ => (LB a (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) 1 =
        -(1 / (2 * Complex.I)) * ((Real.sin θ₂ : ℂ) * (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) -
        (1 / 2 : ℂ) * (((1 - Real.cos θ₂ : ℝ) : ℂ) * (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) := by
    intro θ₁ θ₂
    have hpt : ∀ θ₃,
        (LB a (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) =
          (-(((1 - Real.cos θ₂ : ℝ) : ℂ) * (Real.cos θ₁ : ℂ) * (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ) +
             (Real.sin θ₂ : ℂ) * (Real.sin θ₁ : ℂ) * (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))) +
          (-((Real.sin θ₂ : ℂ) * (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))) * (Real.sin θ₃ : ℂ) +
          (-(((1 - Real.cos θ₂ : ℝ) : ℂ) * (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))) * (Real.cos θ₃ : ℂ) := by
      intro θ₃
      simp only [LB, mkPhase, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show ![I₁, I₂, I₃, θ₁, θ₂, θ₃] = mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃ from rfl,
        hp_ind0, hp_ind1, hp_ind2]
      simp only [mkPhase]; push_cast; ring
    have hc_sin : Continuous (fun θ : ℝ => (Real.sin θ : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_sin
    have hc_cos : Continuous (fun θ : ℝ => (Real.cos θ : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_cos
    simp_rw [hpt]
    rw [fcoeff_add (by fun_prop) (by fun_prop),
      fcoeff_add (by fun_prop) (by fun_prop),
      fcoeff_const, fcoeff_const_mul, fcoeff_const_mul, fcoeff_sin_1, fcoeff_cos_1]
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    ring
  unfold fcoeff3
  simp_rw [hinner]
  rw [fcoeff_const]
  simp only [↓reduceIte]
  have hc1 : Continuous (fun θ₂ : ℝ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) :=
    Complex.continuous_ofReal.comp (hp1.continuous.comp (continuous_mkPhase))
  have hc2 : Continuous (fun θ₂ : ℝ => (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) :=
    Complex.continuous_ofReal.comp (hp2.continuous.comp (continuous_mkPhase))
  have hc_sin2 : Continuous (fun θ₂ : ℝ => (Real.sin θ₂ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  have hc_osc2 : Continuous (fun θ₂ : ℝ => ((1 - Real.cos θ₂ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub Real.continuous_cos)
  rw [fcoeff_sub (continuous_const.fun_mul (hc_sin2.fun_mul hc1)) (continuous_const.fun_mul (hc_osc2.fun_mul hc2)),
    fcoeff_const_mul, fcoeff_const_mul, fcoeff_mul_sin hc1, fcoeff_mul_one_sub_cos hc2]
  have hI : -(1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = (1 / 4 : ℂ) := by
    have hne : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hne]; rw [Complex.I_sq]; ring
  linear_combination hI *
    (fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ - 1) -
     fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ + 1))

/-- `fcoeff3` of `LB a` at mode `(1, k₂, 0)` when `a` is independent of `(θ₁, θ₃)`. -/
private lemma fcoeff3_LB_mode1 {a : Phase → ℝ} (ha : ContDiff ℝ ⊤ a)
    (hind : ∀ I₁ I₂ I₃ θ₁ θ₂ θ₃, a (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = a (mkPhase I₁ I₂ I₃ 0 θ₂ 0))
    (I₁ I₂ I₃ : ℝ) (k₂ : ℤ) :
    fcoeff3 (fun x => (LB a x : ℂ)) I₁ I₂ I₃ 1 k₂ 0 =
      (1 / 4 : ℂ) *
        (fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ - 1) -
         fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ + 1)) -
      (1 / 2 : ℂ) *
        (fcoeff (fun θ₂ => (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) k₂ -
         (1 / 2 : ℂ) *
           (fcoeff (fun θ₂ => (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ - 1) +
            fcoeff (fun θ₂ => (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ + 1))) := by
  have hp0 := contDiff_pderiv ha 0
  have hp1 := contDiff_pderiv ha 1
  have hp_ind0 : ∀ (θ₁ θ₂ θ₃ : ℝ),
      pderiv a 0 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
    intro θ₁ θ₂ θ₃; unfold pderiv
    have heq : (fun t => a (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t)) =
        fun t => a (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t) := by
      ext t
      have h1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t = mkPhase t I₂ I₃ θ₁ θ₂ θ₃ := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      have h2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t = mkPhase t I₂ I₃ 0 θ₂ 0 := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      rw [h1, h2, hind]
    rw [heq]; rfl
  have hp_ind1 : ∀ (θ₁ θ₂ θ₃ : ℝ),
      pderiv a 1 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
    intro θ₁ θ₂ θ₃; unfold pderiv
    have heq : (fun t => a (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 1 t)) =
        fun t => a (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 1 t) := by
      ext t
      have h1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 1 t = mkPhase I₁ t I₃ θ₁ θ₂ θ₃ := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      have h2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 1 t = mkPhase I₁ t I₃ 0 θ₂ 0 := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      rw [h1, h2, hind]
    rw [heq]; rfl
  have hp_ind2 : ∀ (θ₁ θ₂ θ₃ : ℝ),
      pderiv a 2 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
    intro θ₁ θ₂ θ₃; unfold pderiv
    have heq : (fun t => a (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t)) =
        fun t => a (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t) := by
      ext t
      have h1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t = mkPhase I₁ I₂ t θ₁ θ₂ θ₃ := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      have h2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t = mkPhase I₁ I₂ t 0 θ₂ 0 := by
        ext i; fin_cases i <;> simp [mkPhase, Function.update]
      rw [h1, h2, hind]
    rw [heq]; rfl
  -- Evaluate the inner θ₃-Fourier integral at k₃ = 0!
  have hinner : ∀ θ₁ θ₂,
      fcoeff (fun θ₃ => (LB a (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ)) 0 =
        -((Real.cos θ₁ : ℂ) * (((1 - Real.cos θ₂ : ℝ) : ℂ) * (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) +
          (Real.sin θ₁ : ℂ) * ((Real.sin θ₂ : ℂ) * (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))) := by
    intro θ₁ θ₂
    have hpt : ∀ θ₃,
        (LB a (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) : ℂ) =
          (-((Real.cos θ₁ : ℂ) * (((1 - Real.cos θ₂ : ℝ) : ℂ) * (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) +
             (Real.sin θ₁ : ℂ) * ((Real.sin θ₂ : ℂ) * (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)))) +
          (-((Real.sin θ₂ : ℂ) * (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))) * (Real.sin θ₃ : ℂ) +
          (-(((1 - Real.cos θ₂ : ℝ) : ℂ) * (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))) * (Real.cos θ₃ : ℂ) := by
      intro θ₃
      simp only [LB, mkPhase, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show ![I₁, I₂, I₃, θ₁, θ₂, θ₃] = mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃ from rfl,
        hp_ind0, hp_ind1, hp_ind2]
      simp only [mkPhase]; push_cast; ring
    have hc_sin : Continuous (fun θ : ℝ => (Real.sin θ : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_sin
    have hc_cos : Continuous (fun θ : ℝ => (Real.cos θ : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_cos
    simp_rw [hpt]
    rw [fcoeff_add (by fun_prop) (by fun_prop),
      fcoeff_add (by fun_prop) (by fun_prop),
      fcoeff_const, fcoeff_const_mul, fcoeff_const_mul, fcoeff_sin_0, fcoeff_cos_0]
    simp
  unfold fcoeff3
  simp_rw [hinner]
  have hc0 : Continuous (fun θ₂ : ℝ => (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) :=
    Complex.continuous_ofReal.comp (hp0.continuous.comp (continuous_mkPhase))
  have hc1 : Continuous (fun θ₂ : ℝ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) :=
    Complex.continuous_ofReal.comp (hp1.continuous.comp (continuous_mkPhase))
  have hc_osc : Continuous (fun θ₂ : ℝ => ((1 - Real.cos θ₂ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub Real.continuous_cos)
  have hc_sin2 : Continuous (fun θ₂ : ℝ => (Real.sin θ₂ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  have hc_cos2 : Continuous (fun θ₂ : ℝ => (Real.cos θ₂ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  have hmid : ∀ θ₁,
      fcoeff (fun θ₂ =>
        -((Real.cos θ₁ : ℂ) * (((1 - Real.cos θ₂ : ℝ) : ℂ) * (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) +
          (Real.sin θ₁ : ℂ) * ((Real.sin θ₂ : ℂ) * (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)))) k₂ =
      (-fcoeff (fun θ₂ => ((1 - Real.cos θ₂ : ℝ) : ℂ) * (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) k₂) *
        (Real.cos θ₁ : ℂ) +
      (-fcoeff (fun θ₂ => (Real.sin θ₂ : ℂ) * (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) k₂) *
        (Real.sin θ₁ : ℂ) := by
    intro θ₁
    rw [fcoeff_neg,
      fcoeff_add (continuous_const.fun_mul (hc_osc.fun_mul hc0)) (continuous_const.fun_mul (hc_sin2.fun_mul hc1)),
      fcoeff_const_mul, fcoeff_const_mul]
    ring
  simp_rw [hmid]
  rw [fcoeff_add (continuous_const.fun_mul hc_cos2) (continuous_const.fun_mul hc_sin2),
    fcoeff_const_mul, fcoeff_const_mul, fcoeff_cos_1, fcoeff_sin_1,
    fcoeff_mul_one_sub_cos hc0, fcoeff_mul_sin hc1]
  have hI : -(1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = (1 / 4 : ℂ) := by
    have hne : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hne]; rw [Complex.I_sq]; ring
  linear_combination hI *
    (fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ - 1) -
     fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (k₂ + 1))

private lemma continuous_L0 {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Continuous (L0 f) := by
  unfold L0
  exact (((continuous_apply 0).mul (contDiff_pderiv hf 3).continuous).add
    ((continuous_apply 1).mul (contDiff_pderiv hf 4).continuous)).add
    (contDiff_pderiv hf 5).continuous

private lemma continuous_LA {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Continuous (LA f) := by
  unfold LA
  exact ((Real.continuous_sin.comp (continuous_apply 4)).mul (contDiff_pderiv hf 1).continuous).neg

private lemma continuous_LB {f : Phase → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Continuous (LB f) := by
  unfold LB
  have hc4 : Continuous (fun x : Phase => 1 - Real.cos (x 4)) :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_apply 4))
  have hs4 : Continuous (fun x : Phase => Real.sin (x 4)) :=
    Real.continuous_sin.comp (continuous_apply 4)
  have hc3 : Continuous (fun x : Phase => Real.cos (x 3)) :=
    Real.continuous_cos.comp (continuous_apply 3)
  have hc5 : Continuous (fun x : Phase => Real.cos (x 5)) :=
    Real.continuous_cos.comp (continuous_apply 5)
  have hs35 : Continuous (fun x : Phase => Real.sin (x 3) + Real.sin (x 5)) :=
    (Real.continuous_sin.comp (continuous_apply 3)).add (Real.continuous_sin.comp (continuous_apply 5))
  exact ((((hc4.mul hc3).mul (contDiff_pderiv hf 0).continuous).add
    ((hs4.mul hs35).mul (contDiff_pderiv hf 1).continuous)).add
    ((hc4.mul hc5).mul (contDiff_pderiv hf 2).continuous)).neg

private lemma fcoeff_pderiv_of_indep {a : Phase → ℝ} (ha : ContDiff ℝ ⊤ a)
    (I₁ I₂ I₃ : ℝ) (k₂ : ℤ) :
    deriv (fun t => fcoeff (fun θ₂ => (a (mkPhase t I₂ I₃ 0 θ₂ 0) : ℂ)) k₂) I₁ =
      fcoeff (fun θ₂ => (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) k₂ ∧
    deriv (fun t => fcoeff (fun θ₂ => (a (mkPhase I₁ t I₃ 0 θ₂ 0) : ℂ)) k₂) I₂ =
      fcoeff (fun θ₂ => (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) k₂ ∧
    deriv (fun t => fcoeff (fun θ₂ => (a (mkPhase I₁ I₂ t 0 θ₂ 0) : ℂ)) k₂) I₃ =
      fcoeff (fun θ₂ => (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) k₂ := by
  refine ⟨?_, ?_, ?_⟩
  · have hcd : ContDiff ℝ 1 (fun q : ℝ × ℝ => (a (mkPhase q.1 I₂ I₃ 0 q.2 0) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (ha.comp (contDiff_mkPhase))).of_le (by simp)
    rw [deriv_fcoeff hcd k₂ I₁]
    congr 1; ext θ₂
    have hmk : ContDiff ℝ ⊤ (fun t : ℝ => mkPhase t I₂ I₃ 0 θ₂ 0) :=
      contDiff_mkPhase
    have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t =
        mkPhase t I₂ I₃ 0 θ₂ 0 := fun t => by
      ext j; fin_cases j <;> simp [mkPhase, Function.update]
    have hdR : HasDerivAt (fun t => a (mkPhase t I₂ I₃ 0 θ₂ 0))
        (pderiv a 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0)) I₁ := by
      have h := ((ha.comp hmk).differentiable (by simp) I₁).hasDerivAt
      unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt I₁ hdR).deriv
  · have hcd : ContDiff ℝ 1 (fun q : ℝ × ℝ => (a (mkPhase I₁ q.1 I₃ 0 q.2 0) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (ha.comp (contDiff_mkPhase))).of_le (by simp)
    rw [deriv_fcoeff hcd k₂ I₂]
    congr 1; ext θ₂
    have hmk : ContDiff ℝ ⊤ (fun t : ℝ => mkPhase I₁ t I₃ 0 θ₂ 0) :=
      contDiff_mkPhase
    have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 1 t =
        mkPhase I₁ t I₃ 0 θ₂ 0 := fun t => by
      ext j; fin_cases j <;> simp [mkPhase, Function.update]
    have hdR : HasDerivAt (fun t => a (mkPhase I₁ t I₃ 0 θ₂ 0))
        (pderiv a 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0)) I₂ := by
      have h := ((ha.comp hmk).differentiable (by simp) I₂).hasDerivAt
      unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt I₂ hdR).deriv
  · have hcd : ContDiff ℝ 1 (fun q : ℝ × ℝ => (a (mkPhase I₁ I₂ q.1 0 q.2 0) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (ha.comp (contDiff_mkPhase))).of_le (by simp)
    rw [deriv_fcoeff hcd k₂ I₃]
    congr 1; ext θ₂
    have hmk : ContDiff ℝ ⊤ (fun t : ℝ => mkPhase I₁ I₂ t 0 θ₂ 0) :=
      contDiff_mkPhase
    have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t =
        mkPhase I₁ I₂ t 0 θ₂ 0 := fun t => by
      ext j; fin_cases j <;> simp [mkPhase, Function.update]
    have hdR : HasDerivAt (fun t => a (mkPhase I₁ I₂ t 0 θ₂ 0))
        (pderiv a 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0)) I₃ := by
      have h := ((ha.comp hmk).differentiable (by simp) I₃).hasDerivAt
      unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt I₃ hdR).deriv

/-! ## Section 5: Core Theorem for `(A, G)` and Main Disproof -/

/-- **Leading-Term Theorem**: Given sequences `a, g : ℕ → Phase → ℝ` of `C^∞`, `2π`-periodic
functions (with `a k` real-analytic on `Phase`) satisfying:
- `L0 (a 0) = 0`, `L0 (a (n+1)) + LA (a n) = 0`
- `L0 (g 0) = 0`, `L0 (g (n+1)) + LA (g n) + LB (a n) = 0`
- `a j = 0` for all `j < k`
Then `a k x = a k (mkPhase 0 0 (arnoldH 0 0 x) 0 0 0)` for all `x : Phase`. -/
private theorem leading_term_eq_func_of_H0
    {a g : ℕ → Phase → ℝ} {k : ℕ}
    (ha_cd : ∀ n, ContDiff ℝ ⊤ (a n))
    (hg_cd : ∀ n, ContDiff ℝ ⊤ (g n))
    (ha_an : AnalyticOnNhd ℝ (a k) Set.univ)
    (ha_per : ∀ n, IsAnglePeriodic (a n))
    (hg_per : ∀ n, IsAnglePeriodic (g n))
    (ha0 : ∀ x, L0 (a 0) x = 0)
    (ha_rec : ∀ n x, L0 (a (n + 1)) x + LA (a n) x = 0)
    (hg0 : ∀ x, L0 (g 0) x = 0)
    (hg_rec : ∀ n x, L0 (g (n + 1)) x + LA (g n) x + LB (a n) x = 0)
    (ha_vanish : ∀ j < k, ∀ x, a j x = 0) :
    ∀ x : Phase, a k x = a k (mkPhase 0 0 (arnoldH 0 0 x) 0 0 0) := by
  have hkill_mode : ∀ (f : Phase → ℝ), ContDiff ℝ ⊤ f →
      ∀ (k₁ k₂ k₃ : ℤ), (k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0) →
      (∀ (I₁ I₂ I₃ : ℝ),
        ((k₁ : ℂ) * (I₁ : ℂ) + (k₂ : ℂ) * (I₂ : ℂ) + (k₃ : ℂ)) *
          fcoeff3 (fun x => (f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ = 0) →
      ∀ (I₁ I₂ I₃ : ℝ), fcoeff3 (fun x => (f x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ = 0 := by
    intro f hf k₁ k₂ k₃ hk hmul I₁ I₂ I₃
    rcases hk with hk1 | hk2 | hk3
    · have hc : Continuous (fun I₁' => fcoeff3 (fun x => (f x : ℂ)) I₁' I₂ I₃ k₁ k₂ k₃) := by
        simpa only [Function.comp_def, id_eq] using
          (contDiff_one_fcoeff3 hf k₁ k₂ k₃).continuous.comp
            (continuous_id.prodMk ((continuous_const (y := I₂)).prodMk (continuous_const (y := I₃))))
      exact eq_zero_of_mul_linear_eq_zero hc (Int.cast_ne_zero.mpr hk1)
        (fun x => by
          have h := hmul x I₂ I₃
          have heq : ((k₁ : ℝ) : ℂ) * (x : ℂ) + (((k₂ : ℝ) * I₂ + (k₃ : ℝ) : ℝ) : ℂ) =
              (k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (I₂ : ℂ) + (k₃ : ℂ) := by push_cast; ring
          rwa [heq]) I₁
    · have hc : Continuous (fun I₂' => fcoeff3 (fun x => (f x : ℂ)) I₁ I₂' I₃ k₁ k₂ k₃) := by
        simpa only [Function.comp_def, id_eq] using
          (contDiff_one_fcoeff3 hf k₁ k₂ k₃).continuous.comp
            ((continuous_const (y := I₁)).prodMk (continuous_id.prodMk (continuous_const (y := I₃))))
      exact eq_zero_of_mul_linear_eq_zero hc (Int.cast_ne_zero.mpr hk2)
        (fun x => by
          have h := hmul I₁ x I₃
          have heq : ((k₂ : ℝ) : ℂ) * (x : ℂ) + (((k₁ : ℝ) * I₁ + (k₃ : ℝ) : ℝ) : ℂ) =
              (k₁ : ℂ) * (I₁ : ℂ) + (k₂ : ℂ) * (x : ℂ) + (k₃ : ℂ) := by push_cast; ring
          rwa [heq]) I₂
    · by_cases hk1 : k₁ ≠ 0
      · have hc : Continuous (fun I₁' => fcoeff3 (fun x => (f x : ℂ)) I₁' I₂ I₃ k₁ k₂ k₃) := by
          simpa only [Function.comp_def, id_eq] using
            (contDiff_one_fcoeff3 hf k₁ k₂ k₃).continuous.comp
              (continuous_id.prodMk ((continuous_const (y := I₂)).prodMk (continuous_const (y := I₃))))
        exact eq_zero_of_mul_linear_eq_zero hc (Int.cast_ne_zero.mpr hk1)
          (fun x => by
            have h := hmul x I₂ I₃
            have heq : ((k₁ : ℝ) : ℂ) * (x : ℂ) + (((k₂ : ℝ) * I₂ + (k₃ : ℝ) : ℝ) : ℂ) =
                (k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (I₂ : ℂ) + (k₃ : ℂ) := by push_cast; ring
            rwa [heq]) I₁
      · by_cases hk2 : k₂ ≠ 0
        · have hc : Continuous (fun I₂' => fcoeff3 (fun x => (f x : ℂ)) I₁ I₂' I₃ k₁ k₂ k₃) := by
            simpa only [Function.comp_def, id_eq] using
              (contDiff_one_fcoeff3 hf k₁ k₂ k₃).continuous.comp
                ((continuous_const (y := I₁)).prodMk (continuous_id.prodMk (continuous_const (y := I₃))))
          exact eq_zero_of_mul_linear_eq_zero hc (Int.cast_ne_zero.mpr hk2)
            (fun x => by
              have h := hmul I₁ x I₃
              have heq : ((k₂ : ℝ) : ℂ) * (x : ℂ) + (((k₁ : ℝ) * I₁ + (k₃ : ℝ) : ℝ) : ℂ) =
                  (k₁ : ℂ) * (I₁ : ℂ) + (k₂ : ℂ) * (x : ℂ) + (k₃ : ℂ) := by push_cast; ring
              rwa [heq]) I₂
        · push_neg at hk1 hk2
          subst hk1; subst hk2
          have h := hmul I₁ I₂ I₃
          simp only [Int.cast_zero, zero_mul, zero_add] at h
          exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hk3)
  -- Helper: fcoeff3 of ha_rec
  have ha_rec_fc : ∀ n (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ),
      fcoeff3 (fun x => (L0 (a (n + 1)) x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ +
      fcoeff3 (fun x => (LA (a n) x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ = 0 := by
    intro n I₁ I₂ I₃ k₁ k₂ k₃
    have hc1 : Continuous (fun x => (L0 (a (n + 1)) x : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_L0 (ha_cd (n + 1)))
    have hc2 : Continuous (fun x => (LA (a n) x : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_LA (ha_cd n))
    rw [← fcoeff3_add hc1 hc2]
    have hpt : (fun x => (L0 (a (n + 1)) x : ℂ) + (LA (a n) x : ℂ)) = fun _ => 0 := by
      ext x; rw [← Complex.ofReal_add, ha_rec n x, Complex.ofReal_zero]
    rw [hpt]; simp [fcoeff3, fcoeff_zero_fun]
  -- Helper: fcoeff3 of hg_rec
  have hg_rec_fc : ∀ n (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ),
      fcoeff3 (fun x => (L0 (g (n + 1)) x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ +
      fcoeff3 (fun x => (LA (g n) x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ +
      fcoeff3 (fun x => (LB (a n) x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ = 0 := by
    intro n I₁ I₂ I₃ k₁ k₂ k₃
    have hc1 : Continuous (fun x => (L0 (g (n + 1)) x : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_L0 (hg_cd (n + 1)))
    have hc2 : Continuous (fun x => (LA (g n) x : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_LA (hg_cd n))
    have hc3 : Continuous (fun x => (LB (a n) x : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_LB (ha_cd n))
    rw [← fcoeff3_add hc1 hc2, ← fcoeff3_add (hc1.fun_add hc2) hc3]
    have hpt : (fun x => (L0 (g (n + 1)) x : ℂ) + (LA (g n) x : ℂ) + (LB (a n) x : ℂ)) = fun _ => 0 := by
      ext x; rw [← Complex.ofReal_add, ← Complex.ofReal_add, hg_rec n x, Complex.ofReal_zero]
    rw [hpt]; simp [fcoeff3, fcoeff_zero_fun]
  -- Step 1: Every a n has vanishing (k₁, k₂, k₃) mode whenever k₁ ≠ 0 ∨ k₃ ≠ 0
  have ha_mode13 : ∀ n (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ), (k₁ ≠ 0 ∨ k₃ ≠ 0) →
      fcoeff3 (fun x => (a n x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ = 0 := by
    intro n
    induction n with
    | zero =>
      intro I₁ I₂ I₃ k₁ k₂ k₃ hk
      apply hkill_mode (a 0) (ha_cd 0) k₁ k₂ k₃ (hk.elim Or.inl (Or.inr ∘ Or.inr))
      intro I₁' I₂' I₃'
      have h := fcoeff3_L0 (ha_cd 0) (ha_per 0) I₁' I₂' I₃' k₁ k₂ k₃
      have h0 : fcoeff3 (fun x => (L0 (a 0) x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃ = 0 := by
        simp [fcoeff3, ha0, fcoeff_zero_fun]
      rw [h0] at h
      have h1 : Complex.I * (((k₁ : ℂ) * (I₁' : ℂ) + (k₂ : ℂ) * (I₂' : ℂ) + (k₃ : ℂ)) *
          fcoeff3 (fun x => (a 0 x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    | succ n ih =>
      intro I₁ I₂ I₃ k₁ k₂ k₃ hk
      apply hkill_mode (a (n + 1)) (ha_cd (n + 1)) k₁ k₂ k₃ (hk.elim Or.inl (Or.inr ∘ Or.inr))
      intro I₁' I₂' I₃'
      have hL0 := fcoeff3_L0 (ha_cd (n + 1)) (ha_per (n + 1)) I₁' I₂' I₃' k₁ k₂ k₃
      have hLA := fcoeff3_LA (ha_cd n) I₁' I₂' I₃' k₁ k₂ k₃
      have hLA0 : fcoeff3 (fun x => (LA (a n) x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃ = 0 := by
        rw [hLA]
        have h1 : (fun t => fcoeff3 (fun x => (a n x : ℂ)) I₁' t I₃' k₁ (k₂ - 1) k₃) = fun _ => 0 :=
          funext fun t => ih I₁' t I₃' k₁ (k₂ - 1) k₃ hk
        have h2 : (fun t => fcoeff3 (fun x => (a n x : ℂ)) I₁' t I₃' k₁ (k₂ + 1) k₃) = fun _ => 0 :=
          funext fun t => ih I₁' t I₃' k₁ (k₂ + 1) k₃ hk
        rw [h1, h2]; simp
      have hsum := ha_rec_fc n I₁' I₂' I₃' k₁ k₂ k₃
      rw [hL0, hLA0, add_zero] at hsum
      have h1 : Complex.I * (((k₁ : ℂ) * (I₁' : ℂ) + (k₂ : ℂ) * (I₂' : ℂ) + (k₃ : ℂ)) *
          fcoeff3 (fun x => (a (n + 1) x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃) = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  -- Hence every a n is independent of (θ₁, θ₃)!
  have ha_indep13 : ∀ n (I₁ I₂ I₃ θ₁ θ₂ θ₃ : ℝ),
      a n (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) = a n (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := fun n =>
    indep_theta13_of_fcoeff3_eq_zero (ha_cd n) (ha_per n) (ha_mode13 n)
  -- And for any n, fcoeff3 (a n) I₁ I₂ I₃ 0 r 0 = fcoeff (θ₂ ↦ a n (I₁,I₂,I₃,0,θ₂,0)) r!
  have ha_fc3_eq : ∀ n (I₁ I₂ I₃ : ℝ) (r : ℤ),
      fcoeff3 (fun x => (a n x : ℂ)) I₁ I₂ I₃ 0 r 0 =
        fcoeff (fun θ₂ => (a n (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) r := by
    intro n I₁ I₂ I₃ r
    unfold fcoeff3
    simp_rw [ha_indep13 n, fcoeff_const]
    simp
  -- Step 2: For all m, a (k + m) has vanishing θ₂-mode r whenever r > m (as ℤ)
  have ha_band : ∀ (m : ℕ) (I₁ I₂ I₃ : ℝ) (r : ℤ), (m : ℤ) < r →
      fcoeff3 (fun x => (a (k + m) x : ℂ)) I₁ I₂ I₃ 0 r 0 = 0 := by
    intro m
    induction m with
    | zero =>
      intro I₁ I₂ I₃ r hr
      apply hkill_mode (a k) (ha_cd k) 0 r 0 (Or.inr (Or.inl (by omega)))
      intro I₁' I₂' I₃'
      cases k with
      | zero =>
        have h := fcoeff3_L0 (ha_cd 0) (ha_per 0) I₁' I₂' I₃' 0 r 0
        have h0 : fcoeff3 (fun x => (L0 (a 0) x : ℂ)) I₁' I₂' I₃' 0 r 0 = 0 := by
          simp [fcoeff3, ha0, fcoeff_zero_fun]
        rw [h0] at h
        have h1 : Complex.I * (((0 : ℂ) * (I₁' : ℂ) + (r : ℂ) * (I₂' : ℂ) + (0 : ℂ)) *
            fcoeff3 (fun x => (a 0 x : ℂ)) I₁' I₂' I₃' 0 r 0) = 0 := by
          simpa using h.symm
        simpa using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
      | succ k' =>
        have hsum := ha_rec_fc k' I₁' I₂' I₃' 0 r 0
        have hL0 := fcoeff3_L0 (ha_cd (k' + 1)) (ha_per (k' + 1)) I₁' I₂' I₃' 0 r 0
        have hLA0 : fcoeff3 (fun x => (LA (a k') x : ℂ)) I₁' I₂' I₃' 0 r 0 = 0 := by
          have hk' : a k' = fun _ => 0 := funext (ha_vanish k' (Nat.lt_succ_self k'))
          have : LA (a k') = fun _ => 0 := by ext x; simp [LA, hk', pderiv]
          simp [fcoeff3, this, fcoeff_zero_fun]
        rw [hL0, hLA0, add_zero] at hsum
        have h1 : Complex.I * (((0 : ℂ) * (I₁' : ℂ) + (r : ℂ) * (I₂' : ℂ) + (0 : ℂ)) *
            fcoeff3 (fun x => (a (k' + 1) x : ℂ)) I₁' I₂' I₃' 0 r 0) = 0 := by
          simpa using hsum
        simpa using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    | succ m ih =>
      intro I₁ I₂ I₃ r hr
      apply hkill_mode (a (k + (m + 1))) (ha_cd (k + (m + 1))) 0 r 0 (Or.inr (Or.inl (by omega)))
      intro I₁' I₂' I₃'
      have hsum := ha_rec_fc (k + m) I₁' I₂' I₃' 0 r 0
      have hL0 := fcoeff3_L0 (ha_cd (k + m + 1)) (ha_per (k + m + 1)) I₁' I₂' I₃' 0 r 0
      have hLA := fcoeff3_LA (ha_cd (k + m)) I₁' I₂' I₃' 0 r 0
      have hLA0 : fcoeff3 (fun x => (LA (a (k + m)) x : ℂ)) I₁' I₂' I₃' 0 r 0 = 0 := by
        rw [hLA]
        have h1 : (fun t => fcoeff3 (fun x => (a (k + m) x : ℂ)) I₁' t I₃' 0 (r - 1) 0) = fun _ => 0 :=
          funext fun t => ih I₁' t I₃' (r - 1) (by omega)
        have h2 : (fun t => fcoeff3 (fun x => (a (k + m) x : ℂ)) I₁' t I₃' 0 (r + 1) 0) = fun _ => 0 :=
          funext fun t => ih I₁' t I₃' (r + 1) (by omega)
        rw [h1, h2]; simp
      rw [hL0, hLA0, add_zero] at hsum
      have h1 : Complex.I * (((0 : ℂ) * (I₁' : ℂ) + (r : ℂ) * (I₂' : ℂ) + (0 : ℂ)) *
          fcoeff3 (fun x => (a (k + m + 1) x : ℂ)) I₁' I₂' I₃' 0 r 0) = 0 := by
        simpa using hsum
      simpa [Nat.add_assoc] using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  -- Also a k is independent of θ₂! (Same proof for r ≠ 0!)
  have hak_indep2 : ∀ (I₁ I₂ I₃ θ₂ : ℝ),
      a k (mkPhase I₁ I₂ I₃ 0 θ₂ 0) = a k (mkPhase I₁ I₂ I₃ 0 0 0) := by
    apply indep_theta2_of_fcoeff_eq_zero (ha_cd k) (ha_per k)
    intro I₁ I₂ I₃ r hr
    rw [← ha_fc3_eq k I₁ I₂ I₃ r]
    apply hkill_mode (a k) (ha_cd k) 0 r 0 (Or.inr (Or.inl hr))
    intro I₁' I₂' I₃'
    cases k with
    | zero =>
      have h := fcoeff3_L0 (ha_cd 0) (ha_per 0) I₁' I₂' I₃' 0 r 0
      have h0 : fcoeff3 (fun x => (L0 (a 0) x : ℂ)) I₁' I₂' I₃' 0 r 0 = 0 := by
        simp [fcoeff3, ha0, fcoeff_zero_fun]
      rw [h0] at h
      have h1 : Complex.I * (((0 : ℂ) * (I₁' : ℂ) + (r : ℂ) * (I₂' : ℂ) + (0 : ℂ)) *
          fcoeff3 (fun x => (a 0 x : ℂ)) I₁' I₂' I₃' 0 r 0) = 0 := by simpa using h.symm
      simpa using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    | succ k' =>
      have hsum := ha_rec_fc k' I₁' I₂' I₃' 0 r 0
      have hL0 := fcoeff3_L0 (ha_cd (k' + 1)) (ha_per (k' + 1)) I₁' I₂' I₃' 0 r 0
      have hLA0 : fcoeff3 (fun x => (LA (a k') x : ℂ)) I₁' I₂' I₃' 0 r 0 = 0 := by
        have hk' : a k' = fun _ => 0 := funext (ha_vanish k' (Nat.lt_succ_self k'))
        have : LA (a k') = fun _ => 0 := by ext x; simp [LA, hk', pderiv]
        simp [fcoeff3, this, fcoeff_zero_fun]
      rw [hL0, hLA0, add_zero] at hsum
      have h1 : Complex.I * (((0 : ℂ) * (I₁' : ℂ) + (r : ℂ) * (I₂' : ℂ) + (0 : ℂ)) *
          fcoeff3 (fun x => (a (k' + 1) x : ℂ)) I₁' I₂' I₃' 0 r 0) = 0 := by simpa using hsum
      simpa using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  -- Step 3: For n ≤ k and (k₁, k₃) ∈ {(0, 1), (1, 0)}, all modes of g n vanish!
  have hg_vanish_le : ∀ n ≤ k, ∀ (I₁ I₂ I₃ : ℝ) (k₁ k₂ k₃ : ℤ), (k₁ ≠ 0 ∨ k₃ ≠ 0) →
      fcoeff3 (fun x => (g n x : ℂ)) I₁ I₂ I₃ k₁ k₂ k₃ = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ I₁ I₂ I₃ k₁ k₂ k₃ hk
      apply hkill_mode (g 0) (hg_cd 0) k₁ k₂ k₃ (hk.elim Or.inl (Or.inr ∘ Or.inr))
      intro I₁' I₂' I₃'
      have h := fcoeff3_L0 (hg_cd 0) (hg_per 0) I₁' I₂' I₃' k₁ k₂ k₃
      have h0 : fcoeff3 (fun x => (L0 (g 0) x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃ = 0 := by
        simp [fcoeff3, hg0, fcoeff_zero_fun]
      rw [h0] at h
      have h1 : Complex.I * (((k₁ : ℂ) * (I₁' : ℂ) + (k₂ : ℂ) * (I₂' : ℂ) + (k₃ : ℂ)) *
          fcoeff3 (fun x => (g 0 x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    | succ n ih =>
      intro hn I₁ I₂ I₃ k₁ k₂ k₃ hk
      apply hkill_mode (g (n + 1)) (hg_cd (n + 1)) k₁ k₂ k₃ (hk.elim Or.inl (Or.inr ∘ Or.inr))
      intro I₁' I₂' I₃'
      have hsum := hg_rec_fc n I₁' I₂' I₃' k₁ k₂ k₃
      have hL0 := fcoeff3_L0 (hg_cd (n + 1)) (hg_per (n + 1)) I₁' I₂' I₃' k₁ k₂ k₃
      have hLA := fcoeff3_LA (hg_cd n) I₁' I₂' I₃' k₁ k₂ k₃
      have hLA0 : fcoeff3 (fun x => (LA (g n) x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃ = 0 := by
        rw [hLA]
        have h1 : (fun t => fcoeff3 (fun x => (g n x : ℂ)) I₁' t I₃' k₁ (k₂ - 1) k₃) = fun _ => 0 :=
          funext fun t => ih (by omega) I₁' t I₃' k₁ (k₂ - 1) k₃ hk
        have h2 : (fun t => fcoeff3 (fun x => (g n x : ℂ)) I₁' t I₃' k₁ (k₂ + 1) k₃) = fun _ => 0 :=
          funext fun t => ih (by omega) I₁' t I₃' k₁ (k₂ + 1) k₃ hk
        rw [h1, h2]; simp
      have hLB0 : fcoeff3 (fun x => (LB (a n) x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃ = 0 := by
        have han : a n = fun _ => 0 := funext (ha_vanish n (by omega))
        have : LB (a n) = fun _ => 0 := by ext x; simp [LB, han, pderiv]
        simp [fcoeff3, this, fcoeff_zero_fun]
      rw [hL0, hLA0, hLB0, add_zero, add_zero] at hsum
      have h1 : Complex.I * (((k₁ : ℂ) * (I₁' : ℂ) + (k₂ : ℂ) * (I₂' : ℂ) + (k₃ : ℂ)) *
          fcoeff3 (fun x => (g (n + 1) x : ℂ)) I₁' I₂' I₃' k₁ k₂ k₃) = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  -- Step 4: Band limit for g (k + m) on modes (0, r, 1) and (1, r, 0): vanishes for r > m!
  have hg_band_mode3 : ∀ (m : ℕ) (I₁ I₂ I₃ : ℝ) (r : ℤ), (m : ℤ) < r →
      fcoeff3 (fun x => (g (k + m) x : ℂ)) I₁ I₂ I₃ 0 r 1 = 0 := by
    intro m
    induction m with
    | zero =>
      intro I₁ I₂ I₃ r _
      exact hg_vanish_le k le_rfl I₁ I₂ I₃ 0 r 1 (Or.inr one_ne_zero)
    | succ m ih =>
      intro I₁ I₂ I₃ r hr
      apply hkill_mode (g (k + (m + 1))) (hg_cd (k + (m + 1))) 0 r 1 (Or.inr (Or.inr one_ne_zero))
      intro I₁' I₂' I₃'
      have hsum := hg_rec_fc (k + m) I₁' I₂' I₃' 0 r 1
      have hL0 := fcoeff3_L0 (hg_cd (k + m + 1)) (hg_per (k + m + 1)) I₁' I₂' I₃' 0 r 1
      have hLA0 : fcoeff3 (fun x => (LA (g (k + m)) x : ℂ)) I₁' I₂' I₃' 0 r 1 = 0 := by
        rw [fcoeff3_LA (hg_cd (k + m))]
        have h1 : (fun t => fcoeff3 (fun x => (g (k + m) x : ℂ)) I₁' t I₃' 0 (r - 1) 1) = fun _ => 0 :=
          funext fun t => ih I₁' t I₃' (r - 1) (by omega)
        have h2 : (fun t => fcoeff3 (fun x => (g (k + m) x : ℂ)) I₁' t I₃' 0 (r + 1) 1) = fun _ => 0 :=
          funext fun t => ih I₁' t I₃' (r + 1) (by omega)
        rw [h1, h2]; simp
      have hLB0 : fcoeff3 (fun x => (LB (a (k + m)) x : ℂ)) I₁' I₂' I₃' 0 r 1 = 0 := by
        rw [fcoeff3_LB_mode3 (ha_cd (k + m)) (ha_indep13 (k + m))]
        have hdp : ∀ (s : ℤ), (m : ℤ) < s →
            fcoeff (fun θ₂ => (pderiv (a (k + m)) 1 (mkPhase I₁' I₂' I₃' 0 θ₂ 0) : ℂ)) s = 0 ∧
            fcoeff (fun θ₂ => (pderiv (a (k + m)) 2 (mkPhase I₁' I₂' I₃' 0 θ₂ 0) : ℂ)) s = 0 := by
          intro s hs
          have h12 := fcoeff_pderiv_of_indep (ha_cd (k + m)) I₁' I₂' I₃' s
          refine ⟨?_, ?_⟩
          · rw [← h12.2.1]
            have hz : (fun t => fcoeff (fun θ₂ => (a (k + m) (mkPhase I₁' t I₃' 0 θ₂ 0) : ℂ)) s) = fun _ => 0 :=
              funext fun t => by rw [← ha_fc3_eq]; exact ha_band m I₁' t I₃' s hs
            rw [hz]; simp
          · rw [← h12.2.2]
            have hz : (fun t => fcoeff (fun θ₂ => (a (k + m) (mkPhase I₁' I₂' t 0 θ₂ 0) : ℂ)) s) = fun _ => 0 :=
              funext fun t => by rw [← ha_fc3_eq]; exact ha_band m I₁' I₂' t s hs
            rw [hz]; simp
        have hrm1 := hdp (r - 1) (by omega)
        have hrr := hdp r (by omega)
        have hrp1 := hdp (r + 1) (by omega)
        rw [hrm1.1, hrp1.1, hrr.2, hrm1.2, hrp1.2]; ring
      rw [hL0, hLA0, hLB0, add_zero, add_zero] at hsum
      have h1 : Complex.I * (((0 : ℂ) * (I₁' : ℂ) + (r : ℂ) * (I₂' : ℂ) + (1 : ℂ)) *
          fcoeff3 (fun x => (g (k + m + 1) x : ℂ)) I₁' I₂' I₃' 0 r 1) = 0 := by linear_combination hsum
      simpa [Nat.add_assoc] using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  have hg_band_mode1 : ∀ (m : ℕ) (I₁ I₂ I₃ : ℝ) (r : ℤ), (m : ℤ) < r →
      fcoeff3 (fun x => (g (k + m) x : ℂ)) I₁ I₂ I₃ 1 r 0 = 0 := by
    intro m
    induction m with
    | zero =>
      intro I₁ I₂ I₃ r _
      exact hg_vanish_le k le_rfl I₁ I₂ I₃ 1 r 0 (Or.inl one_ne_zero)
    | succ m ih =>
      intro I₁ I₂ I₃ r hr
      apply hkill_mode (g (k + (m + 1))) (hg_cd (k + (m + 1))) 1 r 0 (Or.inl one_ne_zero)
      intro I₁' I₂' I₃'
      have hsum := hg_rec_fc (k + m) I₁' I₂' I₃' 1 r 0
      have hL0 := fcoeff3_L0 (hg_cd (k + m + 1)) (hg_per (k + m + 1)) I₁' I₂' I₃' 1 r 0
      have hLA0 : fcoeff3 (fun x => (LA (g (k + m)) x : ℂ)) I₁' I₂' I₃' 1 r 0 = 0 := by
        rw [fcoeff3_LA (hg_cd (k + m))]
        have h1 : (fun t => fcoeff3 (fun x => (g (k + m) x : ℂ)) I₁' t I₃' 1 (r - 1) 0) = fun _ => 0 :=
          funext fun t => ih I₁' t I₃' (r - 1) (by omega)
        have h2 : (fun t => fcoeff3 (fun x => (g (k + m) x : ℂ)) I₁' t I₃' 1 (r + 1) 0) = fun _ => 0 :=
          funext fun t => ih I₁' t I₃' (r + 1) (by omega)
        rw [h1, h2]; simp
      have hLB0 : fcoeff3 (fun x => (LB (a (k + m)) x : ℂ)) I₁' I₂' I₃' 1 r 0 = 0 := by
        rw [fcoeff3_LB_mode1 (ha_cd (k + m)) (ha_indep13 (k + m))]
        have hdp : ∀ (s : ℤ), (m : ℤ) < s →
            fcoeff (fun θ₂ => (pderiv (a (k + m)) 1 (mkPhase I₁' I₂' I₃' 0 θ₂ 0) : ℂ)) s = 0 ∧
            fcoeff (fun θ₂ => (pderiv (a (k + m)) 0 (mkPhase I₁' I₂' I₃' 0 θ₂ 0) : ℂ)) s = 0 := by
          intro s hs
          have h12 := fcoeff_pderiv_of_indep (ha_cd (k + m)) I₁' I₂' I₃' s
          refine ⟨?_, ?_⟩
          · rw [← h12.2.1]
            have hz : (fun t => fcoeff (fun θ₂ => (a (k + m) (mkPhase I₁' t I₃' 0 θ₂ 0) : ℂ)) s) = fun _ => 0 :=
              funext fun t => by rw [← ha_fc3_eq]; exact ha_band m I₁' t I₃' s hs
            rw [hz]; simp
          · rw [← h12.1]
            have hz : (fun t => fcoeff (fun θ₂ => (a (k + m) (mkPhase t I₂' I₃' 0 θ₂ 0) : ℂ)) s) = fun _ => 0 :=
              funext fun t => by rw [← ha_fc3_eq]; exact ha_band m t I₂' I₃' s hs
            rw [hz]; simp
        have hrm1 := hdp (r - 1) (by omega)
        have hrr := hdp r (by omega)
        have hrp1 := hdp (r + 1) (by omega)
        rw [hrm1.1, hrp1.1, hrr.2, hrm1.2, hrp1.2]; ring
      rw [hL0, hLA0, hLB0, add_zero, add_zero] at hsum
      have h1 : Complex.I * (((1 : ℂ) * (I₁' : ℂ) + (r : ℂ) * (I₂' : ℂ) + (0 : ℂ)) *
          fcoeff3 (fun x => (g (k + m + 1) x : ℂ)) I₁' I₂' I₃' 1 r 0) = 0 := by linear_combination hsum
      simpa [Nat.add_assoc] using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  -- Step 5: Top-mode recurrence for v m (I₁, I₂, I₃) = fcoeff3 (a (k + m)) I₁ I₂ I₃ 0 m 0
  let v : ℕ → ℝ → ℝ → ℝ → ℂ := fun m I₁ I₂ I₃ =>
    fcoeff3 (fun x => (a (k + m) x : ℂ)) I₁ I₂ I₃ 0 (m : ℤ) 0
  have hv_rec : ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ I₃ : ℝ),
      ((m : ℂ) * (I₂ : ℂ)) * v m I₁ I₂ I₃ +
        (1 / 2 : ℂ) * deriv (fun t => v (m - 1) I₁ t I₃) I₂ = 0 := by
    intro m hm I₁ I₂ I₃
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hsum := ha_rec_fc (k + m') I₁ I₂ I₃ 0 (m' + 1 : ℕ) 0
    have hL0 := fcoeff3_L0 (ha_cd (k + m' + 1)) (ha_per (k + m' + 1)) I₁ I₂ I₃ 0 (m' + 1 : ℕ) 0
    have hLA := fcoeff3_LA (ha_cd (k + m')) I₁ I₂ I₃ 0 (m' + 1 : ℕ) 0
    have hplus : (fun t => fcoeff3 (fun x => (a (k + m') x : ℂ)) I₁ t I₃ 0
        (((m' + 1 : ℕ) : ℤ) + 1) 0) = fun _ => 0 :=
      funext fun t => ha_band m' I₁ t I₃ _ (by omega)
    rw [hL0, hLA, hplus] at hsum
    simp only [Int.cast_zero, zero_mul, zero_add, add_zero, deriv_const, sub_zero,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hsum
    have hI : Complex.I * ((((m' + 1 : ℕ) : ℂ) * (I₂ : ℂ)) * v (m' + 1) I₁ I₂ I₃ +
        (1 / 2 : ℂ) * deriv (fun t => v m' I₁ t I₃) I₂) = 0 := by
      simp only [v, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one] at hsum ⊢
      linear_combination hsum
    exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  -- Step 6: Apply Universal Pole Lemma to mode (0, m, 1) (ω = 1) → ∂_{I₂} a_k = I₂ ∂_{I₃} a_k!
  have hrel23 : ∀ (I₁ I₂ I₃ : ℝ),
      pderiv (a k) 1 (mkPhase I₁ I₂ I₃ 0 0 0) =
        I₂ * pderiv (a k) 2 (mkPhase I₁ I₂ I₃ 0 0 0) := by
    intro I₁ I₂_target I₃
    -- Define g23(I₂) = I₂ * ∂_{I₃} a_k(I₁, I₂, I₃, 0, 0, 0) - ∂_{I₂} a_k(I₁, I₂, I₃, 0, 0, 0)
    let w3 : ℕ → ℝ → ℂ := fun j I₂ =>
      fcoeff3 (fun x => (pderiv (a (k + j)) 2 x : ℂ)) I₁ I₂ I₃ 0 (j : ℤ) 0 +
      2 * ((j + 1 : ℕ) : ℂ) * v (j + 1) I₁ I₂ I₃
    let c3 : ℕ → ℝ → ℂ := fun m I₂ =>
      fcoeff3 (fun x => (g (k + m) x : ℂ)) I₁ I₂ I₃ 0 (m : ℤ) 1 +
      (Complex.I / 2) * (m : ℂ) * v m I₁ I₂ I₃
    have hw3_diff : ∀ j, ContDiff ℝ 1 (w3 j) := fun j =>
      (contDiff_one_fcoeff3_I2 (contDiff_pderiv (ha_cd (k + j)) 2) I₁ I₃ 0 (j : ℤ) 0).add
        (contDiff_const.mul (contDiff_one_fcoeff3_I2 (ha_cd (k + (j + 1))) I₁ I₃ 0 ((j + 1 : ℕ) : ℤ) 0))
    have hc3_diff : ∀ m, ContDiff ℝ 1 (c3 m) := fun m =>
      (contDiff_one_fcoeff3_I2 (hg_cd (k + m)) I₁ I₃ 0 (m : ℤ) 1).add
        (contDiff_const.mul (contDiff_one_fcoeff3_I2 (ha_cd (k + m)) I₁ I₃ 0 (m : ℤ) 0))
    have hw3_rec : ∀ j : ℕ, 1 ≤ j → ∀ I₂ : ℝ,
        ((j : ℂ) * (I₂ : ℂ)) * w3 j I₂ + (1 / 2 : ℂ) * deriv (w3 (j - 1)) I₂ = 0 := by
      intro j hj I₂
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      -- Derivative of w3 j' in I₂
      have hd1 : HasDerivAt (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 2 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0)
          (deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 2 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂) I₂ :=
        ((contDiff_one_fcoeff3_I2 (contDiff_pderiv (ha_cd (k + j')) 2) I₁ I₃ 0 (j' : ℤ) 0).differentiable (by norm_num) I₂).hasDerivAt
      have hd2 : HasDerivAt (fun t => 2 * ((j' + 1 : ℕ) : ℂ) * v (j' + 1) I₁ t I₃)
          (2 * ((j' + 1 : ℕ) : ℂ) * deriv (fun t => v (j' + 1) I₁ t I₃) I₂) I₂ :=
        (((contDiff_one_fcoeff3_I2 (ha_cd (k + (j' + 1))) I₁ I₃ 0 ((j' + 1 : ℕ) : ℤ) 0).differentiable (by norm_num) I₂).hasDerivAt).const_mul _
      have hdw : deriv (w3 j') I₂ =
          deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 2 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂ +
          2 * ((j' + 1 : ℕ) : ℂ) * deriv (fun t => v (j' + 1) I₁ t I₃) I₂ := (hd1.add hd2).deriv
      -- Differentiate hv_rec (j'+1) with respect to I₃!
      have hrec_I3 : ((j' + 1 : ℕ) : ℂ) * (I₂ : ℂ) *
            fcoeff3 (fun x => (pderiv (a (k + (j' + 1))) 2 x : ℂ)) I₁ I₂ I₃ 0 ((j' + 1 : ℕ) : ℤ) 0 +
          (1 / 2 : ℂ) * deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 2 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂ = 0 := by
        -- Differentiate (j'+1)*I₂ * v (j'+1) I₁ I₂ s + (1/2) * deriv (v j' I₁ · s) I₂ = 0 at s = I₃!
        have hzero_s : ∀ s : ℝ, ((j' + 1 : ℕ) : ℂ) * (I₂ : ℂ) * v (j' + 1) I₁ I₂ s +
            (1 / 2 : ℂ) * fcoeff3 (fun x => (pderiv (a (k + j')) 1 x : ℂ)) I₁ I₂ s 0 (j' : ℤ) 0 = 0 := by
          intro s
          have h := hv_rec (j' + 1) (Nat.succ_le_succ (Nat.zero_le j')) I₁ I₂ s
          rw [Nat.add_sub_cancel, deriv_fcoeff3_I2 (ha_cd (k + j'))] at h
          exact h
        have hdp1 : HasDerivAt (fun s => v (j' + 1) I₁ I₂ s)
            (fcoeff3 (fun x => (pderiv (a (k + (j' + 1))) 2 x : ℂ)) I₁ I₂ I₃ 0 ((j' + 1 : ℕ) : ℤ) 0) I₃ := by
          have heq1 : (fun s => v (j' + 1) I₁ I₂ s) =
              fun s => fcoeff (fun θ₂ => (a (k + (j' + 1)) (mkPhase I₁ I₂ s 0 θ₂ 0) : ℂ)) ((j' + 1 : ℕ) : ℤ) :=
            funext fun s => ha_fc3_eq (k + (j' + 1)) I₁ I₂ s _
          have heq2 : fcoeff3 (fun x => (pderiv (a (k + (j' + 1))) 2 x : ℂ)) I₁ I₂ I₃ 0 ((j' + 1 : ℕ) : ℤ) 0 =
              fcoeff (fun θ₂ => (pderiv (a (k + (j' + 1))) 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) ((j' + 1 : ℕ) : ℤ) := by
            have hindp : ∀ θ₁ θ₂ θ₃, pderiv (a (k + (j' + 1))) 2 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) =
                pderiv (a (k + (j' + 1))) 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
              intro θ₁ θ₂ θ₃; unfold pderiv
              have h1 : (fun t => a (k + (j' + 1)) (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t)) =
                  fun t => a (k + (j' + 1)) (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t) := by
                ext t
                have u1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t = mkPhase I₁ I₂ t θ₁ θ₂ θ₃ := by
                  ext i; fin_cases i <;> simp [mkPhase, Function.update]
                have u2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t = mkPhase I₁ I₂ t 0 θ₂ 0 := by
                  ext i; fin_cases i <;> simp [mkPhase, Function.update]
                rw [u1, u2, ha_indep13]
              rw [h1]; rfl
            unfold fcoeff3; simp_rw [hindp, fcoeff_const]; simp
          rw [heq1, heq2, ← (fcoeff_pderiv_of_indep (ha_cd (k + (j' + 1))) I₁ I₂ I₃ _).2.2]
          have hcd := contDiff_one_fcoeff (F := fun s θ₂ => (a (k + (j' + 1)) (mkPhase I₁ I₂ s 0 θ₂ 0) : ℂ))
            ((Complex.ofRealCLM.contDiff.comp ((ha_cd (k + (j' + 1))).comp
              (contDiff_mkPhase))).of_le (by simp)) ((j' + 1 : ℕ) : ℤ)
          exact (hcd.differentiable (by norm_num) I₃).hasDerivAt
        have hdp2 : HasDerivAt (fun s => fcoeff3 (fun x => (pderiv (a (k + j')) 1 x : ℂ)) I₁ I₂ s 0 (j' : ℤ) 0)
            (deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 2 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂) I₃ := by
          have hindp1 : ∀ s θ₁ θ₂ θ₃, pderiv (a (k + j')) 1 (mkPhase I₁ I₂ s θ₁ θ₂ θ₃) =
              pderiv (a (k + j')) 1 (mkPhase I₁ I₂ s 0 θ₂ 0) := by
            intro s θ₁ θ₂ θ₃; unfold pderiv
            have h1 : (fun t => a (k + j') (Function.update (mkPhase I₁ I₂ s θ₁ θ₂ θ₃) 1 t)) =
                fun t => a (k + j') (Function.update (mkPhase I₁ I₂ s 0 θ₂ 0) 1 t) := by
              ext t
              have u1 : Function.update (mkPhase I₁ I₂ s θ₁ θ₂ θ₃) 1 t = mkPhase I₁ t s θ₁ θ₂ θ₃ := by
                ext i; fin_cases i <;> simp [mkPhase, Function.update]
              have u2 : Function.update (mkPhase I₁ I₂ s 0 θ₂ 0) 1 t = mkPhase I₁ t s 0 θ₂ 0 := by
                ext i; fin_cases i <;> simp [mkPhase, Function.update]
              rw [u1, u2, ha_indep13]
            rw [h1]; rfl
          have heq1 : (fun s => fcoeff3 (fun x => (pderiv (a (k + j')) 1 x : ℂ)) I₁ I₂ s 0 (j' : ℤ) 0) =
              fun s => fcoeff (fun θ₂ => (pderiv (a (k + j')) 1 (mkPhase I₁ I₂ s 0 θ₂ 0) : ℂ)) (j' : ℤ) := by
            ext s; unfold fcoeff3; simp_rw [hindp1 s, fcoeff_const]; simp
          have heq2 : deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 2 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂ =
              fcoeff (fun θ₂ => (pderiv (pderiv (a (k + j')) 1) 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (j' : ℤ) := by
            rw [deriv_fcoeff3_I2 (contDiff_pderiv (ha_cd (k + j')) 2)]
            have hcomm : ∀ x, pderiv (pderiv (a (k + j')) 2) 1 x = pderiv (pderiv (a (k + j')) 1) 2 x :=
              fun x => pderiv_comm (ha_cd (k + j'))
            simp_rw [hcomm]
            have hindp12 : ∀ θ₁ θ₂ θ₃, pderiv (pderiv (a (k + j')) 1) 2 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) =
                pderiv (pderiv (a (k + j')) 1) 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
              intro θ₁ θ₂ θ₃
              show deriv (fun t => pderiv (a (k + j')) 1 (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t)) _ =
                deriv (fun t => pderiv (a (k + j')) 1 (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t)) _
              have h1 : ∀ t, pderiv (a (k + j')) 1 (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t) =
                  pderiv (a (k + j')) 1 (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t) := fun t => by
                have u1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t = mkPhase I₁ I₂ t θ₁ θ₂ θ₃ := by
                  ext i; fin_cases i <;> simp [mkPhase, Function.update]
                have u2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t = mkPhase I₁ I₂ t 0 θ₂ 0 := by
                  ext i; fin_cases i <;> simp [mkPhase, Function.update]
                rw [u1, u2, hindp1 t]
              simp_rw [h1]; rfl
            unfold fcoeff3; simp_rw [hindp12, fcoeff_const]; simp
          rw [heq1, heq2, ← (fcoeff_pderiv_of_indep (contDiff_pderiv (ha_cd (k + j')) 1) I₁ I₂ I₃ _).2.2]
          have hcd := contDiff_one_fcoeff (F := fun s θ₂ => (pderiv (a (k + j')) 1 (mkPhase I₁ I₂ s 0 θ₂ 0) : ℂ))
            ((Complex.ofRealCLM.contDiff.comp ((contDiff_pderiv (ha_cd (k + j')) 1).comp
              (contDiff_mkPhase))).of_le (by simp)) (j' : ℤ)
          exact (hcd.differentiable (by norm_num) I₃).hasDerivAt
        have htot := (hdp1.const_mul (((j' + 1 : ℕ) : ℂ) * (I₂ : ℂ))).fun_add (hdp2.const_mul (1 / 2 : ℂ))
        have htot0 : deriv (fun s => ((j' + 1 : ℕ) : ℂ) * (I₂ : ℂ) * v (j' + 1) I₁ I₂ s +
            (1 / 2 : ℂ) * fcoeff3 (fun x => (pderiv (a (k + j')) 1 x : ℂ)) I₁ I₂ s 0 (j' : ℤ) 0) I₃ = 0 := by
          rw [show (fun s => _) = fun _ => (0 : ℂ) from funext hzero_s]; simp
        rw [htot.deriv] at htot0
        exact htot0
      have hv_next := hv_rec (j' + 2) (by omega) I₁ I₂ I₃
      rw [show j' + 2 - 1 = j' + 1 by omega] at hv_next
      rw [show j'.succ - 1 = j' from rfl, hdw]
      simp only [w3, Nat.succ_eq_add_one]
      push_cast at hv_next hrec_I3 ⊢
      linear_combination hrec_I3 + 2 * ((j' : ℂ) + 1) * hv_next
    have hc3_0 : ∀ I₂ : ℝ, c3 0 I₂ = 0 := by
      intro I₂; simp only [c3, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact hg_vanish_le k le_rfl I₁ I₂ I₃ 0 0 1 (Or.inr one_ne_zero)
    have hc3_rec : ∀ m : ℕ, 1 ≤ m → ∀ I₂ : ℝ,
        Complex.I * ((m : ℂ) * (I₂ : ℂ) + 1) * c3 m I₂ + (Complex.I / 2) * deriv (c3 (m - 1)) I₂ =
          -(1 / 4 : ℂ) * w3 (m - 1) I₂ := by
      intro m hm I₂
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      -- Get fcoeff3 of hg_rec at (0, m'+1, 1)
      have hsum := hg_rec_fc (k + m') I₁ I₂ I₃ 0 (m' + 1 : ℕ) 1
      have hL0 := fcoeff3_L0 (hg_cd (k + m' + 1)) (hg_per (k + m' + 1)) I₁ I₂ I₃ 0 (m' + 1 : ℕ) 1
      have hLA := fcoeff3_LA (hg_cd (k + m')) I₁ I₂ I₃ 0 (m' + 1 : ℕ) 1
      have hLB := fcoeff3_LB_mode3 (ha_cd (k + m')) (ha_indep13 (k + m')) I₁ I₂ I₃ (m' + 1 : ℕ)
      have hg_plus : (fun t => fcoeff3 (fun x => (g (k + m') x : ℂ)) I₁ t I₃ 0
          (((m' + 1 : ℕ) : ℤ) + 1) 1) = fun _ => 0 :=
        funext fun t => hg_band_mode3 m' I₁ t I₃ _ (by omega)
      have ha_zero_p1 : fcoeff (fun θ₂ => (pderiv (a (k + m')) 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))
          (((m' + 1 : ℕ) : ℤ) + 1) = 0 := by
        rw [← (fcoeff_pderiv_of_indep (ha_cd (k + m')) I₁ I₂ I₃ _).2.1]
        have hz : (fun t => fcoeff (fun θ₂ => (a (k + m') (mkPhase I₁ t I₃ 0 θ₂ 0) : ℂ))
            (((m' + 1 : ℕ) : ℤ) + 1)) = fun _ => 0 :=
          funext fun t => by rw [← ha_fc3_eq]; exact ha_band m' I₁ t I₃ _ (by omega)
        rw [hz]; simp
      have ha_zero_p2 : fcoeff (fun θ₂ => (pderiv (a (k + m')) 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))
          ((m' + 1 : ℕ) : ℤ) = 0 ∧
          fcoeff (fun θ₂ => (pderiv (a (k + m')) 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))
          (((m' + 1 : ℕ) : ℤ) + 1) = 0 := by
        refine ⟨?_, ?_⟩
        · rw [← (fcoeff_pderiv_of_indep (ha_cd (k + m')) I₁ I₂ I₃ _).2.2]
          have hz : (fun t => fcoeff (fun θ₂ => (a (k + m') (mkPhase I₁ I₂ t 0 θ₂ 0) : ℂ))
              ((m' + 1 : ℕ) : ℤ)) = fun _ => 0 :=
            funext fun t => by rw [← ha_fc3_eq]; exact ha_band m' I₁ I₂ t _ (by omega)
          rw [hz]; simp
        · rw [← (fcoeff_pderiv_of_indep (ha_cd (k + m')) I₁ I₂ I₃ _).2.2]
          have hz : (fun t => fcoeff (fun θ₂ => (a (k + m') (mkPhase I₁ I₂ t 0 θ₂ 0) : ℂ))
              (((m' + 1 : ℕ) : ℤ) + 1)) = fun _ => 0 :=
            funext fun t => by rw [← ha_fc3_eq]; exact ha_band m' I₁ I₂ t _ (by omega)
          rw [hz]; simp
      have hp1_eq : fcoeff (fun θ₂ => (pderiv (a (k + m')) 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (m' : ℤ) =
          deriv (fun t => v m' I₁ t I₃) I₂ := by
        rw [← (fcoeff_pderiv_of_indep (ha_cd (k + m')) I₁ I₂ I₃ (m' : ℤ)).2.1]
        congr 1; ext t; exact (ha_fc3_eq (k + m') I₁ t I₃ (m' : ℤ)).symm
      have hp2_eq : fcoeff (fun θ₂ => (pderiv (a (k + m')) 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (m' : ℤ) =
          fcoeff3 (fun x => (pderiv (a (k + m')) 2 x : ℂ)) I₁ I₂ I₃ 0 (m' : ℤ) 0 := by
        have hindp : ∀ θ₁ θ₂ θ₃, pderiv (a (k + m')) 2 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) =
            pderiv (a (k + m')) 2 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
          intro θ₁ θ₂ θ₃; unfold pderiv
          have h1 : (fun t => a (k + m') (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t)) =
              fun t => a (k + m') (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t) := by
            ext t
            have u1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 2 t = mkPhase I₁ I₂ t θ₁ θ₂ θ₃ := by
              ext i; fin_cases i <;> simp [mkPhase, Function.update]
            have u2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 2 t = mkPhase I₁ I₂ t 0 θ₂ 0 := by
              ext i; fin_cases i <;> simp [mkPhase, Function.update]
            rw [u1, u2, ha_indep13]
          rw [h1]; rfl
        unfold fcoeff3; simp_rw [hindp, fcoeff_const]; simp
      rw [hL0, hLA, hLB, hg_plus, ha_zero_p1, ha_zero_p2.1, ha_zero_p2.2] at hsum
      simp only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, deriv_const, sub_zero,
        add_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hsum
      rw [hp1_eq, hp2_eq] at hsum
      -- Derivative of c3 m'
      have hdc : deriv (c3 m') I₂ =
          deriv (fun t => fcoeff3 (fun x => (g (k + m') x : ℂ)) I₁ t I₃ 0 (m' : ℤ) 1) I₂ +
          (Complex.I / 2) * (m' : ℂ) * deriv (fun t => v m' I₁ t I₃) I₂ := by
        have hd1 : HasDerivAt (fun t => fcoeff3 (fun x => (g (k + m') x : ℂ)) I₁ t I₃ 0 (m' : ℤ) 1)
            (deriv (fun t => fcoeff3 (fun x => (g (k + m') x : ℂ)) I₁ t I₃ 0 (m' : ℤ) 1) I₂) I₂ :=
          ((contDiff_one_fcoeff3_I2 (hg_cd (k + m')) I₁ I₃ 0 (m' : ℤ) 1).differentiable (by norm_num) I₂).hasDerivAt
        have hd2 : HasDerivAt (fun t => (Complex.I / 2) * (m' : ℂ) * v m' I₁ t I₃)
            ((Complex.I / 2) * (m' : ℂ) * deriv (fun t => v m' I₁ t I₃) I₂) I₂ :=
          (((contDiff_one_fcoeff3_I2 (ha_cd (k + m')) I₁ I₃ 0 (m' : ℤ) 0).differentiable (by norm_num) I₂).hasDerivAt).const_mul _
        exact (hd1.add hd2).deriv
      have hvr := hv_rec (m' + 1) (Nat.succ_le_succ (Nat.zero_le m')) I₁ I₂ I₃
      rw [Nat.add_sub_cancel] at hvr
      rw [show m'.succ - 1 = m' from rfl, hdc]
      simp only [c3, w3, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
        Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.add_assoc] at hsum hvr ⊢
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination hsum - (1 / 2 : ℂ) * ((m' : ℂ) + 1) * hvr +
        ((1 / 2 : ℂ) * ((m' : ℂ) + 1) * ((m' : ℂ) + 1) * (I₂ : ℂ) * v (m' + 1) I₁ I₂ I₃ +
         (1 / 2 : ℂ) * ((m' : ℂ) + 1) * v (m' + 1) I₁ I₂ I₃ +
         (1 / 4 : ℂ) * (m' : ℂ) * deriv (fun t => v m' I₁ t I₃) I₂) * hI2
    have hpole := universal_pole_vanishing hw3_diff hc3_diff hw3_rec hc3_0 hc3_rec
    -- Define the 1D real-analytic function I₂ ↦ I₂ * ∂_{I₃} a_k(I₁, I₂, I₃, 0,0,0) - ∂_{I₂} a_k(I₁, I₂, I₃, 0,0,0)
    let D23 : ℝ → ℝ := fun I₂ =>
      I₂ * pderiv (a k) 2 (mkPhase I₁ I₂ I₃ 0 0 0) - pderiv (a k) 1 (mkPhase I₁ I₂ I₃ 0 0 0)
    have hD23_an : AnalyticOnNhd ℝ D23 Set.univ := by
      have hmk : AnalyticOnNhd ℝ (fun I₂ : ℝ => mkPhase I₁ I₂ I₃ 0 0 0) Set.univ :=
        analyticOnNhd_mkPhase analyticOnNhd_const analyticOnNhd_id analyticOnNhd_const
          analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const
      have hp_an : ∀ i : Fin 6, AnalyticOnNhd ℝ (pderiv (a k) i) Set.univ := fun i => by
        have heq : pderiv (a k) i = fun x => fderiv ℝ (a k) x (Pi.single i 1) :=
          funext fun x => pderiv_eq_fderiv ((ha_an x (Set.mem_univ x)).differentiableAt)
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).analyticOnNhd Set.univ |>.comp
          ha_an.fderiv (Set.mapsTo_univ _ _)
      exact (analyticOnNhd_id.mul ((hp_an 2).comp hmk (Set.mapsTo_univ _ _))).sub
        ((hp_an 1).comp hmk (Set.mapsTo_univ _ _))
    have hD23_zero : ∀ m : ℕ, 1 ≤ m → D23 (-(1 : ℝ) / m) = 0 := by
      intro m hm
      have hw0 := hpole m hm
      have hvr := hv_rec 1 le_rfl I₁ (-(1 : ℝ) / m) I₃
      simp only [Nat.sub_self, Nat.cast_one, one_mul] at hvr
      -- Relate w3 0 I₂ and v 0 to pderiv (a k)
      have hv0_eq : ∀ t : ℝ, v 0 I₁ t I₃ = (a k (mkPhase I₁ t I₃ 0 0 0) : ℂ) := by
        intro t; simp [v, ha_fc3_eq, hak_indep2, fcoeff_const]
      have hdv0 : deriv (fun t => v 0 I₁ t I₃) (-(1 : ℝ) / m) =
          (pderiv (a k) 1 (mkPhase I₁ (-(1 : ℝ) / m) I₃ 0 0 0) : ℂ) := by
        simp_rw [hv0_eq]
        have hmk : ContDiff ℝ ⊤ (fun t : ℝ => mkPhase I₁ t I₃ 0 0 0) :=
          contDiff_mkPhase
        have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ (-(1 : ℝ) / m) I₃ 0 0 0) 1 t =
            mkPhase I₁ t I₃ 0 0 0 := fun t => by
          ext j; fin_cases j <;> simp [mkPhase, Function.update]
        have hdR : HasDerivAt (fun t => a k (mkPhase I₁ t I₃ 0 0 0))
            (pderiv (a k) 1 (mkPhase I₁ (-(1 : ℝ) / m) I₃ 0 0 0)) (-(1 : ℝ) / m) := by
          have h := (((ha_cd k).comp hmk).differentiable (by simp) (-(1 : ℝ) / m)).hasDerivAt
          unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (-(1 : ℝ) / m) hdR).deriv
      have hp2_val : fcoeff3 (fun x => (pderiv (a k) 2 x : ℂ)) I₁ (-(1 : ℝ) / m) I₃ 0 0 0 =
          (pderiv (a k) 2 (mkPhase I₁ (-(1 : ℝ) / m) I₃ 0 0 0) : ℂ) := by
        have hindp : ∀ θ₁ θ₂ θ₃, pderiv (a k) 2 (mkPhase I₁ (-(1 : ℝ) / m) I₃ θ₁ θ₂ θ₃) =
            pderiv (a k) 2 (mkPhase I₁ (-(1 : ℝ) / m) I₃ 0 0 0) := by
          intro θ₁ θ₂ θ₃; unfold pderiv
          have h1 : (fun t => a k (Function.update (mkPhase I₁ (-(1 : ℝ) / m) I₃ θ₁ θ₂ θ₃) 2 t)) =
              fun t => a k (Function.update (mkPhase I₁ (-(1 : ℝ) / m) I₃ 0 0 0) 2 t) := by
            ext t
            have u1 : Function.update (mkPhase I₁ (-(1 : ℝ) / m) I₃ θ₁ θ₂ θ₃) 2 t =
                mkPhase I₁ (-(1 : ℝ) / m) t θ₁ θ₂ θ₃ := by
              ext i; fin_cases i <;> simp [mkPhase, Function.update]
            have u2 : Function.update (mkPhase I₁ (-(1 : ℝ) / m) I₃ 0 0 0) 2 t =
                mkPhase I₁ (-(1 : ℝ) / m) t 0 0 0 := by
              ext i; fin_cases i <;> simp [mkPhase, Function.update]
            rw [u1, u2, ha_indep13, hak_indep2]
          rw [h1]; rfl
        unfold fcoeff3; simp_rw [hindp, fcoeff_const]; simp
      simp only [w3, Nat.add_zero, Nat.cast_zero, Nat.cast_one, mul_one, hp2_val] at hw0
      rw [hdv0] at hvr
      have hC : ((D23 (-(1 : ℝ) / m) : ℝ) : ℂ) = 0 := by
        simp only [D23]; push_cast at hw0 hvr ⊢
        linear_combination (-(1 : ℂ) / (m : ℂ)) * hw0 - 2 * hvr
      exact Complex.ofReal_injective hC
    have hD23_all := analyticOnNhd_eq_zero_of_neg_div_nat one_ne_zero hD23_an hD23_zero
    have h := hD23_all I₂_target
    simp only [D23] at h
    linarith
  -- Step 7: Apply Scaled Universal Pole Lemma to mode (1, m, 0) (ω = I₁ ≠ 0) → ∂_{I₁} a_k = I₁ ∂_{I₃} a_k!
  have hrel13 : ∀ (I₁ I₂ I₃ : ℝ),
      pderiv (a k) 0 (mkPhase I₁ I₂ I₃ 0 0 0) =
        I₁ * pderiv (a k) 2 (mkPhase I₁ I₂ I₃ 0 0 0) := by
    -- First prove for I₁ ≠ 0, then extend to I₁ = 0 by continuity!
    have hne : ∀ (I₁ I₂ I₃ : ℝ), I₁ ≠ 0 →
        I₂ * pderiv (a k) 0 (mkPhase I₁ I₂ I₃ 0 0 0) =
          I₁ * pderiv (a k) 1 (mkPhase I₁ I₂ I₃ 0 0 0) := by
      intro I₁ I₂_target I₃ hI₁
      let w1 : ℕ → ℝ → ℂ := fun j I₂ =>
        fcoeff3 (fun x => (pderiv (a (k + j)) 0 x : ℂ)) I₁ I₂ I₃ 0 (j : ℤ) 0 +
        2 * (I₁ : ℂ) * ((j + 1 : ℕ) : ℂ) * v (j + 1) I₁ I₂ I₃
      let c1 : ℕ → ℝ → ℂ := fun m I₂ =>
        fcoeff3 (fun x => (g (k + m) x : ℂ)) I₁ I₂ I₃ 1 (m : ℤ) 0 +
        (Complex.I / 2) * (m : ℂ) * v m I₁ I₂ I₃
      have hw1_diff : ∀ j, ContDiff ℝ 1 (w1 j) := fun j =>
        (contDiff_one_fcoeff3_I2 (contDiff_pderiv (ha_cd (k + j)) 0) I₁ I₃ 0 (j : ℤ) 0).add
          (contDiff_const.mul (contDiff_one_fcoeff3_I2 (ha_cd (k + (j + 1))) I₁ I₃ 0 ((j + 1 : ℕ) : ℤ) 0))
      have hc1_diff : ∀ m, ContDiff ℝ 1 (c1 m) := fun m =>
        (contDiff_one_fcoeff3_I2 (hg_cd (k + m)) I₁ I₃ 1 (m : ℤ) 0).add
          (contDiff_const.mul (contDiff_one_fcoeff3_I2 (ha_cd (k + m)) I₁ I₃ 0 (m : ℤ) 0))
      have hw1_rec : ∀ j : ℕ, 1 ≤ j → ∀ I₂ : ℝ,
          ((j : ℂ) * (I₂ : ℂ)) * w1 j I₂ + (1 / 2 : ℂ) * deriv (w1 (j - 1)) I₂ = 0 := by
        intro j hj I₂
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hd1 : HasDerivAt (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 0 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0)
            (deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 0 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂) I₂ :=
          ((contDiff_one_fcoeff3_I2 (contDiff_pderiv (ha_cd (k + j')) 0) I₁ I₃ 0 (j' : ℤ) 0).differentiable (by norm_num) I₂).hasDerivAt
        have hd2 : HasDerivAt (fun t => 2 * (I₁ : ℂ) * ((j' + 1 : ℕ) : ℂ) * v (j' + 1) I₁ t I₃)
            (2 * (I₁ : ℂ) * ((j' + 1 : ℕ) : ℂ) * deriv (fun t => v (j' + 1) I₁ t I₃) I₂) I₂ :=
          (((contDiff_one_fcoeff3_I2 (ha_cd (k + (j' + 1))) I₁ I₃ 0 ((j' + 1 : ℕ) : ℤ) 0).differentiable (by norm_num) I₂).hasDerivAt).const_mul _
        have hdw : deriv (w1 j') I₂ =
            deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 0 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂ +
            2 * (I₁ : ℂ) * ((j' + 1 : ℕ) : ℂ) * deriv (fun t => v (j' + 1) I₁ t I₃) I₂ := (hd1.add hd2).deriv
        have hrec_I1 : ((j' + 1 : ℕ) : ℂ) * (I₂ : ℂ) *
              fcoeff3 (fun x => (pderiv (a (k + (j' + 1))) 0 x : ℂ)) I₁ I₂ I₃ 0 ((j' + 1 : ℕ) : ℤ) 0 +
            (1 / 2 : ℂ) * deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 0 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂ = 0 := by
          have hzero_s : ∀ s : ℝ, ((j' + 1 : ℕ) : ℂ) * (I₂ : ℂ) * v (j' + 1) s I₂ I₃ +
              (1 / 2 : ℂ) * fcoeff3 (fun x => (pderiv (a (k + j')) 1 x : ℂ)) s I₂ I₃ 0 (j' : ℤ) 0 = 0 := by
            intro s
            have h := hv_rec (j' + 1) (Nat.succ_le_succ (Nat.zero_le j')) s I₂ I₃
            rw [Nat.add_sub_cancel, deriv_fcoeff3_I2 (ha_cd (k + j'))] at h
            exact h
          have hdp1 : HasDerivAt (fun s => v (j' + 1) s I₂ I₃)
              (fcoeff3 (fun x => (pderiv (a (k + (j' + 1))) 0 x : ℂ)) I₁ I₂ I₃ 0 ((j' + 1 : ℕ) : ℤ) 0) I₁ := by
            have heq1 : (fun s => v (j' + 1) s I₂ I₃) =
                fun s => fcoeff (fun θ₂ => (a (k + (j' + 1)) (mkPhase s I₂ I₃ 0 θ₂ 0) : ℂ)) ((j' + 1 : ℕ) : ℤ) :=
              funext fun s => ha_fc3_eq (k + (j' + 1)) s I₂ I₃ _
            have heq2 : fcoeff3 (fun x => (pderiv (a (k + (j' + 1))) 0 x : ℂ)) I₁ I₂ I₃ 0 ((j' + 1 : ℕ) : ℤ) 0 =
                fcoeff (fun θ₂ => (pderiv (a (k + (j' + 1))) 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) ((j' + 1 : ℕ) : ℤ) := by
              have hindp : ∀ θ₁ θ₂ θ₃, pderiv (a (k + (j' + 1))) 0 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) =
                  pderiv (a (k + (j' + 1))) 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
                intro θ₁ θ₂ θ₃; unfold pderiv
                have h1 : (fun t => a (k + (j' + 1)) (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t)) =
                    fun t => a (k + (j' + 1)) (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t) := by
                  ext t
                  have u1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t = mkPhase t I₂ I₃ θ₁ θ₂ θ₃ := by
                    ext i; fin_cases i <;> simp [mkPhase, Function.update]
                  have u2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t = mkPhase t I₂ I₃ 0 θ₂ 0 := by
                    ext i; fin_cases i <;> simp [mkPhase, Function.update]
                  rw [u1, u2, ha_indep13]
                rw [h1]; rfl
              unfold fcoeff3; simp_rw [hindp, fcoeff_const]; simp
            rw [heq1, heq2, ← (fcoeff_pderiv_of_indep (ha_cd (k + (j' + 1))) I₁ I₂ I₃ _).1]
            have hcd := contDiff_one_fcoeff (F := fun s θ₂ => (a (k + (j' + 1)) (mkPhase s I₂ I₃ 0 θ₂ 0) : ℂ))
              ((Complex.ofRealCLM.contDiff.comp ((ha_cd (k + (j' + 1))).comp
                (contDiff_mkPhase))).of_le (by simp)) ((j' + 1 : ℕ) : ℤ)
            exact (hcd.differentiable (by norm_num) I₁).hasDerivAt
          have hdp2 : HasDerivAt (fun s => fcoeff3 (fun x => (pderiv (a (k + j')) 1 x : ℂ)) s I₂ I₃ 0 (j' : ℤ) 0)
              (deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 0 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂) I₁ := by
            have hindp1 : ∀ s θ₁ θ₂ θ₃, pderiv (a (k + j')) 1 (mkPhase s I₂ I₃ θ₁ θ₂ θ₃) =
                pderiv (a (k + j')) 1 (mkPhase s I₂ I₃ 0 θ₂ 0) := by
              intro s θ₁ θ₂ θ₃; unfold pderiv
              have h1 : (fun t => a (k + j') (Function.update (mkPhase s I₂ I₃ θ₁ θ₂ θ₃) 1 t)) =
                  fun t => a (k + j') (Function.update (mkPhase s I₂ I₃ 0 θ₂ 0) 1 t) := by
                ext t
                have u1 : Function.update (mkPhase s I₂ I₃ θ₁ θ₂ θ₃) 1 t = mkPhase s t I₃ θ₁ θ₂ θ₃ := by
                  ext i; fin_cases i <;> simp [mkPhase, Function.update]
                have u2 : Function.update (mkPhase s I₂ I₃ 0 θ₂ 0) 1 t = mkPhase s t I₃ 0 θ₂ 0 := by
                  ext i; fin_cases i <;> simp [mkPhase, Function.update]
                rw [u1, u2, ha_indep13]
              rw [h1]; rfl
            have heq1 : (fun s => fcoeff3 (fun x => (pderiv (a (k + j')) 1 x : ℂ)) s I₂ I₃ 0 (j' : ℤ) 0) =
                fun s => fcoeff (fun θ₂ => (pderiv (a (k + j')) 1 (mkPhase s I₂ I₃ 0 θ₂ 0) : ℂ)) (j' : ℤ) := by
              ext s; unfold fcoeff3; simp_rw [hindp1 s, fcoeff_const]; simp
            have heq2 : deriv (fun t => fcoeff3 (fun x => (pderiv (a (k + j')) 0 x : ℂ)) I₁ t I₃ 0 (j' : ℤ) 0) I₂ =
                fcoeff (fun θ₂ => (pderiv (pderiv (a (k + j')) 1) 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (j' : ℤ) := by
              rw [deriv_fcoeff3_I2 (contDiff_pderiv (ha_cd (k + j')) 0)]
              have hcomm : ∀ x, pderiv (pderiv (a (k + j')) 0) 1 x = pderiv (pderiv (a (k + j')) 1) 0 x :=
                fun x => pderiv_comm (ha_cd (k + j'))
              simp_rw [hcomm]
              have hindp10 : ∀ θ₁ θ₂ θ₃, pderiv (pderiv (a (k + j')) 1) 0 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) =
                  pderiv (pderiv (a (k + j')) 1) 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
                intro θ₁ θ₂ θ₃
                show deriv (fun t => pderiv (a (k + j')) 1 (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t)) _ =
                  deriv (fun t => pderiv (a (k + j')) 1 (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t)) _
                have h1 : ∀ t, pderiv (a (k + j')) 1 (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t) =
                    pderiv (a (k + j')) 1 (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t) := fun t => by
                  have u1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t = mkPhase t I₂ I₃ θ₁ θ₂ θ₃ := by
                    ext i; fin_cases i <;> simp [mkPhase, Function.update]
                  have u2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t = mkPhase t I₂ I₃ 0 θ₂ 0 := by
                    ext i; fin_cases i <;> simp [mkPhase, Function.update]
                  rw [u1, u2, hindp1 t]
                simp_rw [h1]; rfl
              unfold fcoeff3; simp_rw [hindp10, fcoeff_const]; simp
            rw [heq1, heq2, ← (fcoeff_pderiv_of_indep (contDiff_pderiv (ha_cd (k + j')) 1) I₁ I₂ I₃ _).1]
            have hcd := contDiff_one_fcoeff (F := fun s θ₂ => (pderiv (a (k + j')) 1 (mkPhase s I₂ I₃ 0 θ₂ 0) : ℂ))
              ((Complex.ofRealCLM.contDiff.comp ((contDiff_pderiv (ha_cd (k + j')) 1).comp
                (contDiff_mkPhase))).of_le (by simp)) (j' : ℤ)
            exact (hcd.differentiable (by norm_num) I₁).hasDerivAt
          have htot := (hdp1.const_mul (((j' + 1 : ℕ) : ℂ) * (I₂ : ℂ))).fun_add (hdp2.const_mul (1 / 2 : ℂ))
          have htot0 : deriv (fun s => ((j' + 1 : ℕ) : ℂ) * (I₂ : ℂ) * v (j' + 1) s I₂ I₃ +
              (1 / 2 : ℂ) * fcoeff3 (fun x => (pderiv (a (k + j')) 1 x : ℂ)) s I₂ I₃ 0 (j' : ℤ) 0) I₁ = 0 := by
            rw [show (fun s => _) = fun _ => (0 : ℂ) from funext hzero_s]; simp
          rw [htot.deriv] at htot0
          exact htot0
        have hv_next := hv_rec (j' + 2) (by omega) I₁ I₂ I₃
        rw [show j' + 2 - 1 = j' + 1 by omega] at hv_next
        rw [show j'.succ - 1 = j' from rfl, hdw]
        simp only [w1, Nat.succ_eq_add_one]
        push_cast at hv_next hrec_I1 ⊢
        linear_combination hrec_I1 + 2 * (I₁ : ℂ) * ((j' : ℂ) + 1) * hv_next
      have hc1_0 : ∀ I₂ : ℝ, c1 0 I₂ = 0 := by
        intro I₂; simp only [c1, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        exact hg_vanish_le k le_rfl I₁ I₂ I₃ 1 0 0 (Or.inl one_ne_zero)
      have hc1_rec : ∀ m : ℕ, 1 ≤ m → ∀ I₂ : ℝ,
          Complex.I * ((m : ℂ) * (I₂ : ℂ) + (I₁ : ℂ)) * c1 m I₂ + (Complex.I / 2) * deriv (c1 (m - 1)) I₂ =
            -(1 / 4 : ℂ) * w1 (m - 1) I₂ := by
        intro m hm I₂
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hsum := hg_rec_fc (k + m') I₁ I₂ I₃ 1 (m' + 1 : ℕ) 0
        have hL0 := fcoeff3_L0 (hg_cd (k + m' + 1)) (hg_per (k + m' + 1)) I₁ I₂ I₃ 1 (m' + 1 : ℕ) 0
        have hLA := fcoeff3_LA (hg_cd (k + m')) I₁ I₂ I₃ 1 (m' + 1 : ℕ) 0
        have hLB := fcoeff3_LB_mode1 (ha_cd (k + m')) (ha_indep13 (k + m')) I₁ I₂ I₃ (m' + 1 : ℕ)
        have hg_plus : (fun t => fcoeff3 (fun x => (g (k + m') x : ℂ)) I₁ t I₃ 1
            (((m' + 1 : ℕ) : ℤ) + 1) 0) = fun _ => 0 :=
          funext fun t => hg_band_mode1 m' I₁ t I₃ _ (by omega)
        have ha_zero_p1 : fcoeff (fun θ₂ => (pderiv (a (k + m')) 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))
            (((m' + 1 : ℕ) : ℤ) + 1) = 0 := by
          rw [← (fcoeff_pderiv_of_indep (ha_cd (k + m')) I₁ I₂ I₃ _).2.1]
          have hz : (fun t => fcoeff (fun θ₂ => (a (k + m') (mkPhase I₁ t I₃ 0 θ₂ 0) : ℂ))
              (((m' + 1 : ℕ) : ℤ) + 1)) = fun _ => 0 :=
            funext fun t => by rw [← ha_fc3_eq]; exact ha_band m' I₁ t I₃ _ (by omega)
          rw [hz]; simp
        have ha_zero_p0 : fcoeff (fun θ₂ => (pderiv (a (k + m')) 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))
            ((m' + 1 : ℕ) : ℤ) = 0 ∧
            fcoeff (fun θ₂ => (pderiv (a (k + m')) 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ))
            (((m' + 1 : ℕ) : ℤ) + 1) = 0 := by
          refine ⟨?_, ?_⟩
          · rw [← (fcoeff_pderiv_of_indep (ha_cd (k + m')) I₁ I₂ I₃ _).1]
            have hz : (fun t => fcoeff (fun θ₂ => (a (k + m') (mkPhase t I₂ I₃ 0 θ₂ 0) : ℂ))
                ((m' + 1 : ℕ) : ℤ)) = fun _ => 0 :=
              funext fun t => by rw [← ha_fc3_eq]; exact ha_band m' t I₂ I₃ _ (by omega)
            rw [hz]; simp
          · rw [← (fcoeff_pderiv_of_indep (ha_cd (k + m')) I₁ I₂ I₃ _).1]
            have hz : (fun t => fcoeff (fun θ₂ => (a (k + m') (mkPhase t I₂ I₃ 0 θ₂ 0) : ℂ))
                (((m' + 1 : ℕ) : ℤ) + 1)) = fun _ => 0 :=
              funext fun t => by rw [← ha_fc3_eq]; exact ha_band m' t I₂ I₃ _ (by omega)
            rw [hz]; simp
        have hp1_eq : fcoeff (fun θ₂ => (pderiv (a (k + m')) 1 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (m' : ℤ) =
            deriv (fun t => v m' I₁ t I₃) I₂ := by
          rw [← (fcoeff_pderiv_of_indep (ha_cd (k + m')) I₁ I₂ I₃ (m' : ℤ)).2.1]
          congr 1; ext t; exact (ha_fc3_eq (k + m') I₁ t I₃ (m' : ℤ)).symm
        have hp0_eq : fcoeff (fun θ₂ => (pderiv (a (k + m')) 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) : ℂ)) (m' : ℤ) =
            fcoeff3 (fun x => (pderiv (a (k + m')) 0 x : ℂ)) I₁ I₂ I₃ 0 (m' : ℤ) 0 := by
          have hindp : ∀ θ₁ θ₂ θ₃, pderiv (a (k + m')) 0 (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) =
              pderiv (a (k + m')) 0 (mkPhase I₁ I₂ I₃ 0 θ₂ 0) := by
            intro θ₁ θ₂ θ₃; unfold pderiv
            have h1 : (fun t => a (k + m') (Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t)) =
                fun t => a (k + m') (Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t) := by
              ext t
              have u1 : Function.update (mkPhase I₁ I₂ I₃ θ₁ θ₂ θ₃) 0 t = mkPhase t I₂ I₃ θ₁ θ₂ θ₃ := by
                ext i; fin_cases i <;> simp [mkPhase, Function.update]
              have u2 : Function.update (mkPhase I₁ I₂ I₃ 0 θ₂ 0) 0 t = mkPhase t I₂ I₃ 0 θ₂ 0 := by
                ext i; fin_cases i <;> simp [mkPhase, Function.update]
              rw [u1, u2, ha_indep13]
            rw [h1]; rfl
          unfold fcoeff3; simp_rw [hindp, fcoeff_const]; simp
        rw [hL0, hLA, hLB, hg_plus, ha_zero_p1, ha_zero_p0.1, ha_zero_p0.2] at hsum
        simp only [Int.cast_zero, Int.cast_one, one_mul, add_zero, deriv_const, sub_zero,
          Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hsum
        rw [hp1_eq, hp0_eq] at hsum
        have hdc : deriv (c1 m') I₂ =
            deriv (fun t => fcoeff3 (fun x => (g (k + m') x : ℂ)) I₁ t I₃ 1 (m' : ℤ) 0) I₂ +
            (Complex.I / 2) * (m' : ℂ) * deriv (fun t => v m' I₁ t I₃) I₂ := by
          have hd1 : HasDerivAt (fun t => fcoeff3 (fun x => (g (k + m') x : ℂ)) I₁ t I₃ 1 (m' : ℤ) 0)
              (deriv (fun t => fcoeff3 (fun x => (g (k + m') x : ℂ)) I₁ t I₃ 1 (m' : ℤ) 0) I₂) I₂ :=
            ((contDiff_one_fcoeff3_I2 (hg_cd (k + m')) I₁ I₃ 1 (m' : ℤ) 0).differentiable (by norm_num) I₂).hasDerivAt
          have hd2 : HasDerivAt (fun t => (Complex.I / 2) * (m' : ℂ) * v m' I₁ t I₃)
              ((Complex.I / 2) * (m' : ℂ) * deriv (fun t => v m' I₁ t I₃) I₂) I₂ :=
            (((contDiff_one_fcoeff3_I2 (ha_cd (k + m')) I₁ I₃ 0 (m' : ℤ) 0).differentiable (by norm_num) I₂).hasDerivAt).const_mul _
          exact (hd1.add hd2).deriv
        have hvr := hv_rec (m' + 1) (Nat.succ_le_succ (Nat.zero_le m')) I₁ I₂ I₃
        rw [Nat.add_sub_cancel] at hvr
        rw [show m'.succ - 1 = m' from rfl, hdc]
        simp only [c1, w1, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
          Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.add_assoc] at hsum hvr ⊢
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination hsum - (1 / 2 : ℂ) * ((m' : ℂ) + 1) * hvr +
          ((1 / 2 : ℂ) * ((m' : ℂ) + 1) * ((m' : ℂ) + 1) * (I₂ : ℂ) * v (m' + 1) I₁ I₂ I₃ +
           (1 / 2 : ℂ) * (I₁ : ℂ) * ((m' : ℂ) + 1) * v (m' + 1) I₁ I₂ I₃ +
           (1 / 4 : ℂ) * (m' : ℂ) * deriv (fun t => v m' I₁ t I₃) I₂) * hI2
      have hpole := universal_pole_vanishing_omega (ω := I₁) hw1_diff hc1_diff hw1_rec hc1_0 hc1_rec
      let D12 : ℝ → ℝ := fun I₂ =>
        I₂ * pderiv (a k) 0 (mkPhase I₁ I₂ I₃ 0 0 0) - I₁ * pderiv (a k) 1 (mkPhase I₁ I₂ I₃ 0 0 0)
      have hD12_an : AnalyticOnNhd ℝ D12 Set.univ := by
        have hmk : AnalyticOnNhd ℝ (fun I₂ : ℝ => mkPhase I₁ I₂ I₃ 0 0 0) Set.univ :=
          analyticOnNhd_mkPhase analyticOnNhd_const analyticOnNhd_id analyticOnNhd_const
            analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const
        have hp_an : ∀ i : Fin 6, AnalyticOnNhd ℝ (pderiv (a k) i) Set.univ := fun i => by
          have heq : pderiv (a k) i = fun x => fderiv ℝ (a k) x (Pi.single i 1) :=
            funext fun x => pderiv_eq_fderiv ((ha_an x (Set.mem_univ x)).differentiableAt)
          rw [heq]
          exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).analyticOnNhd Set.univ |>.comp
            ha_an.fderiv (Set.mapsTo_univ _ _)
        exact (analyticOnNhd_id.mul ((hp_an 0).comp hmk (Set.mapsTo_univ _ _))).sub
          (analyticOnNhd_const.mul ((hp_an 1).comp hmk (Set.mapsTo_univ _ _)))
      have hD12_zero : ∀ m : ℕ, 1 ≤ m → D12 (-I₁ / m) = 0 := by
        intro m hm
        have hw0 := hpole m hm
        have hvr := hv_rec 1 le_rfl I₁ (-I₁ / m) I₃
        simp only [Nat.sub_self, Nat.cast_one, one_mul] at hvr
        have hv0_eq : ∀ t : ℝ, v 0 I₁ t I₃ = (a k (mkPhase I₁ t I₃ 0 0 0) : ℂ) := by
          intro t; simp [v, ha_fc3_eq, hak_indep2, fcoeff_const]
        have hdv0 : deriv (fun t => v 0 I₁ t I₃) (-I₁ / m) =
            (pderiv (a k) 1 (mkPhase I₁ (-I₁ / m) I₃ 0 0 0) : ℂ) := by
          simp_rw [hv0_eq]
          have hmk : ContDiff ℝ ⊤ (fun t : ℝ => mkPhase I₁ t I₃ 0 0 0) :=
            contDiff_mkPhase
          have hupd : ∀ t : ℝ, Function.update (mkPhase I₁ (-I₁ / m) I₃ 0 0 0) 1 t =
              mkPhase I₁ t I₃ 0 0 0 := fun t => by
            ext j; fin_cases j <;> simp [mkPhase, Function.update]
          have hdR : HasDerivAt (fun t => a k (mkPhase I₁ t I₃ 0 0 0))
              (pderiv (a k) 1 (mkPhase I₁ (-I₁ / m) I₃ 0 0 0)) (-I₁ / m) := by
            have h := (((ha_cd k).comp hmk).differentiable (by simp) (-I₁ / m)).hasDerivAt
            unfold pderiv; simp_rw [hupd]; simpa [mkPhase, Function.comp_def] using h
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (-I₁ / m) hdR).deriv
        have hp0_val : fcoeff3 (fun x => (pderiv (a k) 0 x : ℂ)) I₁ (-I₁ / m) I₃ 0 0 0 =
            (pderiv (a k) 0 (mkPhase I₁ (-I₁ / m) I₃ 0 0 0) : ℂ) := by
          have hindp : ∀ θ₁ θ₂ θ₃, pderiv (a k) 0 (mkPhase I₁ (-I₁ / m) I₃ θ₁ θ₂ θ₃) =
              pderiv (a k) 0 (mkPhase I₁ (-I₁ / m) I₃ 0 0 0) := by
            intro θ₁ θ₂ θ₃; unfold pderiv
            have h1 : (fun t => a k (Function.update (mkPhase I₁ (-I₁ / m) I₃ θ₁ θ₂ θ₃) 0 t)) =
                fun t => a k (Function.update (mkPhase I₁ (-I₁ / m) I₃ 0 0 0) 0 t) := by
              ext t
              have u1 : Function.update (mkPhase I₁ (-I₁ / m) I₃ θ₁ θ₂ θ₃) 0 t =
                  mkPhase t (-I₁ / m) I₃ θ₁ θ₂ θ₃ := by
                ext i; fin_cases i <;> simp [mkPhase, Function.update]
              have u2 : Function.update (mkPhase I₁ (-I₁ / m) I₃ 0 0 0) 0 t =
                  mkPhase t (-I₁ / m) I₃ 0 0 0 := by
                ext i; fin_cases i <;> simp [mkPhase, Function.update]
              rw [u1, u2, ha_indep13, hak_indep2]
            rw [h1]; rfl
          unfold fcoeff3; simp_rw [hindp, fcoeff_const]; simp
        simp only [w1, Nat.add_zero, Nat.cast_zero, Nat.cast_one, mul_one, hp0_val] at hw0
        rw [hdv0] at hvr
        have hC : ((D12 (-I₁ / m) : ℝ) : ℂ) = 0 := by
          simp only [D12]; push_cast at hw0 hvr ⊢
          linear_combination (-(I₁ : ℂ) / (m : ℂ)) * hw0 - 2 * (I₁ : ℂ) * hvr
        exact Complex.ofReal_injective hC
      have hD12_all := analyticOnNhd_eq_zero_of_neg_div_nat hI₁ hD12_an hD12_zero
      have h := hD12_all I₂_target
      simp only [D12] at h
      linarith
    -- Now cancel I₂ (using hrel23) and extend by continuity to I₁ = 0 and I₂ = 0!
    have hne_both : ∀ (I₁ I₂ I₃ : ℝ), I₁ ≠ 0 → I₂ ≠ 0 →
        pderiv (a k) 0 (mkPhase I₁ I₂ I₃ 0 0 0) =
          I₁ * pderiv (a k) 2 (mkPhase I₁ I₂ I₃ 0 0 0) := by
      intro I₁ I₂ I₃ hI₁ hI₂
      have h1 := hne I₁ I₂ I₃ hI₁
      rw [hrel23 I₁ I₂ I₃] at h1
      apply mul_left_cancel₀ hI₂
      linarith
    have hcont_diff : Continuous (fun p : ℝ × ℝ × ℝ =>
        pderiv (a k) 0 (mkPhase p.1 p.2.1 p.2.2 0 0 0) -
        p.1 * pderiv (a k) 2 (mkPhase p.1 p.2.1 p.2.2 0 0 0)) := by
      have hmk : Continuous (fun p : ℝ × ℝ × ℝ => mkPhase p.1 p.2.1 p.2.2 0 0 0) :=
        continuous_mkPhase
      exact ((contDiff_pderiv (ha_cd k) 0).continuous.comp hmk).sub
        (continuous_fst.mul ((contDiff_pderiv (ha_cd k) 2).continuous.comp hmk))
    intro I₁ I₂ I₃
    -- First fix I₁ ≠ 0 and let I₂' → I₂, then let I₁' → I₁
    have hfor_I1_ne : ∀ I₁' : ℝ, I₁' ≠ 0 →
        pderiv (a k) 0 (mkPhase I₁' I₂ I₃ 0 0 0) -
        I₁' * pderiv (a k) 2 (mkPhase I₁' I₂ I₃ 0 0 0) = 0 := by
      intro I₁' hI₁'
      by_cases hI₂ : I₂ = 0
      · subst hI₂
        have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
          simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hg := (hcont_diff.comp
          ((continuous_const (y := I₁')).prodMk (continuous_id.prodMk (continuous_const (y := I₃))))).continuousAt.tendsto.comp ht
        have hzero : (fun n : ℕ => pderiv (a k) 0 (mkPhase I₁' (1 / ((n + 1 : ℕ) : ℝ)) I₃ 0 0 0) -
            I₁' * pderiv (a k) 2 (mkPhase I₁' (1 / ((n + 1 : ℕ) : ℝ)) I₃ 0 0 0)) = fun _ => 0 := by
          ext n; have := hne_both I₁' (1 / ((n + 1 : ℕ) : ℝ)) I₃ hI₁' (by positivity); linarith
        have hg0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop
            (𝓝 (pderiv (a k) 0 (mkPhase I₁' 0 I₃ 0 0 0) - I₁' * pderiv (a k) 2 (mkPhase I₁' 0 I₃ 0 0 0))) := by
          have hg' : Filter.Tendsto (fun n : ℕ => pderiv (a k) 0 (mkPhase I₁' (1 / ((n + 1 : ℕ) : ℝ)) I₃ 0 0 0) -
              I₁' * pderiv (a k) 2 (mkPhase I₁' (1 / ((n + 1 : ℕ) : ℝ)) I₃ 0 0 0)) Filter.atTop
              (𝓝 (pderiv (a k) 0 (mkPhase I₁' 0 I₃ 0 0 0) - I₁' * pderiv (a k) 2 (mkPhase I₁' 0 I₃ 0 0 0))) := by
            simpa only [Function.comp_def, id_eq] using hg
          rwa [hzero] at hg'
        exact tendsto_nhds_unique hg0 tendsto_const_nhds
      · have := hne_both I₁' I₂ I₃ hI₁' hI₂; linarith
    by_cases hI₁ : I₁ = 0
    · subst hI₁
      have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hg := (hcont_diff.comp
        (continuous_id.prodMk ((continuous_const (y := I₂)).prodMk (continuous_const (y := I₃))))).continuousAt.tendsto.comp ht
      have hzero : (fun n : ℕ => pderiv (a k) 0 (mkPhase (1 / ((n + 1 : ℕ) : ℝ)) I₂ I₃ 0 0 0) -
          (1 / ((n + 1 : ℕ) : ℝ)) * pderiv (a k) 2 (mkPhase (1 / ((n + 1 : ℕ) : ℝ)) I₂ I₃ 0 0 0)) =
          fun _ => 0 := by
        ext n; exact hfor_I1_ne _ (by positivity)
      have hg0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop
          (𝓝 (pderiv (a k) 0 (mkPhase 0 I₂ I₃ 0 0 0) - 0 * pderiv (a k) 2 (mkPhase 0 I₂ I₃ 0 0 0))) := by
        have hg' : Filter.Tendsto (fun n : ℕ => pderiv (a k) 0 (mkPhase (1 / ((n + 1 : ℕ) : ℝ)) I₂ I₃ 0 0 0) -
            (1 / ((n + 1 : ℕ) : ℝ)) * pderiv (a k) 2 (mkPhase (1 / ((n + 1 : ℕ) : ℝ)) I₂ I₃ 0 0 0)) Filter.atTop
            (𝓝 (pderiv (a k) 0 (mkPhase 0 I₂ I₃ 0 0 0) - 0 * pderiv (a k) 2 (mkPhase 0 I₂ I₃ 0 0 0))) := by
          simpa only [Function.comp_def, id_eq] using hg
        rwa [hzero] at hg'
      have h0 : pderiv (a k) 0 (mkPhase 0 I₂ I₃ 0 0 0) - 0 * pderiv (a k) 2 (mkPhase 0 I₂ I₃ 0 0 0) = 0 :=
        tendsto_nhds_unique hg0 tendsto_const_nhds
      linarith
    · have := hfor_I1_ne I₁ hI₁; linarith
  -- Step 8: Integrate along s ↦ (s*I₁, s*I₂, I₃ + (1 - s²)/2 * (I₁² + I₂²), 0, 0, 0) from 0 to 1!
  intro x
  have hx_eq : x = mkPhase (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    ext j; fin_cases j <;> simp [mkPhase]
  rw [hx_eq, ha_indep13 k, hak_indep2]
  let γ : ℝ → Phase := fun s =>
    mkPhase (s * x 0) (s * x 1) (x 2 + (1 - s ^ 2) / 2 * (x 0 ^ 2 + x 1 ^ 2)) 0 0 0
  have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun t => a k (γ t)) 0 s := by
    intro s
    have hγ_fd : HasDerivAt γ
        (x 0 • Pi.single 0 (1 : ℝ) + x 1 • Pi.single 1 (1 : ℝ) +
          (-(s * (x 0 ^ 2 + x 1 ^ 2))) • Pi.single 2 (1 : ℝ)) s := by
      have hpi : HasFDerivAt γ
          (ContinuousLinearMap.pi fun j : Fin 6 =>
            match j with
            | 0 => (x 0) • ContinuousLinearMap.id ℝ ℝ
            | 1 => (x 1) • ContinuousLinearMap.id ℝ ℝ
            | 2 => (-(s * (x 0 ^ 2 + x 1 ^ 2))) • ContinuousLinearMap.id ℝ ℝ
            | _ => 0) s := by
        rw [hasFDerivAt_pi]
        intro j
        fin_cases j
        · simp only [γ, mkPhase, Matrix.cons_val_zero]
          have hd : HasDerivAt (fun t : ℝ => t * x 0) (x 0) s := by
            simpa using (hasDerivAt_id s).mul_const (x 0)
          have hclm : (x 0) • ContinuousLinearMap.id ℝ ℝ = ContinuousLinearMap.toSpanSingleton ℝ (x 0) := by
            ext v; simp [mul_comm]
          rw [hclm]; exact hd.hasFDerivAt
        · simp only [γ, mkPhase, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hd : HasDerivAt (fun t : ℝ => t * x 1) (x 1) s := by
            simpa using (hasDerivAt_id s).mul_const (x 1)
          have hclm : (x 1) • ContinuousLinearMap.id ℝ ℝ = ContinuousLinearMap.toSpanSingleton ℝ (x 1) := by
            ext v; simp [mul_comm]
          rw [hclm]; exact hd.hasFDerivAt
        · simp only [γ, mkPhase, Matrix.cons_val]
          have hd : HasDerivAt (fun t : ℝ => x 2 + (1 - t ^ 2) / 2 * (x 0 ^ 2 + x 1 ^ 2))
              (-(s * (x 0 ^ 2 + x 1 ^ 2))) s := by
            have h1 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / 2) (-s) s := by
              have h := ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).pow 2)).div_const 2
              simpa [two_mul] using h
            simpa using (h1.mul_const (x 0 ^ 2 + x 1 ^ 2)).const_add (x 2)
          have hclm : (-(s * (x 0 ^ 2 + x 1 ^ 2))) • ContinuousLinearMap.id ℝ ℝ =
              ContinuousLinearMap.toSpanSingleton ℝ (-(s * (x 0 ^ 2 + x 1 ^ 2))) := by
            ext v; simp [mul_comm]
          rw [hclm]; exact hd.hasFDerivAt
        · simp only [γ, mkPhase, Matrix.cons_val]; exact hasFDerivAt_const 0 s
        · simp only [γ, mkPhase, Matrix.cons_val]; exact hasFDerivAt_const 0 s
        · simp only [γ, mkPhase, Matrix.cons_val]; exact hasFDerivAt_const 0 s
      have hval1 : (ContinuousLinearMap.pi fun j : Fin 6 =>
            match j with
            | 0 => (x 0) • ContinuousLinearMap.id ℝ ℝ
            | 1 => (x 1) • ContinuousLinearMap.id ℝ ℝ
            | 2 => (-(s * (x 0 ^ 2 + x 1 ^ 2))) • ContinuousLinearMap.id ℝ ℝ
            | _ => 0) 1 =
          x 0 • Pi.single 0 (1 : ℝ) + x 1 • Pi.single 1 (1 : ℝ) +
            (-(s * (x 0 ^ 2 + x 1 ^ 2))) • Pi.single 2 (1 : ℝ) := by
        ext j; fin_cases j <;> simp
      rw [← hval1]
      exact hpi.hasDerivAt
    have hcomp := (((ha_cd k).differentiable (by simp) (γ s)).hasFDerivAt).comp_hasDerivAt s hγ_fd
    have hval : fderiv ℝ (a k) (γ s)
        (x 0 • Pi.single 0 (1 : ℝ) + x 1 • Pi.single 1 (1 : ℝ) +
          (-(s * (x 0 ^ 2 + x 1 ^ 2))) • Pi.single 2 (1 : ℝ)) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [← pderiv_eq_fderiv ((ha_cd k).differentiable (by simp) (γ s)),
          ← pderiv_eq_fderiv ((ha_cd k).differentiable (by simp) (γ s)),
          ← pderiv_eq_fderiv ((ha_cd k).differentiable (by simp) (γ s))]
      simp only [γ]
      rw [hrel13, hrel23]
      ring
    rwa [hval] at hcomp
  have hconst := is_const_of_deriv_eq_zero (fun s => (hγ_deriv s).differentiableAt)
    (fun s => (hγ_deriv s).deriv) 1 0
  have hγ1 : γ 1 = mkPhase (x 0) (x 1) (x 2) 0 0 0 := by
    simp [γ]
  have hγ0 : γ 0 = mkPhase 0 0 (arnoldH 0 0 (mkPhase (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) 0 0 0 := by
    ext j; fin_cases j <;> simp [γ, arnoldH, mkPhase] <;> ring
  rw [← hγ1, hconst, hγ0]

/-- If `H : ℝ × Phase → ℝ` is `C^∞` on `{|s| < ε₀}` and `∀ j ≤ n, ∀ y, ∂_s^j H(0, y) = 0`,
then for any smooth curve `γ : ℝ → Phase`, `iteratedDeriv n (fun s => H (s, γ s)) 0 = 0`. -/
private lemma iteratedDeriv_comp_curve_eq_zero {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ (n : ℕ) (H : ℝ × Phase → ℝ),
      ContDiffOn ℝ ⊤ H {p | |p.1| < ε₀} →
      (∀ j ≤ n, ∀ y : Phase, iteratedDeriv j (fun s => H (s, y)) 0 = 0) →
      ∀ (γ : ℝ → Phase), ContDiff ℝ ⊤ γ →
        iteratedDeriv n (fun s => H (s, γ s)) 0 = 0 := by
  have hopen : IsOpen ({p : ℝ × Phase | |p.1| < ε₀}) :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  cases n with
  | zero =>
    intro H _ hvan γ _
    simpa using hvan 0 le_rfl (γ 0)
  | succ n =>
    intro H hH hvan γ hγ
    rw [iteratedDeriv_succ']
    have hev : deriv (fun s => H (s, γ s)) =ᶠ[𝓝 0]
        fun s => deriv (fun u => H (u, γ s)) s +
          ∑ i : Fin 6, pderiv (fun y => H (s, y)) i (γ s) * deriv (fun u => γ u i) s := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with s hs
      have hH_at : HasFDerivAt H (fderiv ℝ H (s, γ s)) (s, γ s) :=
        ((hH.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
      have hγ_at : HasDerivAt γ (deriv γ s) s := (hγ.differentiable (by simp) s).hasDerivAt
      have hpair : HasDerivAt (fun u : ℝ => (u, γ u)) ((1 : ℝ), deriv γ s) s := by
        simpa using ((hasDerivAt_id s).hasFDerivAt.prodMk hγ_at.hasFDerivAt).hasDerivAt
      have hcomp := hH_at.comp_hasDerivAt s hpair
      rw [show (fun s => H (s, γ s)) = H ∘ fun u => (u, γ u) from rfl, hcomp.deriv]
      have hvec : ((1 : ℝ), deriv γ s) = ((1 : ℝ), (0 : Phase)) +
          ∑ i : Fin 6, (deriv γ s i) • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · ext j
          simp [Prod.snd_sum, Pi.single_apply]
      rw [hvec, map_add, map_sum]
      congr 1
      · have hd1 : HasDerivAt (fun u : ℝ => (u, γ s)) ((1 : ℝ), (0 : Phase)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s (γ s))
        exact (hH_at.comp_hasDerivAt s hd1).deriv.symm
      · apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
        congr 1
        · unfold pderiv
          have hd2 : HasDerivAt (fun u : ℝ => (s, Function.update (γ s) i u))
              ((0 : ℝ), Pi.single i (1 : ℝ)) (γ s i) :=
            (hasDerivAt_const (γ s i) s).prodMk (hasDerivAt_update (γ s) i (γ s i))
          have hH_at' : HasFDerivAt H (fderiv ℝ H (s, γ s)) (s, Function.update (γ s) i (γ s i)) := by
            simpa [Function.update_eq_self] using hH_at
          exact (hH_at'.comp_hasDerivAt (γ s i) hd2).deriv.symm
        · have hpi := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt s hγ_at
          exact hpi.deriv.symm
    rw [hev.iteratedDeriv_eq n]
    let H_s : ℝ × Phase → ℝ := fun p => deriv (fun u => H (u, p.2)) p.1
    have hHs_cd : ContDiffOn ℝ ⊤ H_s {p | |p.1| < ε₀} := by
      simpa [H_s, iteratedDeriv_one] using contDiffOn_iteratedDeriv_param hH 1
    have hHs_van : ∀ j ≤ n, ∀ y : Phase, iteratedDeriv j (fun s => H_s (s, y)) 0 = 0 := by
      intro j hj y
      have heq : (fun s => H_s (s, y)) = deriv (fun s => H (s, y)) := rfl
      rw [heq, ← iteratedDeriv_succ']
      exact hvan (j + 1) (Nat.succ_le_succ hj) y
    have hterm0 : iteratedDeriv n (fun s => H_s (s, γ s)) 0 = 0 :=
      ih n (Nat.lt_succ_self n) H_s hHs_cd hHs_van γ hγ
    have hcd0 : ContDiffAt ℝ (n : ℕ) (fun s => H_s (s, γ s)) 0 :=
      ((hHs_cd.contDiffAt (hopen.mem_nhds (by simpa using hε₀))).comp 0
        (contDiffAt_id.prodMk hγ.contDiffAt)).of_le (by simp)
    have hcd_i : ∀ i : Fin 6, ContDiffAt ℝ (n : ℕ)
        (fun s => pderiv (fun y => H (s, y)) i (γ s) * deriv (fun u => γ u i) s) 0 := by
      intro i
      let Hi : ℝ × Phase → ℝ := fun p => fderiv ℝ H p (0, Pi.single i 1)
      have hHi_cd : ContDiffOn ℝ ⊤ Hi {p | |p.1| < ε₀} :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn
          (hH.fderiv_of_isOpen hopen (by simp))
      have hevi : (fun s => pderiv (fun y => H (s, y)) i (γ s)) =ᶠ[𝓝 0] fun s => Hi (s, γ s) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with s hs
        unfold pderiv Hi
        have hd2 : HasDerivAt (fun u : ℝ => (s, Function.update (γ s) i u))
            ((0 : ℝ), Pi.single i (1 : ℝ)) (γ s i) :=
          (hasDerivAt_const (γ s i) s).prodMk (hasDerivAt_update (γ s) i (γ s i))
        have hH_at' : HasFDerivAt H (fderiv ℝ H (s, γ s)) (s, Function.update (γ s) i (γ s i)) := by
          simpa [Function.update_eq_self] using
            ((hH.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
        exact (hH_at'.comp_hasDerivAt (γ s i) hd2).deriv
      have hc1 : ContDiffAt ℝ (n : ℕ) (fun s => pderiv (fun y => H (s, y)) i (γ s)) 0 :=
        (((hHi_cd.contDiffAt (hopen.mem_nhds (by simpa using hε₀))).comp 0
          (contDiffAt_id.prodMk hγ.contDiffAt)).congr_of_eventuallyEq hevi).of_le (by simp)
      have hc2 : ContDiffAt ℝ (n : ℕ) (fun s => deriv (fun u => γ u i) s) 0 :=
        ((contDiff_deriv_top ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).contDiff.comp hγ)).contDiffAt).of_le (by simp)
      exact hc1.mul hc2
    have hterm_i : ∀ i : Fin 6, iteratedDeriv n
        (fun s => pderiv (fun y => H (s, y)) i (γ s) * deriv (fun u => γ u i) s) 0 = 0 := by
      intro i
      let Hi : ℝ × Phase → ℝ := fun p => fderiv ℝ H p (0, Pi.single i 1)
      have hHi_cd : ContDiffOn ℝ ⊤ Hi {p | |p.1| < ε₀} :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn
          (hH.fderiv_of_isOpen hopen (by simp))
      have hevi : (fun s => pderiv (fun y => H (s, y)) i (γ s)) =ᶠ[𝓝 0] fun s => Hi (s, γ s) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with s hs
        unfold pderiv Hi
        have hd2 : HasDerivAt (fun u : ℝ => (s, Function.update (γ s) i u))
            ((0 : ℝ), Pi.single i (1 : ℝ)) (γ s i) :=
          (hasDerivAt_const (γ s i) s).prodMk (hasDerivAt_update (γ s) i (γ s i))
        have hH_at' : HasFDerivAt H (fderiv ℝ H (s, γ s)) (s, Function.update (γ s) i (γ s i)) := by
          simpa [Function.update_eq_self] using
            ((hH.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
        exact (hH_at'.comp_hasDerivAt (γ s i) hd2).deriv
      have hHi_van : ∀ j ≤ n, ∀ y : Phase, iteratedDeriv j (fun s => Hi (s, y)) 0 = 0 := by
        intro j hj y
        have hev_y : (fun s => Hi (s, y)) =ᶠ[𝓝 0] fun s => pderiv (fun z => H (s, z)) i y := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with s hs
          unfold pderiv Hi
          have hd2 : HasDerivAt (fun u : ℝ => (s, Function.update y i u))
              ((0 : ℝ), Pi.single i (1 : ℝ)) (y i) :=
            (hasDerivAt_const (y i) s).prodMk (hasDerivAt_update y i (y i))
          have hH_at' : HasFDerivAt H (fderiv ℝ H (s, y)) (s, Function.update y i (y i)) := by
            simpa [Function.update_eq_self] using
              ((hH.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
          exact (hH_at'.comp_hasDerivAt (y i) hd2).deriv.symm
        rw [hev_y.iteratedDeriv_eq j, ← pderiv_iteratedDeriv_param hε₀ hH i j (by simpa using hε₀) y]
        have hzero : (fun z => iteratedDeriv j (fun s => H (s, z)) 0) = fun _ => 0 :=
          funext fun z => hvan j (Nat.le_succ_of_le hj) z
        rw [hzero]; simp [pderiv]
      have hc1 : ContDiffAt ℝ (n : ℕ) (fun s => Hi (s, γ s)) 0 :=
        ((hHi_cd.contDiffAt (hopen.mem_nhds (by simpa using hε₀))).comp 0
          (contDiffAt_id.prodMk hγ.contDiffAt)).of_le (by simp)
      have hc2 : ContDiffAt ℝ (n : ℕ) (fun s => deriv (fun u => γ u i) s) 0 :=
        ((contDiff_deriv_top ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).contDiff.comp hγ)).contDiffAt).of_le (by simp)
      have hev_prod : (fun s => pderiv (fun y => H (s, y)) i (γ s) * deriv (fun u => γ u i) s) =ᶠ[𝓝 0]
          (fun s => Hi (s, γ s)) * (fun s => deriv (fun u => γ u i) s) := by
        filter_upwards [hevi] with s hs; simp [hs]
      rw [hev_prod.iteratedDeriv_eq n, iteratedDeriv_mul hc1 hc2]
      apply Finset.sum_eq_zero
      intro r hr
      have hle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hr0 : iteratedDeriv r (fun s => Hi (s, γ s)) 0 = 0 :=
        ih r (Nat.lt_succ_of_le hle) Hi hHi_cd (fun j hj y => hHi_van j (le_trans hj hle) y) γ hγ
      simp [hr0]
    have hcd_sum : ContDiffAt ℝ (n : ℕ)
        (fun s => ∑ i : Fin 6, pderiv (fun y => H (s, y)) i (γ s) * deriv (fun u => γ u i) s) 0 :=
      ContDiffAt.sum fun i _ => hcd_i i
    rw [iteratedDeriv_fun_add hcd0 hcd_sum, hterm0, zero_add,
      iteratedDeriv_fun_sum (fun i _ => hcd_i i)]
    exact Finset.sum_eq_zero fun i _ => hterm_i i

/-- **Core Theorem for `(A, G)`**: If `A, G : ℝ × Phase → ℝ` are real-analytic on `{|ε| < ε₀}`,
`2π`-periodic in `(θ₁, θ₂, θ₃)`, and satisfy:
1. `L0 (A ε) + ε * LA (A ε) = 0`
2. `L0 (G ε) + ε * LA (G ε) + ε * LB (A ε) = 0`
then `A (ε, x) = A (ε, mkPhase 0 0 (arnoldH ε 0 x) 0 0 0)` for all `|ε| < ε₀` and `x : Phase`. -/
private theorem core_theorem_AG {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {A G : ℝ × Phase → ℝ}
    (hA_an : AnalyticOnNhd ℝ A {p | |p.1| < ε₀})
    (hG_an : AnalyticOnNhd ℝ G {p | |p.1| < ε₀})
    (hA_per : ∀ ε, |ε| < ε₀ → IsAnglePeriodic (fun x => A (ε, x)))
    (hG_per : ∀ ε, |ε| < ε₀ → IsAnglePeriodic (fun x => G (ε, x)))
    (hA_eq : ∀ ε, |ε| < ε₀ → ∀ x, L0 (fun y => A (ε, y)) x + ε * LA (fun y => A (ε, y)) x = 0)
    (hG_eq : ∀ ε, |ε| < ε₀ → ∀ x,
      L0 (fun y => G (ε, y)) x + ε * LA (fun y => G (ε, y)) x + ε * LB (fun y => A (ε, y)) x = 0) :
    ∀ ε, |ε| < ε₀ → ∀ x : Phase,
      A (ε, x) = A (ε, mkPhase 0 0 (arnoldH ε 0 x) 0 0 0) := by
  have hopen : IsOpen ({p : ℝ × Phase | |p.1| < ε₀}) :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  -- Define B(x) = (1 - cos θ₂)(sin θ₁ + sin θ₃)
  let B : Phase → ℝ := fun x => (1 - Real.cos (x 4)) * (Real.sin (x 3) + Real.sin (x 5))
  have hB_an : AnalyticOnNhd ℝ B Set.univ := by
    unfold B
    have h4 : AnalyticOnNhd ℝ (fun x : Phase => Real.cos (x 4)) Set.univ :=
      Real.analyticOnNhd_cos.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) (4 : Fin 6)).analyticOnNhd Set.univ)
        (Set.mapsTo_univ _ _)
    have h3 : AnalyticOnNhd ℝ (fun x : Phase => Real.sin (x 3)) Set.univ :=
      Real.analyticOnNhd_sin.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) (3 : Fin 6)).analyticOnNhd Set.univ)
        (Set.mapsTo_univ _ _)
    have h5 : AnalyticOnNhd ℝ (fun x : Phase => Real.sin (x 5)) Set.univ :=
      Real.analyticOnNhd_sin.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) (5 : Fin 6)).analyticOnNhd Set.univ)
        (Set.mapsTo_univ _ _)
    exact (analyticOnNhd_const.sub h4).mul (h3.add h5)
  have hB_per : IsAnglePeriodic B := fun x => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [B, Function.update, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hB_pderiv : ∀ x, L0 B x + 0 * LA B x = -(LB (arnoldH 0 0) x) := by
    intro x; simp [L0, LB, B, arnoldH, pderiv]; ring
  -- Key identity: for any smooth φ : ℝ → ℝ and ε : ℝ,
  --   L0 (φ ∘ H_{ε,0}) + ε * LA (φ ∘ H_{ε,0}) = 0
  --   L0 (ε * φ'(H_{ε,0}) * B) + ε * LA (ε * φ'(H_{ε,0}) * B) + ε * LB (φ ∘ H_{ε,0}) = 0!
  have hphi_eq : ∀ (φ : ℝ → ℝ), ContDiff ℝ ⊤ φ → ∀ (ε : ℝ) (x : Phase),
      (L0 (fun y => φ (arnoldH ε 0 y)) x + ε * LA (fun y => φ (arnoldH ε 0 y)) x = 0) ∧
      (L0 (fun y => ε * deriv φ (arnoldH ε 0 y) * B y) x +
       ε * LA (fun y => ε * deriv φ (arnoldH ε 0 y) * B y) x +
       ε * LB (fun y => φ (arnoldH ε 0 y)) x = 0) := by
    intro φ hφ ε x
    have hH_cd := arnoldH_contDiff ε 0
    have hB_cd : ContDiff ℝ ⊤ B := AnalyticOnNhd.contDiff_univ hB_an
    have hp_comp : ∀ i : Fin 6,
        pderiv (fun y => φ (arnoldH ε 0 y)) i x = deriv φ (arnoldH ε 0 x) * pderiv (arnoldH ε 0) i x :=
      fun i => pderiv_comp_scalar ((hφ.differentiable (by simp) _)) (hH_cd.differentiable (by simp) x)
    have h1 : L0 (fun y => φ (arnoldH ε 0 y)) x + ε * LA (fun y => φ (arnoldH ε 0 y)) x = 0 := by
      unfold L0 LA
      rw [hp_comp 3, hp_comp 4, hp_comp 5, hp_comp 1,
        pderiv_arnoldH_3, pderiv_arnoldH_4, pderiv_arnoldH_5, pderiv_arnoldH_1]
      ring
    refine ⟨h1, ?_⟩
    -- Compute pderiv of y ↦ ε * deriv φ (arnoldH ε 0 y) * B y
    have hφ' : ContDiff ℝ ⊤ (deriv φ) := contDiff_deriv_top hφ
    have hp_prod : ∀ i : Fin 6,
        pderiv (fun y => ε * deriv φ (arnoldH ε 0 y) * B y) i x =
          ε * deriv (deriv φ) (arnoldH ε 0 x) * pderiv (arnoldH ε 0) i x * B x +
          ε * deriv φ (arnoldH ε 0 x) * pderiv B i x := by
      intro i
      unfold pderiv
      have hdH : HasDerivAt (fun t => arnoldH ε 0 (Function.update x i t)) (pderiv (arnoldH ε 0) i x) (x i) := by
        have hf' : HasFDerivAt (arnoldH ε 0) (fderiv ℝ (arnoldH ε 0) x) (Function.update x i (x i)) := by
          simpa [Function.update_eq_self] using (hH_cd.differentiable (by simp) x).hasFDerivAt
        have hcomp := hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
        rwa [← pderiv_eq_fderiv (hH_cd.differentiable (by simp) x)] at hcomp
      have hdφ' : HasDerivAt (fun t => deriv φ (arnoldH ε 0 (Function.update x i t)))
          (deriv (deriv φ) (arnoldH ε 0 x) * pderiv (arnoldH ε 0) i x) (x i) := by
        have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) (arnoldH ε 0 (Function.update x i (x i))))
            (arnoldH ε 0 (Function.update x i (x i))) := by
          simpa [Function.update_eq_self] using (hφ'.differentiable (by simp) (arnoldH ε 0 x)).hasDerivAt
        simpa [Function.comp_def, Function.update_eq_self] using h2.comp (x i) hdH
      have hdB : HasDerivAt (fun t => B (Function.update x i t)) (pderiv B i x) (x i) := by
        have hf' : HasFDerivAt B (fderiv ℝ B x) (Function.update x i (x i)) := by
          simpa [Function.update_eq_self] using (hB_cd.differentiable (by simp) x).hasFDerivAt
        have hcomp := hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
        rwa [← pderiv_eq_fderiv (hB_cd.differentiable (by simp) x)] at hcomp
      have htot := (hdφ'.const_mul ε).fun_mul hdB
      simpa [Function.update_eq_self, mul_assoc, pderiv] using htot.deriv
    have hpB1 : pderiv B 1 x = 0 := by
      unfold pderiv B; simp [Function.update]
    have hpB3 : pderiv B 3 x = (1 - Real.cos (x 4)) * Real.cos (x 3) := by
      unfold pderiv B
      have hd : HasDerivAt (fun t => (1 - Real.cos (x 4)) * (Real.sin t + Real.sin (x 5)))
          ((1 - Real.cos (x 4)) * Real.cos (x 3)) (x 3) := by
        simpa using ((Real.hasDerivAt_sin (x 3)).add_const (Real.sin (x 5))).const_mul (1 - Real.cos (x 4))
      simpa [Function.update] using hd.deriv
    have hpB4 : pderiv B 4 x = Real.sin (x 4) * (Real.sin (x 3) + Real.sin (x 5)) := by
      unfold pderiv B
      have hd : HasDerivAt (fun t => (1 - Real.cos t) * (Real.sin (x 3) + Real.sin (x 5)))
          (Real.sin (x 4) * (Real.sin (x 3) + Real.sin (x 5))) (x 4) := by
        have h1 : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin (x 4)) (x 4) := by
          simpa using (hasDerivAt_const (x 4) (1 : ℝ)).fun_sub (Real.hasDerivAt_cos (x 4))
        exact h1.mul_const _
      simpa [Function.update] using hd.deriv
    have hpB5 : pderiv B 5 x = (1 - Real.cos (x 4)) * Real.cos (x 5) := by
      unfold pderiv B
      have hd : HasDerivAt (fun t => (1 - Real.cos (x 4)) * (Real.sin (x 3) + Real.sin t))
          ((1 - Real.cos (x 4)) * Real.cos (x 5)) (x 5) := by
        simpa using ((Real.hasDerivAt_sin (x 5)).const_add (Real.sin (x 3))).const_mul (1 - Real.cos (x 4))
      simpa [Function.update] using hd.deriv
    unfold L0 LA LB
    rw [hp_prod 3, hp_prod 4, hp_prod 5, hp_prod 1,
      hp_comp 0, hp_comp 1, hp_comp 2,
      pderiv_arnoldH_0, pderiv_arnoldH_1, pderiv_arnoldH_2,
      pderiv_arnoldH_3, pderiv_arnoldH_4, pderiv_arnoldH_5,
      hpB1, hpB3, hpB4, hpB5]
    ring
  -- Induction on k: for every k, there exist A_k, G_k satisfying the same equations with
  -- A_k(ε, x) = A(ε, x) - ∑_{j<k} ε^j φ_j(arnoldH ε 0 x) and ∂_ε^j A_k(0, x) = 0 for all j < k!
  have hind : ∀ k : ℕ, ∃ (A' G' : ℝ × Phase → ℝ),
      AnalyticOnNhd ℝ A' {p | |p.1| < ε₀} ∧
      AnalyticOnNhd ℝ G' {p | |p.1| < ε₀} ∧
      (∀ ε, |ε| < ε₀ → IsAnglePeriodic (fun x => A' (ε, x))) ∧
      (∀ ε, |ε| < ε₀ → IsAnglePeriodic (fun x => G' (ε, x))) ∧
      (∀ ε, |ε| < ε₀ → ∀ x, L0 (fun y => A' (ε, y)) x + ε * LA (fun y => A' (ε, y)) x = 0) ∧
      (∀ ε, |ε| < ε₀ → ∀ x,
        L0 (fun y => G' (ε, y)) x + ε * LA (fun y => G' (ε, y)) x + ε * LB (fun y => A' (ε, y)) x = 0) ∧
      (∀ j < k, ∀ x, iteratedDeriv j (fun ε => A' (ε, x)) 0 = 0) ∧
      (∀ ε, |ε| < ε₀ → ∀ x,
        A' (ε, x) - A' (ε, mkPhase 0 0 (arnoldH ε 0 x) 0 0 0) =
        A (ε, x) - A (ε, mkPhase 0 0 (arnoldH ε 0 x) 0 0 0)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨A, G, hA_an, hG_an, hA_per, hG_per, hA_eq, hG_eq, fun j hj => absurd hj (Nat.not_lt_zero j),
        fun _ _ _ => rfl⟩
    | succ k ih =>
      rcases ih with ⟨Ak, Gk, hAk_an, hGk_an, hAk_per, hGk_per, hAk_eq, hGk_eq, hAk_van, hAk_diff⟩
      -- Extract ε-Taylor coefficients a_n, g_n of Ak, Gk at ε = 0
      let a : ℕ → Phase → ℝ := fun n x => iteratedDeriv n (fun ε => Ak (ε, x)) 0 / (n.factorial : ℝ)
      let g : ℕ → Phase → ℝ := fun n x => iteratedDeriv n (fun ε => Gk (ε, x)) 0 / (n.factorial : ℝ)
      have ha_an_all : ∀ n, AnalyticOnNhd ℝ (a n) Set.univ := fun n => by
        have h1 := analyticOnNhd_iteratedDeriv_param hAk_an n
        have h2 := h1.comp ((analyticOnNhd_const (v := (0 : ℝ)) (s := Set.univ)).prod analyticOnNhd_id)
          (fun x _ => by simpa using hε₀)
        simpa only [a, Function.comp_def] using
          h2.div (analyticOnNhd_const (v := (n.factorial : ℝ)) (s := Set.univ)) (fun _ _ => by positivity)
      have hg_an_all : ∀ n, AnalyticOnNhd ℝ (g n) Set.univ := fun n => by
        have h1 := analyticOnNhd_iteratedDeriv_param hGk_an n
        have h2 := h1.comp ((analyticOnNhd_const (v := (0 : ℝ)) (s := Set.univ)).prod analyticOnNhd_id)
          (fun x _ => by simpa using hε₀)
        simpa only [g, Function.comp_def] using
          h2.div (analyticOnNhd_const (v := (n.factorial : ℝ)) (s := Set.univ)) (fun _ _ => by positivity)
      have ha_cd : ∀ n, ContDiff ℝ ⊤ (a n) := fun n => AnalyticOnNhd.contDiff_univ (ha_an_all n)
      have hg_cd : ∀ n, ContDiff ℝ ⊤ (g n) := fun n => AnalyticOnNhd.contDiff_univ (hg_an_all n)
      have ha_per : ∀ n, IsAnglePeriodic (a n) := fun n x => by
        refine ⟨?_, ?_, ?_⟩
        · simp only [a]; congr 1
          have hev : (fun ε => Ak (ε, Function.update x 3 (x 3 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun ε => Ak (ε, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
            exact (hAk_per ε hε x).1
          exact hev.iteratedDeriv_eq n
        · simp only [a]; congr 1
          have hev : (fun ε => Ak (ε, Function.update x 4 (x 4 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun ε => Ak (ε, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
            exact (hAk_per ε hε x).2.1
          exact hev.iteratedDeriv_eq n
        · simp only [a]; congr 1
          have hev : (fun ε => Ak (ε, Function.update x 5 (x 5 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun ε => Ak (ε, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
            exact (hAk_per ε hε x).2.2
          exact hev.iteratedDeriv_eq n
      have hg_per : ∀ n, IsAnglePeriodic (g n) := fun n x => by
        refine ⟨?_, ?_, ?_⟩
        · simp only [g]; congr 1
          have hev : (fun ε => Gk (ε, Function.update x 3 (x 3 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun ε => Gk (ε, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
            exact (hGk_per ε hε x).1
          exact hev.iteratedDeriv_eq n
        · simp only [g]; congr 1
          have hev : (fun ε => Gk (ε, Function.update x 4 (x 4 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun ε => Gk (ε, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
            exact (hGk_per ε hε x).2.1
          exact hev.iteratedDeriv_eq n
        · simp only [g]; congr 1
          have hev : (fun ε => Gk (ε, Function.update x 5 (x 5 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun ε => Gk (ε, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
            exact (hGk_per ε hε x).2.2
          exact hev.iteratedDeriv_eq n
      -- Helper: iteratedDeriv n of L0, LA, LB at ε = 0
      have hAk_cd : ContDiffOn ℝ ⊤ Ak {p | |p.1| < ε₀} := (hAk_an.contDiffOn hopen.uniqueDiffOn).of_le le_top
      have hGk_cd : ContDiffOn ℝ ⊤ Gk {p | |p.1| < ε₀} := (hGk_an.contDiffOn hopen.uniqueDiffOn).of_le le_top
      have hp_comm_A : ∀ i n x,
          pderiv (a n) i x = iteratedDeriv n (fun ε => pderiv (fun y => Ak (ε, y)) i x) 0 / (n.factorial : ℝ) := by
        intro i n x
        have h := pderiv_iteratedDeriv_param hε₀ hAk_cd i n (t := 0) (by simpa using hε₀) x
        have hcd := contDiffOn_iteratedDeriv_param hAk_cd n
        have hdiff : DifferentiableAt ℝ (fun y => iteratedDeriv n (fun s => Ak (s, y)) 0) x :=
          ((contDiffOn_univ.mp (hcd.comp
            (show ContDiff ℝ ⊤ (fun y : Phase => ((0 : ℝ), y)) from contDiff_const.prodMk contDiff_id).contDiffOn
            (fun y _ => by simpa using hε₀))).differentiable (by simp) x)
        have hdiv : a n = fun y => (1 / (n.factorial : ℝ)) * iteratedDeriv n (fun s => Ak (s, y)) 0 := by
          ext y; simp [a, div_eq_inv_mul]
        rw [hdiv, pderiv_const_mul _ hdiff, h]; ring
      have hp_comm_G : ∀ i n x,
          pderiv (g n) i x = iteratedDeriv n (fun ε => pderiv (fun y => Gk (ε, y)) i x) 0 / (n.factorial : ℝ) := by
        intro i n x
        have h := pderiv_iteratedDeriv_param hε₀ hGk_cd i n (t := 0) (by simpa using hε₀) x
        have hcd := contDiffOn_iteratedDeriv_param hGk_cd n
        have hdiff : DifferentiableAt ℝ (fun y => iteratedDeriv n (fun s => Gk (s, y)) 0) x :=
          ((contDiffOn_univ.mp (hcd.comp
            (show ContDiff ℝ ⊤ (fun y : Phase => ((0 : ℝ), y)) from contDiff_const.prodMk contDiff_id).contDiffOn
            (fun y _ => by simpa using hε₀))).differentiable (by simp) x)
        have hdiv : g n = fun y => (1 / (n.factorial : ℝ)) * iteratedDeriv n (fun s => Gk (s, y)) 0 := by
          ext y; simp [g, div_eq_inv_mul]
        rw [hdiv, pderiv_const_mul _ hdiff, h]; ring
      -- Smoothness of ε ↦ pderiv (Ak ε) i x at 0
      have hcd_pA : ∀ i x, ContDiffAt ℝ ⊤ (fun ε => pderiv (fun y => Ak (ε, y)) i x) 0 := by
        intro i x
        have hev : (fun ε => pderiv (fun y => Ak (ε, y)) i x) =ᶠ[𝓝 0]
            fun ε => fderiv ℝ Ak (ε, x) (0, Pi.single i 1) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
          unfold pderiv
          have hd : HasDerivAt (fun u : ℝ => (ε, Function.update x i u)) ((0 : ℝ), Pi.single i (1 : ℝ)) (x i) :=
            (hasDerivAt_const (x i) ε).prodMk (hasDerivAt_update x i (x i))
          have hfd : HasFDerivAt Ak (fderiv ℝ Ak (ε, x)) (ε, Function.update x i (x i)) := by
            simpa [Function.update_eq_self] using ((hAk_cd.contDiffAt (hopen.mem_nhds hε)).differentiableAt (by simp)).hasFDerivAt
          exact (hfd.comp_hasDerivAt (x i) hd).deriv
        have hcd0 : ContDiffAt ℝ ⊤ (fun ε => fderiv ℝ Ak (ε, x) (0, Pi.single i 1)) 0 :=
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).contDiff.contDiffAt).comp 0
            (((hAk_cd.fderiv_of_isOpen hopen (by simp)).contDiffAt (hopen.mem_nhds (by simpa using hε₀))).comp 0
              (contDiffAt_id.prodMk contDiffAt_const))
        exact hcd0.congr_of_eventuallyEq hev
      have hcd_pG : ∀ i x, ContDiffAt ℝ ⊤ (fun ε => pderiv (fun y => Gk (ε, y)) i x) 0 := by
        intro i x
        have hev : (fun ε => pderiv (fun y => Gk (ε, y)) i x) =ᶠ[𝓝 0]
            fun ε => fderiv ℝ Gk (ε, x) (0, Pi.single i 1) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
          unfold pderiv
          have hd : HasDerivAt (fun u : ℝ => (ε, Function.update x i u)) ((0 : ℝ), Pi.single i (1 : ℝ)) (x i) :=
            (hasDerivAt_const (x i) ε).prodMk (hasDerivAt_update x i (x i))
          have hfd : HasFDerivAt Gk (fderiv ℝ Gk (ε, x)) (ε, Function.update x i (x i)) := by
            simpa [Function.update_eq_self] using ((hGk_cd.contDiffAt (hopen.mem_nhds hε)).differentiableAt (by simp)).hasFDerivAt
          exact (hfd.comp_hasDerivAt (x i) hd).deriv
        have hcd0 : ContDiffAt ℝ ⊤ (fun ε => fderiv ℝ Gk (ε, x) (0, Pi.single i 1)) 0 :=
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).contDiff.contDiffAt).comp 0
            (((hGk_cd.fderiv_of_isOpen hopen (by simp)).contDiffAt (hopen.mem_nhds (by simpa using hε₀))).comp 0
              (contDiffAt_id.prodMk contDiffAt_const))
        exact hcd0.congr_of_eventuallyEq hev
      -- Verify ha0, ha_rec, hg0, hg_rec by taking iteratedDeriv at ε = 0!
      have ha0 : ∀ x, L0 (a 0) x = 0 := by
        intro x
        have h := hAk_eq 0 (by simpa using hε₀) x
        simpa [a, L0] using h
      have hg0 : ∀ x, L0 (g 0) x = 0 := by
        intro x
        have h := hGk_eq 0 (by simpa using hε₀) x
        simpa [g, L0] using h
      have hiter_L0_A : ∀ n x, iteratedDeriv n (fun ε => L0 (fun y => Ak (ε, y)) x) 0 =
          (n.factorial : ℝ) * L0 (a n) x := by
        intro n x
        unfold L0
        have h3 := (hcd_pA 3 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        have h4 := (hcd_pA 4 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        have h5 := (hcd_pA 5 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        rw [iteratedDeriv_fun_add ((contDiffAt_const.mul h3).add (contDiffAt_const.mul h4)) h5,
          iteratedDeriv_fun_add (contDiffAt_const.mul h3) (contDiffAt_const.mul h4),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          hp_comm_A 3 n x, hp_comm_A 4 n x, hp_comm_A 5 n x]
        have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfac]
      have hiter_LA_A : ∀ n x, iteratedDeriv n (fun ε => LA (fun y => Ak (ε, y)) x) 0 =
          (n.factorial : ℝ) * LA (a n) x := by
        intro n x
        unfold LA
        rw [iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field, hp_comm_A 1 n x]
        have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfac]
      have hiter_LB_A : ∀ n x, iteratedDeriv n (fun ε => LB (fun y => Ak (ε, y)) x) 0 =
          (n.factorial : ℝ) * LB (a n) x := by
        intro n x
        unfold LB
        have h0 := (hcd_pA 0 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        have h1 := (hcd_pA 1 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        have h2 := (hcd_pA 2 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        rw [iteratedDeriv_fun_neg,
          iteratedDeriv_fun_add ((contDiffAt_const.mul h0).add (contDiffAt_const.mul h1))
            (contDiffAt_const.mul h2),
          iteratedDeriv_fun_add (contDiffAt_const.mul h0) (contDiffAt_const.mul h1),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          hp_comm_A 0 n x, hp_comm_A 1 n x, hp_comm_A 2 n x]
        have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfac]
      have hiter_L0_G : ∀ n x, iteratedDeriv n (fun ε => L0 (fun y => Gk (ε, y)) x) 0 =
          (n.factorial : ℝ) * L0 (g n) x := by
        intro n x
        unfold L0
        have h3 := (hcd_pG 3 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        have h4 := (hcd_pG 4 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        have h5 := (hcd_pG 5 x).of_le (by simp : (n : WithTop ℕ∞) ≤ ⊤)
        rw [iteratedDeriv_fun_add ((contDiffAt_const.mul h3).add (contDiffAt_const.mul h4)) h5,
          iteratedDeriv_fun_add (contDiffAt_const.mul h3) (contDiffAt_const.mul h4),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          hp_comm_G 3 n x, hp_comm_G 4 n x, hp_comm_G 5 n x]
        have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfac]
      have hiter_LA_G : ∀ n x, iteratedDeriv n (fun ε => LA (fun y => Gk (ε, y)) x) 0 =
          (n.factorial : ℝ) * LA (g n) x := by
        intro n x
        unfold LA
        rw [iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field, hp_comm_G 1 n x]
        have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfac]
      have ha_rec : ∀ n x, L0 (a (n + 1)) x + LA (a n) x = 0 := by
        intro n x
        have hev : (fun ε => L0 (fun y => Ak (ε, y)) x + ε * LA (fun y => Ak (ε, y)) x) =ᶠ[𝓝 0]
            fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
          exact hAk_eq ε hε x
        have h0 := hev.iteratedDeriv_eq (n + 1)
        simp only [iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte] at h0
        have hc1 : ContDiffAt ℝ (n + 1 : ℕ) (fun ε => L0 (fun y => Ak (ε, y)) x) 0 := by
          unfold L0
          exact (((contDiffAt_const.mul (hcd_pA 3 x)).add (contDiffAt_const.mul (hcd_pA 4 x))).add
            (hcd_pA 5 x)).of_le (by simp)
        have hc2 : ContDiffAt ℝ ⊤ (fun ε => LA (fun y => Ak (ε, y)) x) 0 := by
          unfold LA; exact (contDiffAt_const.mul (hcd_pA 1 x)).neg
        have hc2' : ContDiffAt ℝ (n + 1 : ℕ) (fun ε => ε * LA (fun y => Ak (ε, y)) x) 0 :=
          (contDiffAt_id.mul hc2).of_le (by simp)
        rw [iteratedDeriv_fun_add hc1 hc2',
          hiter_L0_A (n + 1) x, iteratedDeriv_id_mul_zero hc2 (n + 1)] at h0
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hiter_LA_A n x,
          Nat.factorial_succ, Nat.cast_mul] at h0
        have hfac : ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hfac
        linarith
      have hg_rec : ∀ n x, L0 (g (n + 1)) x + LA (g n) x + LB (a n) x = 0 := by
        intro n x
        have hev : (fun ε => L0 (fun y => Gk (ε, y)) x + ε * LA (fun y => Gk (ε, y)) x +
            ε * LB (fun y => Ak (ε, y)) x) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with ε hε
          exact hGk_eq ε hε x
        have h0 := hev.iteratedDeriv_eq (n + 1)
        simp only [iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte] at h0
        have hc1 : ContDiffAt ℝ (n + 1 : ℕ) (fun ε => L0 (fun y => Gk (ε, y)) x) 0 := by
          unfold L0
          exact (((contDiffAt_const.mul (hcd_pG 3 x)).add (contDiffAt_const.mul (hcd_pG 4 x))).add
            (hcd_pG 5 x)).of_le (by simp)
        have hc2 : ContDiffAt ℝ ⊤ (fun ε => LA (fun y => Gk (ε, y)) x) 0 := by
          unfold LA; exact (contDiffAt_const.mul (hcd_pG 1 x)).neg
        have hc3 : ContDiffAt ℝ ⊤ (fun ε => LB (fun y => Ak (ε, y)) x) 0 := by
          unfold LB
          exact (((contDiffAt_const.mul (hcd_pA 0 x)).add (contDiffAt_const.mul (hcd_pA 1 x))).add
            (contDiffAt_const.mul (hcd_pA 2 x))).neg
        have hc2' : ContDiffAt ℝ (n + 1 : ℕ) (fun ε => ε * LA (fun y => Gk (ε, y)) x) 0 :=
          (contDiffAt_id.mul hc2).of_le (by simp)
        have hc3' : ContDiffAt ℝ (n + 1 : ℕ) (fun ε => ε * LB (fun y => Ak (ε, y)) x) 0 :=
          (contDiffAt_id.mul hc3).of_le (by simp)
        rw [iteratedDeriv_fun_add (hc1.add hc2') hc3',
          iteratedDeriv_fun_add hc1 hc2',
          hiter_L0_G (n + 1) x, iteratedDeriv_id_mul_zero hc2 (n + 1),
          iteratedDeriv_id_mul_zero hc3 (n + 1)] at h0
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hiter_LA_G n x, hiter_LB_A n x,
          Nat.factorial_succ, Nat.cast_mul] at h0
        have hfac : ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hfac
        linarith
      -- Apply leading_term_eq_func_of_H0!
      have ha_van : ∀ j < k, ∀ x, a j x = 0 := fun j hj x => by simp [a, hAk_van j hj x]
      have hlead := leading_term_eq_func_of_H0 ha_cd hg_cd (ha_an_all k) ha_per hg_per
        ha0 ha_rec hg0 hg_rec ha_van
      -- Define φ(h) = a k (mkPhase 0 0 h 0 0 0), subtract ε^k * φ(arnoldH ε 0 x) from Ak
      -- and ε^{k+1} * deriv φ (arnoldH ε 0 x) * B x from Gk!
      let φ : ℝ → ℝ := fun h => a k (mkPhase 0 0 h 0 0 0)
      have hφ_an : AnalyticOnNhd ℝ φ Set.univ := by
        have hmk : AnalyticOnNhd ℝ (fun h : ℝ => mkPhase 0 0 h 0 0 0) Set.univ :=
          analyticOnNhd_mkPhase analyticOnNhd_const analyticOnNhd_const analyticOnNhd_id
            analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const
        exact (ha_an_all k).comp hmk (Set.mapsTo_univ _ _)
      have hφ_cd : ContDiff ℝ ⊤ φ := AnalyticOnNhd.contDiff_univ hφ_an
      let Ak' : ℝ × Phase → ℝ := fun p => Ak p - p.1 ^ k * φ (arnoldH p.1 0 p.2)
      let Gk' : ℝ × Phase → ℝ := fun p => Gk p - p.1 ^ k * (p.1 * deriv φ (arnoldH p.1 0 p.2) * B p.2)
      have hH0_an : AnalyticOnNhd ℝ (fun p : ℝ × Phase => arnoldH p.1 0 p.2) Set.univ :=
        arnoldH_analytic.comp (analyticOnNhd_fst.prod (analyticOnNhd_const.prod analyticOnNhd_snd))
          (Set.mapsTo_univ _ _)
      have hAk'_an : AnalyticOnNhd ℝ Ak' {p | |p.1| < ε₀} :=
        hAk_an.sub (((analyticOnNhd_fst.pow k).mul (hφ_an.comp hH0_an (Set.mapsTo_univ _ _))).mono (Set.subset_univ _))
      have hGk'_an : AnalyticOnNhd ℝ Gk' {p | |p.1| < ε₀} :=
        hGk_an.sub (((analyticOnNhd_fst.pow k).mul
          ((analyticOnNhd_fst.mul (hφ_an.deriv.comp hH0_an (Set.mapsTo_univ _ _))).mul
            (hB_an.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)))).mono (Set.subset_univ _))
      have hAk'_per : ∀ ε, |ε| < ε₀ → IsAnglePeriodic (fun x => Ak' (ε, x)) := by
        intro ε hε x
        have h1 := hAk_per ε hε x; have h2 := arnoldH_periodic ε 0 x
        exact ⟨by simp [Ak', h1.1, h2.1], by simp [Ak', h1.2.1, h2.2.1], by simp [Ak', h1.2.2, h2.2.2]⟩
      have hGk'_per : ∀ ε, |ε| < ε₀ → IsAnglePeriodic (fun x => Gk' (ε, x)) := by
        intro ε hε x
        have h1 := hGk_per ε hε x; have h2 := arnoldH_periodic ε 0 x; have h3 := hB_per x
        exact ⟨by simp [Gk', h1.1, h2.1, h3.1], by simp [Gk', h1.2.1, h2.2.1, h3.2.1],
               by simp [Gk', h1.2.2, h2.2.2, h3.2.2]⟩
      have hAk'_eq : ∀ ε, |ε| < ε₀ → ∀ x,
          L0 (fun y => Ak' (ε, y)) x + ε * LA (fun y => Ak' (ε, y)) x = 0 := by
        intro ε hε x
        have hcd1 : DifferentiableAt ℝ (fun y => Ak (ε, y)) x :=
          ((hAk_an (ε, x) hε).differentiableAt).comp x ((differentiableAt_const (c := ε)).prodMk differentiableAt_id)
        have hcd2 : DifferentiableAt ℝ (fun y => φ (arnoldH ε 0 y)) x :=
          (hφ_cd.differentiable (by simp) _).comp x ((arnoldH_contDiff ε 0).differentiable (by simp) x)
        have hp : ∀ i, pderiv (fun y => Ak' (ε, y)) i x =
            pderiv (fun y => Ak (ε, y)) i x - ε ^ k * pderiv (fun y => φ (arnoldH ε 0 y)) i x := fun i => by
          simpa [Ak'] using (pderiv_sub hcd1 (hcd2.const_mul (ε ^ k))).trans
            (by rw [pderiv_const_mul _ hcd2])
        have h1 := hAk_eq ε hε x
        have h2 := (hphi_eq φ hφ_cd ε x).1
        unfold L0 LA at h1 h2 ⊢
        rw [hp 3, hp 4, hp 5, hp 1]
        linear_combination h1 - ε ^ k * h2
      have hGk'_eq : ∀ ε, |ε| < ε₀ → ∀ x,
          L0 (fun y => Gk' (ε, y)) x + ε * LA (fun y => Gk' (ε, y)) x + ε * LB (fun y => Ak' (ε, y)) x = 0 := by
        intro ε hε x
        have hcdA1 : DifferentiableAt ℝ (fun y => Ak (ε, y)) x :=
          ((hAk_an (ε, x) hε).differentiableAt).comp x ((differentiableAt_const (c := ε)).prodMk differentiableAt_id)
        have hcdA2 : DifferentiableAt ℝ (fun y => φ (arnoldH ε 0 y)) x :=
          (hφ_cd.differentiable (by simp) _).comp x ((arnoldH_contDiff ε 0).differentiable (by simp) x)
        have hcdG1 : DifferentiableAt ℝ (fun y => Gk (ε, y)) x :=
          ((hGk_an (ε, x) hε).differentiableAt).comp x ((differentiableAt_const (c := ε)).prodMk differentiableAt_id)
        have hcdG2 : DifferentiableAt ℝ (fun y => ε * deriv φ (arnoldH ε 0 y) * B y) x :=
          ((((contDiff_deriv_top hφ_cd).differentiable (by simp) _).comp x
            ((arnoldH_contDiff ε 0).differentiable (by simp) x)).const_mul ε).mul
            ((AnalyticOnNhd.contDiff_univ hB_an).differentiable (by simp) x)
        have hpA : ∀ i, pderiv (fun y => Ak' (ε, y)) i x =
            pderiv (fun y => Ak (ε, y)) i x - ε ^ k * pderiv (fun y => φ (arnoldH ε 0 y)) i x := fun i => by
          simpa [Ak'] using (pderiv_sub hcdA1 (hcdA2.const_mul (ε ^ k))).trans
            (by rw [pderiv_const_mul _ hcdA2])
        have hpG : ∀ i, pderiv (fun y => Gk' (ε, y)) i x =
            pderiv (fun y => Gk (ε, y)) i x -
              ε ^ k * pderiv (fun y => ε * deriv φ (arnoldH ε 0 y) * B y) i x := fun i => by
          simpa [Gk'] using (pderiv_sub hcdG1 (hcdG2.const_mul (ε ^ k))).trans
            (by rw [pderiv_const_mul _ hcdG2])
        have h1 := hGk_eq ε hε x
        have h2 := (hphi_eq φ hφ_cd ε x).2
        unfold L0 LA LB at h1 h2 ⊢
        rw [hpG 3, hpG 4, hpG 5, hpG 1, hpA 0, hpA 1, hpA 2]
        linear_combination h1 - ε ^ k * h2
      -- Vanishing of iteratedDeriv j (fun ε => Ak' (ε, x)) 0 for all j < k + 1!
      have hAk'_van : ∀ j < k + 1, ∀ x, iteratedDeriv j (fun ε => Ak' (ε, x)) 0 = 0 := by
        intro j hj x
        have hc1 : ContDiffAt ℝ (j : ℕ) (fun ε => Ak (ε, x)) 0 :=
          ((hAk_cd.contDiffAt (hopen.mem_nhds (by simpa using hε₀))).comp 0
            (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
        have hc_phi : ContDiffAt ℝ (j : ℕ) (fun ε => φ (arnoldH ε 0 x)) 0 :=
          ((AnalyticOnNhd.contDiff_univ (hφ_an.comp hH0_an (Set.mapsTo_univ _ _))).comp
            (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp)
        have hc2 : ContDiffAt ℝ (j : ℕ) (fun ε => ε ^ k * φ (arnoldH ε 0 x)) 0 :=
          (contDiffAt_id.pow k).mul hc_phi
        have hsub : iteratedDeriv j (fun ε => Ak' (ε, x)) 0 =
            iteratedDeriv j (fun ε => Ak (ε, x)) 0 -
              iteratedDeriv j (fun ε => ε ^ k * φ (arnoldH ε 0 x)) 0 :=
          iteratedDeriv_fun_sub hc1 hc2
        rw [hsub]
        -- Compute iteratedDeriv j (ε^k * ψ(ε)) 0 by Leibniz rule!
        have hpow_d : ∀ (m i : ℕ), iteratedDeriv i (fun ε : ℝ => ε ^ m) 0 =
            if i = m then (m.factorial : ℝ) else 0 := by
          intro m
          induction m with
          | zero =>
            intro i; cases i with
            | zero => simp
            | succ i => simp [iteratedDeriv_const]
          | succ m ih =>
            intro i
            have heq : (fun ε : ℝ => ε ^ (m + 1)) = fun ε => ε * ε ^ m := by
              ext ε; rw [pow_succ']
            have hcm : ContDiffAt ℝ ⊤ (fun ε : ℝ => ε ^ m) 0 := (contDiff_id.pow m).contDiffAt
            rw [heq, iteratedDeriv_id_mul_zero hcm i]
            cases i with
            | zero => simp
            | succ i =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih i]
              by_cases him : i = m
              · subst him; simp [Nat.factorial_succ]
              · simp [him]
        have hleib : iteratedDeriv j (fun ε => ε ^ k * φ (arnoldH ε 0 x)) 0 =
            if j = k then (k.factorial : ℝ) * φ (arnoldH 0 0 x) else 0 := by
          change iteratedDeriv j ((fun ε : ℝ => ε ^ k) * fun ε => φ (arnoldH ε 0 x)) 0 = _
          have hck : ContDiffAt ℝ (j : ℕ) (fun ε : ℝ => ε ^ k) 0 := (contDiffAt_id.pow k)
          rw [iteratedDeriv_mul hck hc_phi]
          have hterm : ∀ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * iteratedDeriv i (fun ε : ℝ => ε ^ k) 0 *
                iteratedDeriv (j - i) (fun ε => φ (arnoldH ε 0 x)) 0 =
              if i = k then (j.choose k : ℝ) * (k.factorial : ℝ) *
                iteratedDeriv (j - k) (fun ε => φ (arnoldH ε 0 x)) 0 else 0 := by
            intro i _
            rw [hpow_d k i]
            split_ifs with hik
            · subst hik; ring
            · ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases hjk : j = k
          · subst hjk; simp
          · have hlt : j < k := by omega
            have hnotmem : k ∉ Finset.range (j + 1) := by simp; omega
            simp [hjk, hnotmem]
        rw [hleib]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, φ]
          have h1 := hlead x
          simp only [a] at h1
          have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
          have h2 : iteratedDeriv j (fun ε => Ak (ε, x)) 0 =
              (j.factorial : ℝ) * (iteratedDeriv j (fun ε => Ak (ε, mkPhase 0 0 (arnoldH 0 0 x) 0 0 0)) 0 /
                (j.factorial : ℝ)) := by
            rw [← h1]; field_simp [hfac]
          linarith
        · simp only [hjk, ↓reduceIte, sub_zero]
          exact hAk_van j (by omega) x
      -- Difference invariance: arnoldH ε 0 (mkPhase 0 0 (arnoldH ε 0 x) 0 0 0) = arnoldH ε 0 x!
      have hAk'_diff : ∀ ε, |ε| < ε₀ → ∀ x,
          Ak' (ε, x) - Ak' (ε, mkPhase 0 0 (arnoldH ε 0 x) 0 0 0) =
          A (ε, x) - A (ε, mkPhase 0 0 (arnoldH ε 0 x) 0 0 0) := by
        intro ε hε x
        have hH_idem : arnoldH ε 0 (mkPhase 0 0 (arnoldH ε 0 x) 0 0 0) = arnoldH ε 0 x := by
          simp [arnoldH, mkPhase]
        simp only [Ak', hH_idem]
        linarith [hAk_diff ε hε x]
      exact ⟨Ak', Gk', hAk'_an, hGk'_an, hAk'_per, hGk'_per, hAk'_eq, hGk'_eq, hAk'_van, hAk'_diff⟩
  -- Close the ε-induction using analyticOnNhd_eq_zero_of_iteratedDeriv_eq_zero!
  intro ε hε x
  let D : ℝ → ℝ := fun s => A (s, x) - A (s, mkPhase 0 0 (arnoldH s 0 x) 0 0 0)
  have hD_an : AnalyticOnNhd ℝ D (Set.Ioo (-ε₀) ε₀) := by
    have hH0_an : AnalyticOnNhd ℝ (fun s : ℝ => arnoldH s 0 x) Set.univ :=
      arnoldH_analytic.comp (analyticOnNhd_id.prod (analyticOnNhd_const.prod analyticOnNhd_const))
        (Set.mapsTo_univ _ _)
    have hmk : AnalyticOnNhd ℝ (fun s : ℝ => (s, mkPhase 0 0 (arnoldH s 0 x) 0 0 0)) (Set.Ioo (-ε₀) ε₀) :=
      analyticOnNhd_id.prod (analyticOnNhd_mkPhase analyticOnNhd_const analyticOnNhd_const
        (hH0_an.mono (Set.subset_univ _)) analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const)
    exact (hA_an.comp (analyticOnNhd_id.prod analyticOnNhd_const)
        (fun s hs => by simp [abs_lt.mpr hs])).sub
      (hA_an.comp hmk (fun s hs => by simp [abs_lt.mpr hs]))
  have hD_deriv : ∀ n, iteratedDeriv n D 0 = 0 := by
    intro n
    rcases hind (n + 1) with ⟨An, _, hAn_an, _, _, _, _, _, hAn_van, hAn_diff⟩
    have hev : D =ᶠ[𝓝 0] fun s => An (s, x) - An (s, mkPhase 0 0 (arnoldH s 0 x) 0 0 0) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε₀)] with s hs
      exact (hAn_diff s hs x).symm
    rw [hev.iteratedDeriv_eq n]
    have hγ : ContDiff ℝ ⊤ (fun s : ℝ => mkPhase 0 0 (arnoldH s 0 x) 0 0 0) := by
      have hH0_an' : AnalyticOnNhd ℝ (fun s : ℝ => arnoldH s 0 x) Set.univ := by
        simpa only [Function.comp_def] using arnoldH_analytic.comp
          (analyticOnNhd_id.prod ((analyticOnNhd_const (v := (0 : ℝ))).prod (analyticOnNhd_const (v := x))))
          (Set.mapsTo_univ _ _)
      have hH0_cd : ContDiff ℝ ⊤ (fun s : ℝ => arnoldH s 0 x) := AnalyticOnNhd.contDiff_univ hH0_an'
      exact contDiff_mkPhase (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ))) hH0_cd
        (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ)))
    have hAn_cd : ContDiffOn ℝ ⊤ An {p | |p.1| < ε₀} := (hAn_an.contDiffOn hopen.uniqueDiffOn).of_le le_top
    have hc1 : ContDiffAt ℝ (n : ℕ) (fun s => An (s, x)) 0 :=
      ((hAn_cd.contDiffAt (hopen.mem_nhds (by simpa using hε₀))).comp 0
        (contDiffAt_id.prodMk (contDiffAt_const (c := x)))).of_le (by simp)
    have hc2 : ContDiffAt ℝ (n : ℕ) (fun s => An (s, mkPhase 0 0 (arnoldH s 0 x) 0 0 0)) 0 :=
      ((hAn_cd.contDiffAt (hopen.mem_nhds (by simpa using hε₀))).comp 0
        (contDiffAt_id.prodMk hγ.contDiffAt)).of_le (by simp)
    rw [iteratedDeriv_fun_sub hc1 hc2, hAn_van n (Nat.lt_succ_self n) x,
      iteratedDeriv_comp_curve_eq_zero hε₀ n An hAn_cd (fun j hj y => hAn_van j (Nat.lt_succ_of_le hj) y) _ hγ, sub_self]
  have h0 := analyticOnNhd_eq_zero_of_iteratedDeriv_eq_zero hε₀ hD_an hD_deriv ε (abs_lt.mp hε)
  linarith

/-- Helper: `iteratedDeriv i (fun s : ℝ => s ^ m) 0 = if i = m then m! else 0`. -/
private lemma iteratedDeriv_pow_zero (m i : ℕ) :
    iteratedDeriv i (fun s : ℝ => s ^ m) 0 = if i = m then (m.factorial : ℝ) else 0 := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [iteratedDeriv_const]
  | succ m ih =>
    have heq : (fun s : ℝ => s ^ (m + 1)) = fun s => s * s ^ m := by ext s; rw [pow_succ']
    have hcd : ContDiffAt ℝ ⊤ (fun s : ℝ => s ^ m) 0 := (contDiff_id.pow m).contDiffAt
    rw [heq, iteratedDeriv_id_mul_zero hcd i]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih i]
      by_cases him : i = m
      · subst him; simp [Nat.factorial_succ]
      · simp [him]

/-- Helper: `iteratedDeriv` in the `μ`-slot (`p.2.1`) of `F : ℝ × ℝ × Phase → ℝ` is `AnalyticOnNhd`
on `paramDomain ε₀ μ₀`. -/
private lemma analyticOnNhd_iteratedDeriv_mu {F : ℝ × ℝ × Phase → ℝ} {ε₀ μ₀ : ℝ}
    (hF : AnalyticOnNhd ℝ F (paramDomain ε₀ μ₀)) :
    ∀ n : ℕ, AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ × Phase => iteratedDeriv n (fun μ => F (p.1, μ, p.2.2)) p.2.1)
      (paramDomain ε₀ μ₀) := by
  have hopen : IsOpen (paramDomain ε₀ μ₀) :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const)
  intro n
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have heq : Set.EqOn
        (fun p : ℝ × ℝ × Phase => iteratedDeriv (n + 1) (fun μ => F (p.1, μ, p.2.2)) p.2.1)
        (fun p : ℝ × ℝ × Phase => fderiv ℝ (fun q : ℝ × ℝ × Phase =>
          iteratedDeriv n (fun μ => F (q.1, μ, q.2.2)) q.2.1) p (0, 1, 0))
        (paramDomain ε₀ μ₀) := by
      intro ⟨ε, μ, x⟩ hp
      dsimp only
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (fun u : ℝ => (ε, u, x)) ((0 : ℝ), (1 : ℝ), (0 : Phase)) μ :=
        (hasDerivAt_const μ ε).prodMk ((hasDerivAt_id μ).prodMk (hasDerivAt_const μ x))
      have hfd := ((ih (ε, μ, x) hp).differentiableAt).hasFDerivAt
      exact (hfd.comp_hasDerivAt μ hd).deriv
    have han : AnalyticOnNhd ℝ
        (fun p : ℝ × ℝ × Phase => fderiv ℝ (fun q : ℝ × ℝ × Phase =>
          iteratedDeriv n (fun μ => F (q.1, μ, q.2.2)) q.2.1) p (0, 1, 0))
        (paramDomain ε₀ μ₀) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : Phase))).analyticOnNhd Set.univ |>.comp
        ih.fderiv (Set.mapsTo_univ _ _)
    intro p hp
    exact (han p hp).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hp) (fun q hq => (heq hq).symm))

end OMA.Mo69826Proof

open OMA.S_mo_69826 OMA.Mo69826Proof
open scoped Topology

/-- Disproof of MathOverflow 69826: Arnold's autonomous 3-DOF Hamiltonian admits no second
real-analytic first integral family $F(\varepsilon, \mu, I, \theta)$ near $(\varepsilon, \mu) = (0, 0)$. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69826.main) := by
  rintro ⟨ε₀, μ₀, hε₀, hμ₀, F, hF_an, hF_per, hF_pb, ⟨ε_w, μ_w, x_w, hε_w, hμ_w, i_w, j_w, h_indep⟩⟩
  have hopenU : IsOpen (paramDomain ε₀ μ₀) :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const)
  -- Induction on n: construct F_n preserving all hypotheses and all 2×2 minors with arnoldH,
  -- such that ∂_μ^j F_n(ε, 0, x) = 0 for all j < n!
  have hind_mu : ∀ n : ℕ, ∃ Fn : ℝ × ℝ × Phase → ℝ,
      AnalyticOnNhd ℝ Fn (paramDomain ε₀ μ₀) ∧
      (∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ →
        Fn (ε, μ, Function.update x 3 (x 3 + 2 * Real.pi)) = Fn (ε, μ, x) ∧
        Fn (ε, μ, Function.update x 4 (x 4 + 2 * Real.pi)) = Fn (ε, μ, x) ∧
        Fn (ε, μ, Function.update x 5 (x 5 + 2 * Real.pi)) = Fn (ε, μ, x)) ∧
      (∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ →
        poissonBracket (arnoldH ε μ) (fun y => Fn (ε, μ, y)) x = 0) ∧
      (∀ j < n, ∀ ε, |ε| < ε₀ → ∀ x, iteratedDeriv j (fun μ => Fn (ε, μ, x)) 0 = 0) ∧
      (∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ → ∀ i j : Fin 6,
        pderiv (fun y => Fn (ε, μ, y)) i x * pderiv (arnoldH ε μ) j x -
        pderiv (fun y => Fn (ε, μ, y)) j x * pderiv (arnoldH ε μ) i x =
        pderiv (fun y => F (ε, μ, y)) i x * pderiv (arnoldH ε μ) j x -
        pderiv (fun y => F (ε, μ, y)) j x * pderiv (arnoldH ε μ) i x) := by
    intro n
    induction n with
    | zero =>
      exact ⟨F, hF_an, hF_per, hF_pb, fun j hj => absurd hj (Nat.not_lt_zero j),
        fun _ _ _ _ _ _ _ => rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, hFn_an, hFn_per, hFn_pb, hFn_van, hFn_minor⟩
      -- Define A(ε, x) = ∂_μ^n Fn(ε, 0, x) / n!, G(ε, x) = ∂_μ^{n+1} Fn(ε, 0, x) / (n+1)!
      let A : ℝ × Phase → ℝ := fun p => iteratedDeriv n (fun μ => Fn (p.1, μ, p.2)) 0 / (n.factorial : ℝ)
      let G : ℝ × Phase → ℝ := fun p =>
        iteratedDeriv (n + 1) (fun μ => Fn (p.1, μ, p.2)) 0 / ((n + 1).factorial : ℝ)
      have hA_an : AnalyticOnNhd ℝ A {p | |p.1| < ε₀} := by
        have h1 := (analyticOnNhd_iteratedDeriv_mu hFn_an n).comp
          (analyticOnNhd_fst.prod ((analyticOnNhd_const (v := (0 : ℝ))).prod analyticOnNhd_snd))
          (fun p hp => ⟨hp, by simpa using hμ₀⟩)
        exact h1.div analyticOnNhd_const (fun _ _ => by positivity)
      have hG_an : AnalyticOnNhd ℝ G {p | |p.1| < ε₀} := by
        have h1 := (analyticOnNhd_iteratedDeriv_mu hFn_an (n + 1)).comp
          (analyticOnNhd_fst.prod ((analyticOnNhd_const (v := (0 : ℝ))).prod analyticOnNhd_snd))
          (fun p hp => ⟨hp, by simpa using hμ₀⟩)
        exact h1.div analyticOnNhd_const (fun _ _ => by positivity)
      have hA_per : ∀ ε, |ε| < ε₀ → IsAnglePeriodic (fun x => A (ε, x)) := fun ε hε x => by
        refine ⟨?_, ?_, ?_⟩
        · simp only [A]; congr 1
          have hev : (fun μ => Fn (ε, μ, Function.update x 3 (x 3 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun μ => Fn (ε, μ, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
            exact (hFn_per ε μ x hε hμ).1
          exact hev.iteratedDeriv_eq n
        · simp only [A]; congr 1
          have hev : (fun μ => Fn (ε, μ, Function.update x 4 (x 4 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun μ => Fn (ε, μ, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
            exact (hFn_per ε μ x hε hμ).2.1
          exact hev.iteratedDeriv_eq n
        · simp only [A]; congr 1
          have hev : (fun μ => Fn (ε, μ, Function.update x 5 (x 5 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun μ => Fn (ε, μ, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
            exact (hFn_per ε μ x hε hμ).2.2
          exact hev.iteratedDeriv_eq n
      have hG_per : ∀ ε, |ε| < ε₀ → IsAnglePeriodic (fun x => G (ε, x)) := fun ε hε x => by
        refine ⟨?_, ?_, ?_⟩
        · simp only [G]; congr 1
          have hev : (fun μ => Fn (ε, μ, Function.update x 3 (x 3 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun μ => Fn (ε, μ, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
            exact (hFn_per ε μ x hε hμ).1
          exact hev.iteratedDeriv_eq (n + 1)
        · simp only [G]; congr 1
          have hev : (fun μ => Fn (ε, μ, Function.update x 4 (x 4 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun μ => Fn (ε, μ, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
            exact (hFn_per ε μ x hε hμ).2.1
          exact hev.iteratedDeriv_eq (n + 1)
        · simp only [G]; congr 1
          have hev : (fun μ => Fn (ε, μ, Function.update x 5 (x 5 + 2 * Real.pi))) =ᶠ[𝓝 0]
              fun μ => Fn (ε, μ, x) := by
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
            exact (hFn_per ε μ x hε hμ).2.2
          exact hev.iteratedDeriv_eq (n + 1)
      -- Helper: for fixed ε with |ε| < ε₀, slice Fn_ε(μ, x) = Fn(ε, μ, x)
      have hslice_cd : ∀ ε, |ε| < ε₀ →
          ContDiffOn ℝ ⊤ (fun q : ℝ × Phase => Fn (ε, q.1, q.2)) {q | |q.1| < μ₀} := fun ε hε =>
        ((hFn_an.comp ((analyticOnNhd_const (v := ε)).prod analyticOnNhd_id)
          (fun q hq => ⟨hε, hq⟩)).contDiffOn
          (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).uniqueDiffOn).of_le le_top
      have hp_comm_mu : ∀ ε, |ε| < ε₀ → ∀ (i : Fin 6) (m : ℕ) (x : Phase),
          pderiv (fun y => iteratedDeriv m (fun μ => Fn (ε, μ, y)) 0) i x =
            iteratedDeriv m (fun μ => pderiv (fun y => Fn (ε, μ, y)) i x) 0 := fun ε hε i m x =>
        pderiv_iteratedDeriv_param hμ₀ (hslice_cd ε hε) i m (by simpa using hμ₀) x
      have hcd_pFn : ∀ ε, |ε| < ε₀ → ∀ (i : Fin 6) (x : Phase),
          ContDiffAt ℝ ⊤ (fun μ => pderiv (fun y => Fn (ε, μ, y)) i x) 0 := by
        intro ε hε i x
        have hopenμ : IsOpen ({q : ℝ × Phase | |q.1| < μ₀}) :=
          isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
        have hsc := hslice_cd ε hε
        have hev : (fun μ => pderiv (fun y => Fn (ε, μ, y)) i x) =ᶠ[𝓝 0]
            fun μ => fderiv ℝ (fun q : ℝ × Phase => Fn (ε, q.1, q.2)) (μ, x) (0, Pi.single i 1) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
          unfold pderiv
          have hd : HasDerivAt (fun u : ℝ => (μ, Function.update x i u)) ((0 : ℝ), Pi.single i (1 : ℝ)) (x i) :=
            (hasDerivAt_const (x i) μ).prodMk (hasDerivAt_update x i (x i))
          have hfd : HasFDerivAt (fun q : ℝ × Phase => Fn (ε, q.1, q.2))
              (fderiv ℝ (fun q : ℝ × Phase => Fn (ε, q.1, q.2)) (μ, x)) (μ, Function.update x i (x i)) := by
            simpa [Function.update_eq_self] using ((hsc.contDiffAt (hopenμ.mem_nhds hμ)).differentiableAt (by simp)).hasFDerivAt
          exact (hfd.comp_hasDerivAt (x i) hd).deriv
        have hcd0 : ContDiffAt ℝ ⊤
            (fun μ => fderiv ℝ (fun q : ℝ × Phase => Fn (ε, q.1, q.2)) (μ, x) (0, Pi.single i 1)) 0 :=
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).contDiff.contDiffAt).comp 0
            (((hsc.fderiv_of_isOpen hopenμ (by simp)).contDiffAt (hopenμ.mem_nhds (by simpa using hμ₀))).comp 0
              (contDiffAt_id.prodMk contDiffAt_const))
        exact hcd0.congr_of_eventuallyEq hev
      -- Verify L0(A ε) + ε * LA(A ε) = 0 and L0(G ε) + ε * LA(G ε) + ε * LB(A ε) = 0!
      have hA_eq : ∀ ε, |ε| < ε₀ → ∀ x,
          L0 (fun y => A (ε, y)) x + ε * LA (fun y => A (ε, y)) x = 0 := by
        intro ε hε x
        have hev : (fun μ => L0 (fun y => Fn (ε, μ, y)) x + ε * LA (fun y => Fn (ε, μ, y)) x +
            μ * (ε * LB (fun y => Fn (ε, μ, y)) x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
          have hpb := hFn_pb ε μ x hε hμ
          rw [poissonBracket_arnoldH] at hpb
          linarith
        have h0 := hev.iteratedDeriv_eq n
        have h0' : iteratedDeriv n (fun μ => L0 (fun y => Fn (ε, μ, y)) x +
            ε * LA (fun y => Fn (ε, μ, y)) x + μ * (ε * LB (fun y => Fn (ε, μ, y)) x)) 0 = 0 := by
          cases n with
          | zero => simpa using h0
          | succ m => simpa [iteratedDeriv_const] using h0
        have hcL0 : ContDiffAt ℝ ⊤ (fun μ => L0 (fun y => Fn (ε, μ, y)) x) 0 := by
          unfold L0
          exact ((contDiffAt_const.mul (hcd_pFn ε hε 3 x)).add
            (contDiffAt_const.mul (hcd_pFn ε hε 4 x))).add (hcd_pFn ε hε 5 x)
        have hcLA : ContDiffAt ℝ ⊤ (fun μ => LA (fun y => Fn (ε, μ, y)) x) 0 := by
          unfold LA; exact (contDiffAt_const.mul (hcd_pFn ε hε 1 x)).neg
        have hcLB : ContDiffAt ℝ ⊤ (fun μ => ε * LB (fun y => Fn (ε, μ, y)) x) 0 := by
          unfold LB
          exact contDiffAt_const.mul (((contDiffAt_const.mul (hcd_pFn ε hε 0 x)).add
            (contDiffAt_const.mul (hcd_pFn ε hε 1 x))).add (contDiffAt_const.mul (hcd_pFn ε hε 2 x))).neg
        have hcLB' : ContDiffAt ℝ (n : ℕ) (fun μ => μ * (ε * LB (fun y => Fn (ε, μ, y)) x)) 0 :=
          (contDiffAt_id.mul hcLB).of_le (by simp)
        rw [iteratedDeriv_fun_add ((hcL0.add (contDiffAt_const.mul hcLA)).of_le (by simp)) hcLB',
            iteratedDeriv_fun_add (hcL0.of_le (by simp)) ((contDiffAt_const.mul hcLA).of_le (by simp)),
            iteratedDeriv_const_mul_field, iteratedDeriv_id_mul_zero hcLB n] at h0'
        -- The LB term vanishes because n = 0 (factor 0) or n > 0 (∂_μ^{n-1} Fn = 0)!
        have hLB0 : (if n = 0 then (0 : ℝ) else (n : ℝ) *
            iteratedDeriv (n - 1) (fun μ => ε * LB (fun y => Fn (ε, μ, y)) x) 0) = 0 := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, iteratedDeriv_const_mul_field]
            have hp0 : ∀ i : Fin 6, iteratedDeriv m (fun μ => pderiv (fun y => Fn (ε, μ, y)) i x) 0 = 0 := by
              intro i; rw [← hp_comm_mu ε hε i m x]
              have hz : (fun y => iteratedDeriv m (fun μ => Fn (ε, μ, y)) 0) = fun _ => 0 :=
                funext fun y => hFn_van m (Nat.lt_succ_self m) ε hε y
              rw [hz]; simp [pderiv]
            have hLBm : iteratedDeriv m (fun μ => LB (fun y => Fn (ε, μ, y)) x) 0 = 0 := by
              unfold LB
              rw [iteratedDeriv_fun_neg,
                iteratedDeriv_fun_add (((contDiffAt_const.mul (hcd_pFn ε hε 0 x)).add
                  (contDiffAt_const.mul (hcd_pFn ε hε 1 x))).of_le (by simp))
                  ((contDiffAt_const.mul (hcd_pFn ε hε 2 x)).of_le (by simp)),
                iteratedDeriv_fun_add ((contDiffAt_const.mul (hcd_pFn ε hε 0 x)).of_le (by simp))
                  ((contDiffAt_const.mul (hcd_pFn ε hε 1 x)).of_le (by simp)),
                iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
                hp0 0, hp0 1, hp0 2]
              ring
            rw [hLBm]; ring
        rw [hLB0, add_zero] at h0'
        -- Express L0(A ε) and LA(A ε) via hp_comm_mu
        have hpA : ∀ i, pderiv (fun y => A (ε, y)) i x =
            iteratedDeriv n (fun μ => pderiv (fun y => Fn (ε, μ, y)) i x) 0 / (n.factorial : ℝ) := by
          intro i
          have hdiff : DifferentiableAt ℝ (fun y => iteratedDeriv n (fun μ => Fn (ε, μ, y)) 0) x :=
            ((contDiffOn_univ.mp ((contDiffOn_iteratedDeriv_param (hslice_cd ε hε) n).comp
              ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
              (fun y _ => by simpa using hμ₀))).differentiable (by simp) x)
          have hdiv : (fun y => A (ε, y)) = fun y => (1 / (n.factorial : ℝ)) *
              iteratedDeriv n (fun μ => Fn (ε, μ, y)) 0 := by ext y; simp [A, div_eq_inv_mul]
          rw [hdiv, pderiv_const_mul _ hdiff, hp_comm_mu ε hε i n x]; ring
        have hL0n : iteratedDeriv n (fun μ => L0 (fun y => Fn (ε, μ, y)) x) 0 =
            (n.factorial : ℝ) * L0 (fun y => A (ε, y)) x := by
          unfold L0
          rw [iteratedDeriv_fun_add (((contDiffAt_const.mul (hcd_pFn ε hε 3 x)).add
                (contDiffAt_const.mul (hcd_pFn ε hε 4 x))).of_le (by simp))
                ((hcd_pFn ε hε 5 x).of_le (by simp)),
              iteratedDeriv_fun_add ((contDiffAt_const.mul (hcd_pFn ε hε 3 x)).of_le (by simp))
                ((contDiffAt_const.mul (hcd_pFn ε hε 4 x)).of_le (by simp)),
              iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
              hpA 3, hpA 4, hpA 5]
          have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hfac]
        have hLAn : iteratedDeriv n (fun μ => LA (fun y => Fn (ε, μ, y)) x) 0 =
            (n.factorial : ℝ) * LA (fun y => A (ε, y)) x := by
          unfold LA
          rw [iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field, hpA 1]
          have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hfac]
        rw [hL0n, hLAn] at h0'
        have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hfac
        linarith
      have hG_eq : ∀ ε, |ε| < ε₀ → ∀ x,
          L0 (fun y => G (ε, y)) x + ε * LA (fun y => G (ε, y)) x + ε * LB (fun y => A (ε, y)) x = 0 := by
        intro ε hε x
        have hev : (fun μ => L0 (fun y => Fn (ε, μ, y)) x + ε * LA (fun y => Fn (ε, μ, y)) x +
            μ * (ε * LB (fun y => Fn (ε, μ, y)) x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
          have hpb := hFn_pb ε μ x hε hμ
          rw [poissonBracket_arnoldH] at hpb
          linarith
        have h0 := hev.iteratedDeriv_eq (n + 1)
        simp only [iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte] at h0
        have hcL0 : ContDiffAt ℝ ⊤ (fun μ => L0 (fun y => Fn (ε, μ, y)) x) 0 := by
          unfold L0
          exact ((contDiffAt_const.mul (hcd_pFn ε hε 3 x)).add
            (contDiffAt_const.mul (hcd_pFn ε hε 4 x))).add (hcd_pFn ε hε 5 x)
        have hcLA : ContDiffAt ℝ ⊤ (fun μ => LA (fun y => Fn (ε, μ, y)) x) 0 := by
          unfold LA; exact (contDiffAt_const.mul (hcd_pFn ε hε 1 x)).neg
        have hcLB : ContDiffAt ℝ ⊤ (fun μ => ε * LB (fun y => Fn (ε, μ, y)) x) 0 := by
          unfold LB
          exact contDiffAt_const.mul (((contDiffAt_const.mul (hcd_pFn ε hε 0 x)).add
            (contDiffAt_const.mul (hcd_pFn ε hε 1 x))).add (contDiffAt_const.mul (hcd_pFn ε hε 2 x))).neg
        have hcLB' : ContDiffAt ℝ (n + 1 : ℕ) (fun μ => μ * (ε * LB (fun y => Fn (ε, μ, y)) x)) 0 :=
          (contDiffAt_id.mul hcLB).of_le (by simp)
        rw [iteratedDeriv_fun_add ((hcL0.add (contDiffAt_const.mul hcLA)).of_le (by simp)) hcLB',
            iteratedDeriv_fun_add (hcL0.of_le (by simp)) ((contDiffAt_const.mul hcLA).of_le (by simp)),
            iteratedDeriv_const_mul_field, iteratedDeriv_id_mul_zero hcLB (n + 1)] at h0
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, iteratedDeriv_const_mul_field] at h0
        have hpA : ∀ i, pderiv (fun y => A (ε, y)) i x =
            iteratedDeriv n (fun μ => pderiv (fun y => Fn (ε, μ, y)) i x) 0 / (n.factorial : ℝ) := by
          intro i
          have hdiff : DifferentiableAt ℝ (fun y => iteratedDeriv n (fun μ => Fn (ε, μ, y)) 0) x :=
            ((contDiffOn_univ.mp ((contDiffOn_iteratedDeriv_param (hslice_cd ε hε) n).comp
              ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
              (fun y _ => by simpa using hμ₀))).differentiable (by simp) x)
          have hdiv : (fun y => A (ε, y)) = fun y => (1 / (n.factorial : ℝ)) *
              iteratedDeriv n (fun μ => Fn (ε, μ, y)) 0 := by ext y; simp [A, div_eq_inv_mul]
          rw [hdiv, pderiv_const_mul _ hdiff, hp_comm_mu ε hε i n x]; ring
        have hpG : ∀ i, pderiv (fun y => G (ε, y)) i x =
            iteratedDeriv (n + 1) (fun μ => pderiv (fun y => Fn (ε, μ, y)) i x) 0 / ((n + 1).factorial : ℝ) := by
          intro i
          have hdiff : DifferentiableAt ℝ (fun y => iteratedDeriv (n + 1) (fun μ => Fn (ε, μ, y)) 0) x :=
            ((contDiffOn_univ.mp ((contDiffOn_iteratedDeriv_param (hslice_cd ε hε) (n + 1)).comp
              ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
              (fun y _ => by simpa using hμ₀))).differentiable (by simp) x)
          have hdiv : (fun y => G (ε, y)) = fun y => (1 / ((n + 1).factorial : ℝ)) *
              iteratedDeriv (n + 1) (fun μ => Fn (ε, μ, y)) 0 := by ext y; simp [G, div_eq_inv_mul]
          rw [hdiv, pderiv_const_mul _ hdiff, hp_comm_mu ε hε i (n + 1) x]; ring
        have hL0n : iteratedDeriv (n + 1) (fun μ => L0 (fun y => Fn (ε, μ, y)) x) 0 =
            ((n + 1).factorial : ℝ) * L0 (fun y => G (ε, y)) x := by
          unfold L0
          rw [iteratedDeriv_fun_add (((contDiffAt_const.mul (hcd_pFn ε hε 3 x)).add
                (contDiffAt_const.mul (hcd_pFn ε hε 4 x))).of_le (by simp))
                ((hcd_pFn ε hε 5 x).of_le (by simp)),
              iteratedDeriv_fun_add ((contDiffAt_const.mul (hcd_pFn ε hε 3 x)).of_le (by simp))
                ((contDiffAt_const.mul (hcd_pFn ε hε 4 x)).of_le (by simp)),
              iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
              hpG 3, hpG 4, hpG 5]
          have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
          field_simp [hfac]
        have hLAn : iteratedDeriv (n + 1) (fun μ => LA (fun y => Fn (ε, μ, y)) x) 0 =
            ((n + 1).factorial : ℝ) * LA (fun y => G (ε, y)) x := by
          unfold LA
          rw [iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field, hpG 1]
          have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
          field_simp [hfac]
        have hLBn : iteratedDeriv n (fun μ => LB (fun y => Fn (ε, μ, y)) x) 0 =
            (n.factorial : ℝ) * LB (fun y => A (ε, y)) x := by
          unfold LB
          rw [iteratedDeriv_fun_neg,
            iteratedDeriv_fun_add (((contDiffAt_const.mul (hcd_pFn ε hε 0 x)).add
              (contDiffAt_const.mul (hcd_pFn ε hε 1 x))).of_le (by simp))
              ((contDiffAt_const.mul (hcd_pFn ε hε 2 x)).of_le (by simp)),
            iteratedDeriv_fun_add ((contDiffAt_const.mul (hcd_pFn ε hε 0 x)).of_le (by simp))
              ((contDiffAt_const.mul (hcd_pFn ε hε 1 x)).of_le (by simp)),
            iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
            hpA 0, hpA 1, hpA 2]
          have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hfac]
        rw [hL0n, hLAn, hLBn, Nat.factorial_succ, Nat.cast_mul] at h0
        have hfac : ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hfac
        linarith
      -- Apply Core Theorem to (A, G)!
      have hcore := core_theorem_AG hε₀ hA_an hG_an hA_per hG_per hA_eq hG_eq
      -- Define Φ(ε, h) = A(ε, mkPhase 0 0 h 0 0 0) and subtract μ^n * Φ(ε, arnoldH ε μ x) from Fn!
      let Φ : ℝ × ℝ → ℝ := fun p => A (p.1, mkPhase 0 0 p.2 0 0 0)
      have hΦ_an : AnalyticOnNhd ℝ Φ {p | |p.1| < ε₀} := by
        have hmk : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => (p.1, mkPhase 0 0 p.2 0 0 0)) {p | |p.1| < ε₀} :=
          analyticOnNhd_fst.prod (analyticOnNhd_mkPhase analyticOnNhd_const analyticOnNhd_const
            analyticOnNhd_snd analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const)
        exact hA_an.comp hmk (fun p hp => hp)
      let Fn' : ℝ × ℝ × Phase → ℝ := fun p => Fn p - p.2.1 ^ n * Φ (p.1, arnoldH p.1 p.2.1 p.2.2)
      have hFn'_an : AnalyticOnNhd ℝ Fn' (paramDomain ε₀ μ₀) := by
        have h1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => p.2.1 ^ n) (paramDomain ε₀ μ₀) :=
          (analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)).pow n
        have h2 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ × Phase => (p.1, arnoldH p.1 p.2.1 p.2.2))
            (paramDomain ε₀ μ₀) :=
          analyticOnNhd_fst.prod (arnoldH_analytic.mono (Set.subset_univ _))
        exact hFn_an.sub (h1.mul (hΦ_an.comp h2 (fun p hp => hp.1)))
      have hFn'_per : ∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ →
          Fn' (ε, μ, Function.update x 3 (x 3 + 2 * Real.pi)) = Fn' (ε, μ, x) ∧
          Fn' (ε, μ, Function.update x 4 (x 4 + 2 * Real.pi)) = Fn' (ε, μ, x) ∧
          Fn' (ε, μ, Function.update x 5 (x 5 + 2 * Real.pi)) = Fn' (ε, μ, x) := by
        intro ε μ x hε hμ
        have h1 := hFn_per ε μ x hε hμ; have h2 := arnoldH_periodic ε μ x
        exact ⟨by simp [Fn', h1.1, h2.1], by simp [Fn', h1.2.1, h2.2.1], by simp [Fn', h1.2.2, h2.2.2]⟩
      have hpFn' : ∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ → ∀ i : Fin 6,
          pderiv (fun y => Fn' (ε, μ, y)) i x =
            pderiv (fun y => Fn (ε, μ, y)) i x -
              μ ^ n * (deriv (fun h => Φ (ε, h)) (arnoldH ε μ x) * pderiv (arnoldH ε μ) i x) := by
        intro ε μ x hε hμ i
        have hd1 : DifferentiableAt ℝ (fun y => Fn (ε, μ, y)) x :=
          ((hFn_an (ε, μ, x) ⟨hε, hμ⟩).differentiableAt).comp x
            ((differentiableAt_const (c := ε)).prodMk ((differentiableAt_const (c := μ)).prodMk differentiableAt_id))
        have hdΦ : DifferentiableAt ℝ (fun h => Φ (ε, h)) (arnoldH ε μ x) :=
          ((hΦ_an (ε, arnoldH ε μ x) hε).differentiableAt).comp (arnoldH ε μ x)
            ((differentiableAt_const (c := ε)).prodMk differentiableAt_id)
        have hdH : DifferentiableAt ℝ (arnoldH ε μ) x := (arnoldH_contDiff ε μ).differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ (fun y => Φ (ε, arnoldH ε μ y)) x := hdΦ.comp x hdH
        calc pderiv (fun y => Fn' (ε, μ, y)) i x
            = pderiv (fun y => Fn (ε, μ, y)) i x -
                pderiv (fun y => μ ^ n * Φ (ε, arnoldH ε μ y)) i x := pderiv_sub hd1 (hd2.const_mul (μ ^ n))
          _ = pderiv (fun y => Fn (ε, μ, y)) i x -
                μ ^ n * pderiv (fun y => Φ (ε, arnoldH ε μ y)) i x := by rw [pderiv_const_mul _ hd2]
          _ = _ := by rw [pderiv_comp_scalar hdΦ hdH]
      have hFn'_pb : ∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ →
          poissonBracket (arnoldH ε μ) (fun y => Fn' (ε, μ, y)) x = 0 := by
        intro ε μ x hε hμ
        have hpb := hFn_pb ε μ x hε hμ
        unfold poissonBracket at hpb ⊢
        rw [hpFn' ε μ x hε hμ 0, hpFn' ε μ x hε hμ 1, hpFn' ε μ x hε hμ 2,
          hpFn' ε μ x hε hμ 3, hpFn' ε μ x hε hμ 4, hpFn' ε μ x hε hμ 5]
        linear_combination hpb
      have hFn'_minor : ∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ → ∀ i j : Fin 6,
          pderiv (fun y => Fn' (ε, μ, y)) i x * pderiv (arnoldH ε μ) j x -
          pderiv (fun y => Fn' (ε, μ, y)) j x * pderiv (arnoldH ε μ) i x =
          pderiv (fun y => F (ε, μ, y)) i x * pderiv (arnoldH ε μ) j x -
          pderiv (fun y => F (ε, μ, y)) j x * pderiv (arnoldH ε μ) i x := by
        intro ε μ x hε hμ i j
        rw [hpFn' ε μ x hε hμ i, hpFn' ε μ x hε hμ j]
        linear_combination hFn_minor ε μ x hε hμ i j
      have hFn'_van : ∀ j < n + 1, ∀ ε, |ε| < ε₀ → ∀ x,
          iteratedDeriv j (fun μ => Fn' (ε, μ, x)) 0 = 0 := by
        intro j hj ε hε x
        have hc1 : ContDiffAt ℝ (j : ℕ) (fun μ => Fn (ε, μ, x)) 0 :=
          (((hslice_cd ε hε).contDiffAt
            ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
              (by simpa using hμ₀))).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
        have hcΦ : ContDiffAt ℝ (j : ℕ) (fun μ => Φ (ε, arnoldH ε μ x)) 0 := by
          have h1 : AnalyticOnNhd ℝ (fun μ => Φ (ε, arnoldH ε μ x)) Set.univ :=
            hΦ_an.comp (analyticOnNhd_const.prod
              (arnoldH_analytic.comp (analyticOnNhd_const.prod (analyticOnNhd_id.prod analyticOnNhd_const))
                (Set.mapsTo_univ _ _))) (fun _ _ => hε)
          exact ((AnalyticOnNhd.contDiff_univ h1).contDiffAt).of_le (by simp)
        have hc2 : ContDiffAt ℝ (j : ℕ) (fun μ => μ ^ n * Φ (ε, arnoldH ε μ x)) 0 :=
          (contDiffAt_id.pow n).mul hcΦ
        have hsub : iteratedDeriv j (fun μ => Fn' (ε, μ, x)) 0 =
            iteratedDeriv j (fun μ => Fn (ε, μ, x)) 0 -
              iteratedDeriv j (fun μ => μ ^ n * Φ (ε, arnoldH ε μ x)) 0 :=
          iteratedDeriv_fun_sub hc1 hc2
        rw [hsub]
        have hleib : iteratedDeriv j (fun μ => μ ^ n * Φ (ε, arnoldH ε μ x)) 0 =
            if j = n then (n.factorial : ℝ) * Φ (ε, arnoldH ε 0 x) else 0 := by
          change iteratedDeriv j ((fun μ : ℝ => μ ^ n) * fun μ => Φ (ε, arnoldH ε μ x)) 0 = _
          have hcn : ContDiffAt ℝ (j : ℕ) (fun μ : ℝ => μ ^ n) 0 := contDiffAt_id.pow n
          rw [iteratedDeriv_mul hcn hcΦ]
          have hterm : ∀ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * iteratedDeriv i (fun μ : ℝ => μ ^ n) 0 *
                iteratedDeriv (j - i) (fun μ => Φ (ε, arnoldH ε μ x)) 0 =
              if i = n then (j.choose n : ℝ) * (n.factorial : ℝ) *
                iteratedDeriv (j - n) (fun μ => Φ (ε, arnoldH ε μ x)) 0 else 0 := by
            intro i _
            rw [iteratedDeriv_pow_zero n i]
            split_ifs with hin
            · subst hin; ring
            · ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases hjn : j = n
          · subst hjn; simp
          · have hnotmem : n ∉ Finset.range (j + 1) := by simp; omega
            simp [hjn, hnotmem]
        rw [hleib]
        by_cases hjn : j = n
        · subst hjn
          simp only [↓reduceIte, Φ]
          have h1 := hcore ε hε x
          simp only [A] at h1
          have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
          have h2 : iteratedDeriv j (fun μ => Fn (ε, μ, x)) 0 =
              (j.factorial : ℝ) * (iteratedDeriv j (fun μ => Fn (ε, μ, mkPhase 0 0 (arnoldH ε 0 x) 0 0 0)) 0 /
                (j.factorial : ℝ)) := by
            rw [← h1]; field_simp [hfac]
          linarith
        · simp only [hjn, ↓reduceIte, sub_zero]
          exact hFn_van j (by omega) ε hε x
      exact ⟨Fn', hFn'_an, hFn'_per, hFn'_pb, hFn'_van, hFn'_minor⟩
  -- Close the μ-induction at (ε_w, x_w, i_w, j_w): the 2×2 minor M(μ) is analytic on (-μ₀, μ₀)
  -- and has all derivatives 0 at μ = 0!
  let M : ℝ → ℝ := fun μ =>
    pderiv (fun y => F (ε_w, μ, y)) i_w x_w * pderiv (arnoldH ε_w μ) j_w x_w -
    pderiv (fun y => F (ε_w, μ, y)) j_w x_w * pderiv (arnoldH ε_w μ) i_w x_w
  have hM_an : AnalyticOnNhd ℝ M (Set.Ioo (-μ₀) μ₀) := by
    have hpF_an : ∀ k : Fin 6, AnalyticOnNhd ℝ (fun μ => pderiv (fun y => F (ε_w, μ, y)) k x_w)
        (Set.Ioo (-μ₀) μ₀) := by
      intro k
      have heq : Set.EqOn (fun μ => pderiv (fun y => F (ε_w, μ, y)) k x_w)
          (fun μ => fderiv ℝ F (ε_w, μ, x_w) (0, 0, Pi.single k 1)) (Set.Ioo (-μ₀) μ₀) := by
        intro μ hμ
        unfold pderiv
        have hd : HasDerivAt (fun u : ℝ => (ε_w, μ, Function.update x_w k u))
            ((0 : ℝ), (0 : ℝ), Pi.single k (1 : ℝ)) (x_w k) :=
          (hasDerivAt_const (x_w k) ε_w).prodMk ((hasDerivAt_const (x_w k) μ).prodMk (hasDerivAt_update x_w k (x_w k)))
        have hfd : HasFDerivAt F (fderiv ℝ F (ε_w, μ, x_w)) (ε_w, μ, Function.update x_w k (x_w k)) := by
          simpa [Function.update_eq_self] using (hF_an (ε_w, μ, x_w) ⟨hε_w, abs_lt.mpr hμ⟩).differentiableAt.hasFDerivAt
        exact (hfd.comp_hasDerivAt (x_w k) hd).deriv
      have han : AnalyticOnNhd ℝ (fun μ => fderiv ℝ F (ε_w, μ, x_w) (0, 0, Pi.single k 1))
          (Set.Ioo (-μ₀) μ₀) :=
        ((ContinuousLinearMap.apply (E := ℝ × ℝ × Phase) ℝ ℝ ((0 : ℝ), (0 : ℝ), Pi.single k (1 : ℝ))).analyticOnNhd Set.univ).comp
          (hF_an.fderiv.comp
            ((analyticOnNhd_const (v := ε_w)).prod (analyticOnNhd_id.prod (analyticOnNhd_const (v := x_w))))
            (fun μ hμ => ⟨hε_w, abs_lt.mpr hμ⟩)) (Set.mapsTo_univ _ _)
      intro μ hμ
      exact (han μ hμ).congr (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hμ) (fun u hu => (heq hu).symm))
    have hpH_an : ∀ k : Fin 6, AnalyticOnNhd ℝ (fun μ => pderiv (arnoldH ε_w μ) k x_w)
        (Set.Ioo (-μ₀) μ₀) := by
      intro k
      fin_cases k
      · change AnalyticOnNhd ℝ (fun μ => pderiv (arnoldH ε_w μ) 0 x_w) _; simp_rw [pderiv_arnoldH_0]; exact analyticOnNhd_const
      · change AnalyticOnNhd ℝ (fun μ => pderiv (arnoldH ε_w μ) 1 x_w) _; simp_rw [pderiv_arnoldH_1]; exact analyticOnNhd_const
      · change AnalyticOnNhd ℝ (fun μ => pderiv (arnoldH ε_w μ) 2 x_w) _; simp_rw [pderiv_arnoldH_2]; exact analyticOnNhd_const
      · change AnalyticOnNhd ℝ (fun μ => pderiv (arnoldH ε_w μ) 3 x_w) _; simp_rw [pderiv_arnoldH_3]; exact analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const)
      · change AnalyticOnNhd ℝ (fun μ => pderiv (arnoldH ε_w μ) 4 x_w) _; simp_rw [pderiv_arnoldH_4]
        exact analyticOnNhd_const.mul (analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const))
      · change AnalyticOnNhd ℝ (fun μ => pderiv (arnoldH ε_w μ) 5 x_w) _; simp_rw [pderiv_arnoldH_5]; exact analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const)
    exact ((hpF_an i_w).mul (hpH_an j_w)).sub ((hpF_an j_w).mul (hpH_an i_w))
  have hM_deriv : ∀ n : ℕ, iteratedDeriv n M 0 = 0 := by
    intro n
    rcases hind_mu (n + 1) with ⟨Fn, hFn_an, _, _, hFn_van, hFn_minor⟩
    have hev : M =ᶠ[𝓝 0] fun μ =>
        pderiv (fun y => Fn (ε_w, μ, y)) i_w x_w * pderiv (arnoldH ε_w μ) j_w x_w -
        pderiv (fun y => Fn (ε_w, μ, y)) j_w x_w * pderiv (arnoldH ε_w μ) i_w x_w := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
      exact (hFn_minor ε_w μ x_w hε_w hμ i_w j_w).symm
    rw [hev.iteratedDeriv_eq n]
    have hslice_cd : ContDiffOn ℝ ⊤ (fun q : ℝ × Phase => Fn (ε_w, q.1, q.2)) {q | |q.1| < μ₀} :=
      ((hFn_an.comp ((analyticOnNhd_const (v := ε_w)).prod analyticOnNhd_id)
        (fun q hq => ⟨hε_w, hq⟩)).contDiffOn
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).uniqueDiffOn).of_le le_top
    have hp_van : ∀ k : Fin 6, ∀ r ≤ n,
        iteratedDeriv r (fun μ => pderiv (fun y => Fn (ε_w, μ, y)) k x_w) 0 = 0 := by
      intro k r hr
      rw [← pderiv_iteratedDeriv_param hμ₀ hslice_cd k r (by simpa using hμ₀) x_w]
      have hz : (fun y => iteratedDeriv r (fun μ => Fn (ε_w, μ, y)) 0) = fun _ => 0 :=
        funext fun y => hFn_van r (Nat.lt_succ_of_le hr) ε_w hε_w y
      rw [hz]; simp [pderiv]
    have hcd_pFn : ∀ k : Fin 6, ContDiffAt ℝ (n : ℕ) (fun μ => pderiv (fun y => Fn (ε_w, μ, y)) k x_w) 0 := by
      intro k
      have hopenμ : IsOpen ({q : ℝ × Phase | |q.1| < μ₀}) :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      have hevk : (fun μ => pderiv (fun y => Fn (ε_w, μ, y)) k x_w) =ᶠ[𝓝 0]
          fun μ => fderiv ℝ (fun q : ℝ × Phase => Fn (ε_w, q.1, q.2)) (μ, x_w) (0, Pi.single k 1) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hμ₀)] with μ hμ
        unfold pderiv
        have hd : HasDerivAt (fun u : ℝ => (μ, Function.update x_w k u)) ((0 : ℝ), Pi.single k (1 : ℝ)) (x_w k) :=
          (hasDerivAt_const (x_w k) μ).prodMk (hasDerivAt_update x_w k (x_w k))
        have hfd : HasFDerivAt (fun q : ℝ × Phase => Fn (ε_w, q.1, q.2))
            (fderiv ℝ (fun q : ℝ × Phase => Fn (ε_w, q.1, q.2)) (μ, x_w)) (μ, Function.update x_w k (x_w k)) := by
          simpa [Function.update_eq_self] using ((hslice_cd.contDiffAt (hopenμ.mem_nhds hμ)).differentiableAt (by simp)).hasFDerivAt
        exact (hfd.comp_hasDerivAt (x_w k) hd).deriv
      have hcd0 : ContDiffAt ℝ ⊤
          (fun μ => fderiv ℝ (fun q : ℝ × Phase => Fn (ε_w, q.1, q.2)) (μ, x_w) (0, Pi.single k 1)) 0 :=
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single k (1 : ℝ))).contDiff.contDiffAt).comp 0
          (((hslice_cd.fderiv_of_isOpen hopenμ (by simp)).contDiffAt (hopenμ.mem_nhds (by simpa using hμ₀))).comp 0
            (contDiffAt_id.prodMk contDiffAt_const))
      exact (hcd0.congr_of_eventuallyEq hevk).of_le (by simp)
    have hcd_pH : ∀ k : Fin 6, ContDiffAt ℝ (n : ℕ) (fun μ => pderiv (arnoldH ε_w μ) k x_w) 0 := by
      intro k
      fin_cases k
      · change ContDiffAt ℝ (n : ℕ) (fun μ => pderiv (arnoldH ε_w μ) 0 x_w) 0; simp_rw [pderiv_arnoldH_0]; exact contDiffAt_const
      · change ContDiffAt ℝ (n : ℕ) (fun μ => pderiv (arnoldH ε_w μ) 1 x_w) 0; simp_rw [pderiv_arnoldH_1]; exact contDiffAt_const
      · change ContDiffAt ℝ (n : ℕ) (fun μ => pderiv (arnoldH ε_w μ) 2 x_w) 0; simp_rw [pderiv_arnoldH_2]; exact contDiffAt_const
      · change ContDiffAt ℝ (n : ℕ) (fun μ => pderiv (arnoldH ε_w μ) 3 x_w) 0; simp_rw [pderiv_arnoldH_3]; exact contDiffAt_const.mul (contDiffAt_id.mul contDiffAt_const)
      · change ContDiffAt ℝ (n : ℕ) (fun μ => pderiv (arnoldH ε_w μ) 4 x_w) 0; simp_rw [pderiv_arnoldH_4]; exact contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
      · change ContDiffAt ℝ (n : ℕ) (fun μ => pderiv (arnoldH ε_w μ) 5 x_w) 0; simp_rw [pderiv_arnoldH_5]; exact contDiffAt_const.mul (contDiffAt_id.mul contDiffAt_const)
    rw [iteratedDeriv_fun_sub ((hcd_pFn i_w).mul (hcd_pH j_w)) ((hcd_pFn j_w).mul (hcd_pH i_w))]
    have hprod0 : ∀ k l : Fin 6,
        iteratedDeriv n ((fun μ => pderiv (fun y => Fn (ε_w, μ, y)) k x_w) *
          fun μ => pderiv (arnoldH ε_w μ) l x_w) 0 = 0 := by
      intro k l
      rw [iteratedDeriv_mul (hcd_pFn k) (hcd_pH l)]
      apply Finset.sum_eq_zero
      intro r hr
      rw [hp_van k r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      ring
    change iteratedDeriv n ((fun μ => pderiv (fun y => Fn (ε_w, μ, y)) i_w x_w) *
        fun μ => pderiv (arnoldH ε_w μ) j_w x_w) 0 -
      iteratedDeriv n ((fun μ => pderiv (fun y => Fn (ε_w, μ, y)) j_w x_w) *
        fun μ => pderiv (arnoldH ε_w μ) i_w x_w) 0 = 0
    rw [hprod0 i_w j_w, hprod0 j_w i_w, sub_self]
  have hM0 := analyticOnNhd_eq_zero_of_iteratedDeriv_eq_zero hμ₀ hM_an hM_deriv μ_w (abs_lt.mp hμ_w)
  exact h_indep (sub_eq_zero.mp hM0)
