import OMAStatements.S_mo_405514

/- References:
Joe, Global vector fields, MathOverflow, 2021, https://mathoverflow.net/questions/405514
Loïc Teyssier, answer to Global vector fields, MathOverflow, 2021, https://mathoverflow.net/a/405521
-/

open Filter Metric Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by
  intro h
  let f : ℂ → ℂ := fun z => z ^ 2
  have hForward : AnalyticAt ℂ f 1 := analyticAt_id.pow 2
  have hf' : HasDerivAt f 2 1 := by
    change HasDerivAt (id ^ 2 : ℂ → ℂ) 2 1
    simpa using (hasDerivAt_id (1 : ℂ)).pow 2
  have hfStrict : HasStrictDerivAt f 2 1 := hf'.deriv ▸ hForward.hasStrictDerivAt
  have hTwo : (2 : ℂ) ≠ 0 := by norm_num
  let hfEquiv := hfStrict.hasStrictFDerivAt_equiv hTwo
  let e := hfEquiv.toOpenPartialHomeomorph f
  have he : (1 : ℂ) ∈ e.source := hfEquiv.mem_toOpenPartialHomeomorph_source
  have hInverse : AnalyticAt ℂ (fun w => e.symm w) (e 1) :=
    e.analyticAt_symm' he hForward hfEquiv.hasFDerivAt.fderiv
  let K := closedBall (0 : ℂ) 2
  have hOne : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by
    simp [mem_ball, dist_eq_norm]
  obtain ⟨U, ε, Φ, _, hKU, hε, hΦ, hInitial, hGerm⟩ :=
    h K (isCompact_closedBall _ _) 1 (ball_subset_closedBall hOne) e he hForward hInverse 1
  let D := ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) 2
  have hD : IsPreconnected D := ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
  have hΦD : AnalyticOnNhd ℂ Φ D :=
    hΦ.mono (fun _ hz => ⟨hz.1, hKU (ball_subset_closedBall hz.2)⟩)
  let g : ℂ × ℂ → ℂ := fun tz => tz.2 ^ 2 + tz.1
  have hgAnalytic (tz : ℂ × ℂ) : AnalyticAt ℂ g tz :=
    (analyticAt_snd.pow 2).add analyticAt_fst
  have hgBase : g (0, 1) ∈ e.target := by
    have heOne := e.map_source he
    change f 1 ∈ e.target at heOne
    simpa [g, f] using heOne
  have hgTarget : ∀ᶠ tz in 𝓝 ((0 : ℂ), (1 : ℂ)), g tz ∈ e.target :=
    (hgAnalytic _).continuousAt (e.open_target.mem_nhds hgBase)
  have hSquareGerm : (fun tz => Φ tz ^ 2) =ᶠ[𝓝 ((0 : ℂ), (1 : ℂ))] g := by
    filter_upwards [hGerm, hgTarget] with tz ht htarget
    change Φ tz = e.symm (f tz.2 + tz.1 * 1) at ht
    rw [show Φ tz = e.symm (g tz) by simpa only [mul_one] using ht]
    exact e.right_inv htarget
  have hΦSq : AnalyticOnNhd ℂ (fun tz => Φ tz ^ 2) D :=
    fun z hz => (hΦD z hz).pow 2
  have hIdentity : EqOn (fun tz => Φ tz ^ 2) g D :=
    hΦSq.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hgAnalytic z) hD
      ⟨mem_ball_self hε, hOne⟩ hSquareGerm
  have hZeroU : (0 : ℂ) ∈ U := hKU (mem_closedBall_self (by norm_num))
  have hZero : Φ (0, 0) = 0 := hInitial 0 hZeroU
  have hPair : AnalyticAt ℂ (fun t : ℂ => (t, (0 : ℂ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hSlice : AnalyticAt ℂ (fun t : ℂ => Φ (t, 0)) 0 :=
    AnalyticAt.comp (f := fun t : ℂ => (t, (0 : ℂ)))
      (hΦ (0, 0) ⟨mem_ball_self hε, hZeroU⟩) hPair
  have hSliceEq : (fun t : ℂ => Φ (t, 0) ^ 2) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
    simpa [g, id] using hIdentity (show (t, (0 : ℂ)) ∈ D from
      ⟨ht, mem_ball_self (by norm_num)⟩)
  have hDeriv : HasDerivAt (fun t : ℂ => Φ (t, 0) ^ 2) 0 0 := by
    change HasDerivAt ((fun t : ℂ => Φ (t, 0)) ^ 2) 0 0
    simpa [hZero] using hSlice.differentiableAt.hasDerivAt.pow 2
  have hIdDeriv := (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hSliceEq
  exact zero_ne_one (hDeriv.unique hIdDeriv)
