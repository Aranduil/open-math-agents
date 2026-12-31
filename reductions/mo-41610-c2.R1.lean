import OMAStatements.S_mo_41610_c2
-- Credit: @Qwert-ly

open scoped Manifold ContDiff Topology Real
open Function Set Filter OMA.S_mo_41610_c2
noncomputable section

/-!
# Replacing the monodromy of a transverse flow

The two remaining annular interpolation problems are stated at the end of
the file. The proof uses neither spatial smoothness of the new return
map nor a smooth approximation theorem for surface homeomorphisms.

* Lift the angular coordinate along the original orbits. Normalize each
  lift with its own sign. Global visits in both time directions give a
  smooth clock with range all of the real line. Its inverse produces a
  smooth suspension presentation by local homeomorphisms.
* Insert an isotopy from the identity to the old monodromy inverse
  composed with the new monodromy. Constant collars handle every
  integer seam. Translation in this presentation gives the new flow.
  Its time derivative descends to a continuous vector field and has
  nonzero angular component. The identity reparametrization works.
* To regularize a disk motion, interpolate its map and its inverse
  separately. At each refinement a radial compression, a finite word
  on smaller disks and a reverse compression replace an interpolation.
  Choose the compression after the word length is known. This bounds
  the velocity even for an arbitrarily long word. Small preimages of
  the disks bound the change of the inverse independently of time.
  Uniform limits give mutually inverse slices and a continuous velocity.
* Relative extension near an identity slice supplies the requisite
  finite words by connectedness of the time parameter. On the surface
  it also lets us exhaust by compact sets, protecting the earlier sets
  at each stage. Local stationarity takes care of the limiting time.
* The inputs ask for injective interpolations on closed annuli, once
  without and once with prescribed fixed patches. The inner map and
  the identity glue to the annular interpolation by radial intermediate
  values. A second use of the circle lift proves surjectivity.
-/

namespace Turn41610

section

/-! A lift along rays in the time variable. The base need not be connected. -/

private lemma angle_lift {X : Type*} [TopologicalSpace X]
    (g : ℝ × X → Circle) (hg : Continuous g) (hz : ∀ x, g (0, x) = 1) :
    ∃ u : ℝ × X → ℝ, Continuous u ∧ (∀ x, u (0, x) = 0) ∧ ∀ a, Circle.exp (u a) = g a := by
  let H : C(unitInterval × (ℝ × X), Circle) :=
    ⟨fun a => g (a.1.val * a.2.1, a.2.2), hg.comp (by fun_prop)⟩
  let Z : C(ℝ × X, ℝ) := .const _ 0
  have H₀ : ∀ a, H (0, a) = Circle.exp (Z a) := by
    intro a
    change g ((0 : unitInterval).val * a.1, a.2) = Circle.exp 0
    simp [hz]
  let U := Circle.isCoveringMap_exp.liftHomotopy H Z H₀
  have hu (s : unitInterval) (a : ℝ × X) : Circle.exp (U (s, a)) = g (s.val * a.1, a.2) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H Z H₀) (s, a)
  refine ⟨fun a => U (1, a), U.continuous.comp (continuous_const.prodMk continuous_id),
    fun x => ?_, fun a => ?_⟩
  · have h := Circle.isCoveringMap_exp.const_of_comp
      (g := fun s : unitInterval => U (s, (0, x)))
      (U.continuous.comp (continuous_id.prodMk continuous_const))
      (by intro s t; simp only [hu, mul_zero]) 1 0
    exact h.trans (Circle.isCoveringMap_exp.liftHomotopy_zero H Z H₀ (0, x))
  · simpa using hu 1 a

private lemma smooth_lift {E H X : Type*} [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {u : X → ℝ} (hc : Continuous u)
    (he : ContMDiff I (𝓡 1) ∞ (fun x => Circle.exp (u x))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
  intro x
  let g : X → Circle := fun y => Circle.exp (u y) / Circle.exp (u x)
  have hg : ContMDiff I (𝓡 1) ∞ g := he.div contMDiff_const
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  have hlog : ContDiffAt ℝ ∞ Complex.log (g x : ℂ) :=
    (Complex.contDiffAt_log (by simp [g])).restrict_scalars ℝ
  have harg : ContDiffAt ℝ ∞ (fun z : ℂ => z.arg) (g x : ℂ) :=
    by
      simp_rw [← Complex.log_im]
      exact Complex.imCLM.contDiff.contDiffAt.comp _ hlog
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (g y : ℂ).arg + u x) x :=
    (harg.contMDiffAt.comp x ((hcoe.comp hg) x)).add contMDiffAt_const
  apply hs.congr_of_eventuallyEq
  have hsmall : ∀ᶠ y in 𝓝 x, u y - u x ∈ Ioo (-π) π :=
    (hc.sub continuous_const).continuousAt (Ioo_mem_nhds (by simpa using Real.pi_pos)
      (by simpa using Real.pi_pos))
  filter_upwards [hsmall] with y hy
  have eq : g y = Circle.exp (u y - u x) := (Circle.exp_sub _ _).symm
  rw [eq, Circle.arg_exp hy.1 hy.2.le, sub_add_cancel]

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    {p : W → Circle} {b : Circle} {i : L → W} {φ : Flow ℝ W}

private lemma marked (hb : fibred p b i) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ i ∧ (∀ x, p (i x) = b) ∧
    ∃ e : L ≃ₜ {w : W // p w = b}, ∀ x, (e x).val = i x := by
  obtain ⟨U, e, _, hU, hs, ht, he, _, hp, hi⟩ := hb b
  have hm (x : L) : (b, x) ∈ e.source := by rw [hs]; exact hU
  have eq (x : L) := hi rfl x
  have hpi (x : L) : p (i x) = b := by rw [← eq, hp _ (hm x)]
  have sm : ContMDiff (𝓡 2) (𝓡 3) ∞ i := by
    rw [show i = e ∘ fun x => (b, x) from funext fun x => (eq x).symm]
    exact fun x => (he.contMDiffAt (e.open_source.mem_nhds (hm x))).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hmt (y : {w : W // p w = b}) : y.val ∈ e.target := by
    rw [ht]; exact show p y.val ∈ U from y.property.symm ▸ hU
  refine ⟨sm, hpi, ⟨{
    toFun := fun x => ⟨i x, hpi x⟩
    invFun := fun y => (e.symm y.val).2
    left_inv := fun x => by dsimp; rw [← eq, e.left_inv (hm x)]
    right_inv := fun y => by
      apply Subtype.ext
      change i (e.symm y.val).2 = y.val
      have h := hp _ (e.map_target (hmt y))
      rw [e.right_inv (hmt y), y.property] at h
      rw [← eq]
      exact (congrArg (fun z => e (z, (e.symm y.val).2)) h).trans (e.right_inv (hmt y))
    continuous_toFun := sm.continuous.subtype_mk _
    continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val hmt).snd
  }, fun _ => rfl⟩⟩

private lemma smooth_p (hb : fibred p b i) : ContMDiff (𝓡 3) (𝓡 1) ∞ p := by
  intro w
  obtain ⟨U, e, _, hU, _, ht, _, he, hp, _⟩ := hb (p w)
  have h : e.target ∈ 𝓝 w := e.open_target.mem_nhds (by rw [ht]; exact hU)
  apply (he.contMDiffAt h).fst.congr_of_eventuallyEq
  filter_upwards [h] with y hy
  exact (congrArg p (e.right_inv hy)).symm.trans (hp _ (e.map_target hy))

end

section

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    {p : W → Circle} {b : Circle} {i : L → W} {φ : Flow ℝ W}

private lemma real_drop {g : ℝ → ℝ} {j : ℝ → Circle} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ j)
    (h : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (j ∘ g) t ≠ 0) : deriv g t ≠ 0 := by
  intro hz
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t = 0 := by
    rw [mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_eq_smul_deriv, hz, smul_zero]
    rfl
  apply h
  rw [mfderiv_comp t ((hj _).mdifferentiableAt (by simp)) hg.mdifferentiableAt, he]
  exact ContinuousLinearMap.comp_zero _

private lemma regular_angle (hb : fibred p b i)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2))
    (hn : ∀ w : W, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => p (φ t w)) 0 ≠ 0) :
    ∃ u : ℝ × L → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, u (0, x) = 0) ∧ (∀ t x, p (φ t (i x)) = Circle.exp (u (t, x)) * b) ∧
      ∀ x t, deriv (fun s => u (s, x)) t ≠ 0 := by
  have hi := (marked hb).1
  let g : ℝ × L → Circle := fun a => p (φ a.1 (i a.2)) / b
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 1) ∞ g :=
    ((smooth_p hb).comp (hs.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd)))).div_const b
  obtain ⟨u, hc, hz, hu⟩ := angle_lift g hg.continuous (by
    intro x
    change p (φ 0 (i x)) / b = 1
    rw [φ.map_zero_apply, (marked hb).2.1, div_self'])
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ u :=
    smooth_lift hc (by simp only [hu]; exact hg)
  have he (t : ℝ) (x : L) : p (φ t (i x)) = Circle.exp (u (t, x)) * b :=
    by rw [hu]; exact (div_mul_cancel _ _).symm
  refine ⟨u, hsm, hz, he, fun x t => ?_⟩
  let f : ℝ → ℝ := fun s => u (s, x)
  have hdf : ContDiff ℝ ∞ f :=
    contMDiff_iff_contDiff.mp (hsm.comp (contMDiff_id.prodMk contMDiff_const))
  let j : ℝ → Circle := fun v => Circle.exp v * b
  have hj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ j := contMDiff_circleExp.mul contMDiff_const
  have hne : deriv (fun s => f (s + t)) 0 ≠ 0 := by
    apply real_drop (j := j) ((hdf.comp (contDiff_id.add contDiff_const)).differentiable
      (by simp) 0) hj
    have hjg : j ∘ (fun s => f (s + t)) = fun s => p (φ s (φ t (i x))) := by
      funext s
      rw [← φ.map_add, he]
      rfl
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (j ∘ fun s => f (s + t)) 0 ≠ 0
    rw [hjg]
    exact hn _
  rwa [deriv_comp_add_const, zero_add] at hne

private lemma strict_of_regular {u : ℝ → ℝ} (hc : Continuous u) (hd : ∀ t, deriv u t ≠ 0) :
    StrictMono u ∨ StrictAnti u := by
  apply hc.strictMono_of_inj
  intro a b e
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨c, _, he⟩ := exists_deriv_eq_zero h hc.continuousOn e
    exact (hd _ he).elim
  · exact h
  · obtain ⟨c, _, he⟩ := exists_deriv_eq_zero h hc.continuousOn e.symm
    exact (hd _ he).elim

/-- The signed angular displacement in radians of one forward circuit. -/
private def Period (d : ℝ) : Prop := d = 2 * π ∨ d = -(2 * π)

private lemma Period.ne {d : ℝ} (hd : Period d) : d ≠ 0 := by
  rcases hd with rfl|rfl <;> have := Real.pi_pos <;> linarith

private lemma Period.exp_iff {d : ℝ} (hd : Period d) (s t : ℝ) :
    Circle.exp (s * d) = Circle.exp (t * d) ↔ ∃ n : ℤ, s = t + n := by
  have h : 2 * π ≠ 0 := by positivity
  rw [Circle.exp_eq_exp]
  rcases hd with rfl|rfl
  · simp only [← add_mul, mul_left_inj' h]
  · constructor
    · rintro ⟨n, he⟩
      exact ⟨-n, mul_right_cancel₀ h (by push_cast; linarith)⟩
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by push_cast; ring⟩

private lemma Period.exp_one {d : ℝ} (hd : Period d) (t : ℝ) :
    Circle.exp (t * d) = 1 ↔ ∃ n : ℤ, t = n := by
  simpa using hd.exp_iff t 0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L] in
private lemma choose_period {u : ℝ × L → ℝ} (hc : Continuous u) (hz : ∀ x, u (0, x) = 0)
    (hd : ∀ x t, deriv (fun s => u (s, x)) t ≠ 0) :
    ∃ d : L → ℝ, IsLocallyConstant d ∧ (∀ x, Period (d x)) ∧
      ∀ x, StrictMono (fun t => u (t, x) / d x) := by
  have hs (x : L) : StrictMono (fun t => u (t, x)) ∨ StrictAnti (fun t => u (t, x)) :=
    strict_of_regular (hc.comp (continuous_id.prodMk continuous_const)) (hd x)
  let d : L → ℝ := fun x => if 0 < u (1, x) then 2 * π else -(2 * π)
  have hc1 : Continuous (fun x => u (1, x)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have h1 (x : L) : 0 < u (1, x) ∨ u (1, x) < 0 := by
    rcases hs x with h|h
    · exact .inl (by simpa [hz] using h zero_lt_one)
    · exact .inr (by simpa [hz] using h zero_lt_one)
  refine ⟨d, (IsLocallyConstant.iff_eventually_eq _).mpr ?_, fun x => ?_, fun x => ?_⟩
  · intro x
    rcases h1 x with h|h
    · filter_upwards [hc1.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp only [d, if_pos h, if_pos (show 0 < u (1, y) from hy)]
    · filter_upwards [hc1.continuousAt.eventually (gt_mem_nhds h)] with y hy
      simp only [d, if_neg h.not_gt, if_neg (show u (1, y) < 0 from hy).not_gt]
  · unfold d Period
    split <;> simp
  · intro a c hac
    rcases hs x with h|h
    · have hp : 0 < u (1, x) := by simpa [hz] using h zero_lt_one
      simp only [d, if_pos hp]
      exact div_lt_div_of_pos_right (h hac) (by positivity)
    · have hp : u (1, x) < 0 := by simpa [hz] using h zero_lt_one
      simp only [d, if_neg hp.not_gt, div_neg, neg_lt_neg_iff]
      exact div_lt_div_of_pos_right (h hac) (by positivity)

end

section

variable {L W : Type*} [TopologicalSpace L] [TopologicalSpace W]
    {p : W → Circle} {b : Circle} {i : L → W} {φ : Flow ℝ W} {f : L → L}

/-- A strictly increasing clock with integer readings arbitrarily far along
each half orbit attains every real reading. -/
private lemma clock_onto {a : ℝ → ℝ} (ha : Continuous a) (hm : StrictMono a) (hz : a 0 = 0)
    (h : ∀ t, (∃ s, s < t ∧ ∃ n : ℤ, a s = n) ∧ (∃ s, t < s ∧ ∃ n : ℤ, a s = n)) :
    Surjective a := by
  have aux (k : ℕ) : (∃ s, ∃ n : ℤ, a s = n ∧ n ≤ -(k : ℤ)) ∧
      (∃ s, ∃ n : ℤ, a s = n ∧ (k : ℤ) ≤ n) := by
    induction k with
    | zero => exact ⟨⟨0, 0, by simpa using hz, by simp⟩, ⟨0, 0, by simpa using hz, by simp⟩⟩
    | succ k ih =>
      obtain ⟨⟨s, n, hn, hs⟩, ⟨t, m, hm', ht⟩⟩ := ih
      obtain ⟨s', hss, n', hn'⟩ := (h s).1
      obtain ⟨t', htt, m', hm''⟩ := (h t).2
      have h1 : n' < n := by exact_mod_cast (show (n' : ℝ) < n by rw [← hn', ← hn]; exact hm hss)
      have h2 : m < m' := by exact_mod_cast (show (m : ℝ) < m' by rw [← hm', ← hm'']; exact hm htt)
      exact ⟨⟨s', n', hn', by omega⟩, ⟨t', m', hm'', by omega⟩⟩
  intro y
  obtain ⟨k, hk⟩ := exists_nat_gt |y|
  obtain ⟨⟨s, n, hn, hs⟩, ⟨t, m, hm', ht⟩⟩ := aux k
  apply intermediate_value_univ s t ha
  rw [mem_Icc, hn, hm']
  have h1 : (n : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hs
  have h2 : (k : ℝ) ≤ m := by exact_mod_cast ht
  exact ⟨h1.trans (abs_lt.mp hk).1.le, (abs_lt.mp hk).2.le.trans h2⟩

private lemma first_reading {a : ℝ → ℝ} (ha : Continuous a) (hm : StrictMono a) (hz : a 0 = 0)
    {t : ℝ} (ht : 0 < t) (hn : ∃ n : ℤ, a t = n)
    (h : ∀ s, 0 < s → s < t → a s ≠ 1) : a t = 1 := by
  have hl := hm ht
  rw [hz] at hl
  obtain ⟨n, en⟩ := hn
  have hn' : 0 < n := by exact_mod_cast (show (0 : ℝ) < n from en ▸ hl)
  have hge : 1 ≤ a t := by rw [en]; exact_mod_cast (show 1 ≤ n by omega)
  refine hge.eq_or_lt.elim Eq.symm fun hg => ?_
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 t ha (show (1 : ℝ) ∈ Icc (a 0) (a t)
    from ⟨by rw [hz]; norm_num, hg.le⟩)
  exact (h s (hm.lt_iff_lt.mp (by rw [hs, hz]; norm_num)) (hm.lt_iff_lt.mp
    (by rw [hs]; exact hg)) hs).elim

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]

private structure Clock (p : W → Circle) (b : Circle) (i : L → W) (φ : Flow ℝ W) where
  a : ℝ × L → ℝ
  d : L → ℝ
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ a
  regular : ∀ x t, deriv (fun s => a (s, x)) t ≠ 0
  mono : ∀ x, StrictMono (fun t => a (t, x))
  zero : ∀ x, a (0, x) = 0
  sign : IsLocallyConstant d
  period : ∀ x, Period (d x)
  proj : ∀ t x, p (φ t (i x)) = Circle.exp (a (t, x) * d x) * b

private lemma newClock [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (hb : fibred p b i)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2))
    (hn : ∀ w : W, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => p (φ t w)) 0 ≠ 0) :
    Nonempty (Clock p b i φ) := by
  obtain ⟨u, hu, hz, he, hd⟩ := regular_angle hb hs hn
  obtain ⟨d, hloc, hp, hm⟩ := choose_period hu.continuous hz hd
  refine ⟨⟨fun a => u a / d a.2, d, ?_, ?_, hm, fun x => by simp [hz], hloc, hp, ?_⟩⟩
  · intro a
    have h : ContDiff ℝ ∞ (fun s : ℝ => s / d a.2) := contDiff_id.div_const _
    apply (h.contMDiff.contMDiffAt.comp a (hu a)).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (hloc.eventually_eq a.2)] with y hy
    exact congrArg (fun z => u y / z) hy
  · intro x t
    change deriv (fun s => u (s, x) / d x) t ≠ 0
    rw [deriv_div_const]
    exact div_ne_zero (hd x t) (hp x).ne
  · intro t x
    dsimp
    rw [div_mul_cancel₀ _ (hp x).ne, he]

namespace Clock
variable (C : Clock p b i φ)

private lemma cont (x : L) : Continuous (fun t => C.a (t, x)) :=
  C.smooth.continuous.comp (continuous_id.prodMk continuous_const)

private lemma marked_iff (t : ℝ) (x : L) :
    p (φ t (i x)) = b ↔ ∃ n : ℤ, C.a (t, x) = n := by
  rw [C.proj, mul_eq_right, (C.period x).exp_one]

private lemma onto (hr : hasReturn p b i φ f) (x : L) :
    Surjective (fun t => C.a (t, x)) := by
  refine clock_onto (C.cont x) (C.mono x) (C.zero x) (fun t => ?_)
  obtain ⟨⟨s, hs, h⟩, ⟨r, hr', h'⟩⟩ := (hr.1 b).2 (φ t (i x))
  exact ⟨⟨s + t, by linarith, (C.marked_iff _ _).mp (by rw [φ.map_add]; exact h)⟩,
    ⟨r + t, by linarith, (C.marked_iff _ _).mp (by rw [φ.map_add]; exact h')⟩⟩

private lemma at_return (hr : hasReturn p b i φ f) (x : L) :
    ∃ r, φ r (i x) = i (f x) ∧ C.a (r, x) = 1 := by
  obtain ⟨r, hr', he, h⟩ := hr.2 x
  have hi (y : L) : p (i y) = b := by simpa [C.zero] using C.proj 0 y
  refine ⟨r, he, first_reading (C.cont x) (C.mono x) (C.zero x) hr'
    ((C.marked_iff r x).mp (by rw [he, hi])) ?_⟩
  intro s hs hsr e
  exact h s hs hsr ((C.marked_iff s x).mpr ⟨1, by simpa using e⟩)

private lemma change_origin {r : ℝ} {x y : L} (e : φ r (i x) = i y) :
    C.d y = C.d x ∧ ∀ t : ℝ, C.a (t + r, x) = C.a (t, y) + C.a (r, x) := by
  have hb : p (i y) = b := by simpa [C.zero] using C.proj 0 y
  have h0 : Circle.exp (C.a (r, x) * C.d x) = 1 := by
    apply mul_right_cancel (b := b)
    rw [one_mul, ← C.proj, e, hb]
  have hu : (fun t => C.a (t + r, x) * C.d x) =
      fun t => C.a (t, y) * C.d y + C.a (r, x) * C.d x := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (((C.cont x).comp (continuous_id.add continuous_const)).mul continuous_const)
      (((C.cont y).mul continuous_const).add continuous_const) _ 0
    · simp [C.zero]
    · funext t
      change Circle.exp (C.a (t + r, x) * C.d x) =
        Circle.exp (C.a (t, y) * C.d y + C.a (r, x) * C.d x)
      rw [Circle.exp_add, h0, mul_one]
      apply mul_right_cancel (b := b)
      rw [← C.proj, ← C.proj, φ.map_add, e]
  have hd : C.d y = C.d x := by
    have h := congrFun hu 1
    have hx : C.a (r, x) < C.a (1 + r, x) := C.mono x (by linarith)
    have hy : C.a (0, y) < C.a (1, y) := C.mono y zero_lt_one
    rw [C.zero] at hy
    rcases C.period x with ex|ex <;> rcases C.period y with ey|ey <;>
      rw [ex, ey] at h ⊢
    · nlinarith [mul_pos (sub_pos.mpr hx) Real.pi_pos, mul_pos hy Real.pi_pos]
    · nlinarith [mul_pos (sub_pos.mpr hx) Real.pi_pos, mul_pos hy Real.pi_pos]
  refine ⟨hd, fun t => mul_right_cancel₀ (C.period x).ne ?_⟩
  rw [add_mul, ← hd]
  simpa only [hd] using congrFun hu t

end Clock

end

section

/-! A scalar implicit function theorem with manifold parameters.
The algebraic left inverse is already defined globally. Local inverses from
the inverse function theorem therefore identify its germ without a
separate continuity assumption. -/

private lemma implicit_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a g : ℝ × E → ℝ} {s : ℝ} {y : E}
    (ha : ContDiffAt ℝ ∞ a (s, y)) (hd : deriv (fun t => a (t, y)) s ≠ 0)
    (hg : ∀ t z, g (a (t, z), z) = t) : ContDiffAt ℝ ∞ g (a (s, y), y) := by
  let D := fderiv ℝ a (s, y)
  have hda : HasFDerivAt a D (s, y) := (ha.differentiableAt (by simp)).hasFDerivAt
  have hn : D (1, 0) ≠ 0 := by
    have h : HasDerivAt (fun t => a (t, y)) (D (1, 0)) s :=
      hda.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    rwa [← h.deriv]
  let F : ℝ × E → ℝ × E := fun z => (a z, z.2)
  let A := D.prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hin : Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨r, z⟩ e
    change (D (r, z), z) = (0, 0) at e
    obtain ⟨he, rfl⟩ := Prod.mk.inj e
    have hr : r • D (1, 0) = 0 := by
      rw [← map_smul]
      simpa using he
    rw [(smul_eq_zero.mp hr).resolve_right hn]
    rfl
  let A' := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hin, LinearMap.surjective_of_injective hin⟩).toContinuousLinearEquiv
  have hF : ContDiffAt ℝ ∞ F (s, y) := ha.prodMk contDiffAt_snd
  have hF' : HasFDerivAt F (A' : (ℝ × E) →L[ℝ] (ℝ × E)) (s, y) :=
    hda.prodMk hasFDerivAt_snd
  let e := hF.toOpenPartialHomeomorph F hF' (by simp)
  have hreg : ContDiffAt ℝ ∞ e.symm (F (s, y)) := hF.to_localInverse hF' (by simp)
  apply hreg.fst.congr_of_eventuallyEq
  have hem : F (s, y) ∈ e.target := hF.image_mem_toOpenPartialHomeomorph_target hF' (by simp)
  filter_upwards [e.open_target.mem_nhds hem] with z hz
  calc
    g z = g (F (e.symm z)) := congrArg g (e.right_inv hz).symm
    _ = (e.symm z).1 := hg _ _

variable {L W : Type*} [TopologicalSpace L] [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L] {p : W → Circle}
    {b : Circle} {i : L → W} {φ : Flow ℝ W} {f : L → L}

namespace Clock

variable (C : Clock p b i φ) (hr : hasReturn p b i φ f)

/-- Physical time at prescribed angular time. -/
private def time (z : ℝ × L) : ℝ := Function.invFun (fun t => C.a (t, z.2)) z.1

private lemma time_read (s : ℝ) (x : L) : C.time (C.a (s, x), x) = s :=
  Function.leftInverse_invFun (C.mono x).injective s

include hr in
private lemma read_time (s : ℝ) (x : L) : C.a (C.time (s, x), x) = s :=
  Function.rightInverse_invFun (C.onto hr x) s

private lemma time_zero (x : L) : C.time (0, x) = 0 := by
  simpa only [C.zero] using C.time_read 0 x

include hr in
private lemma smooth_time [IsManifold (𝓡 2) ∞ L] :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ C.time := by
  rintro ⟨t, x⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  let s := C.time (t, x)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx
  have hi : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (e.map_source hx)
  let a := fun z : ℝ × EuclideanSpace ℝ (Fin 2) => C.a (z.1, e.symm z.2)
  let g := fun z : ℝ × EuclideanSpace ℝ (Fin 2) => C.time (z.1, e.symm z.2)
  have ha : ContDiffAt ℝ ∞ a (s, e x) := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (C.smooth _).comp _ (contDiffAt_fst.contMDiffAt.prodMk
      (hi.comp (s, e x) (f := Prod.snd) contDiffAt_snd.contMDiffAt))
  have hd : deriv (fun r => a (r, e x)) s ≠ 0 := C.regular (e.symm (e x)) s
  have h := implicit_scalar (g := g) ha hd (fun r z => C.time_read r (e.symm z))
  have he : a (s, e x) = t := by
    change C.a (C.time (t, x), e.symm (e x)) = t
    rw [e.left_inv hx, C.read_time hr]
  rw [he] at h
  have hcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (fun z : ℝ × L => (z.1, e z.2)) (t, x) :=
    contMDiffAt_fst.prodMk_space (hc.comp _ contMDiffAt_snd)
  apply (h.contMDiffAt.comp (t, x) hcoord).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (e.open_source.mem_nhds hx)] with z hz
  change C.time z = C.time (z.1, e.symm (e z.2))
  rw [e.left_inv hz]

private def cover (z : ℝ × L) : W := φ (C.time z) (i z.2)

include hr in
private lemma smooth_cover [IsManifold (𝓡 2) ∞ L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    (hb : fibred p b i)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ C.cover :=
  hs.comp ((C.smooth_time hr).prodMk ((marked hb).1.comp contMDiff_snd))

include hr in
private lemma local_cover [IsManifold (𝓡 2) ∞ L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    (hb : fibred p b i) : IsLocalHomeomorph C.cover := by
  obtain ⟨e, he⟩ := (marked hb).2.2
  let T : (ℝ × L) ≃ₜ (ℝ × L) := {
    toFun := fun z => (C.time z, z.2)
    invFun := fun z => (C.a z, z.2)
    left_inv := fun z => Prod.ext (C.read_time hr z.1 z.2) rfl
    right_inv := fun z => Prod.ext (C.time_read z.1 z.2) rfl
    continuous_toFun := (C.smooth_time hr).continuous.prodMk continuous_snd
    continuous_invFun := C.smooth.continuous.prodMk continuous_snd
  }
  let E := T.trans ((Homeomorph.refl ℝ).prodCongr e)
  have heq : C.cover = (fun z : ℝ × {w : W // p w = b} => φ z.1 z.2.val) ∘ E := by
    funext z
    change φ (C.time z) (i z.2) = φ (C.time z) (e z.2).val
    rw [he]
  rw [heq]
  exact (hr.1 b).1.comp E.isLocalHomeomorph

end Clock

end

section

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    {p : W → Circle} {b : Circle} {i : L → W} {φ : Flow ℝ W} {f h : L ≃ₜ L}

/-- A presentation of W by a real parameter and a marked fibre. The two
separation conditions avoid any need to put a manifold structure on a quotient. -/
private structure Suspension (p : W → Circle) (b : Circle) (i : L → W) (f : L ≃ₜ L) where
  q : ℝ × L → W
  d : L → ℝ
  period : ∀ x, Period (d x)
  sign : IsLocallyConstant d
  proj : ∀ t x, p (q (t, x)) = Circle.exp (t * d x) * b
  zero : ∀ x, q (0, x) = i x
  shift : ∀ t x, q (t + 1, x) = q (t, f x)
  loc : IsLocalHomeomorph q
  onto : Surjective q
  sep : ∀ {s t x y}, q (s, x) = q (t, y) → ∃ n : ℤ, s = t + n
  inj : ∀ t, Injective (fun x => q (t, x))

namespace Clock
variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    (C : Clock p b i φ) (hr : hasReturn p b i φ f)
include hr

private lemma coord_eq {s t : ℝ} {x y : L} (e : C.cover (s, x) = C.cover (t, y)) :
    ∃ r : ℝ, φ r (i x) = i y ∧ s = t + C.a (r, x) := by
  let r := C.time (s, x) - C.time (t, y)
  have he : φ r (i x) = i y := by
    rw [show r = -C.time (t, y) + C.time (s, x) by dsimp [r]; ring, φ.map_add]
    change φ _ (C.cover (s, x)) = _
    rw [e]
    unfold cover
    rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  refine ⟨r, he, ?_⟩
  have eq := (C.change_origin he).2 (C.time (t, y))
  rw [show C.time (t, y) + r = C.time (s, x) by dsimp [r]; ring,
    C.read_time hr, C.read_time hr] at eq
  exact eq

private lemma cover_shift (t : ℝ) (x : L) : C.cover (t + 1, x) = C.cover (t, f x) := by
  obtain ⟨r, he, ha⟩ := C.at_return hr x
  have h := (C.change_origin he).2 (C.time (t, f x))
  rw [C.read_time hr, ha] at h
  have heq : C.time (t + 1, x) = C.time (t, f x) + r := by
    rw [← h, C.time_read]
  unfold cover
  dsimp only
  rw [heq, φ.map_add, he]

private lemma cover_surjective [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    (hb : fibred p b i) : Surjective C.cover := by
  obtain ⟨e, he⟩ := (marked hb).2.2
  intro w
  obtain ⟨s, _, hs⟩ := ((hr.1 b).2 w).1
  obtain ⟨x, hx⟩ := e.surjective ⟨φ s w, hs⟩
  have h : i x = φ s w := (he x).symm.trans (congrArg Subtype.val hx)
  refine ⟨(C.a (-s, x), x), ?_⟩
  change φ (C.time (C.a (-s, x), x)) (i x) = _
  rw [C.time_read, h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]

private def presentation [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 2) ∞ L]
    (hb : fibred p b i) (ret : hasReturn p b i φ f) : Suspension p b i f where
  q := C.cover
  d := C.d
  period := C.period
  sign := C.sign
  proj := by
    intro t x
    change p (φ (C.time (t, x)) (i x)) = _
    rw [C.proj, C.read_time ret]
  zero := fun x => by
    change φ (C.time (0, x)) (i x) = _
    rw [C.time_zero, φ.map_zero_apply]
  shift := C.cover_shift ret
  loc := C.local_cover ret hb
  onto := C.cover_surjective ret hb
  sep := by
    intro s t x y he
    obtain ⟨r, hr', h⟩ := C.coord_eq ret he
    obtain ⟨n, hn⟩ := (C.marked_iff r x).mp (by rw [hr', (marked hb).2.1])
    exact ⟨n, h.trans (congrArg (t + ·) hn)⟩
  inj := by
    intro t x y he
    obtain ⟨r, hr', h⟩ := C.coord_eq ret he
    have hz : r = 0 := (C.mono x).injective (by
      rw [C.zero]
      linarith)
    rw [hz, φ.map_zero_apply] at hr'
    obtain ⟨e, he'⟩ := (marked hb).2.2
    exact e.injective (Subtype.ext (by rw [he', he', hr']))

end Clock

private lemma all_int {P : ℤ → Prop} (h0 : P 0) (hs : ∀ n, P n ↔ P (n + 1)) (n : ℤ) : P n := by
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih => exact (hs _).mp ih
  | pred n ih => apply (hs _).mpr; simpa using ih

namespace Suspension
variable (S : Suspension p b i f)

private lemma shift_int (n : ℤ) (t : ℝ) (x : L) : S.q (t + n, x) = S.q (t, (f ^ n) x) := by
  suffices h : ∀ n : ℤ, ∀ y, S.q (t + n, y) = S.q (t, (f ^ n) y) from h n x
  apply all_int
  · intro y
    simp
  · intro k
    have he (z : L) : S.q (t + ((k + 1 : ℤ) : ℝ), z) = S.q (t + k, f z) := by
      rw [Int.cast_add, Int.cast_one, ← add_assoc, S.shift]
    simp only [he, zpow_add, zpow_one, Homeomorph.mul_apply]
    exact f.surjective.forall

private lemma congr_shift {s t : ℝ} {x y : L} (e : S.q (s, x) = S.q (t, y)) (u : ℝ) :
    S.q (u + s, x) = S.q (u + t, y) := by
  obtain ⟨n, rfl⟩ := S.sep e
  rw [S.shift_int] at e
  rw [← add_assoc, S.shift_int, S.inj t e]

private def move (u : ℝ) (w : W) : W :=
  S.q (u + (S.onto.hasRightInverse.choose w).1, (S.onto.hasRightInverse.choose w).2)

private lemma move_q (u s : ℝ) (x : L) : S.move u (S.q (s, x)) = S.q (u + s, x) :=
  S.congr_shift (S.onto.hasRightInverse.choose_spec (S.q (s, x))) u

private lemma quotient : Topology.IsQuotientMap S.q :=
  S.loc.isOpenMap.isQuotientMap S.loc.continuous S.onto

private def flow : Flow ℝ W where
  toFun := S.move
  cont' := by
    have hq : Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) S.q) :=
      (IsOpenMap.id.prodMap S.loc.isOpenMap).isQuotientMap
        (continuous_id.prodMap S.loc.continuous) (surjective_id.prodMap S.onto)
    rw [hq.continuous_iff]
    have he : uncurry S.move ∘ Prod.map (id : ℝ → ℝ) S.q =
        fun z : ℝ × ℝ × L => S.q (z.1 + z.2.1, z.2.2) := by
      funext z
      exact S.move_q _ _ _
    rw [he]
    exact S.loc.continuous.comp ((continuous_fst.add continuous_snd.fst).prodMk continuous_snd.snd)
  map_add' := by
    intro t s w
    obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
    rw [S.move_q, S.move_q, S.move_q, add_assoc]
  map_zero' := by
    intro w
    obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
    rw [S.move_q, zero_add]

private lemma flow_q (u s : ℝ) (x : L) : S.flow u (S.q (s, x)) = S.q (u + s, x) :=
  S.move_q u s x

end Suspension

end

section

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    {p : W → Circle} {b : Circle} {i : L → W} {ψ : Flow ℝ W} {f : L ≃ₜ L}

private lemma local_criterion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hc : Continuous g) (ho : IsOpenMap g) (hi : IsLocallyInjective g) :
    IsLocalHomeomorph g := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  obtain ⟨U, hU, hx, hin⟩ := hi x
  refine ⟨U, hU.mem_nhds hx, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (ho.comp hU.isOpenMap_subtype_val)⟩
  exact fun a b e => Subtype.ext (hin a.property b.property e)

private lemma open_relative {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {e : X → Z} (he : Topology.IsInducing e)
    (h : ∀ x, ∃ a : Y → Z, Tendsto a (𝓝 (g x)) (𝓝 (e x)) ∧
      ∀ᶠ y in 𝓝 (g x), ∃ z, e z = a y ∧ g z = y) : IsOpenMap g := by
  intro U hU
  obtain ⟨V, hv, rfl⟩ := he.isOpen_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hu⟩ := h x
  filter_upwards [ha (hv.mem_nhds hx), hu] with y hy h'
  obtain ⟨z, hz, hzy⟩ := h'
  exact ⟨z, show e z ∈ V by rw [hz]; exact hy, hzy⟩

private lemma orbit_chart {d : ℝ} (hd : Period d) (z : Circle) :
    IsLocalHomeomorph (fun t : ℝ => Circle.exp (t * d) * z) :=
  (Homeomorph.mulRight z).isLocalHomeomorph.comp
    (isLocalHomeomorph_circleExp.comp (Homeomorph.mulRight₀ d hd.ne).isLocalHomeomorph)

/-- The same sign applies to all times on a neighbourhood of each orbit origin. -/
private def Angular (p : W → Circle) (ψ : Flow ℝ W) : Prop :=
  ∀ w, ∃ d, Period d ∧ ∀ᶠ y in 𝓝 w, ∀ s, p (ψ s y) = Circle.exp (s * d) * p y

private lemma Angular.locally_inj (h : Angular p ψ) (z : Circle) :
    IsLocallyInjective (fun a : ℝ × {w : W // p w = z} => ψ a.1 a.2.val) := by
  rintro ⟨s, w⟩
  obtain ⟨d, hd, he⟩ := h w.val
  obtain ⟨V, hv, hop, hw⟩ := mem_nhds_iff.mp he
  obtain ⟨U, hu, hs, hin⟩ := (orbit_chart hd z).isLocallyInjective s
  refine ⟨U ×ˢ (Subtype.val ⁻¹' V), hu.prod (hop.preimage continuous_subtype_val),
    ⟨hs, hw⟩, ?_⟩
  rintro ⟨r, a⟩ ⟨hr, ha⟩ ⟨t, b⟩ ⟨ht, hb⟩ e
  change ψ r a.val = ψ t b.val at e
  have heq : r = t := by
    apply hin hr ht
    have e' := congrArg p e
    rw [hv ha r, hv hb t, a.property, b.property] at e'
    exact e'
  subst t
  have e' := congrArg (ψ (-r)) e
  rw [← ψ.map_add, ← ψ.map_add, neg_add_cancel, ψ.map_zero_apply, ψ.map_zero_apply] at e'
  exact Prod.ext rfl (Subtype.ext e')

private lemma Angular.open_map (hp : Continuous p) (h : Angular p ψ) (z : Circle) :
    IsOpenMap (fun a : ℝ × {w : W // p w = z} => ψ a.1 a.2.val) := by
  have he : Topology.IsInducing (fun a : ℝ × {w : W // p w = z} => (a.1, a.2.val)) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  apply open_relative he
  rintro ⟨s, w⟩
  obtain ⟨d, hd, hu⟩ := h w.val
  let G := fun t : ℝ => Circle.exp (t * d) * z
  have hg : IsLocalHomeomorph G := orbit_chart hd z
  let e := hg.localInverseAt s
  let τ := fun y => e (p y)
  have hs : p (ψ s w.val) = G s := by rw [hu.self_of_nhds s, w.property]
  have hτ : Tendsto τ (𝓝 (ψ s w.val)) (𝓝 s) := by
    have hc : ContinuousAt e (G s) := e.continuousAt hg.apply_self_mem_localInverseAt_source
    have heq : e (G s) = s := hg.localInverseAt_apply_self
    have ht := hp.tendsto (ψ s w.val)
    rw [hs] at ht
    have hl := hc.tendsto.comp ht
    rw [heq] at hl
    exact hl
  let a := fun y => ψ (-τ y) y
  have ha : Tendsto a (𝓝 (ψ s w.val)) (𝓝 w.val) := by
    have ht := (ψ.cont'.tendsto (-s, ψ s w.val)).comp (hτ.neg.prodMk_nhds tendsto_id)
    change Tendsto a _ (𝓝 (ψ (-s) (ψ s w.val))) at ht
    rwa [← ψ.map_add, neg_add_cancel, ψ.map_zero_apply] at ht
  refine ⟨fun y => (τ y, a y), hτ.prodMk_nhds ha, ?_⟩
  have hu' : ∀ᶠ y in 𝓝 (ψ s w.val), p y ∈ e.source :=
    hp.continuousAt.eventually (e.open_source.mem_nhds (by
      rw [hs]; exact hg.apply_self_mem_localInverseAt_source))
  filter_upwards [hu', ha.eventually hu] with y hy hdir
  have hya : ψ (τ y) (a y) = y := by
    dsimp [a]
    rw [← ψ.map_add, add_neg_cancel, ψ.map_zero_apply]
  have hpz : p (a y) = z := by
    have h1 : G (τ y) = p y := hg.apply_localInverseAt_of_mem hy
    have h2 := hdir (τ y)
    rw [hya, ← h1] at h2
    exact (mul_left_cancel h2).symm
  exact ⟨(τ y, ⟨a y, hpz⟩), rfl, hya⟩

private lemma Angular.local_section (h : Angular p ψ) (hp : Continuous p) (z : Circle) :
    IsLocalHomeomorph (fun a : ℝ × {w : W // p w = z} => ψ a.1 a.2.val) :=
  local_criterion (ψ.continuous continuous_fst continuous_snd.subtype_val)
    (h.open_map hp z) (h.locally_inj z)

namespace Suspension
variable (S : Suspension p b i f)

private lemma angular : Angular p S.flow := by
  intro w
  obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
  refine ⟨S.d x, S.period x, ?_⟩
  rw [← S.loc.map_nhds_eq, eventually_map]
  filter_upwards [(S.sign.comp_continuous continuous_snd).eventually_eq (r, x)] with a ha
  intro t
  change S.d a.2 = S.d x at ha
  rw [S.flow_q, S.proj, S.proj, ha, add_mul, Circle.exp_add, mul_assoc]

private lemma visits (z : Circle) (w : W) :
    (∃ t : ℝ, t < 0 ∧ p (S.flow t w) = z) ∧ (∃ t : ℝ, 0 < t ∧ p (S.flow t w) = z) := by
  obtain ⟨d, hd, hv⟩ := S.angular w
  obtain ⟨v, he⟩ := Circle.exp_surjective (z / p w)
  let u := v / d
  have h (n : ℤ) : p (S.flow (u + n) w) = z := by
    rw [hv.self_of_nhds, (hd.exp_iff (u + n) u).mpr ⟨n, rfl⟩, show u * d = v from
      div_mul_cancel₀ v hd.ne, he, div_mul_cancel]
  obtain ⟨k, hk⟩ := exists_nat_gt |u|
  exact ⟨⟨_, by push_cast; linarith [(abs_lt.mp hk).2], h (-(k : ℤ))⟩,
    ⟨_, by push_cast; linarith [(abs_lt.mp hk).1], h k⟩⟩

private lemma returns (hp : Continuous p) : hasReturn p b i S.flow f := by
  refine ⟨fun z => ⟨S.angular.local_section hp z, S.visits z⟩, fun x => ⟨1, one_pos, ?_, ?_⟩⟩
  · rw [← S.zero, S.flow_q, add_zero, ← zero_add (1 : ℝ), S.shift, S.zero]
  · intro s hs hs1 he
    rw [← S.zero, S.flow_q, add_zero, S.proj, mul_eq_right, (S.period x).exp_one] at he
    obtain ⟨n, rfl⟩ := he
    have h1 : 0 < n := by exact_mod_cast hs
    have h2 : n < 1 := by exact_mod_cast hs1
    omega

end Suspension

end

section

/-! Differentiability only along time, with jointly continuous tangent.
No differentiability of a change of the spatial label is required. -/

section Velocity
variable {E H M X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace X] [TopologicalSpace Y]

private def vel (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)

private def jet (I : ModelWithCorners ℝ E H) (x : M) (v : E) : TangentBundle I M := ⟨x, v⟩

private def speed (I : ModelWithCorners ℝ E H) (q : ℝ × X → M) (a : ℝ × X) : TangentBundle I M :=
  jet I (q a) (vel I (fun t => q (t, a.2)) a.1)

private structure TimeC1 (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (q : ℝ × X → M) : Prop where
  diff : ∀ x t, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => q (s, x)) t
  cont : Continuous (speed I q)

variable {I : ModelWithCorners ℝ E H} {q : ℝ × X → M}

private lemma vel_congr {γ η : ℝ → M} {t : ℝ} (eq : γ =ᶠ[𝓝 t] η) :
    vel I γ t = vel I η t := by
  unfold vel
  rw [eq.mfderiv_eq]
  rfl

private lemma vel_add {γ : ℝ → M} (t r : ℝ) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t + r)) :
    vel I (fun s => γ (s + r)) t = vel I γ (t + r) := by
  have he : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => s + r) t (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id (𝕜 := ℝ) t).add_const r)
  have hm := (hd.hasMFDerivAt.comp t he).mfderiv
  change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun s => s + r) t (1 : ℝ) = _
  rw [hm]
  rfl

private lemma TimeC1.relabel [IsManifold I 1 M] (hq : TimeC1 I q) (r : ℝ) {g : Y → X} (hg : Continuous g) :
    TimeC1 I (fun a : ℝ × Y => q (a.1 + r, g a.2)) := by
  constructor
  · intro y t
    exact (hq.diff (g y) (t + r)).comp t (f := fun s => s + r)
      (differentiableAt_id.add_const r).mdifferentiableAt
  · have he : speed I (fun a : ℝ × Y => q (a.1 + r, g a.2)) =
        speed I q ∘ fun a => (a.1 + r, g a.2) := by
      funext a
      unfold speed
      simp only [Function.comp_apply]
      rw [vel_add a.1 r (hq.diff (g a.2) (a.1 + r))]
    rw [he]
    exact hq.cont.comp ((continuous_fst.add continuous_const).prodMk (hg.comp continuous_snd))

omit [ChartedSpace H M] [TopologicalSpace M] in
private lemma along_time {q' : ℝ × X → M} {a : ℝ × X} (he : q =ᶠ[𝓝 a] q') :
    (fun s => q (s, a.2)) =ᶠ[𝓝 a.1] (fun s => q' (s, a.2)) :=
  he.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto a.1)

private lemma speed_local {q' : ℝ × X → M} {a : ℝ × X} (he : q =ᶠ[𝓝 a] q') :
    speed I q =ᶠ[𝓝 a] speed I q' := by
  filter_upwards [eventually_eventually_nhds.mpr he] with b hb
  unfold speed
  rw [show q b = q' b from hb.self_of_nhds, vel_congr (along_time hb)]

private lemma timeC1_local [IsManifold I 1 M] (h : ∀ a, ∃ q', TimeC1 I q' ∧ q =ᶠ[𝓝 a] q') : TimeC1 I q := by
  constructor
  · intro x t
    obtain ⟨q', hq', he⟩ := h (t, x)
    exact (along_time he).mdifferentiableAt_iff.mpr (hq'.diff x t)
  · refine continuous_iff_continuousAt.mpr fun a => ?_
    obtain ⟨q', hq', he⟩ := h a
    exact hq'.cont.continuousAt.congr_of_eventuallyEq (speed_local he)

private lemma TimeC1.graph [IsManifold I 1 M] (hq : TimeC1 I q) :
    TimeC1 (𝓘(ℝ, ℝ).prod I) (fun z : ℝ × X => (z.1, q z)) := by
  constructor
  · exact fun x t => mdifferentiableAt_id.prodMk (hq.diff x t)
  · have ht : Continuous (fun a : ℝ × X => jet 𝓘(ℝ, ℝ) a.1 (1 : ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_fst.prodMk continuous_const)
    have hc : Continuous (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
    apply (hc.comp (ht.prodMk hq.cont)).congr
    intro a
    have eq : vel (𝓘(ℝ, ℝ).prod I) (fun t => (t, q (t, a.2))) a.1 =
        ((1 : ℝ), vel I (fun t => q (t, a.2)) a.1) := by
      have he := mfderiv_prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))) (hq.diff a.2 a.1)
      rw [mfderiv_id] at he
      exact DFunLike.congr_fun he (1 : ℝ)
    change _ = jet _ _ (vel _ (fun t => (t, q (t, a.2))) a.1)
    rw [eq]
    rfl

private lemma TimeC1.post {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
    {J : ModelWithCorners ℝ F G} [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : M → N} (hq : TimeC1 I q) (hg : ContMDiff I J ∞ g) : TimeC1 J (g ∘ q) := by
  constructor
  · exact fun x t => ((hg _).mdifferentiableAt (by simp)).comp t (hq.diff x t)
  · apply ((hg.continuous_tangentMap (by simp)).comp hq.cont).congr
    intro a
    exact (tangentMap_comp_at (⟨a.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
      ((hg _).mdifferentiableAt (by simp)) (hq.diff a.2 a.1)).symm

end Velocity

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    {p : W → Circle} {b : Circle} {i : L → W} {ψ : Flow ℝ W} {f : L ≃ₜ L}

/-- The angle itself is a smooth test function for nonvanishing at the origin. -/
private lemma angular_regular {γ : ℝ → W} {d : ℝ} (hp : ContMDiff (𝓡 3) (𝓡 1) ∞ p)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0)
    (he : ∀ t, p (γ t) = Circle.exp (t * d) * p (γ 0)) (hd : d ≠ 0) :
    vel (𝓡 3) γ 0 ≠ 0 := by
  let g := fun w => p w / p (γ 0)
  let j := fun w => (g w : ℂ).arg
  have hg : ContMDiff (𝓡 3) (𝓡 1) ∞ g := hp.div_const _
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  have hlog : ContDiffAt ℝ ∞ Complex.log (g (γ 0) : ℂ) :=
    (Complex.contDiffAt_log (by simp [g])).restrict_scalars ℝ
  have hj : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ j (γ 0) := by
    have harg : ContDiffAt ℝ ∞ (fun z : ℂ => z.arg) (g (γ 0) : ℂ) := by
      simp_rw [← Complex.log_im]
      exact Complex.imCLM.contDiff.contDiffAt.comp _ hlog
    exact harg.contMDiffAt.comp (γ 0) ((hcoe.comp hg) (γ 0))
  have h : j ∘ γ =ᶠ[𝓝 0] fun t => t * d := by
    have hc : Continuous (fun t : ℝ => t * d) := continuous_id.mul continuous_const
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t * d ∈ Ioo (-π) π :=
      hc.continuousAt (Ioo_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))
    filter_upwards [hsmall] with t ht
    have eg : g (γ t) = Circle.exp (t * d) := by
      change p (γ t) / p (γ 0) = _
      rw [he t, mul_div_cancel_right]
    change (g (γ t) : ℂ).arg = _
    rw [eg, Circle.arg_exp ht.1 ht.2.le]
  intro hv
  have heq : vel 𝓘(ℝ, ℝ) (j ∘ γ) 0 = d := by
    rw [vel_congr h]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => t * d) 0 (1 : ℝ) = _
    rw [mfderiv_eq_fderiv]
    change deriv (fun t => t * d) 0 = d
    simp
  apply hd
  rw [← heq]
  have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) = 0 := hv
  exact (mfderiv_comp_apply 0 (hj.mdifferentiableAt (by simp)) hγ (1 : ℝ)).trans
    ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) j (γ 0)) hz).trans (map_zero _))

namespace Suspension
variable [IsManifold (𝓡 3) 1 W]
variable (S : Suspension p b i f)

private def field (w : W) : TangentSpace (𝓡 3) w :=
  vel (E := EuclideanSpace ℝ (Fin 3)) (𝓡 3) (fun s => S.flow s w) 0

private lemma orbit_diff (h : TimeC1 (𝓡 3) S.q) (w : W) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => S.flow s w) t := by
  obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
  simp only [S.flow_q]
  exact (h.relabel r (continuous_id (X := L))).diff x t

private lemma field_q (h : TimeC1 (𝓡 3) S.q) (x : L) (t : ℝ) :
    (S.field (S.q (t, x)) : EuclideanSpace ℝ (Fin 3)) = vel (𝓡 3) (fun s => S.q (s, x)) t := by
  unfold field
  simp only [S.flow_q]
  have h' := vel_add 0 t (h.diff x (0 + t))
  simp only [zero_add] at h'
  exact h'

private lemma continuous_field (h : TimeC1 (𝓡 3) S.q) :
    Continuous (fun w => (⟨w, S.field w⟩ : TangentBundle (𝓡 3) W)) := by
  rw [S.quotient.continuous_iff]
  apply h.cont.congr
  rintro ⟨t, x⟩
  change jet (𝓡 3) _ _ = jet (𝓡 3) (S.q (t, x)) (S.field (S.q (t, x)))
  rw [S.field_q h]

private lemma nonzero (h : TimeC1 (𝓡 3) S.q) (hp : ContMDiff (𝓡 3) (𝓡 1) ∞ p) (w : W) :
    S.field w ≠ 0 := by
  obtain ⟨d, hd, he⟩ := S.angular w
  exact angular_regular hp (S.orbit_diff h w 0)
    (fun t => by rw [S.flow.map_zero_apply]; exact he.self_of_nhds t) hd.ne

private lemma integral (h : TimeC1 (𝓡 3) S.q) (w : W) :
    IsMIntegralCurve (I := 𝓡 3) (fun s => S.flow s w) S.field := by
  obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
  simp only [S.flow_q]
  apply IsMIntegralCurve.comp_add (γ := fun t => S.q (t, x))
  intro t
  apply (h.diff x t).hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  change _ = (1 : ℝ) • S.field (S.q (t, x))
  rw [one_smul]
  exact (S.field_q h x t).symm

end Suspension

end

section

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    {p : W → Circle} {b : Circle} {i : L → W} {f h : L ≃ₜ L}

private lemma loc_of_germs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (h : ∀ x, ∃ g, IsLocalHomeomorph g ∧ q =ᶠ[𝓝 x] g) : IsLocalHomeomorph q := by
  apply IsLocalHomeomorph.mk
  intro x
  obtain ⟨g, hg, he⟩ := h x
  obtain ⟨e, hx, rfl⟩ := hg x
  obtain ⟨U, hu, hop, hx'⟩ := mem_nhds_iff.mp he
  refine ⟨e.restr U, ?_, ?_⟩
  · rw [e.restr_source' U hop]; exact ⟨hx, hx'⟩
  · rw [e.restr_source' U hop]
    exact fun _ hy => hu hy.2

/-- An isotopy with constant collars. All parameters are real, so there
are no one-sided derivatives or tangent bundles with corners to identify. -/
private structure Collar (f h : L ≃ₜ L) where
  K : ℝ → L ≃ₜ L
  cont : Continuous (fun a : ℝ × L => K a.1 a.2)
  back : Continuous (fun a : ℝ × L => (K a.1).symm a.2)
  left : ∀ t, t ≤ 1 / 4 → ∀ x, K t x = x
  right : ∀ t, 3 / 4 ≤ t → ∀ x, f (K t x) = h x

namespace Collar
variable (A : Collar f h) (S : Suspension p b i f)

private def graph : (ℝ × L) ≃ₜ (ℝ × L) where
  toFun := fun a => (a.1, A.K a.1 a.2)
  invFun := fun a => (a.1, (A.K a.1).symm a.2)
  left_inv := fun a => Prod.ext rfl ((A.K a.1).symm_apply_apply a.2)
  right_inv := fun a => Prod.ext rfl ((A.K a.1).apply_symm_apply a.2)
  continuous_toFun := continuous_fst.prodMk A.cont
  continuous_invFun := continuous_fst.prodMk A.back

private def twist (a : ℝ × L) : W :=
  S.q (Int.fract a.1, A.K (Int.fract a.1) ((h ^ ⌊a.1⌋) a.2))

private lemma twist_add (s : ℝ) (n : ℤ) (x : L) :
    A.twist S (s + n, x) = A.twist S (s, (h ^ n) x) := by
  simp only [twist, Int.fract_add_intCast, Int.floor_add_intCast, zpow_add, Homeomorph.mul_apply]

private lemma twist_base {s : ℝ} (hs : -(1 / 4) < s) (hu : s < 1) (x : L) :
    A.twist S (s, x) = S.q (s, A.K s x) := by
  have hbase (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (y : L) :
      A.twist S (t, y) = S.q (t, A.K t y) := by
    have h0 := Int.floor_eq_zero_iff.mpr (show t ∈ Ico (0 : ℝ) 1 from ⟨ht, ht'⟩)
    simp [twist, Int.fract, h0]
  rcases le_or_gt 0 s with hp|hp
  · exact hbase s hp hu x
  have e := A.twist_add S s 1 (h.symm x)
  rw [Int.cast_one, zpow_one, h.apply_symm_apply, hbase _ (by linarith) (by linarith),
    S.shift, A.right _ (by linarith), h.apply_symm_apply] at e
  rw [A.left s (by linarith)]
  exact e.symm

private lemma twist_germ (a : ℝ × L) :
    ∃ n : ℤ, A.twist S =ᶠ[𝓝 a] fun z => (S.q ∘ A.graph) (z.1 + -(n : ℝ), (h ^ n) z.2) := by
  let n := ⌊a.1⌋
  have h1 : -(1 / 4) < a.1 + -(n : ℝ) := by
    have h : (n : ℝ) ≤ a.1 := Int.floor_le a.1
    linarith
  have h2 : a.1 + -(n : ℝ) < 1 := by
    have h : a.1 < (n : ℝ) + 1 := Int.lt_floor_add_one a.1
    linarith
  have hc : Continuous (fun z : ℝ × L => z.1 + -(n : ℝ)) := continuous_fst.add continuous_const
  refine ⟨n, ?_⟩
  filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds h1 h2)] with z hz
  have he := A.twist_add S (z.1 + -(n : ℝ)) n z.2
  rw [show z.1 + -(n : ℝ) + n = z.1 by ring, A.twist_base S hz.1 hz.2] at he
  exact he

private lemma twist_loc : IsLocalHomeomorph (A.twist S) := by
  apply loc_of_germs
  intro a
  obtain ⟨n, he⟩ := A.twist_germ S a
  let e := (Homeomorph.addRight (-(n : ℝ))).prodCongr (h ^ n)
  exact ⟨_, (S.loc.comp A.graph.isLocalHomeomorph).comp e.isLocalHomeomorph, he⟩

private lemma preserves (t : ℝ) (x : L) : S.d (A.K t x) = S.d x := by
  have hc : Continuous (fun r => A.K r x) := A.cont.comp (continuous_id.prodMk continuous_const)
  have e := (S.sign.comp_continuous hc).apply_eq_of_preconnectedSpace t 0
  simpa only [Function.comp_apply, A.left 0 (by norm_num)] using e

private lemma old_sign (x : L) : S.d (f x) = S.d x := by
  have he : (fun t : ℝ => t * S.d (f x)) = fun t => t * S.d x := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
    · simp
    · funext t
      change Circle.exp (t * S.d (f x)) = Circle.exp (t * S.d x)
      apply mul_right_cancel (b := b)
      rw [← S.proj, ← S.shift, S.proj, ((S.period x).exp_iff (t + 1) t).mpr ⟨1, by simp⟩]
  simpa only [one_mul] using congrFun he 1

include A in
private lemma new_sign (n : ℤ) (x : L) : S.d ((h ^ n) x) = S.d x := by
  have hs (y : L) : S.d (h y) = S.d y := by
    rw [← A.right 1 (by norm_num), old_sign, A.preserves]
  apply all_int (P := fun k => S.d ((h ^ k) x) = S.d x) _ _ n
  · simp
  · intro k
    rw [add_comm k, zpow_add, zpow_one, Homeomorph.mul_apply, hs]

private def modify : Suspension p b i h where
  q := A.twist S
  d := S.d
  period := S.period
  sign := S.sign
  proj := by
    intro t x
    simp only [twist, S.proj, A.preserves S, A.new_sign S]
    congr 1
    exact ((S.period x).exp_iff _ _).mpr ⟨-⌊t⌋, by rw [Int.cast_neg, Int.fract, sub_eq_add_neg]⟩
  zero := by
    intro x
    rw [A.twist_base S (by norm_num) (by norm_num), A.left _ (by norm_num), S.zero]
  shift := by
    intro t x
    simpa using A.twist_add S t 1 x
  loc := A.twist_loc S
  onto := by
    intro w
    obtain ⟨⟨t, x⟩, rfl⟩ := S.onto w
    obtain ⟨y, hy⟩ := (A.K (Int.fract t)).surjective ((f ^ ⌊t⌋) x)
    obtain ⟨z, hz⟩ := (h ^ ⌊t⌋).surjective y
    refine ⟨(t, z), ?_⟩
    simp only [twist, hz, hy, ← S.shift_int, Int.fract_add_floor]
  sep := by
    intro s t x y e
    obtain ⟨n, hn⟩ := S.sep e
    change Int.fract s = Int.fract t + n at hn
    exact ⟨n + ⌊s⌋ - ⌊t⌋, by push_cast; unfold Int.fract at hn; linarith⟩
  inj := by
    intro t x y he
    exact (h ^ ⌊t⌋).injective ((A.K (Int.fract t)).injective (S.inj _ he))

private lemma time_twist [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    [IsManifold (𝓡 2) ∞ L] [IsManifold (𝓡 3) ∞ W]
    (hk : TimeC1 (𝓡 2) (fun z : ℝ × L => A.K z.1 z.2))
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ S.q) :
    TimeC1 (𝓡 3) (A.modify S).q := by
  have h' : TimeC1 (𝓡 3) (S.q ∘ A.graph) := hk.graph.post hs
  refine timeC1_local fun a => ?_
  obtain ⟨n, he⟩ := A.twist_germ S a
  exact ⟨_, h'.relabel (-(n : ℝ)) (h ^ n).continuous, he⟩

end Collar

end

section

variable {L : Type*} [TopologicalSpace L]

/-- An ambient topological isotopy from the identity, with continuous inverse. -/
private def FromId (k : L ≃ₜ L) : Prop :=
  ∃ H : (ℝ × L) ≃ₜ (ℝ × L), (∀ a, (H a).1 = a.1) ∧
    (∀ x, H (0, x) = (0, x)) ∧ (∀ x, H (1, x) = (1, k x))

private lemma remove_monodromy (f h : L ≃ₜ L)
    (H : (ℝ × L) ≃ₜ (ℝ × L)) (ht : ∀ a, (H a).1 = a.1)
    (hl : ∀ x, H (0, x) = (0, f x)) (hr : ∀ x, H (1, x) = (1, h x)) :
    FromId (f⁻¹ * h) := by
  refine ⟨H.trans ((Homeomorph.refl ℝ).prodCongr f.symm), ht, ?_, ?_⟩
  · intro x
    change ((H (0, x)).1, f.symm (H (0, x)).2) = _
    simp [hl]
  · intro x
    change ((H (1, x)).1, f.symm (H (1, x)).2) = _
    rw [hr x]
    rfl

private def restore {f h : L ≃ₜ L} (A : Collar 1 (f⁻¹ * h)) : Collar f h where
  K := A.K
  cont := A.cont
  back := A.back
  left := A.left
  right := by
    intro t ht x
    have he : A.K t x = f.symm (h x) := A.right t ht x
    rw [he, f.apply_symm_apply]

private def Regularize [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L] [IsManifold (𝓡 2) ∞ L]
    (k : L ≃ₜ L) : Prop :=
  ∃ A : Collar 1 k, TimeC1 (𝓡 2) (fun z : ℝ × L => A.K z.1 z.2)

universe u

/-- Reducing to a two-dimensional question loses no regularity in the
suspension. We even obtain integral curves without changing their speed. -/
private def SurfaceStep : Prop := ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
      (k : M ≃ₜ M), FromId k → Regularize k

private theorem from_surface (R : SurfaceStep.{u}) :
    ∀ (W : Type*) (L : Type u) [TopologicalSpace W] [TopologicalSpace L]
      [T2Space W] [SecondCountableTopology W] [T2Space L] [SecondCountableTopology L]
      [Nonempty L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
      [IsManifold (𝓡 3) ∞ W] [IsManifold (𝓡 2) ∞ L]
      (p : W → Circle) (b : Circle) (i : L → W) (φ : Flow ℝ W)
      (f : L ≃ₘ⟮𝓡 2, 𝓡 2⟯ L) (h : L ≃ₜ L),
    fibred p b i →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2) →
    (∀ w : W, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => p (φ t w)) 0 ≠ 0) →
    hasReturn p b i φ f →
    (∃ H : (ℝ × L) ≃ₜ (ℝ × L), (∀ a, (H a).1 = a.1) ∧
      (∀ x, H (0, x) = (0, f x)) ∧ (∀ x, H (1, x) = (1, h x))) →
    ∃ (ψ : Flow ℝ W) (v : (w : W) → TangentSpace (𝓡 3) w),
      hasReturn p b i ψ h ∧
      Continuous (fun w : W => (⟨w, v w⟩ : TangentBundle (𝓡 3) W)) ∧
      (∀ w, v w ≠ 0) ∧
      ∀ w : W, ∃ r : ℝ ≃ₜ ℝ, StrictMono r ∧ r 0 = 0 ∧
        IsMIntegralCurveAt (I := 𝓡 3) (fun t => ψ (r t) w) v 0 := by
  intro W L _ _ _ _ _ _ _ _ _ _ _ p b i φ f h hb hs hn hr hH
  obtain ⟨H, ht, hl, he⟩ := hH
  obtain ⟨A, ha⟩ := R L _ (remove_monodromy f.toHomeomorph h H ht hl he)
  obtain ⟨C⟩ := newClock hb hs hn
  let S := C.presentation (f := f.toHomeomorph) hb hr
  let T := (restore A).modify S
  have hc : TimeC1 (𝓡 3) T.q :=
    (restore A).time_twist S ha (C.smooth_cover hr hb hs)
  exact ⟨T.flow, T.field, T.returns (smooth_p hb).continuous, T.continuous_field hc,
    T.nonzero hc (smooth_p hb), fun w => ⟨Homeomorph.refl ℝ, strictMono_id, rfl,
      (T.integral hc w).isMIntegralCurveAt 0⟩⟩

end

section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A time-dependent planar map is a homeomorphism over time if all
its slices are bijective and the support stays in one compact set. -/
private lemma compact_inverse {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {F : ℝ × X → X} {K : Set X} (hc : Continuous F)
    (hb : ∀ t, Bijective (fun x => F (t, x))) (hk : IsCompact K)
    (hf : ∀ t x, x ∉ K → F (t, x) = x) :
    ∃ A : ℝ → X ≃ₜ X, (∀ t x, A t x = F (t, x)) ∧
      Continuous (fun z : ℝ × X => (A z.1).symm z.2) := by
  let G : ℝ × X → ℝ × X := fun z => (z.1, F z)
  have cg : Continuous G := continuous_fst.prodMk hc
  have bg : Bijective G := by
    constructor
    · rintro ⟨s, x⟩ ⟨t, y⟩ h
      obtain ⟨rfl, e⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((hb s).1 e)
    · rintro ⟨s, x⟩
      obtain ⟨y, hy⟩ := (hb s).2 x
      exact ⟨(s, y), Prod.ext rfl hy⟩
  have pg : IsProperMap G := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨cg, fun U hu => ?_⟩
    apply (hu.union ((hu.image continuous_fst).prod hk)).of_isClosed_subset
      (hu.isClosed.preimage cg)
    rintro ⟨t, x⟩ hx
    by_cases h : x ∈ K
    · exact .inr ⟨⟨G (t, x), hx, rfl⟩, h⟩
    · exact .inl (by simpa only [mem_preimage, G, hf t x h] using hx)
  let e := (Equiv.ofBijective G bg).toHomeomorphOfContinuousClosed cg pg.isClosedMap
  have h (t : ℝ) (x : X) : (e.symm (t, F (t, x))).2 = x :=
    congrArg Prod.snd (e.symm_apply_apply (t, x))
  let A : ℝ → X ≃ₜ X := fun t => {
    toFun := fun x => F (t, x)
    invFun := fun x => (e.symm (t, x)).2
    left_inv := h t
    right_inv := fun y => by
      obtain ⟨x, rfl⟩ := (hb t).2 y
      exact congrArg (fun z => F (t, z)) (h t x)
    continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd
  }
  exact ⟨A, fun _ _ => rfl, e.symm.continuous.snd⟩

/-- A planar motion with a quantitative uniform velocity bound. -/
private structure Segment (U : Set Plane) (g h : Plane → Plane) (B : ℝ) where
  F : ℝ × Plane → Plane
  V : ℝ × Plane → Plane
  cont : Continuous F
  cv : Continuous V
  diff : ∀ t x, HasDerivAt (fun s => F (s, x)) (V (t, x)) t
  bound : ∀ z, ‖V z‖ ≤ B
  bij : ∀ t, Bijective (fun x => F (t, x))
  outside : ∀ t x, x ∉ U → F (t, x) = x
  start : ∀ t, t ≤ 1 / 4 → ∀ x, F (t, x) = g x
  finish : ∀ t, 3 / 4 ≤ t → ∀ x, F (t, x) = h x

namespace Segment
variable {U : Set Plane} {g h k : Plane → Plane} {B D : ℝ}

private def stationary (U : Set Plane) : Segment U id id 0 where
  F := Prod.snd
  V := fun _ => 0
  cont := continuous_snd
  cv := continuous_const
  diff := fun t x => hasDerivAt_const t x
  bound := fun _ => (norm_zero).le
  bij := fun _ => bijective_id
  outside := fun _ _ _ => rfl
  start := fun _ _ _ => rfl
  finish := fun _ _ _ => rfl

end Segment

namespace Segment

private lemma affine (a b t : ℝ) : HasDerivAt (fun s => a * s - b) a t := by
  simpa using (((hasDerivAt_id t).const_mul a).sub_const b)

end Segment

/-- A cutoff and a single, scale-independent bound for its derivative. -/
private structure Cutoff where
  ρ : ℝ → ℝ
  B : ℝ
  pos : 1 ≤ B
  lo : ∀ t, 0 ≤ ρ t
  hi : ∀ t, ρ t ≤ 1
  left : ∀ t, t ≤ 1/4 → ρ t = 0
  right : ∀ t, 3/4 ≤ t → ρ t = 1
  diff : Differentiable ℝ ρ
  cont : Continuous (deriv ρ)
  bound : ∀ t, |deriv ρ t| ≤ B

private lemma cutoff_exists : Nonempty Cutoff := by
  let ρ := fun t : ℝ => Real.smoothTransition (2 * t - 1/2)
  have hs : ContDiff ℝ 1 ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl (t : ℝ) (ht : t ≤ 1/4) : ρ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr (t : ℝ) (ht : 3/4 ≤ t) : ρ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hd := hs.differentiable one_ne_zero
  have hc := hs.continuous_deriv le_rfl
  obtain ⟨B, hb⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0 : ℝ) 1) hc.abs.continuousOn
  refine ⟨⟨ρ, max 1 B, le_max_left _ _, fun _ => Real.smoothTransition.nonneg _,
    fun _ => Real.smoothTransition.le_one _, hl, hr, hd, hc, fun t => ?_⟩⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact le_max_of_le_right (hb (mem_image_of_mem _ ht))
  have hz : deriv ρ t = 0 := by
    rcases lt_or_ge t 0 with h|h
    · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (f₁ := ρ) ((gt_mem_nhds h).mono fun u hu => hl u (by linarith))).deriv
    · have h' : 1 < t := not_le.mp fun he => ht ⟨h, he⟩
      exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (f₁ := ρ) ((lt_mem_nhds h').mono fun u hu => hr u (by linarith))).deriv
  rw [hz, abs_zero]
  exact le_max_of_le_left zero_le_one

/-! Simultaneous radial compression in separated disks. The interpolation
is linear in the parameter on each ray, including the annulus. -/
open Metric

private def taper (r u : ℝ) : ℝ := max 0 (min 1 (2 - u / r))

private lemma taper_lo (r u : ℝ) : 0 ≤ taper r u := le_max_left _ _
private lemma taper_hi (r u : ℝ) : taper r u ≤ 1 := max_le zero_le_one (min_le_left _ _)
private lemma taper_down {r : ℝ} (hr : 0 < r) : Antitone (taper r) := by
  intro u v h
  exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left (div_le_div_of_nonneg_right h hr.le) _))

private lemma taper_one {r u : ℝ} (hr : 0 < r) (h : u ≤ r) : taper r u = 1 := by
  have := (div_le_iff₀ hr).mpr (show u ≤ 1 * r by simpa)
  unfold taper
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma taper_zero {r u : ℝ} (hr : 0 < r) (h : 2 * r ≤ u) : taper r u = 0 := by
  have := (le_div_iff₀ hr).mpr h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private def push (r : ℝ) (c x : Plane) : Plane := taper r (dist x c) • (c - x)

private lemma push_eq {r : ℝ} (a : ℝ) (c x : Plane) :
    x + a • push r c x = c + (1 - a * taper r (dist x c)) • (x - c) := by
  unfold push
  module

private lemma push_injective {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (ha' : a < 1) (c : Plane) :
    Injective (fun x => x + a • push r c x) := by
  let m := fun u => 1 - a * taper r u
  have mp (u : ℝ) : 0 < m u :=
    sub_pos.mpr ((mul_le_of_le_one_right ha (taper_hi r u)).trans_lt ha')
  have mm : Monotone m := fun _ _ h =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (taper_down hr h) ha) _
  have hi : StrictMonoOn (fun u => m u * u) (Ici 0) := by
    intro u hu v _ huv
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (mm huv.le) huv hu (mp _)
  intro x y he
  dsimp only at he
  rw [push_eq, push_eq, add_right_inj] at he
  have hn := congrArg norm he
  change ‖m (dist x c) • (x - c)‖ = ‖m (dist y c) • (y - c)‖ at hn
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (mp _).le, Real.norm_of_nonneg (mp _).le,
    ← dist_eq_norm, ← dist_eq_norm] at hn
  have hd := hi.injOn (show dist x c ∈ Ici 0 from dist_nonneg) (show dist y c ∈ Ici 0 from
    dist_nonneg) hn
  rw [hd] at he
  exact sub_left_inj.mp (smul_right_injective Plane (mp (dist y c)).ne' he)

private lemma push_surjective {r a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (c : Plane) :
    Surjective (fun x => x + a • push r c x) := by
  intro y
  let x := fun t : ℝ => c + t • (y - c)
  let b := (1 - a)⁻¹
  let m := fun t => (1 - a * taper r (dist (x t) c)) * t
  have hm : Continuous m := by unfold m x taper; fun_prop
  have hle : 1 ≤ m b := by
    have hp : 0 < 1 - a := sub_pos.mpr ha'
    have hb : 0 < b := inv_pos.mpr hp
    calc
      1 = (1 - a) * b := (mul_inv_cancel₀ hp.ne').symm
      _ ≤ m b := mul_le_mul_of_nonneg_right
        (sub_le_sub_left (mul_le_of_le_one_right ha (taper_hi _ _)) _) hb.le
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 b hm (show 1 ∈ Icc (m 0) (m b) from
    ⟨by simp [m], hle⟩)
  refine ⟨x t, ?_⟩
  change x t + a • push r c (x t) = y
  rw [push_eq, show x t - c = t • (y - c) from add_sub_cancel_left _ _, smul_smul]
  change c + m t • (y - c) = y
  rw [ht, one_smul, add_sub_cancel]

/-- The doubled disks in a layer are disjoint. -/
private structure ArrayOfDisks (U : Set Plane) (r : ℝ) where
  centers : Finset Plane
  pos : 0 < r
  sep : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → 4 * r ≤ dist c d
  room : ∀ c ∈ centers, ball c (2 * r) ⊆ U

namespace ArrayOfDisks
variable {U : Set Plane} {r : ℝ} (A : ArrayOfDisks U r)

private def move (x : Plane) : Plane := ∑ c ∈ A.centers, push r c x

private lemma continuous_move : Continuous A.move := by
  unfold move
  exact continuous_finsetSum _ (fun _ _ => by unfold push taper; fun_prop)

private lemma at_center {c x : Plane} (hc : c ∈ A.centers) (hx : dist x c < 2 * r) :
    A.move x = push r c x := by
  classical
  apply Finset.sum_eq_single_of_mem c hc
  intro d hd hdc
  have hn : 2 * r ≤ dist x d := by
    linarith [A.sep _ hd _ hc hdc, dist_triangle d x c, dist_comm d x]
  rw [push, taper_zero A.pos hn, zero_smul]

private lemma off {x : Plane} (h : ∀ c ∈ A.centers, 2 * r ≤ dist x c) : A.move x = 0 := by
  apply Finset.sum_eq_zero
  intro c hc
  rw [push, taper_zero A.pos (h c hc), zero_smul]

private lemma outside (x : Plane) (hx : x ∉ U) : A.move x = 0 :=
  A.off fun c hc => not_lt.mp fun he => hx (A.room c hc (mem_ball.mpr he))

private lemma size (x : Plane) : ‖A.move x‖ ≤ 2 * r := by
  by_cases h : ∀ c ∈ A.centers, 2 * r ≤ dist x c
  · rw [A.off h, norm_zero]
    exact mul_nonneg (by norm_num) A.pos.le
  push Not at h
  obtain ⟨c, hc, hx⟩ := h
  rw [A.at_center hc hx, push, norm_smul, Real.norm_of_nonneg (taper_lo _ _),
    ← dist_eq_norm, dist_comm c x]
  exact (mul_le_of_le_one_left dist_nonneg (taper_hi _ _)).trans hx.le

private lemma core {c x : Plane} (hc : c ∈ A.centers) (hx : dist x c ≤ r) : x + A.move x = c := by
  rw [A.at_center hc (by linarith [A.pos]), push, taper_one A.pos hx, one_smul, add_sub_cancel]

private lemma stable {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {c x : Plane} (hc : c ∈ A.centers)
    (hx : dist x c < 2 * r) : dist (x + a • A.move x) c < 2 * r := by
  have h0 := mul_nonneg ha (taper_lo r (dist x c))
  have h1 := (mul_le_of_le_one_right ha (taper_hi r (dist x c))).trans_lt ha'
  rw [A.at_center hc hx, push_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h1.le), ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ h0)).trans_lt hx

private lemma one_in {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {c y : Plane}
    (hc : c ∈ A.centers) (hy : dist (y + a • A.move y) c < 2 * r) :
    dist y c < 2 * r := by
  by_cases h : ∀ d ∈ A.centers, 2 * r ≤ dist y d
  · simpa only [A.off h, smul_zero, add_zero] using hy
  push Not at h
  obtain ⟨d, hd, h⟩ := h
  by_cases e : d = c
  · rwa [← e]
  have ht := A.stable ha ha' hd h
  have hh := dist_triangle d (y + a • A.move y) c
  rw [dist_comm d (y + a • A.move y)] at hh
  linarith [A.sep _ hd _ hc e]

private lemma bijective {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Bijective (fun x => x + a • A.move x) := by
  constructor
  · intro x y e
    change x + a • A.move x = y + a • A.move y at e
    by_cases h : ∀ c ∈ A.centers, 2 * r ≤ dist x c
    · have h' : ∀ c ∈ A.centers, 2 * r ≤ dist y c := by
        intro c hc
        by_contra! he
        exact (h c hc).not_gt (A.one_in ha ha' hc (by rw [e]; exact A.stable ha ha' hc he))
      simpa only [A.off h, A.off h', smul_zero, add_zero] using e
    push Not at h
    obtain ⟨c, hc, he⟩ := h
    have hy := A.one_in ha ha' (y := y) hc (by rw [← e]; exact A.stable ha ha' hc he)
    rw [A.at_center hc he, A.at_center hc hy] at e
    exact push_injective A.pos ha ha' c e
  · intro y
    by_cases h : ∀ c ∈ A.centers, 2 * r ≤ dist y c
    · exact ⟨y, by simp only [A.off h, smul_zero, add_zero]⟩
    push Not at h
    obtain ⟨c, hc, hy⟩ := h
    obtain ⟨x, hx⟩ := push_surjective (r := r) ha ha' c y
    change x + a • push r c x = y at hx
    have he : dist x c < 2 * r := by
      by_contra! h
      rw [push, taper_zero A.pos h, zero_smul, smul_zero, add_zero] at hx
      exact h.not_gt (hx.symm ▸ hy)
    exact ⟨x, by dsimp only; rw [A.at_center hc he, hx]⟩

end ArrayOfDisks

namespace Segment

variable {U : Set Plane} {g h : Plane → Plane} {B : ℝ}

private def reverse (P : Segment U g h B) : Segment U h g B where
  F := fun z => P.F (1 - z.1, z.2)
  V := fun z => (-1 : ℝ) • P.V (1 - z.1, z.2)
  cont := P.cont.comp (by fun_prop)
  cv := (P.cv.comp (f := fun z : ℝ × Plane => (1 - z.1, z.2)) (by fun_prop)).const_smul (-1 : ℝ)
  diff := fun t x => (P.diff (1 - t) x).scomp t (h := fun s : ℝ => 1 - s)
    ((hasDerivAt_id t).const_sub 1)
  bound := fun z => by simpa using P.bound (1 - z.1, z.2)
  bij := fun t => P.bij (1 - t)
  outside := fun _ _ hx => P.outside _ _ hx
  start := fun _ ht x => P.finish _ (by linarith) x
  finish := fun _ ht x => P.start _ (by linarith) x

end Segment

namespace ArrayOfDisks
variable {U : Set Plane} {r B : ℝ} {g : Plane → Plane} (A : ArrayOfDisks U r)

private def shrink (a : ℝ) (x : Plane) := x + a • A.move x

private def ramp (C : Cutoff) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Segment U id (A.shrink a) (2 * C.B * r) where
  F := fun z => z.2 + (a * C.ρ z.1) • A.move z.2
  V := fun z => (a * deriv C.ρ z.1) • A.move z.2
  cont := continuous_snd.add ((continuous_const.mul
    (C.diff.continuous.comp continuous_fst)).smul (A.continuous_move.comp continuous_snd))
  cv := (continuous_const.mul (C.cont.comp continuous_fst)).smul (A.continuous_move.comp continuous_snd)
  diff := fun t x => (((C.diff t).hasDerivAt.const_mul a).smul_const (A.move x)).const_add x
  bound := by
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    have h : a * |deriv C.ρ z.1| ≤ C.B :=
      (mul_le_of_le_one_left (abs_nonneg _) ha'.le).trans (C.bound _)
    calc
      _ ≤ C.B * (2 * r) := mul_le_mul h (A.size _) (norm_nonneg _) (by linarith [C.pos])
      _ = _ := by ring
  bij := fun t => A.bijective (mul_nonneg ha (C.lo t))
    ((mul_le_of_le_one_right ha (C.hi t)).trans_lt ha')
  outside := fun _ _ hx => by rw [A.outside _ hx, smul_zero, add_zero]
  start := fun _ ht _ => by rw [C.left _ ht, mul_zero, zero_smul, add_zero]; rfl
  finish := fun _ ht _ => by rw [C.right _ ht, mul_one]; rfl

end ArrayOfDisks

/-! A timetable shared by the planar and surface constructions. -/

private def width (n : ℕ) : ℝ := (1 / 4) * (1 / 2) ^ n

private def mark (n : ℕ) : ℝ := 3 / 4 - 2 * width n

private lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private lemma sum_width : Summable width :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _

private lemma mark_zero : mark 0 = 1/4 := by norm_num [mark, width]

private lemma mark_step (n : ℕ) : mark (n + 1) = mark n + width n := by
  unfold mark width
  rw [pow_succ]
  ring

private lemma mark_mono : StrictMono mark :=
  strictMono_nat_of_lt_succ fun n => by rw [mark_step]; exact lt_add_of_pos_right _ (width_pos n)

private lemma mark_lt (n : ℕ) : mark n < 3/4 := by unfold mark; linarith [width_pos n]

private lemma mark_limit : Tendsto mark atTop (𝓝 (3/4)) := by
  have hh := tendsto_const_nhds (x := (3/4 : ℝ)) |>.sub (sum_width.tendsto_atTop_zero.const_mul 2)
  rw [mul_zero, sub_zero] at hh
  exact hh

private lemma stage_exists (t : ℝ) (h : t < 3/4) :
    ∃ n : ℕ, t < mark (n+1) ∧ (n = 0 ∨ mark n ≤ t) := by
  have ex : ∃ n : ℕ, t < mark (n+1) := by
    obtain ⟨n, hn⟩ := (mark_limit.eventually (lt_mem_nhds h)).exists
    exact ⟨n, hn.trans (mark_mono (Nat.lt_succ_self _))⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  by_cases h0 : Nat.find ex = 0
  · exact Or.inl h0
  have h' := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)] at h'
  exact Or.inr (not_lt.mp h')

private def phase (n : ℕ) (t : ℝ) : ℝ := (t - mark n) / width n

private lemma phase_cont (n : ℕ) : Continuous (phase n) := by unfold phase; fun_prop

private lemma phase_deriv (n : ℕ) (t : ℝ) : HasDerivAt (phase n) (width n)⁻¹ t := by
  have h := ((hasDerivAt_id' t).sub_const (mark n)).div_const (width n)
  rw [one_div] at h
  exact h

private lemma phase_early {t : ℝ} {n : ℕ} (h : t ≤ mark n) : phase n t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (width_pos _).le

private lemma phase_late {t : ℝ} {n : ℕ} (h : mark (n+1) ≤ t) : 1 ≤ phase n t := by
  rw [mark_step] at h
  exact (le_div_iff₀ (width_pos _)).mpr (by linarith)

/-! Compact planar supports and the continuous Alexander path. -/

open Metric

private def FixOff {X : Type*} (U : Set X) (g : X → X) : Prop := ∀ x, x ∉ U → g x = x

private lemma FixOff.comp {X : Type*} {U : Set X} {g h : X → X}
    (hg : FixOff U g) (hh : FixOff U h) : FixOff U (g ∘ h) := by
  intro x hx
  rw [Function.comp_apply, hh x hx, hg x hx]

private lemma FixOff.maps {X : Type*} {U : Set X} {g : X → X}
    (hg : FixOff U g) (hin : Injective g) : MapsTo g U U := by
  intro x hx
  by_contra he
  have h : g x = x := hin (hg (g x) he)
  exact he (h.symm ▸ hx)

private lemma FixOff.symm {X : Type*} [TopologicalSpace X] {U : Set X} {g : X ≃ₜ X}
    (hg : FixOff U g) : FixOff U g.symm := fun x hx =>
  g.injective ((g.apply_symm_apply _).trans (hg x hx).symm)

private lemma FixOff.mono {X : Type*} {U V : Set X} {g : X → X} (hg : FixOff U g) (hu : U ⊆ V) :
    FixOff V g := fun x hx => hg x (mt (@hu x) hx)

private lemma ball_bound {f : Plane → Plane} (hf : Continuous f) {r : ℝ} {c : Plane}
    (ho : ∀ y, r < dist y c → f y = 0) : ∃ B : ℝ, ∀ y, ‖f y‖ ≤ B := by
  obtain ⟨B, hb⟩ := (isCompact_closedBall c r).bddAbove_image hf.norm.continuousOn
  refine ⟨max 0 B, fun y => ?_⟩
  rcases le_or_gt (dist y c) r with h|h
  · exact le_max_of_le_right (hb (mem_image_of_mem _ (mem_closedBall.mpr h)))
  · rw [ho y h, norm_zero]
    exact le_max_left _ _

namespace Alexander

private def arg (C : Cutoff) (c : Plane) (z : ℝ × Plane) : Plane :=
  c + (C.ρ z.1)⁻¹ • (z.2 - c)

private lemma arg_cont (C : Cutoff) (c : Plane) (z : ℝ × Plane) (hz : C.ρ z.1 ≠ 0) :
    ContinuousAt (arg C c) z :=
  continuousAt_const.add (((C.diff.continuous.comp continuous_fst).continuousAt.inv₀ hz).smul
    (continuousAt_snd.sub continuousAt_const))

private lemma weighted (C : Cutoff) (c : Plane) {l : ℝ → ℝ} (hl : Continuous l)
    (hz : ∀ t, C.ρ t = 0 → l t = 0) {b : Plane → Plane} (hb : Continuous b)
    (hm : ∃ M, ∀ y, ‖b y‖ ≤ M) :
    Continuous (fun z : ℝ × Plane => l z.1 • b (arg C c z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases he : C.ρ z.1 = 0
  · have ht := (hl.comp continuous_fst).tendsto z
    simp only [Function.comp_apply, hz _ he] at ht
    obtain ⟨M, hm⟩ := hm
    rw [ContinuousAt, hz _ he, zero_smul]
    exact ht.zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨M, fun _ => hm _⟩)
  · exact (hl.comp continuous_fst).continuousAt.smul (hb.continuousAt.comp (arg_cont C c z he))

private lemma slices (C : Cutoff) (t : ℝ) (c : Plane) (g : Plane ≃ₜ Plane) :
    Bijective (fun x => x + C.ρ t • (g (arg C c (t, x)) - arg C c (t, x))) := by
  by_cases h : C.ρ t = 0
  · simp only [h, zero_smul, add_zero]
    exact bijective_id
  let D : Plane ≃ Plane := {
    toFun := fun x => c + C.ρ t • (x-c)
    invFun := fun y => arg C c (t, y)
    left_inv := fun x => by dsimp [arg]; rw [add_sub_cancel_left, inv_smul_smul₀ h, add_sub_cancel]
    right_inv := fun y => by dsimp [arg]; rw [add_sub_cancel_left, smul_inv_smul₀ h, add_sub_cancel]
  }
  have he : (fun x => x + C.ρ t • (g (arg C c (t, x)) - arg C c (t, x))) =
      D ∘ g ∘ D.symm := by
    funext x
    change x + C.ρ t • (g (arg C c (t, x)) - arg C c (t, x)) = c + C.ρ t • (g (arg C c (t, x)) - c)
    rw [smul_sub, smul_sub, show C.ρ t • arg C c (t, x) = C.ρ t • c + (x - c) by
      unfold arg; dsimp; rw [smul_add, smul_inv_smul₀ h]]
    abel
  rw [he]
  exact D.bijective.comp (g.bijective.comp D.symm.bijective)

private lemma support (C : Cutoff) (c x : Plane) (t r : ℝ) {g : Plane ≃ₜ Plane}
    (hg : FixOff (ball c r) g) (hx : x ∉ ball c r) :
    x + C.ρ t • (g (arg C c (t, x)) - arg C c (t, x)) = x := by
  by_cases h : C.ρ t = 0
  · simp [h]
  have hn : arg C c (t, x) ∉ ball c r := by
    intro he
    have hl : dist x c ≤ dist (arg C c (t, x)) c := by
      rw [dist_eq_norm, dist_eq_norm, arg]
      dsimp only
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (C.lo _))]
      exact le_mul_of_one_le_left (norm_nonneg _)
        ((one_le_inv₀ (lt_of_le_of_ne (C.lo t) (Ne.symm h))).mpr (C.hi _))
    exact hx (mem_ball.mpr (hl.trans_lt (mem_ball.mp he)))
  rw [hg _ hn, sub_self, smul_zero, add_zero]

end Alexander

end

section

/-! A provisional time differentiable map and an independently
interpolated inverse. They will become inverse to one another in the
limit. No spatial derivative will be taken anywhere in the refinement. -/

open Metric

private structure Sketch (g h : Plane ≃ₜ Plane) where
  F : ℝ × Plane → Plane
  V : ℝ × Plane → Plane
  G : ℝ × Plane → Plane
  cont : Continuous F
  cv : Continuous V
  back : Continuous G
  diff : ∀ t x, HasDerivAt (fun s => F (s, x)) (V (t,x)) t
  start : ∀ t, t ≤ 1/4 → ∀ x, F (t,x) = g x
  finish : ∀ t, 3/4 ≤ t → ∀ x, F (t,x) = h x
  g_start : ∀ t, t ≤ 1/4 → ∀ x, G (t,x) = g.symm x
  g_finish : ∀ t, 3/4 ≤ t → ∀ x, G (t,x) = h.symm x

namespace Sketch

variable {g h k : Plane ≃ₜ Plane} {U W : Set Plane} {a b d : ℝ}

private lemma v_start (P : Sketch g h) {t : ℝ} (ht : t < 1/4) (x : Plane) : P.V (t, x) = 0 :=
  (P.diff t x).unique ((hasDerivAt_const t (g x)).congr_of_eventuallyEq <|
    (gt_mem_nhds ht).mono fun s hs => P.start s hs.le x)

private lemma v_finish (P : Sketch g h) {t : ℝ} (ht : 3/4 < t) (x : Plane) : P.V (t, x) = 0 :=
  (P.diff t x).unique ((hasDerivAt_const t (h x)).congr_of_eventuallyEq <|
    (lt_mem_nhds ht).mono fun s hs => P.finish s hs.le x)

private def join (P : Sketch g h) (Q : Sketch h k) : Sketch g k where
  F := fun z => if z.1 ≤ 1/2 then P.F (4 * z.1 - 1, z.2) else Q.F (4 * z.1 - 2, z.2)
  V := fun z => if z.1 ≤ 1/2 then (4 : ℝ) • P.V (4 * z.1 - 1, z.2)
    else (4 : ℝ) • Q.V (4 * z.1 - 2, z.2)
  G := fun z => if z.1 ≤ 1/2 then P.G (4 * z.1 - 1, z.2) else Q.G (4 * z.1 - 2, z.2)
  back := by
    refine Continuous.if_le (P.back.comp (by fun_prop)) (Q.back.comp (by fun_prop))
      continuous_fst continuous_const ?_
    intro z he
    rw [P.g_finish _ (by linarith), Q.g_start _ (by linarith)]
  cont := by
    refine Continuous.if_le (P.cont.comp (by fun_prop)) (Q.cont.comp (by fun_prop))
      continuous_fst continuous_const ?_
    intro z he
    rw [P.finish _ (by linarith), Q.start _ (by linarith)]
  cv := by
    refine Continuous.if_le ((continuous_const (y := (4 : ℝ))).smul (P.cv.comp (f := fun z : ℝ × Plane => (4 * z.1 - 1, z.2)) (by fun_prop)))
      ((continuous_const (y := (4 : ℝ))).smul (Q.cv.comp (f := fun z : ℝ × Plane => (4 * z.1 - 2, z.2)) (by fun_prop))) continuous_fst continuous_const ?_
    intro z he
    rw [P.v_finish (by linarith), Q.v_start (by linarith)]
  diff := by
    intro t x
    dsimp
    split_ifs with ht
    · apply ((P.diff (4 * t - 1) x).scomp t (Segment.affine 4 1 t)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (show t < 9/16 by linarith)] with s hs
      simp only [Function.comp_apply]
      split_ifs with he
      · rfl
      · rw [Q.start _ (by linarith), P.finish _ (by linarith)]
    · apply ((Q.diff (4 * t - 2) x).scomp t (Segment.affine 4 2 t)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds (lt_of_not_ge ht)] with s hs
      simp only [if_neg hs.not_ge, Function.comp_apply]
  start := by
    intro t ht x
    dsimp
    rw [if_pos (by linarith), P.start _ (by linarith)]
  finish := by
    intro t ht x
    dsimp
    rw [if_neg (by linarith), Q.finish _ (by linarith)]

  g_start := by
    intro t ht x
    dsimp
    rw [if_pos (by linarith), P.g_start _ (by linarith)]
  g_finish := by
    intro t ht x
    dsimp
    rw [if_neg (by linarith), Q.g_finish _ (by linarith)]

private def Local (U : Set Plane) (f : Plane → Plane) := FixOff U f ∧ MapsTo f U U

private lemma local_homeo {f : Plane ≃ₜ Plane} (h : FixOff U f) : Local U f := ⟨h, h.maps f.injective⟩

private lemma Local.mono {f : Plane → Plane} (hf : Local U f) (hs : U ⊆ W) : Local W f := by
  refine ⟨hf.1.mono hs, fun x hx => ?_⟩
  by_cases h : x ∈ U
  · exact hs (hf.2 h)
  · rwa [hf.1 x h]

private lemma Local.comp {f g : Plane → Plane} (hf : Local U f) (hg : Local U g) : Local U (f ∘ g) :=
  ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

private def Stays (P : Sketch g h) (U : Set Plane) : Prop :=
  ∀ t, Local U (fun y => P.F (t, g.symm y)) ∧ Local U (fun y => g (P.G (t,y)))

private lemma Stays.mono {P : Sketch g h} (hp : P.Stays U) (hs : U ⊆ W) : P.Stays W :=
  fun t => ⟨(hp t).1.mono hs, (hp t).2.mono hs⟩

private lemma Stays.join {P : Sketch g h} {Q : Sketch h k} (hp : P.Stays U) (hq : Q.Stays U) :
    (P.join Q).Stays U := by
  intro t
  by_cases ht : t ≤ 1/2
  · simpa only [Sketch.join, if_pos ht] using hp (4*t-1)
  · have hl := ((hq (4*t-2)).1.comp (hp 1).1)
    have hr := ((hp 1).2.comp (hq (4*t-2)).2)
    simpa only [Sketch.join, if_neg ht, Function.comp_def, P.finish 1 (by norm_num),
      P.g_finish 1 (by norm_num), Homeomorph.symm_apply_apply] using And.intro hl hr

private def Error (P : Sketch g h) (a b : ℝ) : Prop :=
  ∀ t x, dist (P.F (t,P.G (t,x))) x ≤ a ∧ dist (P.G (t,P.F (t,x))) x ≤ b

private def Close (P Q : Sketch g h) (a b : ℝ) : Prop :=
  ∀ z, dist (P.F z) (Q.F z) ≤ a ∧ dist (P.V z) (Q.V z) ≤ a ∧ dist (P.G z) (Q.G z) ≤ b

private def Bounded (P : Sketch g h) (d : ℝ) : Prop := ∀ z, ‖P.V z‖ ≤ d

private lemma Error.mono {P : Sketch g h} {a' b' : ℝ} (e : P.Error a b) (ha : a ≤ a') (hb : b ≤ b') :
    P.Error a' b' := fun t x => ⟨(e t x).1.trans ha, (e t x).2.trans hb⟩

private lemma Close.mono {P Q : Sketch g h} {a' b' : ℝ} (e : P.Close Q a b)
    (ha : a ≤ a') (hb : b ≤ b') : P.Close Q a' b' :=
  fun z => ⟨(e z).1.trans ha, (e z).2.1.trans ha, (e z).2.2.trans hb⟩

private lemma Error.join {P : Sketch g h} {Q : Sketch h k} (e : P.Error a b) (f : Q.Error a b) :
    (P.join Q).Error (4*a) b := by
  have h0 := dist_nonneg.trans (e 0 0).1
  intro t x
  by_cases ht : t ≤ 1/2
  · simpa only [Sketch.join, if_pos ht] using e.mono (show a ≤ 4*a by linarith) le_rfl (4*t-1) x
  · simpa only [Sketch.join, if_neg ht] using f.mono (show a ≤ 4*a by linarith) le_rfl (4*t-2) x

private lemma Close.join {P P' : Sketch g h} {Q Q' : Sketch h k}
    (e : P.Close P' a b) (f : Q.Close Q' a b) : (P.join Q).Close (P'.join Q') (4*a) b := by
  have aux {u v : Plane ≃ₜ Plane} {S S' : Sketch u v} (h : S.Close S' a b) (z) :
      dist (S.F z) (S'.F z) ≤ 4*a ∧ dist ((4:ℝ) • S.V z) ((4:ℝ) • S'.V z) ≤ 4*a ∧
        dist (S.G z) (S'.G z) ≤ b := by
    rw [dist_smul₀, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact ⟨by linarith [(h z).1, dist_nonneg.trans (h z).1],
      mul_le_mul_of_nonneg_left (h z).2.1 (by norm_num), (h z).2.2⟩
  intro z
  by_cases ht : z.1 ≤ 1/2
  · simpa only [Sketch.join, if_pos ht] using aux e (4*z.1-1,z.2)
  · simpa only [Sketch.join, if_neg ht] using aux f (4*z.1-2,z.2)

private lemma Bounded.join {P : Sketch g h} {Q : Sketch h k} (hp : P.Bounded d) (hq : Q.Bounded d) :
    (P.join Q).Bounded (4*d) := by
  intro z
  change ‖if z.1 ≤ 1/2 then (4:ℝ) • _ else (4:ℝ) • _‖ ≤ _
  split
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (hp _) (by norm_num)
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (hq _) (by norm_num)

end Sketch

open Metric
namespace Sketch

variable {g h k : Plane ≃ₜ Plane} {c : Plane} {r a b : ℝ} {U : Set Plane}

/-- Uniform control of an enlarged disk in the original labels. -/
private def Narrow (g : Plane ≃ₜ Plane) (U : Set Plane) (b : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, dist (g.symm x) (g.symm y) ≤ b

private lemma ball_dist {x y : Plane} (hx : x ∈ ball c r) (hy : y ∈ ball c r) : dist x y ≤ 2*r := by
  linarith [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_right x y c]

private lemma Stays.error {P : Sketch g h} (hp : P.Stays (ball c r)) (hr : 0 < r)
    (hn : Narrow g (ball c r) b) : P.Error (2*r) b := by
  have hb := dist_nonneg.trans (hn c (mem_ball_self hr) c (mem_ball_self hr))
  intro t x
  constructor
  · have h := (hp t).1.comp (hp t).2
    have h' : Local (ball c r) (fun x => P.F (t,P.G (t,x))) := by
      simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using h
    by_cases hx : x ∈ ball c r
    · exact ball_dist (h'.2 hx) hx
    · rw [show P.F (t,P.G (t,x)) = x from h'.1 _ hx, dist_self]; positivity
  · have h := (hp t).2.comp (hp t).1
    have he : ((fun y => g (P.G (t,y))) ∘ fun y => P.F (t,g.symm y)) (g x) =
        g (P.G (t,P.F (t,x))) := by simp
    by_cases hx : g x ∈ ball c r
    · have h' := hn _ (h.2 hx) _ hx
      rwa [he, g.symm_apply_apply, g.symm_apply_apply] at h'
    · have h' := h.1 _ hx
      rw [he] at h'
      rwa [g.injective h', dist_self]

private lemma Stays.close {P Q : Sketch g h} (hp : P.Stays (ball c r)) (hq : Q.Stays (ball c r))
    (hr : 0 < r) (hn : Narrow g (ball c r) b)
    (hb : P.Bounded a) (hc : Q.Bounded a) (hle : r ≤ a) :
    P.Close Q (2*a) b := by
  have hz := dist_nonneg.trans (hn c (mem_ball_self hr) c (mem_ball_self hr))
  rintro ⟨t,x⟩
  refine ⟨?_, ?_, ?_⟩
  · have e := (hp t).1
    have f := (hq t).1
    obtain ⟨y, rfl⟩ := g.symm.surjective x
    by_cases hy : y ∈ ball c r
    · exact (ball_dist (e.2 hy) (f.2 hy)).trans (by linarith)
    · rw [show P.F (t,g.symm y) = y from e.1 _ hy,
        show Q.F (t,g.symm y) = y from f.1 _ hy, dist_self]
      linarith
  · rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb (t,x), hc (t,x)])
  · by_cases hx : x ∈ ball c r
    · have he := hn _ ((hp t).2.2 hx) _ ((hq t).2.2 hx)
      simpa only [Homeomorph.symm_apply_apply] using he
    · have he : g (P.G (t,x)) = g (Q.G (t,x)) :=
        ((hp t).2.1 _ hx).trans ((hq t).2.1 _ hx).symm
      rwa [g.injective he, dist_self]

private def blend (C : Cutoff) (g h : Plane ≃ₜ Plane) : Sketch g h where
  F := fun z => g z.2 + C.ρ z.1 • (h z.2 - g z.2)
  V := fun z => deriv C.ρ z.1 • (h z.2 - g z.2)
  G := fun z => g.symm (z.2 + C.ρ z.1 • (g (h.symm z.2) - z.2))
  cont := by have := C.diff.continuous; fun_prop
  cv := by have := C.cont; fun_prop
  back := by have := C.diff.continuous; fun_prop
  diff := fun t x => (((C.diff t).hasDerivAt.smul_const (h x - g x)).const_add (g x))
  start := fun t ht x => by simp [C.left t ht]
  finish := fun t ht x => by simp [C.right t ht]
  g_start := fun t ht x => by simp [C.left t ht]
  g_finish := fun t ht x => by simp [C.right t ht]

private lemma blended (C : Cutoff) (t) (u : Plane ≃ₜ Plane) (hu : FixOff (ball c r) u) :
    Local (ball c r) (fun x => x + C.ρ t • (u x - x)) := by
  constructor
  · intro x hx
    simp [hu x hx]
  · intro x hx
    exact (convex_ball c r).add_smul_sub_mem hx (hu.maps u.injective hx) ⟨C.lo t, C.hi t⟩

private lemma blend_stays (C : Cutoff) (hfix : FixOff (ball c r) (h * g⁻¹ : Plane ≃ₜ Plane)) :
    (blend C g h).Stays (ball c r) := by
  intro t
  constructor
  · simp only [blend, Homeomorph.apply_symm_apply]
    have hm := blended C t (h * g⁻¹) hfix
    exact hm
  · simp only [blend, Homeomorph.apply_symm_apply]
    have hm := blended C t (h * g⁻¹).symm hfix.symm
    exact hm

private lemma blend_bound (C : Cutoff) (hr : 0 < r) (hf : FixOff (ball c r) (h * g⁻¹ : Plane ≃ₜ Plane)) :
    (blend C g h).Bounded (C.B * (2*r)) := by
  intro z
  have hd : dist (h z.2) (g z.2) ≤ 2*r := by
    have he : (h * g⁻¹ : Plane ≃ₜ Plane) (g z.2) = h z.2 := by
      change h (g.symm (g z.2)) = _
      rw [g.symm_apply_apply]
    rw [← he]
    by_cases hx : g z.2 ∈ ball c r
    · exact ball_dist (hf.maps (Homeomorph.injective _) hx) hx
    rw [hf _ hx, dist_self]
    positivity
  change ‖deriv C.ρ z.1 • (h z.2 - g z.2)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  exact mul_le_mul (C.bound _) hd dist_nonneg (by linarith [C.pos])

end Sketch

open Metric
namespace Sketch

variable {g h k : Plane ≃ₜ Plane} {U W : Set Plane} {a b d : ℝ} {C : Cutoff}

private def budget (C : Cutoff) (r : ℝ) := 64*C.B*r

private lemma budget_ge {r : ℝ} (C : Cutoff) (hr : 0 < r) : 4*r ≤ budget C r := by
  unfold budget
  nlinarith [C.pos]

/-- The three numerical indices are the uniform velocity bound, the
tolerance for the map and its velocity, and the inverse tolerance.
The last tolerance is unaffected by speeding up a time interval. -/
private inductive Built (C : Cutoff) :
    {g h : Plane ≃ₜ Plane} → Set Plane → ℝ → ℝ → ℝ → Sketch g h → Prop where
  | exactPath {g h : Plane ≃ₜ Plane} {U : Set Plane} {d : ℝ} {P : Sketch g h} (stay : P.Stays U) (bound : P.Bounded d)
      (perfect : P.Error 0 0) : Built C U d 0 0 P
  | hole {g h : Plane ≃ₜ Plane} {c : Plane} {r b : ℝ} (pos : 0 < r)
      (supp : FixOff (ball c r) (h * g⁻¹ : Plane ≃ₜ Plane))
      (small : Narrow g (ball c (4*r)) b) :
      Built C (ball c (4*r)) (budget C r) (2 * budget C r) b (blend C g h)
  | join {g h k : Plane ≃ₜ Plane} {U : Set Plane} {d a b : ℝ} {P : Sketch g h} {Q : Sketch h k}
      (left : Built C U d a b P) (right : Built C U d a b Q) :
      Built C U (4*d) (4*a) b (P.join Q)
  | weaken {g h : Plane ≃ₜ Plane} {U W : Set Plane} {d a b d' a' b' : ℝ} {P : Sketch g h} (prev : Built C U d a b P)
      (sub : U ⊆ W) (hd : d ≤ d') (ha : a ≤ a') (hb : b ≤ b') :
      Built C W d' a' b' P

private lemma Built.data {P : Sketch g h} (hp : Built C U d a b P) :
    P.Stays U ∧ P.Bounded d ∧ P.Error a b := by
  induction hp with
  | exactPath s h e => exact ⟨s,h,e⟩
  | @hole g h c r b hr hf hn =>
    have hs := (blend_stays C hf).mono (ball_subset_ball (by linarith : r ≤ 4*r))
    refine ⟨hs, fun z => (blend_bound C hr hf z).trans ?_,
      (hs.error (by positivity) hn).mono (by linarith [budget_ge C hr]) le_rfl⟩
    unfold budget
    nlinarith [C.pos]
  | join _ _ ih iq => exact ⟨ih.1.join iq.1, ih.2.1.join iq.2.1, ih.2.2.join iq.2.2⟩
  | weaken _ hs hd ha hb ih =>
    exact ⟨ih.1.mono hs, fun z => (ih.2.1 z).trans hd, ih.2.2.mono ha hb⟩

private def Make (C : Cutoff) (U : Set Plane) (d a b : ℝ) (g h : Plane ≃ₜ Plane) :=
  ∃ P : Sketch g h, Built C U d a b P

private lemma Make.weaken {a' b' d' : ℝ} (p : Make C U d a b g h)
    (hs : U ⊆ W) (hd : d ≤ d') (ha : a ≤ a') (hb : b ≤ b') :
    Make C W d' a' b' g h := by
  obtain ⟨P,hp⟩ := p
  exact ⟨P,hp.weaken hs hd ha hb⟩

private lemma Make.join (p : Make C U d a b g h) (q : Make C U d a b h k) :
    Make C U (4*d) (4*a) b g k := by
  obtain ⟨P,hp⟩ := p
  obtain ⟨Q,hq⟩ := q
  exact ⟨P.join Q,.join hp hq⟩

private lemma of_segment (C : Cutoff) {u v : Plane ≃ₜ Plane} (P : Segment U u v d)
    (g : Plane ≃ₜ Plane) (hu : FixOff U u) {K : Set Plane} (hk : IsCompact K) (hs : U ⊆ K) :
    Make C U d 0 0 (u*g) (v*g) := by
  obtain ⟨A, he, ha⟩ := compact_inverse P.cont P.bij hk
    (fun t => FixOff.mono (g := fun x => P.F (t,x)) (P.outside t) hs)
  have h0 (t) (ht : t ≤ 1/4) : A t = u :=
    Homeomorph.ext fun x => (he _ _).trans (P.start _ ht _)
  have h1 (t) (ht : 3/4 ≤ t) : A t = v :=
    Homeomorph.ext fun x => (he _ _).trans (P.finish _ ht _)
  let Q : Sketch (u*g) (v*g) := {
    F := fun z => P.F (z.1,g z.2)
    V := fun z => P.V (z.1,g z.2)
    G := fun z => g.symm ((A z.1).symm z.2)
    cont := P.cont.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
    cv := P.cv.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
    back := g.symm.continuous.comp ha
    diff := fun t x => P.diff t (g x)
    start := fun t ht x => P.start _ ht _
    finish := fun t ht x => P.finish _ ht _
    g_start := fun t ht x => by rw [h0 t ht]; rfl
    g_finish := fun t ht x => by rw [h1 t ht]; rfl
  }
  refine ⟨Q, .exactPath ?_ (fun z => P.bound (z.1,g z.2)) ?_⟩
  · intro t
    have hf : FixOff U (A t) := fun x hx => (he t x).trans (P.outside t x hx)
    constructor
    · change Local U (fun y => P.F (t, g (g.symm (u.symm y))))
      simp only [Homeomorph.apply_symm_apply, ← he]
      exact (local_homeo hf).comp (local_homeo hu.symm)
    · change Local U (fun y => u (g (g.symm ((A t).symm y))))
      simp only [Homeomorph.apply_symm_apply]
      exact (local_homeo hu).comp (local_homeo hf.symm)
  · intro t x
    simp only [Q, ← he, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, dist_self,
      le_refl, and_self]

end Sketch

/-! A single radial compression leaves the exterior of the quadruple
disk unchanged. On the double disk it is an exact similarity. -/

open Metric
namespace Sketch

variable {c : Plane} {r ε : ℝ} {S : Plane ≃ₜ Plane}

private def Scales (S : Plane ≃ₜ Plane) (c : Plane) (r ε : ℝ) :=
  ∀ x ∈ ball c (2*r), ∀ y ∈ ball c (2*r), S x - S y = ε • (x-y)

private lemma radial (C : Cutoff) (c : Plane) (hr : 0 < r) (he : 0 < ε) (hle : ε ≤ 1) :
    ∃ S : Plane ≃ₜ Plane, FixOff (ball c (4*r)) S ∧ Scales S c r ε ∧
      Nonempty (Segment (ball c (4*r)) id S (4*C.B*r)) := by
  let A : ArrayOfDisks (ball c (4*r)) (2*r) := {
    centers := {c}
    pos := by positivity
    sep := by simp
    room := by
      intro d hd
      rw [Finset.mem_singleton.mp hd, show 2*(2*r) = 4*r by ring]
  }
  let P := A.ramp C (sub_nonneg.mpr hle) (show 1 - ε < 1 by linarith)
  obtain ⟨H, hH, _⟩ := compact_inverse P.cont P.bij (isCompact_closedBall c (4*r))
    (fun t => FixOff.mono (g := fun x => P.F (t,x)) (P.outside t) ball_subset_closedBall)
  have hS : ⇑(H 1) = A.shrink (1-ε) :=
    funext fun x => (hH _ _).trans (P.finish 1 (by norm_num) x)
  refine ⟨H 1, ?_, ?_, ?_⟩
  · intro x hx
    exact (hH _ _).trans (P.outside _ x hx)
  · intro x hx y hy
    have h0 (z : Plane) (hz : z ∈ ball c (2*r)) : A.move z = c - z :=
      eq_sub_of_add_eq' (A.core (show c ∈ A.centers by simp [A]) (mem_ball.mp hz).le)
    rw [hS]
    unfold ArrayOfDisks.shrink
    rw [h0 x hx, h0 y hy]
    module
  · rw [hS, show 4*C.B*r = 2*C.B*(2*r) by ring]
    exact ⟨P⟩

private lemma Scales.subdisk {y : Plane} {s : ℝ} (hs : Scales S c r ε) (he : 0 < ε)
    (hp : 0 < s) (hy : dist y c + s ≤ 2*r) (x : Plane) :
    x ∈ ball (S y) (ε*s) ↔ S.symm x ∈ ball y s := by
  have hy' : y ∈ ball c (2*r) := mem_ball.mpr (by linarith)
  have hd (z) (hz : z ∈ ball y s) : z ∈ ball c (2*r) :=
    mem_ball.mpr (by linarith [mem_ball.mp hz, dist_triangle z y c])
  constructor
  · intro hx
    let z := y + ε⁻¹ • (x - S y)
    have hz : z ∈ ball y s := by
      rw [mem_ball, dist_eq_norm]
      unfold z
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.mpr he).le,
        ← dist_eq_norm, inv_mul_lt_iff₀ he]
      exact hx
    have h := hs z (hd _ hz) y hy'
    have heq : S z = x := by
      apply sub_left_injective (b := S y)
      change S z - S y = x - S y
      rw [h, show z - y = ε⁻¹ • (x - S y) by unfold z; abel, smul_inv_smul₀ he.ne']
    rwa [← heq, S.symm_apply_apply]
  · intro hx
    have h := hs (S.symm x) (hd _ hx) y hy'
    rw [S.apply_symm_apply] at h
    rw [mem_ball, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg he.le, ← dist_eq_norm]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hx) he

end Sketch

/-! Only topological fragmentation is needed. The size condition is
on the inverse images of enlarged supporting disks under the preceding
partial products. There is no bound on the number of factors. -/

open Metric
namespace Sketch

private def Fine : Prop :=
  ∀ (c : Plane) (r : ℝ), 0 < r → ∀ k : Plane ≃ₜ Plane, FixOff (ball c r) k →
    ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (p : ℕ → Plane ≃ₜ Plane), p 0 = 1 ∧ p n = k ∧
      ∀ i < n, ∃ (y : Plane) (s : ℝ), 0 < s ∧ dist y c + 4*s ≤ 2*r ∧
        FixOff (ball y s) (p (i+1) * (p i)⁻¹ : Plane ≃ₜ Plane) ∧ Narrow (p i) (ball y (4*s)) δ

variable {c y : Plane} {r s ε b : ℝ} {S g h : Plane ≃ₜ Plane}

private lemma change_scale (hs : Scales S c r ε) (he : 0 < ε) (hp : 0 < s)
    (hy : dist y c + 4*s ≤ 2*r)
    (hf : FixOff (ball y s) (h * g⁻¹ : Plane ≃ₜ Plane)) :
    FixOff (ball (S y) (ε*s)) (S * h * (S * g)⁻¹ : Plane ≃ₜ Plane) := by
  intro x hx
  have h₀ := hf (S.symm x) (mt (hs.subdisk he hp (by linarith) x).mpr hx)
  change S (h (g.symm (S.symm x))) = x
  exact (congrArg S h₀).trans (S.apply_symm_apply _)

private lemma change_narrow (hs : Scales S c r ε) (he : 0 < ε) (hp : 0 < s)
    (hy : dist y c + 4*s ≤ 2*r) (hn : Narrow g (ball y (4*s)) b) :
    Narrow (S*g) (ball (S y) (4*(ε*s))) b := by
  rw [show 4*(ε*s) = ε*(4*s) by ring]
  have h := hs.subdisk he (show 0 < 4*s by positivity) hy
  intro x hx z hz
  exact hn _ ((h x).mp hx) _ ((h z).mp hz)

private lemma disk_subset (hy : dist y c + 4*s ≤ 2*r) : ball y (4*s) ⊆ ball c (2*r) :=
  fun x hx => mem_ball.mpr (by linarith [mem_ball.mp hx, dist_triangle x y c])

private lemma scaled_subset (hs : Scales S c r ε) (he : 0 < ε) (hp : 0 < s)
    (hy : dist y c + 4*s ≤ 2*r) (ho : FixOff (ball c (4*r)) S) :
    ball (S y) (4*(ε*s)) ⊆ ball c (4*r) := by
  rw [show 4*(ε*s) = ε*(4*s) by ring]
  intro x hx
  have h1 := disk_subset hy ((hs.subdisk he (by positivity) hy x).mp hx)
  have h2 := ho.maps S.injective (ball_subset_ball (show 2*r ≤ 4*r by
    linarith [dist_nonneg (x := y) (y := c)]) h1)
  rwa [S.apply_symm_apply] at h2

private lemma stationary (C : Cutoff) (U : Set Plane) (g : Plane ≃ₜ Plane) :
    Make C U 0 0 0 g g := by
  let P : Sketch g g := {
    F := fun z => g z.2
    V := fun _ => 0
    G := fun z => g.symm z.2
    cont := g.continuous.comp continuous_snd
    cv := continuous_const
    back := g.symm.continuous.comp continuous_snd
    diff := fun t x => hasDerivAt_const t (g x)
    start := fun _ _ _ => rfl
    finish := fun _ _ _ => rfl
    g_start := fun _ _ _ => rfl
    g_finish := fun _ _ _ => rfl
  }
  refine ⟨P, .exactPath ?_ (fun _ => (norm_zero).le) ?_⟩
  · intro t
    have hid : Local U (fun x => x) := ⟨fun _ _ => rfl, mapsTo_id _⟩
    simpa only [P, Homeomorph.apply_symm_apply] using And.intro hid hid
  · intro t x
    simp [P]

private lemma chain (C : Cutoff) (hs : Scales S c r ε) (he : 0 < ε) (ho : FixOff (ball c (4*r)) S)
    (hb : 0 ≤ b) {n : ℕ} (p : ℕ → Plane ≃ₜ Plane)
    (hf : ∀ i < n, ∃ (y : Plane) (s : ℝ), 0 < s ∧ dist y c + 4*s ≤ 2*r ∧
      FixOff (ball y s) (p (i+1) * (p i)⁻¹ : Plane ≃ₜ Plane) ∧ Narrow (p i) (ball y (4*s)) b)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hsmall : 4^n * (2 * budget C (ε*r)) ≤ min a d) :
    Make C (ball c (4*r)) d a b (S * p 0) (S * p n) := by
  induction n generalizing a d with
  | zero => exact (stationary C _ _).weaken Subset.rfl hd.le ha.le hb
  | succ n ih =>
    obtain ⟨y,s,hp,hy,hfx,hn⟩ := hf n (by omega)
    have hr : 0 < r := by linarith [dist_nonneg (x := y) (y := c)]
    have hle : 2 * budget C (ε*s) ≤ 4^n * (2 * budget C (ε*r)) := by
      have hsr : s ≤ r := by linarith [dist_nonneg (x := y) (y := c)]
      apply le_trans _ (le_mul_of_one_le_left (by
        have := C.pos; unfold budget; have hh : 0 < C.B := by linarith
        positivity) (one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num)))
      unfold budget
      have hh : 0 < C.B := by linarith [C.pos]
      gcongr
    rw [pow_succ] at hsmall
    have hm : 4^n * (2 * budget C (ε*r)) ≤ min (a/4) (d/4) := by
      rw [le_min_iff] at hsmall ⊢
      constructor <;> linarith
    have h1 := ih (fun i hi => hf i (by omega)) (by positivity : 0 < a/4)
      (by positivity : 0 < d/4) hm
    have h2 : Make C (ball c (4*r)) (d/4) (a/4) b (S * p n) (S * p (n+1)) := by
      have hb' := hle.trans hm
      refine ⟨_, (Built.hole (C := C) (mul_pos he hp) (change_scale hs he hp hy hfx)
        (change_narrow hs he hp hy hn)).weaken (scaled_subset hs he hp hy ho) ?_
          (hb'.trans (min_le_left _ _)) le_rfl⟩
      linarith [hb'.trans (min_le_right _ _), budget_ge C (mul_pos he hp)]
    exact (h1.join h2).weaken Subset.rfl (by linarith) (by linarith) le_rfl

end Sketch

open Metric
namespace Sketch

variable {c : Plane} {r a b d : ℝ} {U : Set Plane} {g h : Plane ≃ₜ Plane} {C : Cutoff}

private lemma labelled (fine : Fine) (hr : 0 < r) (hf : FixOff (ball c r) (h*g⁻¹ : Plane ≃ₜ Plane))
    (hb : 0 < b) :
    ∃ (n : ℕ) (p : ℕ → Plane ≃ₜ Plane), p 0 = g ∧ p n = h ∧
      ∀ i < n, ∃ (y : Plane) (s : ℝ), 0 < s ∧ dist y c + 4*s ≤ 2*r ∧
        FixOff (ball y s) (p (i+1) * (p i)⁻¹ : Plane ≃ₜ Plane) ∧ Narrow (p i) (ball y (4*s)) b := by
  have huc := (isCompact_closedBall c (2*r)).uniformContinuousOn_of_continuous
    g.symm.continuous.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp huc b hb
  obtain ⟨n,p,h0,hn,hp⟩ := fine _ _ hr _ hf _ (half_pos hδ)
  have hs (i) (hi : i ≤ n) : FixOff (ball c (2*r)) (p i) := by
    induction i with
    | zero => rw [h0]; exact fun _ _ => rfl
    | succ i ih =>
      obtain ⟨y,s,h,h1,h2,_⟩ := hp i hi
      have h3 := h2.mono ((ball_subset_ball (show s ≤ 4*s by linarith)).trans (disk_subset h1))
      have h4 : FixOff (ball c (2*r)) ((p (i+1) * (p i)⁻¹) * p i : Plane ≃ₜ Plane) :=
        h3.comp (ih (Nat.le_of_succ_le hi))
      rwa [inv_mul_cancel_right] at h4
  refine ⟨n, fun i => p i * g, by dsimp; rw [h0, one_mul], by dsimp; rw [hn, inv_mul_cancel_right], ?_⟩
  intro i hi
  obtain ⟨y,s,h,h1,h2,h3⟩ := hp i hi
  refine ⟨y,s,h,h1,?_,?_⟩
  · rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  · have hm := (hs i hi.le).symm.maps (p i).symm.injective
    have hmem {x} (hx : x ∈ ball y (4*s)) : (p i).symm x ∈ closedBall c (2*r) :=
      ball_subset_closedBall (hm (disk_subset h1 hx))
    intro x hx z hz
    exact (hu _ (hmem hx) _ (hmem hz) ((h3 x hx z hz).trans_lt (half_lt_self hδ))).le

private lemma fill (fine : Fine) (C : Cutoff) (hr : 0 < r)
    (hf : FixOff (ball c r) (h*g⁻¹ : Plane ≃ₜ Plane)) (ha : 0 < a) (hb : 0 < b) :
    Make C (ball c (4*r)) (budget C r) a b g h := by
  obtain ⟨n,p,h0,hn,hp⟩ := labelled fine hr hf hb
  let D := 4*C.B*r
  have hd : 0 < D := by
    unfold D
    have : 0 < C.B := by linarith [C.pos]
    positivity
  have hm : 0 < min (a/16) D := lt_min (by positivity) hd
  obtain ⟨η,hη,hη'⟩ := exists_pos_mul_lt hm ((4:ℝ)^n * (2 * budget C r))
  let ε := min η 1
  have he : 0 < ε := lt_min hη one_pos
  have he' : 4^n * (2 * budget C (ε*r)) ≤ min (a/16) D := by
    apply le_trans _ hη'.le
    rw [show 4^n * (2 * budget C (ε*r)) = (4:ℝ)^n * (2 * budget C r) * ε by
      unfold budget; ring]
    apply mul_le_mul_of_nonneg_left (min_le_left _ _)
    have : 0 < C.B := by linarith [C.pos]
    unfold budget
    positivity
  obtain ⟨S, ho, hs, ⟨P⟩⟩ := radial C c hr he (min_le_right η 1)
  have hh := chain C hs he ho hb.le p hp (by positivity : 0 < a/16) hd he'
  rw [h0, hn] at hh
  have hm1 : Make C (ball c (4*r)) D 0 0 (1*g) (S*g) :=
    of_segment C (u := 1) P g (fun _ _ => rfl) (isCompact_closedBall _ _) ball_subset_closedBall
  have hm2 : Make C (ball c (4*r)) D 0 0 (S*h) (1*h) :=
    of_segment C (v := 1) P.reverse h ho (isCompact_closedBall _ _) ball_subset_closedBall
  rw [one_mul] at hm1 hm2
  have r1 := (hm1.weaken Subset.rfl le_rfl (by positivity : 0 ≤ a/16) hb.le).join hh
  have r2 := r1.join (hm2.weaken Subset.rfl (by linarith) (by positivity) hb.le)
  exact r2.weaken Subset.rfl (by unfold D budget; linarith) (by linarith) le_rfl

private lemma Built.refine_more (fine : Fine) {P : Sketch g h} (hp : Built C U d a b P)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ Q, Built C U d α β Q ∧ P.Close Q a b := by
  induction hp generalizing α β with
  | exactPath hs hd he =>
    exact ⟨_, (Built.exactPath hs hd he).weaken Subset.rfl le_rfl hα.le hβ.le, by
      intro z; simp⟩
  | @hole g h c r b hr hf hn =>
    obtain ⟨Q,hq⟩ := fill fine C hr hf hα hβ
    have h0 := (Built.hole (C := C) hr hf hn).data
    exact ⟨Q,hq,h0.1.close hq.data.1 (by positivity) hn h0.2.1 hq.data.2.1 (budget_ge C hr)⟩
  | join _ _ ih iq =>
    obtain ⟨P',hp',he⟩ := ih (by positivity : 0 < α/4) hβ
    obtain ⟨Q',hq',hf⟩ := iq (by positivity : 0 < α/4) hβ
    exact ⟨_, (hp'.join hq').weaken Subset.rfl le_rfl (by linarith) le_rfl, he.join hf⟩
  | weaken _ hs hd ha hb ih =>
    obtain ⟨Q,hq,he⟩ := ih hα hβ
    exact ⟨Q,hq.weaken hs hd le_rfl le_rfl,he.mono ha hb⟩

end Sketch

/-! Uniform convergence controls the inverse even at times contained
in infinitely many nested intervals. The provisional velocities converge
uniformly too, so the limit has the required derivative. -/

open Metric
namespace Sketch

private lemma uniform_limit {X : Type*} [TopologicalSpace X] (u : ℕ → X → Plane)
    (hc : ∀ n, Continuous (u n)) (hd : ∀ n x, dist (u n x) (u (n+1) x) ≤ width n) :
    ∃ v : X → Plane, Continuous v ∧ TendstoUniformly u v atTop := by
  have h (x : X) := cauchySeq_of_dist_le_of_summable (f := fun n => u n x)
    width (fun n => hd n x) sum_width
  choose v hv using fun x => cauchySeq_tendsto_of_complete (h x)
  have hh : TendstoUniformly u v atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have ht := sum_width.tendsto_atTop_zero.div_const (1 - 1/2)
    rw [zero_div] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro x
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto (1/2) (1/4) (by norm_num)
      (fun i => hd i x) (hv x) n).trans_lt hn
  exact ⟨v, hh.continuous (Eventually.of_forall hc).frequently, hh⟩

variable {g h : Plane ≃ₜ Plane} {C : Cutoff} {U : Set Plane} {d : ℝ}

private lemma stream (fine : Fine) (h0 : ∀ a b : ℝ, 0 < a → 0 < b → Make C U d a b g h) :
    ∃ P : ℕ → Sketch g h, (∀ n, Built C U d (width n) (width n) (P n)) ∧
      ∀ n, (P n).Close (P (n+1)) (width n) (width n) := by
  let X := fun n => {P : Sketch g h // Built C U d (width n) (width n) P}
  have start := h0 _ _ (width_pos 0) (width_pos 0)
  let next (n) (p : X n) := Built.refine_more fine p.property (width_pos (n+1)) (width_pos (n+1))
  let seq := Nat.rec (motive := X) ⟨start.choose,start.choose_spec⟩
    (fun n p => ⟨(next n p).choose,(next n p).choose_spec.1⟩)
  exact ⟨fun n => (seq n).val, fun n => (seq n).property,
    fun n => (next n (seq n)).choose_spec.2⟩

private lemma limit_inverse (F G : ℝ × Plane → Plane) (A B : ℕ → ℝ × Plane → Plane)
    (ha : TendstoUniformly A F atTop) (hb : TendstoUniformly B G atTop)
    (hc : Continuous F) (he : ∀ n t x, dist (A n (t,B n (t,x))) x ≤ width n)
    (t : ℝ) (x : Plane) : F (t,G (t,x)) = x := by
  have ht : Tendsto (fun n => (t,B n (t,x))) atTop (𝓝 (t,G (t,x))) :=
    tendsto_const_nhds.prodMk_nhds (hb.tendsto_at _)
  have hl := ha.tendsto_comp hc.continuousAt ht
  have hx : Tendsto (fun n => A n (t,B n (t,x))) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => he n t x) sum_width.tendsto_atTop_zero)
  exact tendsto_nhds_unique hl hx

private lemma realize (fine : Fine) (h0 : ∀ a b : ℝ, 0 < a → 0 < b → Make C U d a b 1 h) :
    Nonempty (Segment U id h d) := by
  obtain ⟨P,hp,hq⟩ := stream fine h0
  obtain ⟨F,cf,hF⟩ := uniform_limit (fun n => (P n).F) (fun n => (P n).cont)
    (fun n x => (hq n x).1)
  obtain ⟨V,cv,hV⟩ := uniform_limit (fun n => (P n).V) (fun n => (P n).cv)
    (fun n x => (hq n x).2.1)
  obtain ⟨G,cg,hG⟩ := uniform_limit (fun n => (P n).G) (fun n => (P n).back)
    (fun n x => (hq n x).2.2)
  refine ⟨⟨F,V,cf,cv,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t x
    exact hasDerivAt_of_tendstoUniformly (f := fun n s => (P n).F (s,x))
      (g := fun s => F (s,x)) (hV.comp (fun s => (s,x)))
      (Eventually.of_forall (fun n s => (P n).diff s x)) (fun s => hF.tendsto_at (s,x)) t
  · intro z
    exact le_of_tendsto (hV.tendsto_at z).norm
      (Eventually.of_forall fun n => (hp n).data.2.1 z)
  · intro t
    have hf := limit_inverse F G _ _ hF hG cf (fun n s x => ((hp n).data.2.2 s x).1) t
    have hg := limit_inverse G F _ _ hG hF cg (fun n s x => ((hp n).data.2.2 s x).2) t
    exact ⟨LeftInverse.injective (g := fun x => G (t,x)) hg,
      RightInverse.surjective (g := fun x => G (t,x)) hf⟩
  · intro t x hx
    exact tendsto_nhds_unique (hF.tendsto_at (t,x))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (((hp n).data.1 t).1.1 x hx).symm))
  · intro t ht x
    exact tendsto_nhds_unique (hF.tendsto_at (t,x))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((P n).start t ht x).symm))
  · intro t ht x
    exact tendsto_nhds_unique (hF.tendsto_at (t,x))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((P n).finish t ht x).symm))

private theorem disk_motion (fine : Fine) {c : Plane} {r : ℝ} (hr : 0 ≤ r)
    {k : Plane ≃ₜ Plane} (hk : FixOff (ball c r) k) :
    ∃ M, Nonempty (Segment (ball c (4*r)) id k M) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have he : (k : Plane → Plane) = id := funext fun x => hk x (by simp)
    rw [he]
    exact ⟨_, ⟨Segment.stationary _⟩⟩
  obtain ⟨C⟩ := cutoff_exists
  refine ⟨budget C r, realize (C := C) fine (fun a b ha hb => fill fine C h ?_ ha hb)⟩
  rwa [inv_one, mul_one]

end Sketch

end

section

/-! Transport through a chart. The closed, enlarged disk lies in the
target, so its inverse image gives compact control at the chart boundary. -/

open Metric
variable {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X Plane)
    {c : Plane} {r : ℝ}

open scoped Classical in
private def plug (g : Plane → Plane) (x : X) : X :=
  if x ∈ e.source then e.symm (g (e x)) else x

private def region (c : Plane) (r : ℝ) : Set X := e.source ∩ e ⁻¹' ball c r

private lemma plug_in (g : Plane → Plane) {x : X} (hx : x ∈ e.source) :
    plug e g x = e.symm (g (e x)) := by simp [plug, hx]

private lemma plug_out (g : Plane → Plane) {x : X} (hx : x ∉ e.source) :
    plug e g x = x := by simp [plug, hx]

private lemma plug_fixed {g : Plane → Plane} (hg : FixOff (ball c r) g) :
    FixOff (region e c r) (plug e g) := by
  intro x hx
  by_cases he : x ∈ e.source
  · rw [plug_in e g he, hg (e x) (fun h => hx ⟨he, h⟩), e.left_inv he]
  · exact plug_out e g he

private lemma plug_id (x : X) : plug e id x = x := by
  by_cases he : x ∈ e.source
  · rw [plug_in e id he, id_eq, e.left_inv he]
  · exact plug_out e id he

private lemma plug_bij {g : Plane → Plane} (h : Bijective g) (hg : FixOff e.target g) :
    Bijective (plug e g) := by
  have hm := hg.maps h.1
  have hs : MapsTo (plug e g) e.source e.source := by
    intro x hx
    rw [plug_in e g hx]
    exact e.map_target (hm (e.map_source hx))
  constructor
  · intro x y he
    by_cases hx : x ∈ e.source
    · by_cases hy : y ∈ e.source
      · rw [plug_in e g hx, plug_in e g hy] at he
        exact e.injOn hx hy (h.1 (e.symm.injOn (hm (e.map_source hx)) (hm (e.map_source hy)) he))
      · rw [plug_out e g hy] at he
        exact (hy (he ▸ hs hx)).elim
    · rw [plug_out e g hx] at he
      by_cases hy : y ∈ e.source
      · exact (hx (he.symm ▸ hs hy)).elim
      · exact he.trans (plug_out e g hy)
  · intro y
    by_cases hy : y ∈ e.source
    · obtain ⟨x, hx⟩ := h.2 (e y)
      have hxt : x ∈ e.target := by
        by_contra hn
        rw [hg x hn] at hx
        exact hn (hx.symm ▸ e.map_source hy)
      refine ⟨e.symm x, ?_⟩
      rw [plug_in e g (e.map_target hxt), e.right_inv hxt, hx, e.left_inv hy]
    · exact ⟨y, plug_out e g hy⟩

private lemma region_subset (c : Plane) (r : ℝ) :
    region e c r ⊆ e.symm '' closedBall c r := by
  rintro x ⟨hx, hy⟩
  exact ⟨e x, ball_subset_closedBall hy, e.left_inv hx⟩

private lemma region_safe [T2Space X] (hr : closedBall c r ⊆ e.target) (x : X) :
    x ∈ e.source ∨ ∀ᶠ y in 𝓝 x, y ∉ region e c r := by
  by_cases hx : x ∈ e.source
  · exact .inl hx
  right
  have hc := (isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hr)
  have h : x ∉ e.symm '' closedBall c r := by
    rintro ⟨y, hy, rfl⟩
    exact hx (e.map_target (hr hy))
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with y hy
  exact fun z => hy (region_subset e c r z)

private lemma plug_cont [T2Space X] (hr : closedBall c r ⊆ e.target)
    {F : ℝ × Plane → Plane} (hc : Continuous F)
    (hi : ∀ t, Injective (fun x => F (t, x))) (hf : ∀ t, FixOff (ball c r) (fun x => F (t, x))) :
    Continuous (fun z : ℝ × X => plug e (fun x => F (z.1, x)) z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases region_safe e hr z.2 with hx | hx
  · have hm := ((hf z.1).mono (ball_subset_closedBall.trans hr)).maps (hi z.1) (e.map_source hx)
    have hu : ContinuousAt (fun a : ℝ × X => (a.1, e a.2)) z :=
      continuousAt_fst.prodMk ((e.continuousAt hx).comp continuousAt_snd)
    have hF := hc.continuousAt.comp hu
    have hs : ContinuousAt (fun a : ℝ × X => e.symm (F (a.1, e a.2))) z :=
      (e.symm.continuousAt hm).comp (f := fun a : ℝ × X => F (a.1, e a.2)) hF
    apply hs.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)]
      with a ha
    exact plug_in e _ ha
  · apply continuousAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hx] with a ha
    exact plug_fixed e (hf a.1) _ ha

end

section

open Metric

private lemma Segment.time {U : Set Plane} {g h : Plane → Plane} {B : ℝ}
    (P : Segment U g h B) (n : ℕ) :
    TimeC1 (𝓡 2) (fun z : ℝ × Plane => P.F (phase n z.1, z.2)) := by
  let u : ℝ × Plane → ℝ × Plane := fun z => (phase n z.1, z.2)
  have cu : Continuous u := ((phase_cont n).comp continuous_fst).prodMk continuous_snd
  have hv (a : ℝ × Plane) : HasDerivAt (fun s => P.F (phase n s, a.2))
      ((width n)⁻¹ • P.V (u a)) a.1 :=
    (P.diff (phase n a.1) a.2).scomp a.1 (phase_deriv n a.1)
  constructor
  · exact fun x t => (hv (t,x)).differentiableAt.mdifferentiableAt
  · have hc : Continuous (fun a => (P.F (u a), (width n)⁻¹ • P.V (u a))) :=
      (P.cont.comp cu).prodMk ((P.cv.comp cu).const_smul (width n)⁻¹)
    apply ((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp hc).congr
    intro a
    have he : vel (𝓡 2) (fun s => P.F (phase n s, a.2)) a.1 =
        (width n)⁻¹ • P.V (u a) := by
      unfold vel
      rw [mfderiv_eq_fderiv]
      exact (hv a).deriv
    unfold speed
    rw [he]
    rfl

variable {L : Type*} [TopologicalSpace L] [ChartedSpace Plane L] [IsManifold (𝓡 2) ∞ L]

private lemma time_const (k : L ≃ₜ L) : TimeC1 (𝓡 2) (fun a : ℝ × L => k a.2) := by
  constructor
  · intro x t
    change MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun _ : ℝ => k x) t
    exact mdifferentiableAt_const
  · have h : Continuous (Bundle.zeroSection Plane (TangentSpace (𝓡 2) : L → Type)) :=
      Bundle.Trivialization.continuous_zeroSection ℝ
    apply (h.comp (k.continuous.comp continuous_snd)).congr
    intro a
    have he : vel (𝓡 2) (fun _ : ℝ => k a.2) a.1 = 0 := by
      unfold vel
      rw [mfderiv_const]
      rfl
    change _ = jet (𝓡 2) (k a.2) (vel (𝓡 2) (fun _ : ℝ => k a.2) a.1)
    rw [he]
    rfl

private lemma time_plug [T2Space L] {e : OpenPartialHomeomorph L Plane}
    (hs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {c : Plane} {r : ℝ} (hr : closedBall c r ⊆ e.target)
    {F : ℝ × Plane → Plane} (hF : TimeC1 (𝓡 2) F)
    (hi : ∀ t, Injective (fun x => F (t, x))) (hf : ∀ t, FixOff (ball c r) (fun x => F (t, x))) :
    TimeC1 (𝓡 2) (fun z : ℝ × L => plug e (fun x => F (z.1, x)) z.2) := by
  let q : ℝ × L → L := fun z => plug e (fun x => F (z.1, x)) z.2
  let u : ℝ × L → ℝ × Plane := fun z => (z.1, e z.2)
  have hm (a : ℝ × L) (hx : a.2 ∈ e.source) : F (u a) ∈ e.target :=
    ((hf a.1).mono (ball_subset_closedBall.trans hr)).maps (hi a.1) (e.map_source hx)
  have hd {y : Plane} (hy : y ∈ e.target) : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm y :=
    (hs.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have eq (a : ℝ × L) (ha : a.2 ∈ e.source) :
      q =ᶠ[𝓝 a] e.symm ∘ F ∘ u := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ha)]
      with z hz
    exact plug_in e _ hz
  constructor
  · intro x t
    by_cases hx : x ∈ e.source
    · apply (along_time (eq (t,x) hx)).mdifferentiableAt_iff.mpr
      exact (hd (hm (t,x) hx)).comp t (hF.diff (e x) t)
    · have he : (fun s => q (s, x)) = fun _ : ℝ => x := funext fun s => plug_out e _ hx
      rw [he]
      exact mdifferentiableAt_const
  · refine continuous_iff_continuousAt.mpr fun a => ?_
    rcases region_safe e hr a.2 with ha|ha
    · have hu : ContinuousAt u a :=
        continuousAt_fst.prodMk ((e.continuousAt ha).comp continuousAt_snd)
      have huq := e.open_target.uniqueMDiffOn (I := 𝓡 2)
      have ht := hs.continuousOn_tangentMapWithin (by simp) huq
      have hp : Continuous (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) Plane → Plane) :=
        (tangentBundleModelSpaceHomeomorph (𝓡 2)).continuous.fst
      have ht' := ht.continuousAt (x := speed (𝓡 2) F (u a))
        ((e.open_target.preimage hp).mem_nhds (hm a ha))
      apply ContinuousAt.congr_of_eventuallyEq _ (speed_local (eq a ha))
      have hh := hF.cont.continuousAt.comp hu
      apply (ht'.comp (f := speed (𝓡 2) F ∘ u) hh).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ha)]
        with b hb
      simp only [Function.comp_apply]
      rw [tangentMapWithin_eq_tangentMap (huq _ (hm b hb)) (hd (hm b hb))]
      exact tangentMap_comp_at (⟨b.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
        (hd (hm b hb)) (hF.diff (e b.2) b.1)
    · have he : q =ᶠ[𝓝 a] (fun z => (1 : L ≃ₜ L) z.2) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds ha] with b hb
        exact plug_fixed e (hf b.1) _ hb
      exact (time_const 1).cont.continuousAt.congr_of_eventuallyEq (speed_local he)

end

section

/-! Purely topological local factors, with eventual stationarity
on a neighborhood of each point of a possibly noncompact surface. -/

open Metric
variable {X : Type*} [TopologicalSpace X]

private structure Patch (D : X → OpenPartialHomeomorph X Plane) where
  owner : X
  c : Plane
  r : ℝ
  nonneg : 0 ≤ r
  room : closedBall c (4*r) ⊆ (D owner).target
  u : Plane ≃ₜ Plane
  fixed : FixOff (ball c r) u

variable {D : X → OpenPartialHomeomorph X Plane}

private def Patch.op (b : Patch D) : X → X := plug (D b.owner) b.u

private def Patch.area (b : Patch D) : Set X := region (D b.owner) b.c (4*b.r)

private structure LocalSeries (D : X → OpenPartialHomeomorph X Plane) (k : X ≃ₜ X) where
  g : ℕ → X ≃ₜ X
  patch : ℕ → Patch D
  start : ∀ x, g 0 x = x
  step : ∀ n x, g (n+1) x = (patch n).op (g n x)
  tail : ∀ x, ∃ V ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ V,
    g n y = k y ∧ k y ∉ (patch n).area

end

section

/-! Continuous paths in the homeomorphism group, written using joint
continuity so that no choice of topology on the group is needed. -/

open Metric
variable {X : Type*} [TopologicalSpace X]

private structure Family (X : Type*) [TopologicalSpace X] where
  op : ℝ → X ≃ₜ X
  cont : Continuous (fun a : ℝ × X => op a.1 a.2)
  back : Continuous (fun a : ℝ × X => (op a.1).symm a.2)

namespace Family

private def const (k : X ≃ₜ X) : Family X :=
  ⟨fun _ => k, k.continuous.comp continuous_snd, k.symm.continuous.comp continuous_snd⟩

private def inv (P : Family X) : Family X := ⟨fun t => (P.op t)⁻¹, P.back, P.cont⟩

private def mul (P Q : Family X) : Family X :=
  ⟨fun t => P.op t * Q.op t, P.cont.comp (continuous_fst.prodMk Q.cont),
    Q.back.comp (continuous_fst.prodMk P.back)⟩

private def along (P : Family X) {f : ℝ → ℝ} (hf : Continuous f) : Family X :=
  ⟨fun t => P.op (f t), P.cont.comp ((hf.comp continuous_fst).prodMk continuous_snd),
    P.back.comp ((hf.comp continuous_fst).prodMk continuous_snd)⟩

private lemma of_isotopy {k : X ≃ₜ X} (hk : FromId k) : ∃ P : Family X, P.op 0 = 1 ∧ P.op 1 = k := by
  obtain ⟨H, ht, h0, h1⟩ := hk
  have ht' (a : ℝ × X) : (H.symm a).1 = a.1 :=
    (ht (H.symm a)).symm.trans (congrArg Prod.fst (H.apply_symm_apply a))
  let K : ℝ → X ≃ₜ X := fun t => {
    toFun := fun x => (H (t, x)).2
    invFun := fun x => (H.symm (t, x)).2
    left_inv := by
      intro x
      have h : (t, (H (t, x)).2) = H (t, x) := Prod.ext (ht (t,x)).symm rfl
      change (H.symm (t, (H (t, x)).2)).2 = x
      rw [h, H.symm_apply_apply]
    right_inv := by
      intro x
      have h : (t, (H.symm (t, x)).2) = H.symm (t, x) := Prod.ext (ht' (t,x)).symm rfl
      change (H (t, (H.symm (t, x)).2)).2 = x
      rw [h, H.apply_symm_apply]
    continuous_toFun := (H.continuous.comp (continuous_const.prodMk continuous_id)).snd
    continuous_invFun := (H.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd
  }
  exact ⟨⟨K, H.continuous.snd, H.symm.continuous.snd⟩,
    Homeomorph.ext fun x => congrArg Prod.snd (h0 x), Homeomorph.ext fun x => congrArg Prod.snd (h1 x)⟩

end Family

variable {D : X → OpenPartialHomeomorph X Plane} {Z : Set X}

private structure Site (D : X → OpenPartialHomeomorph X Plane) (Z : Set X) where
  owner : X
  c : Plane
  r : ℝ
  pos : 0 < r
  room : closedBall c (4*r) ⊆ (D owner).target
  avoid : Disjoint (region (D owner) c (4*r)) Z

private def Site.core (b : Site D Z) : Set X := region (D b.owner) b.c (b.r/2)

private lemma Site.open_core (b : Site D Z) : IsOpen b.core :=
  (D b.owner).isOpen_inter_preimage isOpen_ball

/-- A word may use only enlarged disks disjoint from the protected set. -/
private inductive Word (D : X → OpenPartialHomeomorph X Plane) (Z : Set X) : (X ≃ₜ X) → Prop where
  | nil : Word D Z 1
  | cons {u g : X ≃ₜ X} (b : Patch D) (avoid : Disjoint b.area Z)
      (eq : ∀ x, u x = b.op x) (tail : Word D Z g) : Word D Z (u * g)

private lemma Word.mul {u g : X ≃ₜ X} (hu : Word D Z u) (hg : Word D Z g) : Word D Z (u*g) := by
  induction hu with
  | nil => rwa [one_mul]
  | cons b ha he _ ih =>
    rw [mul_assoc]
    exact .cons b ha he ih

private def Patch.inv (b : Patch D) : Patch D :=
  ⟨b.owner, b.c, b.r, b.nonneg, b.room, b.u.symm, b.fixed.symm⟩

private lemma Patch.inv_op (b : Patch D) (x : X) : b.inv.op (b.op x) = x := by
  let e := D b.owner
  by_cases hx : x ∈ e.source
  · have hs : ball b.c b.r ⊆ e.target := (ball_subset_ball (by linarith [b.nonneg] :
        b.r ≤ 4*b.r)).trans (ball_subset_closedBall.trans b.room)
    have hm := (b.fixed.mono hs).maps b.u.injective (e.map_source hx)
    change plug e b.u.symm (plug e b.u x) = x
    rw [plug_in e b.u hx, plug_in e _ (e.map_target hm), e.right_inv hm,
      b.u.symm_apply_apply, e.left_inv hx]
  · change plug e b.u.symm (plug e b.u x) = x
    rw [plug_out _ _ hx, plug_out _ _ hx]

private lemma Word.inv {g : X ≃ₜ X} (hg : Word D Z g) : Word D Z g⁻¹ := by
  induction hg with
  | nil => rw [inv_one]; exact .nil
  | @cons u g b ha he _ ih =>
    rw [mul_inv_rev]
    apply ih.mul
    have he' (x : X) : (u⁻¹ : X ≃ₜ X) x = b.inv.op x := by
      obtain ⟨y, rfl⟩ := u.surjective x
      change u.symm (u y) = b.inv.op (u y)
      rw [u.symm_apply_apply, he, b.inv_op]
    simpa only [mul_one] using Word.cons b.inv ha he' (Word.nil (D := D) (Z := Z))

/-- Relative extension for a path of germs of local homeomorphisms of
the plane. The closed disk is in both the source and the target. -/
private def DiskIsotopy : Prop :=
  ∀ (c : Plane) (r : ℝ), 0 < r → ∀ (F V : Set Plane), IsClosed F → IsOpen V → F ⊆ V →
    ∀ (a : ℝ) (I : Set ℝ), IsOpen I → a ∈ I → ∀ P : ℝ → OpenPartialHomeomorph Plane Plane,
      (∀ t ∈ I, closedBall c r ⊆ (P t).source ∩ (P t).target) →
      ContinuousOn (fun z : ℝ × Plane => P z.1 z.2) (I ×ˢ closedBall c r) →
      ContinuousOn (fun z : ℝ × Plane => (P z.1).symm z.2) (I ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, P a x = x) →
      (∀ t ∈ I, EqOn (P t) id (ball c r ∩ V)) →
      ∃ B : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => B z.1 z.2) ∧
        B a = 1 ∧ (∀ t, FixOff (ball c r) (B t)) ∧
        ∀ᶠ t in 𝓝 a, EqOn (B t) (P t) (ball c (r/2)) ∧ EqOn (B t) id F

end

section

open Metric
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {D : X → OpenPartialHomeomorph X Plane} {Z F V : Set X} {a : ℝ}

private lemma lift_disk (ex : DiskIsotopy) (b : Site D Z)
    (hf : IsClosed F) (hv : IsOpen V) (hfv : F ⊆ V)
    (P : Family X) (ha : P.op a = 1) (hp : ∀ᶠ t in 𝓝 a, EqOn (P.op t) id V) :
    ∃ B : Family X, B.op a = 1 ∧ (∀ t, Word D Z (B.op t)) ∧
      ∀ᶠ t in 𝓝 a, EqOn (B.op t) (P.op t) b.core ∧ EqOn (B.op t) id F := by
  let e := D b.owner
  let C := closedBall b.c b.r
  have hC : C ⊆ e.target := (closedBall_subset_closedBall (by linarith [b.pos] :
    b.r ≤ 4*b.r)).trans b.room
  have hbt : ball b.c b.r ⊆ e.target := ball_subset_closedBall.trans hC
  let H : ℝ × X → X := fun z => P.op z.1 z.2
  let R : ℝ × X → X := fun z => (P.op z.1).symm z.2
  let K := e.symm '' C
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hC)
  have hsub : ({a} : Set ℝ) ×ˢ K ⊆ (H ⁻¹' e.source ∩ R ⁻¹' e.source) := by
    rintro ⟨t,x⟩ ⟨ht, y, hy, rfl⟩
    change t = a at ht
    change P.op t (e.symm y) ∈ e.source ∧ (P.op t).symm (e.symm y) ∈ e.source
    rw [ht, ha]
    exact ⟨e.map_target (hC hy),e.map_target (hC hy)⟩
  obtain ⟨I,T,hi,_,hi',ht,hs⟩ := generalized_tube_lemma isCompact_singleton hk
    ((e.open_source.preimage P.cont).inter (e.open_source.preimage P.back)) hsub
  obtain ⟨J,hj,ho,haJ⟩ := _root_.mem_nhds_iff.mp hp
  have hI : a ∈ I ∩ J := ⟨hi' (mem_singleton a), haJ⟩
  have hm (t) (htt : t ∈ I) (y) (hy : y ∈ C) :
      P.op t (e.symm y) ∈ e.source ∧ (P.op t).symm (e.symm y) ∈ e.source :=
    @hs (t, e.symm y) ⟨htt, ht ⟨y,hy,rfl⟩⟩
  let G := fun t => e.symm.trans ((P.op t).toOpenPartialHomeomorph.trans e)
  have gd (t) (htt : t ∈ I ∩ J) : C ⊆ (G t).source ∩ (G t).target := by
    intro y hy
    exact ⟨⟨hC hy,mem_univ _,(hm t htt.1 y hy).1⟩,⟨hC hy,mem_univ _⟩,(hm t htt.1 y hy).2⟩
  have cc : ContinuousOn (fun z : ℝ × Plane => (z.1, e.symm z.2)) ((I ∩ J) ×ˢ C) :=
    continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd (fun _ h => hC h.2))
  have cg : ContinuousOn (fun z : ℝ × Plane => G z.1 z.2) ((I ∩ J) ×ˢ C) :=
    e.continuousOn.comp (P.cont.comp_continuousOn cc) (fun _ h => (hm _ h.1.1 _ h.2).1)
  have ci : ContinuousOn (fun z : ℝ × Plane => (G z.1).symm z.2) ((I ∩ J) ×ˢ C) :=
    e.continuousOn.comp (P.back.comp_continuousOn cc) (fun _ h => (hm _ h.1.1 _ h.2).2)
  have gid (y) (hy : y ∈ C) : G a y = y := by
    change e (P.op a (e.symm y)) = _
    rw [ha]
    exact e.right_inv (hC hy)
  have gfix (t) (ht' : t ∈ I ∩ J) :
      EqOn (G t) id (ball b.c b.r ∩ (e.target ∩ e.symm ⁻¹' V)) := by
    intro x hx
    change e (P.op t (e.symm x)) = x
    rw [show P.op t (e.symm x) = e.symm x from (hj ht'.2) hx.2.2, e.right_inv hx.2.1]
  have hfc := (e.continuousOn_symm.mono hC).preimage_isClosed_of_isClosed isClosed_closedBall hf
  obtain ⟨B, cb, ba, hb, eb⟩ := ex b.c b.r b.pos _ _ hfc (e.isOpen_inter_preimage_symm hv)
    (fun _ h => ⟨hC h.1, hfv h.2⟩) a _ (hi.inter ho) hI G gd cg ci gid gfix
  let G' : ℝ × X → X := fun z => plug e (B z.1) z.2
  have cg' : Continuous G' := plug_cont e hC cb (fun t => (B t).injective) hb
  have bg' (t : ℝ) : Bijective (fun x => G' (t,x)) :=
    plug_bij e (B t).bijective ((hb t).mono hbt)
  obtain ⟨A, he, hback⟩ := compact_inverse cg' bg' hk
    (fun t => (plug_fixed e (hb t)).mono (region_subset e _ _))
  have heq : (fun z : ℝ × X => A z.1 z.2) = G' := funext fun z => he _ _
  refine ⟨⟨A, heq.symm ▸ cg', hback⟩, ?_, ?_, ?_⟩
  · change A a = 1
    apply Homeomorph.ext
    intro x
    rw [he]
    change plug e (B a) x = x
    rw [ba]
    exact plug_id e x
  · intro t
    let p : Patch D := ⟨b.owner, b.c, b.r, b.pos.le, b.room, B t, hb t⟩
    have hw : Word D Z (A t * 1) := .cons p b.avoid (he t) .nil
    rwa [mul_one] at hw
  · filter_upwards [eb, hi.mem_nhds hI.1] with t ht' htI
    constructor
    · rintro x ⟨hx, hy⟩
      have hy' : e x ∈ ball b.c b.r := ball_subset_ball (by linarith [b.pos] : b.r/2 ≤ b.r) hy
      change A t x = P.op t x
      rw [he]
      change plug e (B t) x = _
      rw [plug_in e _ hx, show B t (e x) = e (P.op t (e.symm (e x))) from ht'.1 hy,
        e.left_inv (hm t htI _ (ball_subset_closedBall hy')).1, e.left_inv hx]
    · intro x hx
      change A t x = x
      rw [he]
      by_cases hy : x ∈ region e b.c b.r
      · change plug e (B t) x = x
        have hxf : e.symm (e x) ∈ F := (e.left_inv hy.1).symm ▸ hx
        have hxx : B t (e x) = e x := ht'.2 ⟨ball_subset_closedBall hy.2, hxf⟩
        rw [plug_in e _ hy.1, hxx, e.left_inv hy.1]
      · exact plug_fixed e (hb t) _ hy

end

section

/-! A finite number of local extensions matches any compact restriction
of a sufficiently short interval of an isotopy. -/

open Metric

variable {X : Type*} [TopologicalSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {Z V K : Set X} {a : ℝ}

private lemma site_at (hD : ∀ x, x ∈ (D x).source) (hz : IsClosed Z) (x : X) (hx : x ∉ Z) :
    ∃ b : Site D Z, x ∈ b.core := by
  let e := D x
  have he : e x ∈ e.target ∩ e.symm ⁻¹' Zᶜ :=
    ⟨e.map_source (hD x), show e.symm (e x) ∉ Z by rwa [e.left_inv (hD x)]⟩
  obtain ⟨ε, hε, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    ((e.isOpen_inter_preimage_symm hz.isOpen_compl).mem_nhds he)
  let r := ε/4
  have hp : 0 < r := by unfold r; positivity
  have hs' : closedBall (e x) (4*r) ⊆ e.target ∩ e.symm ⁻¹' Zᶜ := by
    rwa [show 4*r = ε by unfold r; ring]
  have ha : Disjoint (region e (e x) (4*r)) Z := by
    rw [disjoint_left]
    intro y hy hzy
    have h : e.symm (e y) ∉ Z := (hs' (ball_subset_closedBall hy.2)).2
    exact h (by rwa [e.left_inv hy.1])
  exact ⟨⟨x, e x, r, hp, fun _ h => (hs' h).1, ha⟩, hD x, mem_ball_self (half_pos hp)⟩

private lemma finite_sites (hD : ∀ x, x ∈ (D x).source) (hz : IsClosed Z) (hv : IsOpen V)
    (hzv : Z ⊆ V) (hk : IsCompact K) :
    ∃ s : Finset (Site D Z), ∀ x ∈ K, x ∈ V ∨ ∃ b ∈ s, x ∈ b.core := by
  have hs : K \ V ⊆ ⋃ b : Site D Z, b.core := by
    rintro x ⟨_, hvx⟩
    obtain ⟨b, hb⟩ := site_at hD hz x (fun h => hvx (hzv h))
    exact mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨s, h⟩ := (hk.diff hv).elim_finite_subcover _ Site.open_core hs
  refine ⟨s, fun x hx => or_iff_not_imp_left.mpr fun he => ?_⟩
  obtain ⟨b, hb, hx'⟩ := mem_iUnion₂.mp (h ⟨hx, he⟩)
  exact ⟨b, hb, hx'⟩

private lemma match_compact [T2Space X] [LocallyCompactSpace X] [NormalSpace X]
    (ex : DiskIsotopy) (hk : IsCompact K) (s : Finset (Site D Z))
    (hv : IsOpen V) (hcover : ∀ x ∈ K, x ∈ V ∨ ∃ b ∈ s, x ∈ b.core)
    (P : Family X) (ha : P.op a = 1) (hp : ∀ᶠ t in 𝓝 a, EqOn (P.op t) id V) :
    ∃ B : Family X, (∀ t, Word D Z (B.op t)) ∧ ∀ᶠ t in 𝓝 a, EqOn (B.op t) (P.op t) K := by
  classical
  induction s using Finset.induction_on generalizing V P with
  | empty =>
    have hkv : K ⊆ V := fun x hx => by simpa using hcover x hx
    refine ⟨Family.const 1, fun _ => .nil, ?_⟩
    filter_upwards [hp] with t ht
    exact fun _ hx => (ht (hkv hx)).symm
  | @insert b s _ ih =>
    let W := ⋃ c ∈ s, c.core
    have hw : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Site.open_core _
    have hsub : K \ (b.core ∪ W) ⊆ V := by
      rintro x ⟨hx, hn⟩
      apply (hcover x hx).resolve_right
      rintro ⟨c, hc, hxc⟩
      rcases Finset.mem_insert.mp hc with rfl|h
      · exact hn (.inl hxc)
      exact hn (.inr (mem_iUnion₂.mpr ⟨c,h,hxc⟩))
    obtain ⟨U, hu, hu', hcl⟩ := normal_exists_closure_subset
      (hk.isClosed.inter (b.open_core.union hw).isClosed_compl) hv hsub
    obtain ⟨B, ba, bw, hb⟩ := lift_disk ex b isClosed_closure hv hcl P ha hp
    let Q := B.inv.mul P
    have qa : Q.op a = 1 := by
      change (B.op a)⁻¹ * P.op a = _
      rw [ba, ha, inv_one, one_mul]
    have qh : ∀ᶠ t in 𝓝 a, EqOn (Q.op t) id (b.core ∪ U) := by
      filter_upwards [hp, hb] with t ht ht'
      intro x hx
      have he : B.op t x = P.op t x := by
        rcases hx with h|h
        · exact ht'.1 h
        · exact (ht'.2 (subset_closure h)).trans (ht (hcl (subset_closure h))).symm
      change (B.op t).symm (P.op t x) = x
      rw [← he, Homeomorph.symm_apply_apply]
    have cov (x) (hx : x ∈ K) : x ∈ b.core ∪ U ∨ ∃ c ∈ s, x ∈ Site.core c := by
      by_cases h : x ∈ b.core ∪ W
      · refine h.imp Or.inl fun h' => ?_
        obtain ⟨c, hc, hx'⟩ := mem_iUnion₂.mp h'
        exact ⟨c, hc, hx'⟩
      exact .inl (.inr (hu' ⟨hx, h⟩))
    obtain ⟨C, cw, hc⟩ := ih (b.open_core.union hu) cov Q qa qh
    refine ⟨B.mul C, fun t => (bw t).mul (cw t), ?_⟩
    filter_upwards [hc] with t ht
    intro x hx
    change B.op t (C.op t x) = _
    rw [ht hx]
    exact (B.op t).apply_symm_apply (P.op t x)

end

section

/-! Short lifts give local constancy of a relative isotopy class.
Connectedness of the real line then supplies a finite word at time one. -/

variable {X : Type*} [TopologicalSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {Z K V : Set X} {g f : X ≃ₜ X}

private def Stationary (K : Set X) (g : X ≃ₜ X) : Prop :=
  ∃ P : Family X, P.op 0 = 1 ∧ P.op 1 = g ∧ ∀ t, EqOn (P.op t) id K

private lemma Stationary.one (K : Set X) : Stationary K 1 :=
  ⟨Family.const 1, rfl, rfl, fun _ _ _ => rfl⟩

private lemma Stationary.mul (hg : Stationary K g) (hf : Stationary K f) : Stationary K (g * f) := by
  obtain ⟨P, ha, hb, hp⟩ := hg
  obtain ⟨Q, hc, hd, hq⟩ := hf
  refine ⟨P.mul Q, ?_, ?_, ?_⟩
  · change P.op 0 * Q.op 0 = 1
    rw [ha, hc, mul_one]
  · change P.op 1 * Q.op 1 = _
    rw [hb, hd]
  · intro t x hx
    change P.op t (Q.op t x) = _
    rw [hq t hx]
    exact hp t hx

private lemma Stationary.inv (hg : Stationary K g) : Stationary K g⁻¹ := by
  obtain ⟨P, ha, rfl, hp⟩ := hg
  refine ⟨P.inv, ?_, rfl, ?_⟩
  · change (P.op 0)⁻¹ = 1
    rw [ha, inv_one]
  · intro t x hx
    change (P.op t).symm x = x
    exact (P.op t).injective (((P.op t).apply_symm_apply _).trans (hp t hx).symm)

private lemma Stationary.mono (hg : Stationary K g) (h : V ⊆ K) : Stationary V g := by
  obtain ⟨P, ha, hb, hp⟩ := hg
  exact ⟨P, ha, hb, fun t => (hp t).mono h⟩

private lemma interval_move {s t l u : ℝ} (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u) :
    ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = s ∧ m 1 = t ∧ ∀ x, m x ∈ Ioo l u := by
  let m := fun x : ℝ => max (min s t) (min (max s t) (s + (t - s) * x))
  refine ⟨m, by unfold m; fun_prop, ?_, ?_, ?_⟩
  · simp [m]
  · simp [m]
  · exact fun _ => ⟨lt_of_lt_of_le (lt_min hs.1 ht.1) (le_max_left _ _),
      max_lt ((min_le_left s t).trans_lt hs.2) ((min_le_left _ _).trans_lt (max_lt hs.2 ht.2))⟩

private def Reached (D : X → OpenPartialHomeomorph X Plane) (Z K : Set X) (P : Family X) (t : ℝ) : Prop :=
  ∃ v : X ≃ₜ X, Word D Z v ∧ Stationary K ((P.op t)⁻¹ * v)

private lemma reached_transfer {P B : Family X} {s t l u : ℝ} {a : ℝ}
    (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u)
    (bw : ∀ x, Word D Z (B.op x))
    (hb : ∀ y ∈ Ioo l u, ∀ x ∈ K, B.op y (P.op a x) = P.op y x)
    (h : Reached D Z K P s) : Reached D Z K P t := by
  obtain ⟨v, hv, hr⟩ := h
  obtain ⟨m, cm, hm, hm', hI⟩ := interval_move hs ht
  let Q := ((P.inv.mul B).mul (Family.const ((B.op s)⁻¹ * P.op s))).along cm
  have hq : Stationary K ((P.op t)⁻¹ * B.op t * ((B.op s)⁻¹ * P.op s)) := by
    refine ⟨Q, ?_, ?_, ?_⟩
    · change (P.op (m 0))⁻¹ * B.op (m 0) * ((B.op s)⁻¹ * P.op s) = 1
      rw [hm, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
    · change (P.op (m 1))⁻¹ * B.op (m 1) * ((B.op s)⁻¹ * P.op s) = _
      rw [hm']
    · intro y x hx
      change (P.op (m y)).symm (B.op (m y) ((B.op s).symm (P.op s x))) = x
      rw [← hb s hs x hx, Homeomorph.symm_apply_apply, hb _ (hI y) x hx,
        Homeomorph.symm_apply_apply]
  refine ⟨B.op t * ((B.op s)⁻¹ * v), (bw t).mul ((bw s).inv.mul hv), ?_⟩
  have hx := hq.mul hr
  simpa only [mul_assoc, mul_inv_cancel_left] using hx

private lemma relative_word [T2Space X] [LocallyCompactSpace X] [NormalSpace X]
    (ex : DiskIsotopy) (hD : ∀ x, x ∈ (D x).source)
    (hz : IsClosed Z) (hv : IsOpen V) (hzv : Z ⊆ V) (hk : IsCompact K)
    (hg : Stationary V g) : ∃ v, Word D Z v ∧ Stationary K (v * g) := by
  obtain ⟨P, h0, rfl, hp⟩ := hg
  let A := {t | Reached D Z K P t}
  have he (a : ℝ) : ∀ᶠ t in 𝓝 a, t ∈ A ↔ a ∈ A := by
    let R := P.mul (Family.const (P.op a)⁻¹)
    have ha : R.op a = 1 := mul_inv_cancel _
    have hr : ∀ᶠ t in 𝓝 a, EqOn (R.op t) id V := by
      apply Eventually.of_forall
      intro t x hx
      change P.op t ((P.op a).symm x) = x
      have h : (P.op a).symm x = x :=
        (P.op a).injective (((P.op a).apply_symm_apply _).trans (hp a hx).symm)
      rw [h]
      exact hp t hx
    have hK := hk.image (P.op a).continuous
    obtain ⟨s, hs⟩ := finite_sites hD hz hv hzv hK
    obtain ⟨B, bw, hb⟩ := match_compact ex hK s hv hs R ha hr
    obtain ⟨l, u, hau, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hb
    have hb' (t : ℝ) (ht : t ∈ Ioo l u) (x) (hx : x ∈ K) : B.op t (P.op a x) = P.op t x := by
      have h : B.op t (P.op a x) = P.op t ((P.op a).symm (P.op a x)) :=
        (hu ht) (mem_image_of_mem _ hx)
      rwa [Homeomorph.symm_apply_apply] at h
    filter_upwards [isOpen_Ioo.mem_nhds hau] with t ht
    exact ⟨reached_transfer ht hau bw hb', reached_transfer hau ht bw hb'⟩
  have hA : IsClopen A := by
    constructor
    · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a ha =>
        (he a).mono fun _ h => mt h.mp ha)
    · exact isOpen_iff_mem_nhds.mpr fun a ha => (he a).mono fun _ h => h.mpr ha
  have hin : (0 : ℝ) ∈ A := ⟨1, .nil, by rw [h0, inv_one, mul_one]; exact .one K⟩
  have h1 : (1 : ℝ) ∈ A := by rw [hA.eq_univ ⟨0, hin⟩]; exact mem_univ _
  obtain ⟨v, hw, hs⟩ := h1
  refine ⟨v⁻¹, hw.inv, ?_⟩
  simpa only [mul_inv_rev, inv_inv] using hs.inv

end

section

/-! Finite words with a positive length and intermediate products.
An empty word takes a single stationary slot in a disk of radius zero. -/

open Metric
variable {X : Type*} [TopologicalSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {Z : Set X} {g : X ≃ₜ X}

private structure Block (D : X → OpenPartialHomeomorph X Plane) (Z : Set X) (g : X ≃ₜ X) where
  len : ℕ
  pos : 0 < len
  path : ℕ → X ≃ₜ X
  part : ℕ → Patch D
  start : path 0 = 1
  finish : path len = g
  step : ∀ j < len, ∀ x, path (j+1) x = (part j).op (path j x)
  away : ∀ j < len, Disjoint (part j).area Z

private lemma Word.block [Nonempty X] (hD : ∀ x, x ∈ (D x).source) (h : Word D Z g) :
    Nonempty (Block D Z g) := by
  induction h with
  | nil =>
    let x := Classical.arbitrary X
    let c := D x x
    have hr : closedBall c (4*0) ⊆ (D x).target := by
      simpa only [mul_zero, closedBall_zero, singleton_subset_iff] using (D x).map_source (hD x)
    let b : Patch D := ⟨x, c, 0, le_rfl, hr, 1, fun _ _ => rfl⟩
    refine ⟨⟨1, one_pos, fun _ => 1, fun _ => b, rfl, rfl, ?_, ?_⟩⟩
    · exact fun _ _ y => (plug_id (D x) y).symm
    · intro j _
      change Disjoint (region (D x) c (4*0)) Z
      simp [region]
  | @cons u f b ha he _ ih =>
    obtain ⟨B⟩ := ih
    refine ⟨⟨B.len+1, Nat.succ_pos _, fun j => if j ≤ B.len then B.path j else u*f,
      fun j => if j < B.len then B.part j else b, ?_, ?_, ?_, ?_⟩⟩
    · rw [if_pos (Nat.zero_le _), B.start]
    · rw [if_neg (Nat.not_succ_le_self _)]
    · intro j hj x
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
      · subst j
        rw [if_neg (Nat.not_succ_le_self _), if_neg (lt_irrefl _), if_pos le_rfl, B.finish]
        exact he (f x)
      · rw [if_pos h, if_pos (Nat.succ_le_of_lt h), if_pos h.le]
        exact B.step _ h x
    · intro j hj
      split
      · exact B.away _ (by assumption)
      · exact ha

private lemma Block.fixes (B : Block D Z g) {y : X} (hy : y ∈ Z) {i : ℕ} (hi : i ≤ B.len) :
    B.path i y = y := by
  induction i with
  | zero => rw [B.start]; rfl
  | succ i ih =>
    rw [B.step i hi, ih (Nat.le_of_succ_le hi)]
    let b := B.part i
    have h : FixOff (ball b.c (4*b.r)) b.u := b.fixed.mono (ball_subset_ball (by linarith [b.nonneg]))
    exact plug_fixed (D b.owner) h _ (fun he => disjoint_left.mp (B.away i hi) he hy)

end

section

/-! Reindex a sequence of positive finite blocks by a single natural
number, including the equality at the last slot in each block. -/

namespace Slots

variable (b : ℕ → ℕ)

private def offset : ℕ → ℕ
  | 0 => 0
  | n+1 => offset n + b n

private lemma step (n : ℕ) : offset b (n+1) = offset b n + b n := rfl

variable (hb : ∀ n, 0 < b n)

include hb in
private lemma mono : StrictMono (offset b) :=
  strictMono_nat_of_lt_succ fun n => by rw [step]; exact Nat.lt_add_of_pos_right (hb n)

include hb in
private lemma exists_slot (m : ℕ) : ∃ n, offset b n ≤ m ∧ m < offset b (n+1) := by
  have h : ∃ n, m < offset b (n+1) := ⟨m, lt_of_lt_of_le (Nat.lt_succ_self _) ((mono b hb).id_le _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases he : Nat.find h with
  | zero => exact Nat.zero_le _
  | succ n => exact le_of_not_gt (Nat.find_min h (show n < Nat.find h by omega))

private def slot (hb : ∀ n, 0 < b n) (m : ℕ) := (exists_slot b hb m).choose

private lemma bounds (m : ℕ) : offset b (slot b hb m) ≤ m ∧ m < offset b (slot b hb m + 1) :=
  (exists_slot b hb m).choose_spec

private lemma le_slot {n m : ℕ} (h : offset b n ≤ m) : n ≤ slot b hb m :=
  Nat.le_of_lt_succ ((mono b hb).lt_iff_lt.mp (h.trans_lt (bounds b hb m).2))

private lemma slot_add {i n : ℕ} (hi : i < b n) : slot b hb (offset b n + i) = n := by
  apply le_antisymm _ (le_slot b hb (Nat.le_add_right _ _))
  apply Nat.le_of_lt_succ
  apply (mono b hb).lt_iff_lt.mp
  exact (bounds b hb _).1.trans_lt (Nat.add_lt_add_left hi _)

end Slots

variable {X : Type*} [TopologicalSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {k : X ≃ₜ X}

open Slots in
private lemma flatten (K : CompactExhaustion X) (g v : ℕ → X ≃ₜ X)
    (h0 : g 0 = 1) (hs : ∀ n, g (n+1) = v n * g n)
    (hfix : ∀ n y, k y ∈ K n → g n y = k y)
    (B : ∀ n, Block D (K n) (v n)) : Nonempty (LocalSeries D k) := by
  let b := fun n => (B n).len
  have hb (n) : 0 < b n := (B n).pos
  let j := slot b hb
  let d := fun m => m - offset b (j m)
  let G := fun m => (B (j m)).path (d m) * g (j m)
  let p := fun m => (B (j m)).part (d m)
  have hlt (m) : d m < b (j m) := by
    have hl : offset b (j m) ≤ m ∧ m < offset b (j m + 1) := bounds b hb m
    rw [step] at hl
    unfold d
    omega
  have hmain (n i) (hi : i < b n) : G (offset b n + i) = (B n).path i * g n := by
    have he : j (offset b n + i) = n := slot_add b hb hi
    unfold G d
    rw [he, Nat.add_sub_cancel_left]
  have hleft (n) : G (offset b n) = g n := by
    simpa only [Nat.add_zero, (B n).start, one_mul] using hmain n 0 (hb n)
  have hall (n i) (hi : i ≤ b n) : G (offset b n + i) = (B n).path i * g n := by
    rcases hi.eq_or_lt with h|h
    · subst i
      rw [← step, hleft, hs, show (B n).path (b n) = _ from (B n).finish]
    · exact hmain n i h
  refine ⟨⟨G, p, ?_, ?_, ?_⟩⟩
  · intro x
    change G (offset b 0) x = _
    rw [hleft, h0]
    rfl
  · intro m x
    have he : m+1 = offset b (j m) + (d m + 1) := by
      have h : offset b (j m) ≤ m := (bounds b hb m).1
      unfold d
      omega
    rw [he, hall _ _ (hlt m)]
    exact (B (j m)).step _ (hlt m) _
  · intro x
    obtain ⟨n, hn⟩ := K.exists_mem_nhds (k x)
    refine ⟨k ⁻¹' K n, k.continuous.continuousAt.preimage_mem_nhds hn, offset b n, ?_⟩
    intro m hm y hy
    have hk : k y ∈ K (j m) := K.subset (le_slot b hb hm) hy
    constructor
    · change (B (j m)).path (d m) (g (j m) y) = _
      rw [hfix _ _ hk]
      exact (B (j m)).fixes hk (hlt m).le
    · exact fun h => disjoint_left.mp ((B (j m)).away _ (hlt m)) h hk

end

section

/-! Fine fragmentation follows from relative extension without
quantitative bounds. We keep track of where the disks are pulled back
by the preceding factors. -/

open Metric
namespace Sketch

variable {c : Plane} {r δ : ℝ} {g h k : Plane ≃ₜ Plane}

private def Link (c : Plane) (r δ : ℝ) (g h : Plane ≃ₜ Plane) : Prop :=
  ∃ (y : Plane) (s : ℝ), 0 < s ∧ dist y c + 4*s ≤ 2*r ∧
    FixOff (ball y s) (h * g⁻¹ : Plane ≃ₜ Plane) ∧ Narrow g (ball y (4*s)) δ

private lemma Link.symm (hl : Link c r δ g h) : Link c r δ h g := by
  obtain ⟨y,s,hs,hy,hf,hn⟩ := hl
  have hi : FixOff (ball y s) (g * h⁻¹ : Plane ≃ₜ Plane) := by
    have hx : FixOff (ball y s) ((h * g⁻¹)⁻¹ : Plane ≃ₜ Plane) := hf.symm
    rwa [mul_inv_rev, inv_inv] at hx
  have hm := (hi.mono (ball_subset_ball (by linarith : s ≤ 4*s))).maps (Homeomorph.injective _)
  refine ⟨y,s,hs,hy,hi,fun x hx z hz => ?_⟩
  have h' := hn _ (hm hx) _ (hm hz)
  change dist (g.symm (g (h.symm x))) (g.symm (g (h.symm z))) ≤ δ at h'
  rwa [g.symm_apply_apply, g.symm_apply_apply] at h'

private abbrev Walk (c : Plane) (r δ : ℝ) := Relation.ReflTransGen (Link c r δ)

private lemma walk_symm (hw : Walk c r δ g h) : Walk c r δ h g := by
  induction hw with
  | refl => exact .refl
  | tail _ hl ih => exact ih.head hl.symm

private lemma walk_list (hw : Walk c r δ g h) :
    ∃ (n : ℕ) (p : ℕ → Plane ≃ₜ Plane), p 0 = g ∧ p n = h ∧
      ∀ i < n, Link c r δ (p i) (p (i+1)) := by
  induction hw with
  | refl => exact ⟨0,fun _ => g,rfl,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | @tail u v _ hl ih =>
    obtain ⟨n,p,h0,hn,hp⟩ := ih
    refine ⟨n+1,fun i => if i ≤ n then p i else v,by simp [h0],by simp,?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|e
    · subst i
      simpa only [if_pos le_rfl, if_neg (Nat.not_succ_le_self _), hn] using hl
    · dsimp only
      rw [if_pos e.le, if_pos (Nat.succ_le_of_lt e)]
      exact hp i e

private lemma narrow_near {a s : ℝ} {y : Plane} {L : Family Plane}
    (h : ∀ x ∈ closedBall y (4*s), ∀ z ∈ closedBall y (4*s),
      dist ((L.op a).symm x) ((L.op a).symm z) < δ) :
    ∀ᶠ t in 𝓝 a, Narrow (L.op t) (ball y (4*s)) δ := by
  let Q : ℝ × (Plane × Plane) → ℝ := fun z =>
    dist ((L.op z.1).symm z.2.1) ((L.op z.1).symm z.2.2)
  have cq : Continuous Q := (L.back.comp (continuous_fst.prodMk continuous_snd.fst)).dist
    (L.back.comp (continuous_fst.prodMk continuous_snd.snd))
  have hk := isCompact_closedBall y (4*s)
  have hs : ({a} : Set ℝ) ×ˢ (closedBall y (4*s) ×ˢ closedBall y (4*s)) ⊆ Q ⁻¹' Iio δ := by
    rintro ⟨t,x,z⟩ ⟨ht,hx,hz⟩
    change t = a at ht
    subst t
    exact h x hx z hz
  obtain ⟨I,_,hi,_,ha,hb,hc⟩ := generalized_tube_lemma isCompact_singleton (hk.prod hk)
    (isOpen_Iio.preimage cq) hs
  filter_upwards [hi.mem_nhds (ha (mem_singleton a))] with t ht
  intro x hx z hz
  exact le_of_lt (@hc (t,x,z) ⟨ht,hb ⟨ball_subset_closedBall hx, ball_subset_closedBall hz⟩⟩)

private lemma family_of_disk (B : ℝ → Plane ≃ₜ Plane) (hc : Continuous (fun z : ℝ × Plane => B z.1 z.2))
    (ho : ∀ t, FixOff (ball c r) (B t)) : ∃ P : Family Plane, P.op = B := by
  obtain ⟨A,he,ha⟩ := compact_inverse hc (fun t => (B t).bijective)
    (isCompact_closedBall c r) (fun t => (ho t).mono ball_subset_closedBall)
  have h : A = B := funext fun t => Homeomorph.ext (he t)
  subst A
  exact ⟨⟨B,hc,ha⟩,rfl⟩

private lemma extend_inverse (ex : DiskIsotopy) {y : Plane} {s a : ℝ} (hs : 0 < s)
    {F V : Set Plane} (hf : IsClosed F) (hv : IsOpen V) (hsu : F ⊆ V)
    (P : Family Plane) (ha : P.op a = 1) (hp : ∀ᶠ t in 𝓝 a, EqOn (P.op t) id V) :
    ∃ B : Family Plane, B.op a = 1 ∧ (∀ t, FixOff (ball y s) (B.op t)) ∧
      ∀ᶠ t in 𝓝 a, EqOn (B.op t) (P.op t).symm (ball y (s/2)) ∧ EqOn (B.op t) id F := by
  obtain ⟨I,hi,ho,ha'⟩ := _root_.mem_nhds_iff.mp hp
  have he (t) (ht : t ∈ I) : EqOn (P.op t).symm id (ball y s ∩ V) := by
    intro x hx
    exact (P.op t).injective (((P.op t).apply_symm_apply x).trans ((hi ht) hx.2).symm)
  obtain ⟨B,bc,ba,bo,be⟩ := ex y s hs F V hf hv hsu a I ho ha'
    (fun t => (P.op t).symm.toOpenPartialHomeomorph) (fun _ _ _ _ => ⟨mem_univ _,mem_univ _⟩)
    P.back.continuousOn P.cont.continuousOn (fun x _ => by change (P.op a).symm x = x; rw [ha]; rfl) he
  obtain ⟨Q,hq⟩ := family_of_disk B bc bo
  subst B
  exact ⟨Q,ba,bo,be⟩

end Sketch

open Metric
namespace Sketch
variable {c : Plane} {r δ a s : ℝ}

private lemma nearby_walk (ex : DiskIsotopy) (hs : 0 < s) (T : Finset Plane)
    (ht : ∀ y ∈ T, dist y c + 4*s ≤ 2*r)
    {V : Set Plane} (hv : IsOpen V) (cover : ∀ x, x ∈ V ∨ ∃ y ∈ T, x ∈ ball y (s/2))
    (L P : Family Plane) (ha : P.op a = 1) (hp : ∀ᶠ t in 𝓝 a, EqOn (P.op t) id V)
    (hn : ∀ y ∈ T, ∀ x ∈ closedBall y (4*s), ∀ z ∈ closedBall y (4*s),
      dist ((L.op a).symm x) ((L.op a).symm z) < δ) :
    ∀ᶠ t in 𝓝 a, Walk c r δ (L.op t) (P.op t * L.op t) := by
  classical
  induction T using Finset.induction_on generalizing V L P with
  | empty =>
    filter_upwards [hp] with t h
    have he : P.op t = 1 := Homeomorph.ext fun x => h (show x ∈ V by simpa using cover x)
    rw [he, one_mul]
  | @insert y T _ ih =>
    let W := ⋃ z ∈ T, ball z (s/2)
    have hw : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hsub : (ball y (s/2) ∪ W)ᶜ ⊆ V := by
      intro x hx
      apply (cover x).resolve_right
      rintro ⟨z,hz,hh⟩
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact hx (.inl hh)
      exact hx (.inr (mem_iUnion₂.mpr ⟨z,h,hh⟩))
    obtain ⟨U,hu,hu',hcl⟩ := normal_exists_closure_subset
      (isOpen_ball.union hw).isClosed_compl hv hsub
    obtain ⟨B,ba,bo,be⟩ := extend_inverse (y := y) ex hs isClosed_closure hv hcl P ha hp
    let Q := P.mul B
    let M := B.inv.mul L
    have qa : Q.op a = 1 := by change P.op a * B.op a = 1; rw [ha,ba,mul_one]
    have ma : M.op a = L.op a := by change (B.op a)⁻¹ * L.op a = _; rw [ba,inv_one,one_mul]
    have qh : ∀ᶠ t in 𝓝 a, EqOn (Q.op t) id (ball y (s/2) ∪ U) := by
      filter_upwards [hp,be] with t ht he
      intro x hx
      change P.op t (B.op t x) = x
      rcases hx with hx|hx
      · rw [he.1 hx, Homeomorph.apply_symm_apply]
      · rw [he.2 (subset_closure hx)]
        exact ht (hcl (subset_closure hx))
    have hcov (x) : x ∈ ball y (s/2) ∪ U ∨ ∃ z ∈ T, x ∈ ball z (s/2) := by
      by_cases h : x ∈ ball y (s/2) ∪ W
      · refine h.imp Or.inl fun h' => ?_
        obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp h'
        exact ⟨z,hz,hx⟩
      exact .inl (.inr (hu' h))
    have ih' := ih (fun z hz => ht z (Finset.mem_insert_of_mem hz)) (isOpen_ball.union hu)
      hcov M Q qa qh (fun z hz => by rw [ma]; exact hn z (Finset.mem_insert_of_mem hz))
    filter_upwards [ih', narrow_near (hn y (Finset.mem_insert_self _ _))] with t hi he
    have hl : Link c r δ (L.op t) (M.op t) := by
      refine ⟨y,s,hs,ht y (Finset.mem_insert_self _ _),?_,he⟩
      change FixOff _ ((B.op t)⁻¹ * L.op t * (L.op t)⁻¹ : Plane ≃ₜ Plane)
      rw [mul_inv_cancel_right]
      exact (bo t).symm
    have heq : Q.op t * M.op t = P.op t * L.op t := by
      change P.op t * B.op t * ((B.op t)⁻¹ * L.op t) = _
      rw [mul_assoc, mul_inv_cancel_left]
    rw [heq] at hi
    exact hi.head hl

private lemma walk_neighborhood (ex : DiskIsotopy) (hr : 0 < r) (hd : 0 < δ)
    (P : Family Plane) (ho : ∀ t, FixOff (ball c r) (P.op t)) (a : ℝ) :
    ∀ᶠ t in 𝓝 a, Walk c r δ (P.op a) (P.op t) := by
  let L := Family.const (P.op a)
  let R := P.mul L.inv
  have ra : R.op a = 1 := mul_inv_cancel _
  have rp : ∀ᶠ t in 𝓝 a, EqOn (R.op t) id (closedBall c r)ᶜ :=
    Eventually.of_forall fun t x hx => ((ho t).comp (ho a).symm).mono ball_subset_closedBall x hx
  have huc := (isCompact_closedBall c (2*r)).uniformContinuousOn_of_continuous
    (P.op a).symm.continuous.continuousOn
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp huc δ hd
  let s := min (r/4) (η/16)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s ≤ r/4 := min_le_left _ _
  have hs2 : s ≤ η/16 := min_le_right _ _
  let K := closedBall c r
  have hc : K ⊆ ⋃ y ∈ K, ball y (s/2) :=
    fun y hy => mem_iUnion₂.mpr ⟨y,hy,mem_ball_self (half_pos hs)⟩
  obtain ⟨T,ht,hfin,hT⟩ := (isCompact_closedBall c r).elim_finite_subcover_image
    (c := fun y => ball y (s/2)) (fun _ _ => isOpen_ball) hc
  have hmem (y) (hy : y ∈ hfin.toFinset) : dist y c ≤ r :=
    mem_closedBall.mp (ht (hfin.mem_toFinset.mp hy))
  have cover (x) : x ∈ (closedBall c r)ᶜ ∨ ∃ y ∈ hfin.toFinset, x ∈ ball y (s/2) := by
    by_cases h : x ∈ K
    · obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hT h)
      exact .inr ⟨y,hfin.mem_toFinset.mpr hy,hxy⟩
    exact .inl h
  have hsmall (y) (hy : y ∈ hfin.toFinset) (x) (hx : x ∈ closedBall y (4*s)) :
      x ∈ closedBall c (2*r) := mem_closedBall.mpr (by
    linarith [hmem _ hy, mem_closedBall.mp hx, dist_triangle x y c])
  have h := nearby_walk (c := c) (r := r) (δ := δ) ex hs hfin.toFinset
    (fun y hy => by linarith [hmem y hy]) isClosed_closedBall.isOpen_compl cover L R ra rp
    (fun y hy x hx z hz => hu _ (hsmall y hy x hx) _ (hsmall y hy z hz) (by
      linarith [mem_closedBall.mp hx, mem_closedBall.mp hz, dist_triangle_right x z y]))
  filter_upwards [h] with t ht'
  change Walk _ _ _ (P.op a) (P.op t * (P.op a)⁻¹ * P.op a) at ht'
  rwa [inv_mul_cancel_right] at ht'

end Sketch

open Metric
namespace Sketch

private lemma alexander_path {c : Plane} {r : ℝ} {k : Plane ≃ₜ Plane} (hk : FixOff (ball c r) k) :
    ∃ P : Family Plane, P.op 0 = 1 ∧ P.op 1 = k ∧ ∀ t, FixOff (ball c r) (P.op t) := by
  obtain ⟨C⟩ := cutoff_exists
  let b := fun x => k x - x
  have cb : Continuous b := k.continuous.sub continuous_id
  have hb := ball_bound cb (c := c) (r := r)
    (fun x h => sub_eq_zero.mpr (hk x (mt mem_ball.mp h.not_gt)))
  let F := fun z : ℝ × Plane => z.2 + C.ρ z.1 • b (Alexander.arg C c z)
  have cf : Continuous F :=
    continuous_snd.add (Alexander.weighted C c C.diff.continuous (fun _ h => h) cb hb)
  have hf (t) : FixOff (ball c r) (fun x => F (t,x)) :=
    fun x hx => Alexander.support C c x t r hk hx
  obtain ⟨A,he,ha⟩ := compact_inverse cf (fun t => Alexander.slices C t c k)
    (isCompact_closedBall c r) (fun t => (hf t).mono ball_subset_closedBall)
  have hh : (fun z : ℝ × Plane => A z.1 z.2) = F := funext fun z => he _ _
  refine ⟨⟨A,hh.symm ▸ cf,ha⟩, ?_, ?_, ?_⟩
  · change A 0 = 1
    apply Homeomorph.ext
    intro x
    rw [he]
    simp [F, C.left 0 (by norm_num)]
  · change A 1 = k
    apply Homeomorph.ext
    intro x
    rw [he]
    simp [F, b, Alexander.arg, C.right 1 (by norm_num)]
  · exact fun t x hx => (he t x).trans (hf t x hx)

private theorem fine_of_extension (ex : DiskIsotopy) : Fine := by
  intro c r hr k hk δ hδ
  obtain ⟨P,h0,h1,ho⟩ := alexander_path hk
  let A := {t : ℝ | Walk c r δ 1 (P.op t)}
  have hx (a) : ∀ᶠ t in 𝓝 a, t ∈ A ↔ a ∈ A := by
    filter_upwards [walk_neighborhood ex hr hδ P ho a] with t ht
    exact ⟨fun h => Relation.ReflTransGen.trans h (walk_symm ht),
      fun h => Relation.ReflTransGen.trans h ht⟩
  have hc : IsClopen A := by
    constructor
    · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a ha =>
        (hx a).mono fun _ h => mt h.mp ha)
    · exact isOpen_iff_mem_nhds.mpr fun a ha => (hx a).mono fun _ h => h.mpr ha
  have hz : (0 : ℝ) ∈ A := by
    change Walk c r δ 1 (P.op 0)
    rw [h0]
  have h : (1 : ℝ) ∈ A := by rw [hc.eq_univ ⟨0,hz⟩]; exact mem_univ _
  change Walk c r δ 1 (P.op 1) at h
  rw [h1] at h
  exact walk_list h

end Sketch

end

section

/-! The surface motion for one entry of the series. -/

open Metric
variable {L : Type*} [TopologicalSpace L] [ChartedSpace Plane L] [IsManifold (𝓡 2) ∞ L]

private structure Motion (n : ℕ) (g h : L ≃ₜ L) (U : Set L) where
  op : ℝ → L ≃ₜ L
  cont : Continuous (fun z : ℝ × L => op z.1 z.2)
  back : Continuous (fun z : ℝ × L => (op z.1).symm z.2)
  reg : TimeC1 (𝓡 2) (fun z : ℝ × L => op z.1 z.2)
  start : ∀ t, phase n t ≤ 1/4 → op t = g
  finish : ∀ t, 3/4 ≤ phase n t → op t = h
  fixed : ∀ t x, g x ∉ U → op t x = g x

private lemma patch_motion [T2Space L] (fine : Sketch.Fine)
    (b : Patch (chartAt Plane : L → OpenPartialHomeomorph L Plane))
    (g h : L ≃ₜ L) (hg : ∀ x, h x = b.op (g x)) (n : ℕ) :
    Nonempty (Motion n g h b.area) := by
  let := ChartedSpace.locallyCompactSpace Plane L
  let e := chartAt Plane b.owner
  obtain ⟨_, ⟨P⟩⟩ := Sketch.disk_motion fine b.nonneg b.fixed
  let F : ℝ × Plane → Plane := fun z => P.F (phase n z.1, z.2)
  have hc : Continuous F := P.cont.comp (((phase_cont n).comp continuous_fst).prodMk continuous_snd)
  have hi (t : ℝ) : Bijective (fun x => F (t, x)) := P.bij (phase n t)
  have hf (t : ℝ) : FixOff (ball b.c (4*b.r)) (fun x => F (t, x)) := P.outside (phase n t)
  let G : ℝ × L → L := fun z => plug e (fun x => F (z.1, x)) z.2
  have cg : Continuous G := plug_cont e b.room hc (fun t => (hi t).1) hf
  have hg' : TimeC1 (𝓡 2) G :=
    time_plug (e := e) contMDiffOn_chart_symm b.room (P.time n) (fun t => (hi t).1) hf
  have bg (t : ℝ) : Bijective (fun x => G (t, x)) :=
    plug_bij e (hi t) ((hf t).mono (ball_subset_closedBall.trans b.room))
  have co := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono b.room)
  obtain ⟨A, ha, hback⟩ := compact_inverse cg bg co
    (fun t => (plug_fixed e (hf t)).mono (region_subset e _ _))
  have he : (fun z : ℝ × L => A z.1 z.2) = G := funext fun z => ha z.1 z.2
  have ca : Continuous (fun z : ℝ × L => A z.1 z.2) := he.symm ▸ cg
  have ra : TimeC1 (𝓡 2) (fun z : ℝ × L => A z.1 z.2) := he.symm ▸ hg'
  refine ⟨⟨fun t => g.trans (A t), ca.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)),
    g.symm.continuous.comp hback, ?_, ?_, ?_, ?_⟩⟩
  · change TimeC1 (𝓡 2) (fun z : ℝ × L => A z.1 (g z.2))
    simpa only [add_zero] using ra.relabel 0 g.continuous
  · intro t ht
    ext x
    change A t (g x) = g x
    rw [ha]
    change plug e (fun y => P.F (phase n t, y)) (g x) = _
    simp only [P.start _ ht, id_eq]
    exact plug_id e _
  · intro t ht
    ext x
    change A t (g x) = h x
    rw [ha, hg]
    change plug e (fun y => P.F (phase n t, y)) (g x) = _
    simp only [P.finish _ ht]
    rfl
  · intro t x hx
    change A t (g x) = _
    rw [ha]
    exact plug_fixed e (hf t) _ hx

end

section

/-! Concatenate the surface motions. At each internal junction the two
descriptions agree on an open collar. At the limit, on any sufficiently
small neighborhood in the surface only finitely many motions matter. -/

variable {L : Type*} [TopologicalSpace L] [ChartedSpace Plane L] [IsManifold (𝓡 2) ∞ L]
    {D : L → OpenPartialHomeomorph L Plane} {k : L ≃ₜ L}

namespace LocalSeries

variable (S : LocalSeries D k) (F : ∀ n, Motion n (S.g n) (S.g (n+1)) (S.patch n).area)

private def run (t : ℝ) : L ≃ₜ L :=
  if ht : t < 3/4 then (F (stage_exists t ht).choose).op t else k

private lemma run_stage {t : ℝ} {n : ℕ} (h : t < mark (n+1)) (h' : n = 0 ∨ mark n ≤ t) :
    S.run F t = (F n).op t := by
  have ht : t < 3/4 := h.trans (mark_lt _)
  rw [run, dif_pos ht]
  obtain ⟨ha, hb⟩ := (stage_exists t ht).choose_spec
  have he : (stage_exists t ht).choose = n := by
    apply le_antisymm
    · rcases hb with hb|hb
      · exact hb.le.trans (Nat.zero_le _)
      · exact Nat.le_of_lt_succ (mark_mono.lt_iff_lt.mp (hb.trans_lt h))
    · rcases h' with hl|hl
      · exact hl.le.trans (Nat.zero_le _)
      · exact Nat.le_of_lt_succ (mark_mono.lt_iff_lt.mp (hl.trans_lt ha))
  rw [he]

private lemma run_local {t : ℝ} (ht : t < 3/4) :
    ∃ n, ∀ᶠ s in 𝓝 t, S.run F s = (F n).op s := by
  obtain ⟨n, hn, hn'⟩ := stage_exists t ht
  refine ⟨n, ?_⟩
  rcases hn' with hn'|hn'
  · filter_upwards [gt_mem_nhds hn] with s hs
    exact S.run_stage F hs (.inl hn')
  rcases hn'.eq_or_lt with h|h
  · subst t
    cases n with
    | zero =>
      filter_upwards [gt_mem_nhds hn] with s hs
      exact S.run_stage F hs (.inl rfl)
    | succ n =>
      have ha : 3/4 < phase n (mark (n+1)) := lt_of_lt_of_le (by norm_num) (phase_late le_rfl)
      have hb : phase (n+1) (mark (n+1)) < 1/4 :=
        lt_of_le_of_lt (phase_early le_rfl) (by norm_num)
      filter_upwards [gt_mem_nhds hn, lt_mem_nhds (mark_mono (Nat.lt_succ_self n)),
        (phase_cont n).continuousAt.preimage_mem_nhds (lt_mem_nhds ha),
        (phase_cont (n+1)).continuousAt.preimage_mem_nhds (gt_mem_nhds hb)] with s hs hl hu hv
      rcases lt_or_ge s (mark (n+1)) with h'|h'
      · rw [S.run_stage F h' (.inr (le_of_lt hl)), (F n).finish s (le_of_lt hu),
          (F (n+1)).start s (le_of_lt hv)]
      · exact S.run_stage F hs (.inr h')
  · filter_upwards [gt_mem_nhds hn, lt_mem_nhds h] with s hs hl
    exact S.run_stage F hs (.inr (le_of_lt hl))

private lemma run_tail {a : ℝ × L} (ha : 3/4 ≤ a.1) :
    ∀ᶠ z in 𝓝 a, S.run F z.1 z.2 = k z.2 := by
  obtain ⟨V, hV, N, hN⟩ := S.tail a.2
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (lt_mem_nhds ((mark_lt N).trans_le ha)), continuous_snd.continuousAt.preimage_mem_nhds hV]
    with z hz hy
  by_cases h : z.1 < 3/4
  · obtain ⟨n, hn, hn'⟩ := stage_exists z.1 h
    have hle := Nat.le_of_lt_succ (mark_mono.lt_iff_lt.mp (lt_trans hz hn))
    obtain ⟨he, hf⟩ := hN n hle z.2 hy
    rw [S.run_stage F hn hn', (F n).fixed z.1 z.2 (he.symm ▸ hf), he]
  · rw [run, dif_neg h]

private lemma run_inverse_tail {a : ℝ × L} (ha : 3/4 ≤ a.1) :
    ∀ᶠ z in 𝓝 a, (S.run F z.1).symm z.2 = k.symm z.2 := by
  have hc : Continuous (fun z : ℝ × L => (z.1, k.symm z.2)) :=
    continuous_fst.prodMk (k.symm.continuous.comp continuous_snd)
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (S.run_tail F (a := (a.1, k.symm a.2)) ha)] with z hz
  apply (S.run F z.1).injective
  rw [Homeomorph.apply_symm_apply]
  exact ((show S.run F z.1 (k.symm z.2) = _ from hz).trans (k.apply_symm_apply _)).symm

private lemma run_cont : Continuous (fun z : ℝ × L => S.run F z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  rcases lt_or_ge a.1 (3/4) with ha|ha
  · obtain ⟨n, hn⟩ := S.run_local F ha
    apply (F n).cont.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hn] with z hz
    exact congrArg (fun e : L ≃ₜ L => e z.2) hz
  · exact (k.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq (S.run_tail F ha)

private lemma run_back : Continuous (fun z : ℝ × L => (S.run F z.1).symm z.2) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  rcases lt_or_ge a.1 (3/4) with ha|ha
  · obtain ⟨n, hn⟩ := S.run_local F ha
    apply (F n).back.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hn] with z hz
    exact congrArg (fun e : L ≃ₜ L => e.symm z.2) hz
  · exact (k.symm.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
      (S.run_inverse_tail F ha)

private lemma run_reg : TimeC1 (𝓡 2) (fun z : ℝ × L => S.run F z.1 z.2) := by
  apply timeC1_local
  intro a
  rcases lt_or_ge a.1 (3/4) with ha|ha
  · obtain ⟨n, hn⟩ := S.run_local F ha
    refine ⟨_, (F n).reg, ?_⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hn] with z hz
    exact congrArg (fun e : L ≃ₜ L => e z.2) hz
  · exact ⟨_, time_const k, S.run_tail F ha⟩

private def collar : Collar 1 k where
  K := S.run F
  cont := S.run_cont F
  back := S.run_back F
  left := by
    intro t ht x
    have h0 : t ≤ mark 0 := ht.trans_eq mark_zero.symm
    rw [S.run_stage F (h0.trans_lt (mark_mono (Nat.lt_succ_self 0))) (.inl rfl),
      (F 0).start t ((phase_early h0).trans (by norm_num))]
    exact S.start x
  right := by
    intro t ht x
    rw [run, dif_neg (not_lt.mpr ht)]
    rfl

end LocalSeries

end

section

/-! Exhaustion of the surface by compact sets. At stage n the
residual map is isotopic to the identity while fixing a neighborhood
of the nth compact set. The next block can thus avoid this set. -/

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [Nonempty X] [LocallyCompactSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {k : X ≃ₜ X}

private lemma fragment_isotopy (ex : DiskIsotopy) (hD : ∀ x, x ∈ (D x).source)
    (hk : FromId k) : Nonempty (LocalSeries D k) := by
  let K := (CompactExhaustion.choice X).shiftr.shiftr
  let State := fun n : ℕ => {g : X ≃ₜ X // Stationary (interior (K (n+1))) (g * k⁻¹)}
  have init : Stationary (interior (K 1)) (1 * k⁻¹) := by
    rw [one_mul, show K 1 = ∅ from rfl, interior_empty]
    obtain ⟨P, ha, hb⟩ := Family.of_isotopy hk
    exact Stationary.inv ⟨P, ha, hb, fun _ _ hx => hx.elim⟩
  have next (n : ℕ) (s : State n) :
      ∃ v : X ≃ₜ X, Word D (K n) v ∧
        Stationary (interior (K (n+2))) ((v*s.val) * k⁻¹) := by
    obtain ⟨v, hv, ht⟩ := relative_word ex hD (K.isCompact n).isClosed isOpen_interior
      (K.subset_interior_succ n) (K.isCompact (n+2)) s.property
    exact ⟨v, hv, by rw [mul_assoc]; exact ht.mono interior_subset⟩
  let seq := Nat.rec (motive := State) ⟨1, init⟩
    (fun n s => ⟨(next n s).choose * s.val, (next n s).choose_spec.2⟩)
  let g := fun n => (seq n).val
  let v := fun n => (next n (seq n)).choose
  have hfix (n : ℕ) (y : X) (hy : k y ∈ K n) : g n y = k y := by
    obtain ⟨P, _, hp, hf⟩ := (seq n).property
    have h := hf 1 (K.subset_interior_succ n hy)
    rw [hp] at h
    change g n (k.symm (k y)) = k y at h
    rwa [k.symm_apply_apply] at h
  exact flatten K g v rfl (fun _ => rfl) hfix
    (fun n => Classical.choice ((next n (seq n)).choose_spec.1.block hD))

universe u

private theorem regularize_from_disks (loc : DiskIsotopy) :
    SurfaceStep.{u} := by
  intro L _ _ _ _ _ _ h hh
  let := ChartedSpace.locallyCompactSpace Plane L
  obtain ⟨S⟩ := fragment_isotopy (D := chartAt Plane) loc (mem_chart_source Plane) hh
  let F := fun n => Classical.choice
    (patch_motion (Sketch.fine_of_extension loc) (S.patch n) _ _ (S.step n) n)
  exact ⟨S.collar F, S.run_reg F⟩

end

section

open Metric

private lemma to_circle {c x : Plane} {R d : ℝ} (hr : d < R) (hd : 0 < d)
    (h : |dist x c - R| ≤ d) : ∃ y ∈ sphere c R, dist x y ≤ d := by
  have ht : 0 < dist x c := by linarith [(abs_le.mp h).1]
  have hR : 0 < R := hd.trans hr
  let a := R / dist x c
  have ha : 0 < a := div_pos hR ht
  have ha' : a * dist x c = R := div_mul_cancel₀ _ ht.ne'
  refine ⟨c + a • (x - c), ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le,
      ← dist_eq_norm, ha']
  · rw [dist_eq_norm, show x - (c + a • (x - c)) = (1-a) • (x-c) by module,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    calc
      _ = |(1-a)*dist x c| := by rw [abs_mul, abs_of_nonneg dist_nonneg]
      _ = |dist x c - R| := by rw [sub_mul, one_mul, ha']
      _ ≤ d := h

private lemma circle_cover {c : Plane} {r : ℝ} (hr : 0 < r) {F V : Set Plane}
    (hf : IsClosed F) (hv : IsOpen V) (hsub : F ⊆ V) :
    ∃ (d : ℝ) (S : Finset Plane), 0 < d ∧ d < r/32 ∧
      (∀ y ∈ S, y ∈ sphere c (5*r/8)) ∧
      (∀ y ∈ S, ball y (4*d) ⊆ ball c (3*r/4) ∩ V) ∧
      ∀ x ∈ F, |dist x c - 5*r/8| ≤ d → ∃ y ∈ S, x ∈ ball y (2*d) := by
  let K := closedBall c r ∩ F
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right hf
  obtain ⟨ε,hε,hc⟩ := hk.exists_thickening_subset_open hv (fun _ hx => hsub hx.2)
  let d := min (ε/6) (r/64)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd1 : d ≤ ε/6 := min_le_left _ _
  have hd2 : d ≤ r/64 := min_le_right _ _
  let L := K ∩ {x | |dist x c - 5*r/8| ≤ d}
  have hl : IsCompact L := hk.inter_right (isClosed_le (by fun_prop) continuous_const)
  let T := sphere c (5*r/8) ∩ {y | ∃ x ∈ K, dist x y ≤ d}
  have hcov : L ⊆ ⋃ y ∈ T, ball y (2*d) := by
    rintro x ⟨hx,he⟩
    obtain ⟨y,hy,hxy⟩ := to_circle (by linarith : d < 5*r/8) hd he
    exact mem_iUnion₂.mpr ⟨y,⟨hy,x,hx,hxy⟩, mem_ball.mpr (by linarith)⟩
  obtain ⟨S,hs,hfin,hsu⟩ := hl.elim_finite_subcover_image
    (c := fun y => ball y (2*d)) (fun _ _ => isOpen_ball) hcov
  have ht (y) (hy : y ∈ hfin.toFinset) : y ∈ T := hs (hfin.mem_toFinset.mp hy)
  refine ⟨d,hfin.toFinset,hd,by linarith,fun y hy => (ht y hy).1,?_,?_⟩
  · intro y hy z hz
    obtain ⟨h1,x,hx,hxy⟩ := ht y hy
    have hzc := dist_triangle z y c
    have hzx := dist_triangle_right z x y
    constructor
    · exact mem_ball.mpr (by linarith [mem_ball.mp hz, mem_sphere.mp h1])
    · exact hc (mem_thickening_iff.mpr ⟨x,hx,by linarith [mem_ball.mp hz]⟩)
  · intro x hx h
    have hxc : x ∈ closedBall c r := mem_closedBall.mpr (by linarith [(abs_le.mp h).2])
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hsu ⟨⟨hxc,hx⟩,h⟩)
    exact ⟨y,hfin.mem_toFinset.mpr hy,hxy⟩

end

section

/-! A continuous map of the plane that is the identity off a bounded
disk is onto. A missed point would give a contraction of the circle.
Use the same covering lift that was used to normalize the flow. -/

open Metric
namespace RingFill

private lemma circle_obstruction (F : ℝ × Circle → Circle) (hc : Continuous F)
    (z : Circle) (h0 : ∀ x, F (0,x) = z) (h1 : ∀ x, F (1,x) = x) : False := by
  obtain ⟨u,cu,_,hu⟩ := angle_lift (fun a => F a / z) (by simp only [div_eq_mul_inv]; exact hc.mul continuous_const) (by
    intro x
    rw [h0, div_self'])
  let f := fun t : ℝ => u (1,Circle.exp t) - t
  have cf : Continuous f := (cu.comp (continuous_const.prodMk Circle.exp.continuous)).sub continuous_id
  have he (t) : Circle.exp (f t) = z⁻¹ := by
    unfold f
    rw [Circle.exp_sub, hu, h1]
    simp [div_eq_mul_inv, mul_comm]
  have hp : Circle.exp (2*π) = 1 := by
    have h := Period.exp_one (d := 2*π) (.inl rfl) 1
    simpa only [one_mul] using h.mpr ⟨1,by simp⟩
  have hh := Circle.isCoveringMap_exp.const_of_comp cf
    (by intro s t; exact (he _).trans (he _).symm) (2*π) 0
  simp only [f,hp,Circle.exp_zero,sub_zero] at hh
  linarith [Real.pi_pos]

private lemma plane_onto {f : Plane → Plane} (hc : Continuous f) {c : Plane} {r : ℝ}
    (ho : FixOff (ball c r) f) : Surjective f := by
  intro y
  by_contra! hn
  let e := Complex.orthonormalBasisOneI.repr
  let H := fun x => e.symm (f x - y)
  have ch : Continuous H := e.symm.continuous.comp (hc.sub continuous_const)
  have hne (x) : H x ≠ 0 := by
    intro h
    exact hn x (sub_eq_zero.mp (e.symm.injective (h.trans (map_zero e.symm).symm)))
  let v : Plane → Circle := fun x => ⟨‖H x‖⁻¹ • H x, by
    change ‖H x‖⁻¹ • H x ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]⟩
  have cv : Continuous v :=
    (((ch.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul ch)).subtype_mk _
  let R := |r| + dist y c + 1
  have hp : 0 < R := by unfold R; positivity
  let q := fun a : ℝ × Circle => y + (R*a.1) • e a.2.val
  have cq : Continuous q := by unfold q; fun_prop
  refine circle_obstruction (v ∘ q) (cv.comp cq) (v y) (by intro x; simp [q]) ?_
  intro x
  have he : dist (y + R • e x.val) y = R := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, e.norm_map, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hp.le]
  have hx : y + R • e x.val ∉ ball c r := by
    intro h
    have hl := dist_triangle_right (y + R • e x.val) y c
    have hh := mem_ball.mp h
    linarith [show R = |r| + dist y c + 1 from rfl, le_abs_self r]
  have hh : H (q (1,x)) = R • x.val := by
    change e.symm (f (y + (R*1) • e x.val) - y) = _
    rw [mul_one, ho _ hx, add_sub_cancel_left, map_smul, e.symm_apply_apply]
  apply Subtype.ext
  change ‖H (q (1,x))‖⁻¹ • H (q (1,x)) = x.val
  rw [hh, norm_smul, Real.norm_of_nonneg hp.le, Circle.norm_coe, mul_one, inv_smul_smul₀ hp.ne']

end RingFill

end

section

/-! An injective interpolation on a closed annulus suffices.
Intermediate values on radial segments keep the middle piece from
crossing either of its prescribed boundary curves. -/

open Metric
namespace RingFill

private def band (c : Plane) (s u : ℝ) := {x | s ≤ dist x c ∧ dist x c ≤ u}

private lemma band_compact (c : Plane) (s u : ℝ) : IsCompact (band c s u) :=
  (isCompact_closedBall c u).inter_left (isClosed_le (continuous_const (y := s)) (continuous_id.dist (continuous_const (y := c))))

variable {c : Plane} {s u : ℝ} {x : Plane}

private lemma radial_path (hs : 0 < s) (hx : x ∈ band c s u) :
    ∃ p : ℝ → Plane, Continuous p ∧ p (dist x c) = x ∧
      ∀ t ∈ Icc s u, dist (p t) c = t := by
  have hd : 0 < dist x c := hs.trans_le hx.1
  refine ⟨fun t => c + (t / dist x c) • (x-c), by fun_prop, ?_, ?_⟩
  · simp [hd.ne']
  · intro t ht
    have ht' := hs.trans_le ht.1
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']

private lemma ring_order (hs : 0 < s) (hsu : s < u) {q : Plane → ℝ}
    (hq : ContinuousOn q (band c s u)) (hl : ∀ y ∈ sphere c s, q y < u)
    (he : ∀ y ∈ band c s u, q y = u → dist y c = u)
    (hx : x ∈ band c s u) (hx' : dist x c < u) : q x < u := by
  obtain ⟨p,hp,px,h⟩ := radial_path hs hx
  have hm : MapsTo p (Icc s u) (band c s u) := by
    intro t ht
    change s ≤ dist (p t) c ∧ dist (p t) c ≤ u
    rwa [h t ht]
  have sub : Icc s (dist x c) ⊆ Icc s u := Icc_subset_Icc le_rfl hx'.le
  have h0 : q (p s) < u := hl _ (mem_sphere.mpr (h s ⟨le_rfl, hsu.le⟩))
  by_contra! h1
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hx.1
    ((hq.comp hp.continuousOn hm).mono sub)
    (show u ∈ Icc (q (p s)) (q (p (dist x c))) from ⟨h0.le, by rwa [px]⟩)
  have e := (h t (sub ht)).symm.trans (he _ (hm (sub ht)) ht')
  exact (ht.2.trans_lt hx').ne e

private lemma ring_order' (hs : 0 < s) (hsu : s < u) {q : Plane → ℝ}
    (hq : ContinuousOn q (band c s u)) (hl : ∀ y ∈ sphere c u, s < q y)
    (he : ∀ y ∈ band c s u, q y = s → dist y c = s)
    (hx : x ∈ band c s u) (hx' : s < dist x c) : s < q x := by
  obtain ⟨p,hp,px,h⟩ := radial_path hs hx
  have hm : MapsTo p (Icc s u) (band c s u) := by
    intro t ht
    change s ≤ dist (p t) c ∧ dist (p t) c ≤ u
    rwa [h t ht]
  have sub : Icc (dist x c) u ⊆ Icc s u := Icc_subset_Icc hx'.le le_rfl
  have h0 : s < q (p u) := hl _ (mem_sphere.mpr (h u ⟨hsu.le,le_rfl⟩))
  by_contra! h1
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hx.2
    ((hq.comp hp.continuousOn hm).mono sub)
    (show s ∈ Icc (q (p (dist x c))) (q (p u)) from ⟨by rwa [px],h0.le⟩)
  have e := (h t (sub ht)).symm.trans (he _ (hm (sub ht)) ht')
  exact (hx'.trans_le ht.1).ne e.symm

end RingFill

end

section

open Metric
namespace RingFill

private def glue (c : Plane) (s u : ℝ) (p : OpenPartialHomeomorph Plane Plane)
    (q : Plane → Plane) (x : Plane) : Plane :=
  if dist x c ≤ s then p x else if dist x c ≤ u then q x else x

private structure Good (c : Plane) (s u : ℝ) (p : OpenPartialHomeomorph Plane Plane)
    (q : Plane → Plane) : Prop where
  hs : 0 < s
  hu : s < u
  src : closedBall c s ⊆ p.source
  core : MapsTo p (closedBall c s) (ball c u)
  trg : MapsTo q (band c s u) p.target
  cont : ContinuousOn q (band c s u)
  inj : InjOn q (band c s u)
  inner : EqOn q p (sphere c s)
  outer : EqOn q id (sphere c u)

variable {c : Plane} {s u : ℝ} {p : OpenPartialHomeomorph Plane Plane} {q : Plane → Plane}

private lemma core_apply {x : Plane} (hx : dist x c ≤ s) : glue c s u p q x = p x :=
  if_pos hx

private lemma Good.middle (h : Good c s u p q) {x : Plane} (hx : x ∈ band c s u) :
    glue c s u p q x = q x := by
  by_cases he : dist x c ≤ s
  · exact (core_apply he).trans (h.inner (mem_sphere.mpr (he.antisymm hx.1))).symm
  simp only [glue,if_neg he,if_pos hx.2]

private lemma Good.fixed (h : Good c s u p q) : FixOff (ball c u) (glue c s u p q) := by
  intro x hx
  have hu := le_of_not_gt (mt mem_ball.mpr hx)
  rcases hu.eq_or_lt with he|he
  · exact (h.middle ⟨h.hu.le.trans hu,he.ge⟩).trans (h.outer (mem_sphere.mpr he.symm))
  simp only [glue,if_neg (h.hu.trans he).not_ge,if_neg he.not_ge]

private lemma Good.outside (h : Good c s u p q) {x : Plane} (hx : x ∈ band c s u) (hx' : s < dist x c) :
    s < dist (p.symm (q x)) c := by
  refine ring_order' (q := fun y => dist (p.symm (q y)) c) h.hs h.hu
    ((continuous_id.dist continuous_const).comp_continuousOn (p.continuousOn_symm.comp h.cont h.trg)) ?_ ?_ hx hx'
  · intro y hy
    have hb : y ∈ band c s u := ⟨h.hu.le.trans (mem_sphere.mp hy).ge,(mem_sphere.mp hy).le⟩
    by_contra! he
    have hm := mem_ball.mp (h.core (mem_closedBall.mpr he))
    rw [p.right_inv (h.trg hb),h.outer hy,id_eq,mem_sphere.mp hy] at hm
    exact (lt_irrefl u) hm
  intro y hy he
  have hb : p.symm (q y) ∈ band c s u := ⟨he.ge,he.le.trans h.hu.le⟩
  have he' := h.inj hb hy ((h.inner (mem_sphere.mpr he)).trans (p.right_inv (h.trg hy)))
  rwa [he'] at he

private lemma Good.inside (h : Good c s u p q) {x : Plane} (hx : x ∈ band c s u) (hx' : dist x c < u) :
    dist (q x) c < u := by
  refine ring_order (q := fun y => dist (q y) c) h.hs h.hu
    ((continuous_id.dist continuous_const).comp_continuousOn h.cont) ?_ ?_ hx hx'
  · intro y hy
    rw [h.inner hy]
    exact mem_ball.mp (h.core (mem_closedBall.mpr (mem_sphere.mp hy).le))
  intro y hy he
  have hb : q y ∈ band c s u := ⟨h.hu.le.trans he.ge,he.le⟩
  have he' : q y = y := h.inj hb hy (h.outer (mem_sphere.mpr he))
  rw [← he',he]

private lemma Good.maps (h : Good c s u p q) : MapsTo (glue c s u p q) (ball c u) (ball c u) := by
  intro x hx
  by_cases hi : dist x c ≤ s
  · rw [core_apply hi]
    exact h.core (mem_closedBall.mpr hi)
  have hb : x ∈ band c s u := ⟨(lt_of_not_ge hi).le,(mem_ball.mp hx).le⟩
  rw [h.middle hb]
  exact mem_ball.mpr (h.inside hb (mem_ball.mp hx))

private lemma Good.one_to_one (h : Good c s u p q) : Injective (glue c s u p q) := by
  intro x y e
  wlog hxy : dist x c ≤ dist y c generalizing x y
  · exact (this e.symm (le_of_not_ge hxy)).symm
  by_cases hy : y ∈ ball c u
  · have hx := hxy.trans (mem_ball.mp hy).le
    by_cases hys : dist y c ≤ s
    · rw [core_apply (hxy.trans hys), core_apply hys] at e
      exact p.injOn (h.src (mem_closedBall.mpr (hxy.trans hys))) (h.src (mem_closedBall.mpr hys)) e
    have hb : y ∈ band c s u := ⟨(lt_of_not_ge hys).le,(mem_ball.mp hy).le⟩
    rw [h.middle hb] at e
    by_cases hxs : dist x c ≤ s
    · rw [core_apply hxs] at e
      have ho := h.outside hb (lt_of_not_ge hys)
      rw [← e,p.left_inv (h.src (mem_closedBall.mpr hxs))] at ho
      exact (ho.not_ge hxs).elim
    have ha : x ∈ band c s u := ⟨(lt_of_not_ge hxs).le,hx⟩
    rw [h.middle ha] at e
    exact h.inj ha hb e
  rw [h.fixed y hy] at e
  by_cases hx : x ∈ ball c u
  · exact (hy (e ▸ h.maps hx)).elim
  exact (h.fixed x hx).symm.trans e

end RingFill

end

section

open Metric
namespace RingFill

private lemma uniform_range {a : ℝ} {J : Set ℝ} (hj : J ∈ 𝓝 a)
    {F : ℝ × Plane → Plane} {K V : Set Plane} (hk : IsCompact K) (hv : IsOpen V)
    (hc : ContinuousOn F (J ×ˢ K)) (ha : MapsTo (fun x => F (a,x)) K V) :
    ∀ᶠ t in 𝓝 a, MapsTo (fun x => F (t,x)) K V := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hj
  have cc := hc.mono (prod_mono hsub (Subset.refl K))
  have hb := cc.preimage_isClosed_of_isClosed (isClosed_closedBall.prod hk.isClosed) hv.isClosed_compl
  have hh : {a} ×ˢ K ⊆ ((closedBall a ε ×ˢ K) ∩ F ⁻¹' Vᶜ)ᶜ := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩ he
    obtain rfl : t = a := ht
    exact he.2 (ha hx)
  obtain ⟨U,W,ho,_,hu,hw,he⟩ := generalized_tube_lemma isCompact_singleton hk hb.isOpen_compl hh
  filter_upwards [ho.mem_nhds (hu (mem_singleton a)), closedBall_mem_nhds a hε] with t ht ht'
  intro x hx
  by_contra hn
  exact @he (t,x) ⟨ht,hw hx⟩ ⟨⟨ht',hx⟩,hn⟩

private lemma clamp {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 a, P t) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ t, P (σ t)) ∧ ∀ᶠ t in 𝓝 a, σ t = t := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  let σ := fun t => max (a-ε) (min (a+ε) t)
  refine ⟨σ,by unfold σ; fun_prop,fun t => hsub (mem_closedBall.mpr ?_),?_⟩
  · rw [Real.dist_eq,abs_le]
    have hu : σ t ≤ a+ε := max_le (by linarith) (min_le_left _ _)
    have hl : a-ε ≤ σ t := le_max_left _ _
    constructor <;> linarith
  · filter_upwards [closedBall_mem_nhds a hε] with t ht
    rw [mem_closedBall,Real.dist_eq,abs_le] at ht
    unfold σ
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma continuous_glue {c : Plane} {s u : ℝ} {p : ℝ → OpenPartialHomeomorph Plane Plane}
    {q : ℝ × Plane → Plane} (hp : ContinuousOn (fun z : ℝ × Plane => p z.1 z.2)
      (univ ×ˢ closedBall c s)) (hq : ContinuousOn q (univ ×ˢ band c s u))
    (hg : ∀ t, Good c s u (p t) (fun x => q (t,x))) :
    Continuous (fun z : ℝ × Plane => glue c s u (p z.1) (fun x => q (z.1,x)) z.2) := by
  let F := fun z : ℝ × Plane => glue c s u (p z.1) (fun x => q (z.1,x)) z.2
  have hd : Continuous (fun z : ℝ × Plane => dist z.2 c) := continuous_snd.dist continuous_const
  have ci : ContinuousOn F (univ ×ˢ closedBall c s) :=
    hp.congr (fun _ hx => core_apply (mem_closedBall.mp hx.2))
  have cm : ContinuousOn F (univ ×ˢ band c s u) :=
    hq.congr (fun z hz => (hg z.1).middle hz.2)
  have co : ContinuousOn F {z | u ≤ dist z.2 c} :=
    continuous_snd.continuousOn.congr (fun z hz => (hg z.1).fixed _ (mt mem_ball.mp (not_lt.mpr hz)))
  have hi : IsClosed ((univ : Set ℝ) ×ˢ closedBall c s) := isClosed_univ.prod isClosed_closedBall
  have hm : IsClosed ((univ : Set ℝ) ×ˢ band c s u) := isClosed_univ.prod (band_compact c s u).isClosed
  rw [← continuousOn_univ]
  refine ((ci.union_of_isClosed cm hi hm).union_of_isClosed co (hi.union hm)
    (isClosed_le continuous_const hd)).mono ?_
  intro z _
  rcases le_total (dist z.2 c) s with h|h
  · exact .inl (.inl ⟨mem_univ _, mem_closedBall.mpr h⟩)
  rcases le_total (dist z.2 c) u with k|k
  · exact .inl (.inr ⟨mem_univ _,h,k⟩)
  exact .inr k

end RingFill

end

section

open Metric
namespace RingFill

private lemma bridge {c : Plane} {s u r a : ℝ} {I J : Set ℝ}
    (hs : 0 < s) (hu : s < u) (hr : u < r) (hi : I ∈ 𝓝 a) (hj : J ∈ 𝓝 a)
    (p : ℝ → OpenPartialHomeomorph Plane Plane) (q : ℝ × Plane → Plane)
    (hp : ∀ t ∈ I, closedBall c r ⊆ (p t).source ∩ (p t).target)
    (cp : ContinuousOn (fun z : ℝ × Plane => p z.1 z.2) (I ×ˢ closedBall c r))
    (pa : ∀ x ∈ closedBall c r, p a x = x)
    (cq : ContinuousOn q (J ×ˢ band c s u))
    (qa : ∀ x ∈ band c s u, q (a,x) = x)
    (hq : ∀ t ∈ J, InjOn (fun x => q (t,x)) (band c s u) ∧
      EqOn (fun x => q (t,x)) (p t) (sphere c s) ∧ EqOn (fun x => q (t,x)) id (sphere c u)) :
    ∃ B : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => B z.1 z.2) ∧ B a = 1 ∧
      (∀ t, FixOff (ball c u) (B t)) ∧ ∀ᶠ t in 𝓝 a, ∀ x, B t x = glue c s u (p t) (fun y => q (t,y)) x := by
  have sub : closedBall c s ⊆ closedBall c r := closedBall_subset_closedBall (hu.trans hr).le
  have pe := uniform_range hi (isCompact_closedBall c s) (show IsOpen (ball c u) from isOpen_ball)
    (cp.mono (prod_mono (Subset.refl I) sub)) (by
      intro x hx
      change p a x ∈ ball c u
      rw [pa x (sub hx)]
      exact closedBall_subset_ball hu hx)
  have qe := uniform_range hj (band_compact c s u) (show IsOpen (ball c r) from isOpen_ball) cq (by
    intro x hx
    change q (a,x) ∈ ball c r
    rw [qa x hx]
    exact mem_ball.mpr (hx.2.trans_lt hr))
  have ready : ∀ᶠ t in 𝓝 a, t ∈ I ∧ t ∈ J ∧ Good c s u (p t) (fun x => q (t,x)) := by
    filter_upwards [hi,hj,pe,qe] with t ti tj ht ht'
    exact ⟨ti,tj,hs,hu,fun _ hx => (hp t ti (sub hx)).1, ht,
      fun _ hx => (hp t ti (ball_subset_closedBall (ht' hx))).2,
      cq.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨tj,hx⟩),
      (hq t tj).1,(hq t tj).2.1,(hq t tj).2.2⟩
  obtain ⟨σ,cs,sg,se⟩ := clamp ready
  let F := fun z : ℝ × Plane => glue c s u (p (σ z.1)) (fun x => q (σ z.1,x)) z.2
  have cm : Continuous (fun z : ℝ × Plane => (σ z.1,z.2)) :=
    (cs.comp continuous_fst).prodMk continuous_snd
  have cf : Continuous F := continuous_glue (p := fun t => p (σ t))
    (q := fun z => q (σ z.1,z.2))
    (cp.comp cm.continuousOn (fun z hz => ⟨(sg z.1).1,sub hz.2⟩))
    (cq.comp cm.continuousOn (fun z hz => ⟨(sg z.1).2.1,hz.2⟩)) (fun t => (sg t).2.2)
  have fo (t) : FixOff (ball c u) (fun x => F (t,x)) := (sg t).2.2.fixed
  have fb (t) : Bijective (fun x => F (t,x)) :=
    ⟨(sg t).2.2.one_to_one, plane_onto (cf.comp (continuous_const.prodMk continuous_id)) (fo t)⟩
  obtain ⟨B,he,_⟩ := compact_inverse cf fb (isCompact_closedBall c u)
    (fun t => (fo t).mono ball_subset_closedBall)
  have hb : (fun z : ℝ × Plane => B z.1 z.2) = F := funext (fun z => he z.1 z.2)
  have be : ∀ᶠ t in 𝓝 a, ∀ x, B t x = glue c s u (p t) (fun y => q (t,y)) x := by
    filter_upwards [se] with t ht
    intro x
    rw [he]
    unfold F
    rw [ht]
  refine ⟨B, hb.symm ▸ cf, ?_, fun t x hx => (he t x).trans (fo t x hx),be⟩
  apply Homeomorph.ext
  intro x
  rw [be.self_of_nhds x]
  change glue c s u (p a) (fun y => q (a,y)) x = x
  unfold glue
  split_ifs with h k
  · exact pa x (sub (mem_closedBall.mpr h))
  · exact qa x ⟨(lt_of_not_ge h).le,k⟩
  rfl

end RingFill

end

end Turn41610

namespace OMA.R_mo_41610_c2_R1

open Metric

/-!
## The remaining planar topology

Both statements below follow informally from the deformation theorem
of Edwards and Kirby, Annals of Mathematics 93 (1971), Theorem 5.1.
See also Yagasaki, arXiv 1203.4028, Theorem 2.1. Here is the application,
so that the precise gap between the mathematical and formal arguments
is explicit.

Write s and u for the radii of the inner and outer circles. In the
notation of the deformation theorem, take the manifold to be the
plane, U the closed disk of radius r and C the circle of radius u.
Take K to be a closed annular neighborhood of C strictly between radii
s and r. Restrict the input maps to U. They are embeddings, and joint
continuity on the product with the compact disk gives continuity of
this path in the compact-open topology. The path passes through the
inclusion and hence lies in the deformation neighborhood for all
parameters sufficiently close to a.

The endpoint of the deformation gives embeddings equal to the identity
on C, unchanged off K, and still equal to the inclusion at parameter a.
Restrict them to the closed annulus of radii s and u to get Q. In the
second application choose the closed set D to be the finite union of
the protected closed disks of radius 2d and its closed neighborhood to
be the union with radii enlarged to 3d. The input fixes this neighborhood
near a, so the relative clause keeps D fixed. The construction above
proves that no control of the images or of the inverses of Q needs to
be included in either hypothesis.
-/

/-- Annular interpolation for a path of local homeomorphisms of the
plane. Only the two boundary values are prescribed. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∀ (c : E) (r : ℝ), 0 < r → ∀ (a : ℝ) (I : Set ℝ), IsOpen I → a ∈ I →
    ∀ P : ℝ → OpenPartialHomeomorph E E,
      (∀ t ∈ I, closedBall c r ⊆ (P t).source ∩ (P t).target) →
      ContinuousOn (fun z : ℝ × E => P z.1 z.2) (I ×ˢ closedBall c r) →
      ContinuousOn (fun z : ℝ × E => (P z.1).symm z.2) (I ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, P a x = x) →
      let s := 3*r/4
      let u := 7*r/8
      let A := {x : E | s ≤ dist x c ∧ dist x c ≤ u}
      ∃ J ∈ 𝓝 a, ∃ Q : ℝ × E → E, ContinuousOn Q (J ×ˢ A) ∧
        (∀ x ∈ A, Q (a,x) = x) ∧
        ∀ t ∈ J, InjOn (fun x => Q (t,x)) A ∧
          EqOn (fun x => Q (t,x)) (P t) (sphere c s) ∧ EqOn (fun x => Q (t,x)) id (sphere c u)

/-- Interpolation on a thin annulus for a path of global homeomorphisms.
Keep finitely many round patches fixed along the middle circle. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∀ (c : E) (r d : ℝ), 0 < d → d < r/32 →
    ∀ S : Finset E, (∀ y ∈ S, y ∈ sphere c (5*r/8)) →
    ∀ (a : ℝ) (P : ℝ → E ≃ₜ E), Continuous (fun z : ℝ × E => P z.1 z.2) → P a = 1 →
      (∀ t, EqOn (P t) id (ball c r)ᶜ) →
      (∀ᶠ t in 𝓝 a, ∀ y ∈ S, EqOn (P t) id (ball y (4*d))) →
      let s := 5*r/8-d
      let u := 5*r/8+d
      let A := {x : E | s ≤ dist x c ∧ dist x c ≤ u}
      ∃ J ∈ 𝓝 a, ∃ Q : ℝ × E → E, ContinuousOn Q (J ×ˢ A) ∧
        (∀ x ∈ A, Q (a,x) = x) ∧
        ∀ t ∈ J, InjOn (fun x => Q (t,x)) A ∧
          EqOn (fun x => Q (t,x)) (P t) (sphere c s) ∧ EqOn (fun x => Q (t,x)) id (sphere c u) ∧
          ∀ y ∈ S, EqOn (fun x => Q (t,x)) id (A ∩ ball y (2*d))

section

open Turn41610 Turn41610.RingFill

private lemma extend_path (h : H1) :
  ∀ (c : Plane) (r : ℝ), 0 < r → ∀ (a : ℝ) (I : Set ℝ), IsOpen I → a ∈ I →
    ∀ P : ℝ → OpenPartialHomeomorph Plane Plane,
      (∀ t ∈ I, closedBall c r ⊆ (P t).source ∩ (P t).target) →
      ContinuousOn (fun z : ℝ × Plane => P z.1 z.2) (I ×ˢ closedBall c r) →
      ContinuousOn (fun z : ℝ × Plane => (P z.1).symm z.2) (I ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, P a x = x) →
      ∃ B : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => B z.1 z.2) ∧ B a = 1 ∧
        (∀ t, EqOn (B t) id (ball c r)ᶜ) ∧
        ∀ᶠ t in 𝓝 a, EqOn (B t) (P t) (ball c (3*r/4)) := by
  intro c r hr a I hi ha P hp cp ci pa
  obtain ⟨J,hj,Q,cq,qa,hq⟩ := h c r hr a I hi ha P hp cp ci pa
  obtain ⟨B,cb,ba,bo,be⟩ := bridge (c := c) (s := 3*r/4) (u := 7*r/8) (r := r)
    (by linarith) (by linarith) (by linarith) (hi.mem_nhds ha) hj P Q hp cp pa cq qa hq
  refine ⟨B,cb,ba,fun t x hx => bo t x (fun he => hx (ball_subset_ball (by linarith : 7*r/8 ≤ r) he)),?_⟩
  filter_upwards [be] with t ht
  intro x hx
  exact (ht x).trans (core_apply (mem_ball.mp hx).le)

private lemma cut_path (h : H2) :
  ∀ (c : Plane) (r d : ℝ), 0 < d → d < r/32 →
    ∀ S : Finset Plane, (∀ y ∈ S, y ∈ sphere c (5*r/8)) →
    ∀ (a : ℝ) (P : ℝ → Plane ≃ₜ Plane), Continuous (fun z : ℝ × Plane => P z.1 z.2) → P a = 1 →
      (∀ t, EqOn (P t) id (ball c r)ᶜ) →
      (∀ᶠ t in 𝓝 a, ∀ y ∈ S, EqOn (P t) id (ball y (4*d))) →
      ∃ B : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => B z.1 z.2) ∧ B a = 1 ∧
        (∀ t, EqOn (B t) id (ball c (5*r/8+d))ᶜ) ∧
        ∀ᶠ t in 𝓝 a, EqOn (B t) (P t) (ball c (5*r/8-d)) ∧
          ∀ y ∈ S, EqOn (B t) id (ball y (2*d)) := by
  intro c r d hd hdr S hs a P cp pa po pe
  obtain ⟨J,hj,Q,cq,qa,hq⟩ := h c r d hd hdr S hs a P cp pa po pe
  obtain ⟨B,cb,ba,bo,be⟩ := bridge (c := c) (s := 5*r/8-d) (u := 5*r/8+d) (r := r)
    (by linarith) (by linarith) (by linarith) univ_mem hj
    (fun t => (P t).toOpenPartialHomeomorph) Q (fun _ _ _ _ => ⟨mem_univ _,mem_univ _⟩)
    cp.continuousOn (by intro x _; rw [pa]; rfl) cq qa
    (fun t ht => ⟨(hq t ht).1,(hq t ht).2.1,(hq t ht).2.2.1⟩)
  refine ⟨B,cb,ba,fun t _ hx => bo t _ hx,?_⟩
  filter_upwards [be,pe,hj] with t ht hfix tj
  constructor
  · intro x hx
    exact (ht x).trans (core_apply (mem_ball.mp hx).le)
  intro y hy x hx
  rw [ht x]
  unfold glue
  split_ifs with hi ho
  · exact hfix y hy (ball_subset_ball (by linarith : 2*d ≤ 4*d) hx)
  · exact (hq t tj).2.2.2 y hy ⟨⟨(lt_of_not_ge hi).le,ho⟩,hx⟩
  rfl

private lemma local_extension (h1 : H1) (h2 : H2) : Turn41610.DiskIsotopy := by
  intro c r hr F V hf hv hsub a I hi ha G gd cg ci g0 gf
  obtain ⟨P,cp,pa,po,pe⟩ := extend_path h1 c r hr a I hi ha G gd cg ci g0
  obtain ⟨d,S,hd,hdr,hs,ho,hcover⟩ := Turn41610.circle_cover (c := c) hr hf hv hsub
  have hp : ∀ᶠ t in 𝓝 a, EqOn (P t) id (ball c (3*r/4) ∩ V) := by
    filter_upwards [pe, hi.mem_nhds ha] with t he ht
    intro x hx
    exact (he hx.1).trans (gf t ht ⟨ball_subset_ball (by linarith : 3*r/4 ≤ r) hx.1, hx.2⟩)
  obtain ⟨B,cb,ba,bo,be⟩ := cut_path h2 c r d hd hdr S hs a P cp pa po
    (hp.mono (fun _ h y hy => h.mono (ho y hy)))
  refine ⟨B,cb,ba,fun t x hx => bo t (fun h => hx (ball_subset_ball
    (by linarith : 5*r/8+d ≤ r) h)),?_⟩
  filter_upwards [pe,be,hp] with t he ht hfix
  constructor
  · intro x hx
    exact (ht.1 (ball_subset_ball (by linarith : r/2 ≤ 5*r/8-d) hx)).trans
      (he (ball_subset_ball (by linarith : r/2 ≤ 3*r/4) hx))
  · intro x hx
    by_cases h : x ∈ ball c (5*r/8-d)
    · exact (ht.1 h).trans (hfix ⟨ball_subset_ball (by linarith : 5*r/8-d ≤ 3*r/4) h, hsub hx⟩)
    by_cases h' : x ∈ ball c (5*r/8+d)
    · obtain ⟨y,hy,hxy⟩ := hcover x hx (abs_le.mpr (by
        have hh := le_of_not_gt (mt mem_ball.mpr h)
        constructor <;> linarith [mem_ball.mp h']))
      exact ht.2 y hy hxy
    exact bo t h'

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_41610_c2.main := by
  intro h1 h2
  apply Turn41610.from_surface
  exact Turn41610.regularize_from_disks (local_extension h1 h2)

end OMA.R_mo_41610_c2_R1

