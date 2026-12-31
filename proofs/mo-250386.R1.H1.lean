import OMAReductions.R_mo_250386_R1

-- Credit: @bigdegenenergy
section
open scoped Manifold ContDiff Topology
open OMA.S_mo_250386 Filter Function

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {f g : M → M} {x : M}

private noncomputable def jac (a b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (f : M → M) (x : M) : ℝ :=
  (fderiv ℝ (b ∘ f ∘ a.symm) (a x)).det

private theorem coords_smooth (A : OrientedAtlas n M) (ha : a ∈ A.charts) (hb : b ∈ A.charts)
    (hx : x ∈ a.source) (hy : f x ∈ b.source) (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x) :
    ContDiffAt ℝ ∞ (b ∘ f ∘ a.symm) (a x) := by
  simpa [contDiffWithinAt_univ] using ((contMDiffAt_iff_of_mem_maximalAtlas (A.2 a ha) (A.2 b hb) hx hy).1 hf).2

private theorem jac_comp (A : OrientedAtlas n M) (ha : a ∈ A.charts) (hb : b ∈ A.charts)
    (hc : c ∈ A.charts) (hx : x ∈ a.source) (hy : f x ∈ b.source) (hz : g (f x) ∈ c.source)
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x) (hg : ContMDiffAt (𝓡 n) (𝓡 n) ∞ g (f x)) :
    jac a c (g ∘ f) x = jac b c g (f x) * jac a b f x := by
  have hp : (b ∘ f ∘ a.symm) (a x) = b (f x) := by simp [a.left_inv hx]
  have h₁ := (coords_smooth A ha hb hx hy hf).differentiableAt (by simp)
  have h₂ := (coords_smooth A hb hc hy hz hg).differentiableAt (by simp)
  rw [← hp] at h₂
  have germ : (c ∘ g ∘ b.symm) ∘ (b ∘ f ∘ a.symm) =ᶠ[𝓝 (a x)] c ∘ (g ∘ f) ∘ a.symm := by
    filter_upwards [(hf.continuousAt.tendsto.comp (a.tendsto_symm hx)) (b.open_source.mem_nhds hy)]
      with z (hz : f (a.symm z) ∈ b.source)
    simp [b.left_inv hz]
  rw [jac, ← germ.fderiv_eq, fderiv_comp _ h₂ h₁, hp]
  exact LinearMap.det_comp _ _

private theorem sign_in_chart (A : OrientedAtlas n M) (ha : a ∈ A.charts) (hb : b ∈ A.charts)
    (hx : x ∈ a.source) (hy : f x ∈ b.source) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) :
    localSign n M A f x = SignType.sign (jac a b f x) := by
  have H : ∀ c ∈ A.charts, ∀ d ∈ A.charts, x ∈ c.source → f x ∈ d.source →
      SignType.sign (jac c d f x) = SignType.sign (jac a b f x) := by
    intro c hc d hd hx' hy'
    have H₁ := jac_comp A hc ha hb hx' hx hy contMDiffAt_id hf.contMDiffAt
    have H₂ := jac_comp A hc hb hd hx' hy hy' hf.contMDiffAt contMDiffAt_id
    have p : 0 < jac b d id (f x) := A.4 b hb d hd _ ⟨hy, hy'⟩
    have q : 0 < jac c a id x := A.4 c hc a ha _ ⟨hx', hx⟩
    simp only [id, comp_id, id_comp] at H₁ H₂
    simp [H₂, H₁, sign_mul, sign_pos p, sign_pos q]
  have hp : HasPositiveJacobian n M A f x ↔ 0 < jac a b f x :=
    ⟨fun ⟨c, hc, d, hd, hx', hy', h⟩ => sign_eq_one_iff.1 ((H c hc d hd hx' hy').symm.trans (sign_pos h)),
      fun h => ⟨a, ha, b, hb, hx, hy, h⟩⟩
  have hn : HasNegativeJacobian n M A f x ↔ jac a b f x < 0 :=
    ⟨fun ⟨c, hc, d, hd, hx', hy', h⟩ => sign_eq_neg_one_iff.1 ((H c hc d hd hx' hy').symm.trans (sign_neg h)),
      fun h => ⟨a, ha, b, hb, hx, hy, h⟩⟩
  simp only [localSign, hp, hn, sign_apply]
  split_ifs <;> rfl

private theorem sign_constant [PreconnectedSpace M] (A : OrientedAtlas n M)
    (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hreg : ∀ x, ∃ g : M → M, g (f x) = x ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ g (f x) ∧ f ∘ g = id) :
    (∀ x, IsRegularPoint n M A f x ∧ |localSign n M A f x| = 1) ∧
      ∀ x y, localSign n M A f x = localSign n M A f y := by
  have H (x : M) : ∃ a ∈ A.charts, ∃ b ∈ A.charts, x ∈ a.source ∧ f x ∈ b.source ∧
      jac a b f x ≠ 0 := by
    obtain ⟨a, ha, hx⟩ := A.3 x
    obtain ⟨b, hb, hy⟩ := A.3 (f x)
    obtain ⟨g, hgx, hg, hi⟩ := hreg x
    refine ⟨a, ha, b, hb, hx, hy, fun h => ?_⟩
    have hh := jac_comp A hb ha hb (f := g) (g := f) hy (by rwa [hgx]) (by rwa [hgx]) hg
      hf.contMDiffAt
    rw [hi, hgx, h, zero_mul] at hh
    exact (show 0 < jac b b id (f x) from A.4 b hb b hb _ ⟨hy, hy⟩).ne' hh
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · obtain ⟨a, ha, b, hb, hx, hy, h⟩ := H x
    rw [sign_in_chart A ha hb hx hy hf]
    rcases h.lt_or_gt with h | h
    · exact ⟨.inr ⟨a, ha, b, hb, hx, hy, h⟩, by simp [sign_neg h]⟩
    · exact ⟨.inl ⟨a, ha, b, hb, hx, hy, h⟩, by simp [sign_pos h]⟩
  · refine IsLocallyConstant.apply_eq_of_preconnectedSpace
      ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_) x y
    obtain ⟨a, ha, b, hb, hx, hy, h⟩ := H x
    have hc : ContinuousAt (jac a b f) x :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        ((coords_smooth A ha hb hx hy hf.contMDiffAt).continuousAt_fderiv (by simp))).comp
          (a.continuousAt hx)
    have hs := (continuousAt_sign_of_ne_zero h).comp hc
    rw [ContinuousAt, nhds_discrete SignType, tendsto_pure] at hs
    filter_upwards [a.open_source.mem_nhds hx,
      hf.continuous.continuousAt (b.open_source.mem_nhds hy), hs] with z hz hw he
    rw [sign_in_chart A ha hb hz hw hf, sign_in_chart A ha hb hx hy hf]
    exact congrArg _ he

private noncomputable def rootAt (z w : Circle) : Circle :=
  z * Circle.exp (Complex.arg ((w / z ^ 2 : Circle) : ℂ) / 2)

private theorem rootAt_sq (z w : Circle) : rootAt z w ^ 2 = w := by
  rw [rootAt, mul_pow, sq (Circle.exp _), ← Circle.exp_add, add_halves, Circle.exp_arg,
    mul_div_cancel]

private theorem rootAt_smooth (z : Circle) : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (rootAt z) (z ^ 2) := by
  have := finrank_real_complex_fact'
  have harg : ContDiffAt ℝ ∞ (fun w : ℂ => w.arg / 2) 1 := by
    simpa [Complex.log_im, comp_def] using (Complex.imCLM.contDiff.contDiffAt.comp (1 : ℂ)
      ((Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ)).div_const 2
  have hd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => ((w / z ^ 2 : Circle) : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (contMDiff_id.div contMDiff_const)
  exact contMDiffAt_const.mul (contMDiff_circleExp.contMDiffAt.comp _
    (harg.contMDiffAt.comp_of_eq hd.contMDiffAt (by simp)))

theorem OMA.solution : OMA.R_mo_250386_R1.H1 := by
  intro n M _ _ _ _ _ _ _ A ⟨k, N, _, _, _, ⟨e⟩⟩
  have hfst : ContMDiff ((𝓡 1).prod (𝓡 k)) (𝓡 1) ∞ (Prod.fst : Circle × N → Circle) :=
    contMDiff_fst
  refine ⟨fun h => ?_, ?_⟩
  · have he : ContMDiff ((𝓡 1).prod (𝓡 n)) _ ∞ fun p : Circle × M => e p.2 :=
      e.contMDiff.comp contMDiff_snd
    obtain ⟨x⟩ : Nonempty M := inferInstance
    have := congrArg (fun y => (e y).1) <| h (fun p => e.symm (p.1 * (e p.2).1, (e p.2).2))
      (e.symm.contMDiff.comp ((contMDiff_fst.mul he.fst).prodMk he.snd)) (by simp)
      (by simp [mul_assoc]) (-1) x
    exact Circle.neg_ne_self (e x).1 (by simpa using this)
  · classical
    let f : M → M := fun x => e.symm ((e x).1 ^ 2, (e x).2)
    have hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f :=
      e.symm.contMDiff.comp (((hfst.pow 2).prodMk contMDiff_snd).comp e.contMDiff)
    have hreg (x : M) : ∃ g : M → M, g (f x) = x ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ g (f x) ∧
        f ∘ g = id := by
      refine ⟨fun y => e.symm (rootAt (e x).1 (e y).1, (e y).2), by simp [f, rootAt], ?_,
        funext fun y => by simp [f, rootAt_sq]⟩
      have hG : ContMDiffAt ((𝓡 1).prod (𝓡 k)) ((𝓡 1).prod (𝓡 k)) ∞
          (fun p : Circle × N => (rootAt (e x).1 p.1, p.2)) ((e x).1 ^ 2, (e x).2) :=
        ((rootAt_smooth (e x).1).comp ((e x).1 ^ 2, (e x).2) hfst.contMDiffAt).prodMk
          contMDiffAt_snd
      exact e.symm.contMDiff.contMDiffAt.comp (f x)
        (hG.comp_of_eq e.contMDiff.contMDiffAt (by simp [f]))
    obtain ⟨hr, hc⟩ := sign_constant A hf hreg
    obtain ⟨x₀⟩ : Nonempty M := inferInstance
    refine ⟨f, localSign n M A f x₀ * 2, ⟨hf, ⟨x₀, fun x _ => (hr x).1⟩, fun y _ => ?_⟩,
      by rw [abs_mul, (hr x₀).2]; rfl⟩
    obtain ⟨⟨w, m⟩, rfl⟩ := e.symm.surjective y
    obtain ⟨r, rfl⟩ : ∃ r : Circle, r ^ 2 = w := ⟨rootAt 1 w, rootAt_sq _ _⟩
    have huv : e.symm (r, m) ≠ e.symm (-r, m) :=
      e.symm.injective.ne (by simp [(Circle.neg_ne_self r).symm])
    refine ⟨{e.symm (r, m), e.symm (-r, m)}, fun x => ?_,
      by rw [Finset.sum_pair huv, hc _ x₀, hc (e.symm _) x₀, mul_two]⟩
    obtain ⟨⟨z, q⟩, rfl⟩ := e.symm.surjective x
    simp [f, ← Circle.coe_inj, sq_eq_sq_iff_eq_or_eq_neg, or_and_right]

end
