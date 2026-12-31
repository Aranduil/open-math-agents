import OMAStatements.S_mo_445563

section

open Set Filter MeasureTheory OMA.S_mo_445563
open scoped Topology InnerProductSpace unitInterval Manifold

theorem deficit (t m : ℝ) :
    energy t (shift t) + (m - shift t)^2 / 2 ≤ energy t m := by
  unfold energy shift
  split_ifs with h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (max m 0)]
  · have ht : 0 ≤ t := by linarith
    rw [max_eq_left (by linarith : 0 ≤ t / 2)]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left m 0) ht, sq_nonneg (max m 0 - t / 2)]

theorem shift_not_differentiable : ¬ DifferentiableAt ℝ shift 0 := fun hd => by
  refine not_differentiableAt_abs_zero
    (((differentiableAt_id.const_mul 3).sub (hd.const_mul 4)).congr_of_eventuallyEq (.of_forall fun t => ?_))
  unfold shift
  dsimp
  split_ifs with h
  · rw [abs_of_nonpos h]; ring
  · rw [abs_of_pos (not_le.1 h)]; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem loss_iff (u e : H) (he : ‖e‖ = 1) (t : ℝ) (S : Set H) (hS : u + shift t • e ∈ S) (x : H) :
    (∀ y ∈ S, loss u e t x ≤ loss u e t y) ↔ x = u + shift t • e := by
  have key (y : H) : loss u e t (u + shift t • e) + ‖y - (u + shift t • e)‖^2 / 2 ≤ loss u e t y := by
    have h := deficit t ⟪e, y - u⟫_ℝ
    rw [← sub_sub, norm_sub_sq_real (y - u)]
    simp [loss, meanShift, energy, real_inner_smul_right, real_inner_comm e, norm_smul, he] at *
    linarith
  refine ⟨fun h => ?_, fun h y _ => h ▸ le_trans (le_add_of_nonneg_right (by positivity)) (key y)⟩
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  nlinarith [h _ hS, key x, sq_nonneg ‖x - (u + shift t • e)‖]

theorem loss_strong (u e : H) (t : ℝ) (S : Set H) (hS : Convex ℝ S) :
    StrongConvexOn S 1 (loss u e t) := by
  refine strongConvexOn_iff_convex.2 ⟨hS, fun x _ y _ a b ha hb hab => ?_⟩
  have hm : meanShift u e (a • x + b • y) = a * meanShift u e x + b * meanShift u e y := by
    simp only [meanShift, inner_sub_right, inner_add_right, real_inner_smul_right]
    linear_combination ⟪e,u⟫_ℝ * hab
  have hj := (((convexOn_id (𝕜 := ℝ) convex_univ).sup (convexOn_const 0 convex_univ)).pow
    (fun _ _ => le_max_right _ _) 2).2 (mem_univ (meanShift u e x)) (mem_univ (meanShift u e y)) ha hb hab
  simp at hj
  simp only [loss, hm, norm_sub_sq_real, inner_add_left, real_inner_smul_left, smul_eq_mul]
  nlinarith only [hj, congrArg (fun k : ℝ => k * ‖u‖^2) hab]

theorem loss_C1 (u e : H) : ContDiff ℝ 1 (fun v : ℝ × H => loss u e v.1 v.2) := by
  have hd (z : ℝ) : HasDerivAt (fun x : ℝ => (max x 0)^2) (2 * max z 0) z := by
    have h : (fun y => max y 0 ^ 2 - 2 * max z 0 * (y - z) - max z 0 ^ 2) =O[𝓝 z] fun y => ‖y - z‖ ^ 2 :=
      .of_bound 1 <| .of_forall fun y => by
        rw [one_mul, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_le]
        rcases le_total y 0 with hy | hy <;> rcases le_total z 0 with hz | hz <;>
          simp only [max_eq_left, max_eq_right, hy, hz] <;> constructor <;> nlinarith
    exact ((((h.hasFDerivAt one_lt_two).hasDerivAt.add
      (((hasDerivAt_id z).sub_const z).const_mul (2 * max z 0))).add_const (max z 0 ^ 2)).congr_deriv
      (by simp)).congr_of_eventuallyEq (.of_forall fun y => by simp; ring)
  have hs : ContDiff ℝ 1 (fun x : ℝ => (max x 0)^2) := by
    refine contDiff_one_iff_deriv.2 ⟨fun z => (hd z).differentiableAt, ?_⟩
    rw [funext fun z => (hd z).deriv]
    fun_prop
  have h : ContDiff ℝ 1 (fun v : ℝ × H => v.2-u) := contDiff_snd.sub contDiff_const
  have hm : ContDiff ℝ 1 (fun v : ℝ × H => meanShift u e v.2) := contDiff_const.inner ℝ h
  exact (((h.norm_sq ℝ).add (hs.comp hm)).div_const 2).sub (contDiff_fst.mul hm)

theorem quantiles_convex : Convex ℝ quantiles := by
  rintro x ⟨f,hf,hx⟩ y ⟨g,hg,hy⟩ a b ha hb _
  refine ⟨_, ((monotone_mul_left_of_nonneg ha).comp_monotoneOn hf).add
    ((monotone_mul_left_of_nonneg hb).comp_monotoneOn hg), ?_⟩
  filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x,
    Lp.coeFn_smul b y, hx, hy] with i h hs ht hu hv
  simp only [h, hs, ht, hu, hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]

theorem translate_density (s : ℝ) : uniformQ + s • oneQ ∈ densityQuantiles := by
  have h : ⇑(uniformQ + s • oneQ) =ᵐ[volume] fun z : I => (z : ℝ) + s := by
    filter_upwards [Lp.coeFn_add uniformQ (s • oneQ), Lp.coeFn_smul s oneQ,
      show uniformQ =ᵐ[volume] fun z : I => (z : ℝ) from MemLp.coeFn_toLp _,
      show oneQ =ᵐ[volume] fun _ => (1:ℝ) from Lp.coeFn_const ..] with z h hs hu he
    simp only [h, hs, hu, he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  refine ⟨⟨_, fun i _ j _ hij => add_le_add_left (show (i : ℝ) ≤ j from hij) s, h⟩, ?_⟩
  rw [law, Measure.map_congr h]
  exact ((measurePreserving_add_right volume s).quasiMeasurePreserving.comp
    (unitInterval.measurePreserving_coe.quasiMeasurePreserving.mono_right
      Measure.restrict_le_self.absolutelyContinuous)).absolutelyContinuous

theorem norm_oneQ : ‖oneQ‖ = 1 := by simp [oneQ, Lp.norm_const]

theorem OMA.solution : type_of% @OMA.S_mo_445563.main := by
  refine ⟨?_, fun hG hJ hzero => by simpa [hzero] using hG.clm_apply hJ,
    fun B hB => ⟨hB.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv,
      by ext; exact hB.continuousLinearEquivOfBilin_apply _ _⟩,
    ?_, loss_C1 _ _, fun t => loss_strong _ _ t _ quantiles_convex,
    fun t r hr {x y} hx hy z h₀ h₁ => ?_,
    fun t => translate_density _, fun t x _ => loss_iff _ _ norm_oneQ t _ (translate_density _) x,
    fun hd => shift_not_differentiable <| by
      simpa [optimal, real_inner_smul_left, norm_oneQ] using (hd.sub_const uniformQ).inner ℝ (differentiableAt_const oneQ),
    fun ⟨v, h⟩ => shift_not_differentiable (hasDerivAt_iff_tendsto_slope.2 (h.congr fun t => ?_)).differentiableAt⟩
  · intro P E M N _ _ _ _ _ _ _ _ _ _ F best a hbest hpath hsmooth hf J hJ hinv
    set p := chartAt P a
    set c := chartAt E (best a)
    have ha : a ∈ p.source := mem_chart_source _ _
    have hx : best a ∈ c.source := mem_chart_source _ _
    have hS : HasStrictFDerivAt (station p c F) J (p a, c (best a)) := by
      rw [hJ]
      refine (ContDiffAt.fderiv (n := 2) (f := fun (w : P × E) y => F (p.symm w.1) (c.symm y)) (g := Prod.snd)
        ?_ contDiffAt_snd (by norm_num)).hasStrictFDerivAt one_ne_zero
      exact hf.comp (f := fun z : (P × E) × E => (z.1.1, z.2)) ((p a, c (best a)), c (best a)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hz : station p c F (p a, c (best a)) = 0 :=
      IsLocalMin.fderiv_eq_zero <| .of_forall fun z => by
        simpa [p.left_inv ha, c.left_inv hx] using (hbest a _).2 rfl (c.symm z)
    let g := hS.implicitFunctionOfProdDomain hinv
    have ht : Tendsto g (𝓝 (p a)) (𝓝 (c (best a))) := hS.tendsto_implicitFunctionOfProdDomain hinv
    have hloc : ∀ᶠ b in 𝓝 (p a), best (p.symm b) = c.symm (g b) ∧ g b ∈ c.target := by
      filter_upwards [p.open_target.mem_nhds (p.map_source ha), ht (c.open_target.mem_nhds (c.map_source hx)),
        hS.eventually_apply_implicitFunctionOfProdDomain hinv] with b hb hg h0
      refine ⟨((hbest _ _).1 fun y => ?_).symm, hg⟩
      obtain ⟨γ, h0', h1, hc, hd, hv⟩ := hpath b hb _ hg y
      have hder := (hsmooth b hb _ hg).hasFDerivAt
      rw [show fderiv ℝ _ (g b) = 0 from h0.trans hz] at hder
      have hf0 : HasDerivAt (F (p.symm b) ∘ γ) 0 0 := by
        have := hder.comp_hasDerivAt_of_eq 0 hd.hasDerivAt (show g b = (c ∘ γ) 0 by simp [h0', c.right_inv hg])
        refine (by simpa using this : HasDerivAt ((F (p.symm b) ∘ c.symm) ∘ (c ∘ γ)) 0 0).congr_of_eventuallyEq ?_
        filter_upwards [hc (c.open_source.mem_nhds (h0' ▸ c.map_target hg))] with s hs
        simp [c.left_inv hs]
      simpa [slope_def_field, h0', h1] using hv.le_slope_of_hasDerivAt (x := 0) (y := 1) (by simp) (by simp) one_pos hf0
    refine ⟨?_, ((hS.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).congr_of_eventuallyEq
      (hloc.mono fun b hb => show g b = c (best (p.symm b)) by rw [hb.1, c.right_inv hb.2])).hasFDerivAt.hasFDerivWithinAt⟩
    have h := ((c.continuousAt_symm (c.map_source hx)).tendsto.comp ht).comp (p.continuousAt ha)
    rw [c.left_inv hx] at h
    refine h.congr' ?_
    filter_upwards [p.continuousAt ha hloc, p.eventually_left_inverse ha] with m hm hm'
    simpa [hm'] using hm.1.symm
  · have ident : loss (0 : ℝ) 1 = energy := by
      funext t x; simp [loss, energy, meanShift]
    rw [← ident]
    exact ⟨loss_C1 0 1, fun t => loss_strong 0 1 t _ convex_univ,
      fun t x => by simpa using loss_iff (0:ℝ) 1 (by simp) t _ (mem_univ _) x, shift_not_differentiable⟩
  · have h := (loss_strong uniformQ oneQ t _ quantiles_convex).2 hx hy (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    obtain rfl := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (x := x) (y := z) (z := y) (r := r)
      (by simpa [dist_comm] using h₀) (by simpa [dist_comm] using h₁)
    rw [AffineMap.lineMap_apply_module, dist_eq_norm]
    simp only [smul_eq_mul] at h
    linarith
  · rw [slope_def_field]
    simp [optimal, show shift 0 = 0 from if_pos le_rfl, dist_eq_norm, norm_smul, norm_oneQ, ← abs_div]
    unfold shift
    split_ifs with ht
    · exact div_nonneg_of_nonpos ht ht
    · have := not_le.1 ht; positivity

end
