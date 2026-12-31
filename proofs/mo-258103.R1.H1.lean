import OMAReductions.R_mo_258103_R1

-- Credit: @GusEllerm
-- Credit: @Qwert-ly

open Set Filter Topology Metric
open scoped Manifold ContDiff
open OMA.S_mo_258103

noncomputable section
namespace BallProof

section Regularity
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

-- Apply Schwarz to differences on a fixed smaller ball.
private lemma diff_limit {x : V} {r : ℝ} (hr : 0 < r)
    {u : ℂ → V → W} {f : V → W}
    (hd : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ y ∈ ball x r, DifferentiableAt ℂ (u t) y)
    (hu : TendstoUniformlyOn u f (𝓝[≠] (0 : ℂ)) (ball x r)) :
    DifferentiableAt ℂ f x := by
  let l := 𝓝[≠] (0 : ℂ)
  let D := fun t => fderiv ℂ (u t)
  have hc : UniformCauchySeqOn D l (ball x (r/2)) := by
    intro U hU
    obtain ⟨ε, hε, he⟩ := Metric.mem_uniformity_dist.mp hU
    let δ := ε * (r/2) / 4
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [hu.uniformCauchySeqOn _ (dist_mem_uniformity hδ),
      hd.prod_mk hd] with p hp hpd
    intro y hy
    have hb : ball y (r/2) ⊆ ball x r :=
      ball_subset_ball' (by linarith [mem_ball.mp hy])
    have h1 := hpd.1 y (hb (mem_ball_self (half_pos hr)))
    have h2 := hpd.2 y (hb (mem_ball_self (half_pos hr)))
    let g := fun z => u p.1 z - u p.2 z
    have hg : DifferentiableOn ℂ g (ball y (r/2)) := fun z hz =>
      ((hpd.1 z (hb hz)).sub (hpd.2 z (hb hz))).differentiableWithinAt
    have hn (z) (hz : z ∈ ball x r) : ‖g z‖ < δ := by
      unfold g
      rw [← dist_eq_norm_sub]
      exact hp z hz
    have hm : MapsTo g (ball y (r/2)) (closedBall (g y) (δ+δ)) := by
      intro z hz
      exact mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans
        (add_le_add (hn z (hb hz)).le (hn y (hb (mem_ball_self (half_pos hr)))).le))
    apply he
    change dist (fderiv ℂ (u p.1) y) (fderiv ℂ (u p.2) y) < ε
    rw [dist_eq_norm_sub, ← fderiv_sub h1 h2]
    exact (Complex.norm_fderiv_le_div_of_mapsTo_ball hg hm (half_pos hr)).trans_lt
      ((div_lt_iff₀ (half_pos hr)).mpr (by unfold δ; nlinarith))
  let L := fun y => limUnder l (fun t => D t y)
  have hL : TendstoUniformlyOn D L l (ball x (r/2)) := by
    apply hc.tendstoUniformlyOn_of_tendsto
    intro y hy
    apply tendsto_nhds_limUnder
    apply cauchy_map_iff_exists_tendsto.mp
    apply cauchy_map_iff'.mpr
    intro U hU
    exact (hc U hU).mono fun p hp => hp y hy
  have hb := ball_mem_nhds x hr
  refine (hasFDerivAt_of_tendstoUniformlyOnFilter (f := u) (g := f)
    ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mp hL).mono_right
      (le_principal_iff.mpr (ball_mem_nhds x (half_pos hr)))) ?_ ?_).differentiableAt
  · exact (hd.prod_mk (eventually_mem_set.mpr hb)).mono fun p hp =>
      (hp.1 p.2 hp.2).hasFDerivAt
  · exact (eventually_mem_set.mpr hb).mono fun _ hy => hu.tendsto_at hy

private lemma direction_diff {s : Set V} (hs : IsOpen s) {f : V → W}
    (hf : DifferentiableOn ℂ f s) (v : V) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) s := by
  intro x hx
  let G := fun p : V × ℂ => p.1 + p.2 • v
  have hG : Continuous G := continuous_fst.add (continuous_snd.smul continuous_const)
  have h0 : G (x, 0) ∈ s := by simpa [G] using hx
  have ho := hs.mem_nhds h0
  have hm := (hG.tendsto (x, 0)) ho
  have hc := ((hf.continuousOn.continuousAt ho).tendsto.comp (hG.tendsto (x, 0))).norm
  let C := ‖f (G (x, 0))‖ + 1
  have hN : {p | G p ∈ s ∧ ‖f (G p)‖ < C} ∈ 𝓝 (x, (0 : ℂ)) :=
    inter_mem hm (hc.eventually (gt_mem_nhds (by unfold C; linarith)))
  rw [nhds_prod_eq] at hN
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hN
  obtain ⟨r, hr, ha⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp hB
  have bound (y) (hy : y ∈ ball x r) (t) (ht : t ∈ ball (0 : ℂ) R) :
      y + t • v ∈ s ∧ ‖f (y + t • v)‖ < C := hAB (show (y,t) ∈ A ×ˢ B from ⟨ha hy, hb ht⟩)
  have hy' (y) (hy : y ∈ ball x r) : y ∈ s := by
    simpa using (bound y hy 0 (mem_ball_self hR)).1
  let g := fun (y : V) (t : ℂ) => f (y + t • v)
  let u := fun t y => dslope (g y) 0 t
  apply DifferentiableAt.differentiableWithinAt
  refine diff_limit (u := u) hr ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR),
      self_mem_nhdsWithin] with t ht ht0
    intro y hy
    have ne : t ≠ 0 := ht0
    have he : u t = fun z => t⁻¹ • (f (z + t • v) - f z) := by
      funext z
      simp [u, dslope_of_ne _ ne, slope_def_module, g]
    rw [he]
    exact (((hf.differentiableAt (hs.mem_nhds (bound y hy t ht).1)).comp y
      (differentiableAt_id.add_const (t • v))).sub
        (hf.differentiableAt (hs.mem_nhds (hy' y hy)))).const_smul _
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let M := (C+C)/R
    have htend : Tendsto (fun t : ℂ => (M+M)/R * dist t 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using! ((continuous_const.mul (continuous_id.dist (continuous_const (y := (0 : ℂ))))
        : Continuous (fun t : ℂ => (M+M)/R * dist t 0)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR),
      htend.eventually (gt_mem_nhds hε)] with t ht hlt
    intro y hy
    have hg : DifferentiableOn ℂ (g y) (ball 0 R) := fun z hz =>
      ((hf.differentiableAt (hs.mem_nhds (bound y hy z hz).1)).comp z
        ((differentiableAt_const y).add (differentiableAt_id.smul (differentiableAt_const v)))).differentiableWithinAt
    have hmaps : MapsTo (g y) (ball 0 R) (closedBall (g y 0) (C+C)) := fun z hz =>
      mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans (add_le_add
        (bound y hy z hz).2.le (bound y hy 0 (mem_ball_self hR)).2.le))
    have hM (z) (hz : z ∈ ball (0 : ℂ) R) : ‖dslope (g y) 0 z‖ ≤ M :=
      Complex.norm_dslope_le_div_of_mapsTo_ball hg hmaps hz
    have he : dslope (g y) 0 0 = fderiv ℂ f y v := by
      rw [dslope_same]
      exact (hf.differentiableAt (hs.mem_nhds (hy' y hy))).lineDeriv_eq_fderiv
    rw [← he, dist_comm]
    exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).mpr hg)
      (fun z hz => mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans
        (add_le_add (hM z hz) (hM 0 (mem_ball_self hR))))) ht).trans_lt hlt

private lemma smooth [FiniteDimensional ℂ V] {s : Set V} (hs : IsOpen s) {f : V → W}
    (hf : DifferentiableOn ℂ f s) : ContDiffOn ℂ ∞ f s := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing f with
  | zero => simpa using hf.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨hf, by simp, contDiffOn_clm_apply.mpr fun v => ih (direction_diff hs hf v)⟩
end Regularity


variable {n : ℕ} {N : Type} [MetricSpace N]

private def Good (F : E n → N) (e : OpenPartialHomeomorph N (E n)) : Prop :=
  e.target ⊆ (ball (0 : E n) 1) ∧ EqOn F e.symm e.target

private lemma sheets {p : Ball n → N} (hp : IsLocalHomeomorph p)
    {F : E n → N} (hF : ∀ z : Ball n, F z = p z) (z : Ball n) :
    ∃ e : OpenPartialHomeomorph N (E n), Good F e ∧ (z : E n) ∈ e.target := by
  let : Nonempty (Ball n) := ⟨z⟩
  let i : OpenPartialHomeomorph (Ball n) (E n) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let e := (hp.localInverseAt z).trans i
  have he (q) (hq : q ∈ e.source) : F (e q) = q :=
    (hF (hp.localInverseAt z q)).trans (hp.apply_localInverseAt_of_mem hq.1)
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [← e.right_inv hx]
    exact (hp.localInverseAt z (e.symm x)).property
  · intro x hx
    exact (congrArg F (e.right_inv hx)).symm.trans (he _ (e.map_target hx))
  · have hq : p z ∈ e.source := ⟨hp.apply_self_mem_localInverseAt_source, mem_univ _⟩
    have hz : e (p z) = z := congrArg Subtype.val (hp.localInverseAt_apply_self (x := z))
    exact hz ▸ e.map_source hq

private lemma charts {F : E n → N} (hs : F '' (ball (0 : E n) 1) = univ)
    (he : ∀ z : Ball n, ∃ e, Good F e ∧ (z : E n) ∈ e.target) :
    ∃ c : ChartedSpace (E n) N, ∀ e, e ∈ @atlas (E n) _ N _ c ↔ Good F e := by
  have ex (q : N) : ∃ e, Good F e ∧ q ∈ e.source := by
    obtain ⟨x,hx,rfl⟩ := show q ∈ F '' (ball (0 : E n) 1) by rw [hs]; trivial
    obtain ⟨e,h,hx'⟩ := he ⟨x,hx⟩
    exact ⟨e,h, (h.2 hx').symm ▸ e.map_target hx'⟩
  choose e h h' using ex
  exact ⟨⟨{a | Good F a}, e, h', h⟩, fun _ => Iff.rfl⟩

private lemma transitions {Γ : Subgroup (Equiv.Perm (Ball n))}
    (hΓ : FreeDiscreteHolomorphic Γ) {F : E n → N}
    (horb : ∀ x y : Ball n, F x = F y ↔ ∃ g : Γ, g.val x = y)
    {e d : OpenPartialHomeomorph N (E n)} (he : Good F e) (hd : Good F d) :
    DifferentiableOn ℂ (e.symm.trans d) (e.symm.trans d).source := by
  intro x hx
  have hx' : x ∈ e.target := hx.1
  have hq : e.symm x ∈ d.source := hx.2
  have hy := d.map_source hq
  obtain ⟨g,hg⟩ := (horb ⟨x,he.1 hx'⟩ ⟨d (e.symm x),hd.1 hy⟩).mp
    ((he.2 hx').trans ((hd.2 hy).trans (d.left_inv hq)).symm)
  obtain ⟨A,hA,hgA⟩ := hΓ.1 g
  have ha : A x = d (e.symm x) :=
    (hgA ⟨x,he.1 hx'⟩).trans (congrArg Subtype.val hg)
  have hax := hA.differentiableAt (isOpen_ball.mem_nhds (he.1 hx'))
  apply DifferentiableAt.differentiableWithinAt
  apply hax.congr_of_eventuallyEq
  have hm : A x ∈ d.target := ha.symm ▸ hy
  filter_upwards [e.open_target.mem_nhds hx',
    hax.continuousAt.preimage_mem_nhds (d.open_target.mem_nhds hm)] with y hye hyd
  have hf : F y = F (A y) := (horb ⟨y,he.1 hye⟩ ⟨A y,hd.1 hyd⟩).mpr
    ⟨g, Subtype.ext (hgA ⟨y,he.1 hye⟩).symm⟩
  change d (e.symm y) = A y
  rw [← he.2 hye, hf, hd.2 hyd, d.right_inv hyd]

private lemma manifold [ChartedSpace (E n) N] {Γ : Subgroup (Equiv.Perm (Ball n))}
    (hΓ : FreeDiscreteHolomorphic Γ) {F : E n → N}
    (horb : ∀ x y : Ball n, F x = F y ↔ ∃ g : Γ, g.val x = y)
    (ha : ∀ e, e ∈ atlas (E n) N ↔ Good F e) :
    IsManifold 𝓘(ℂ, E n) ∞ N := by
  apply isManifold_of_contDiffOn
  intro e d he hd
  have ht := transitions hΓ horb ((ha e).mp he) ((ha d).mp hd)
  exact (smooth (e.symm.trans d).open_source ht).mono fun _ h => h.1

section Projection
variable [ChartedSpace (E n) N] [IsManifold 𝓘(ℂ, E n) ∞ N]

private lemma projection {F : E n → N}
    (ha : ∀ e, e ∈ atlas (E n) N ↔ Good F e)
    (he : ∀ z : Ball n, ∃ e, Good F e ∧ (z : E n) ∈ e.target) (x : E n) (hx : x ∈ (ball (0 : E n) 1)) :
    MDifferentiableAt 𝓘(ℂ, E n) 𝓘(ℂ, E n) F x ∧
      Function.Injective (mfderiv 𝓘(ℂ, E n) 𝓘(ℂ, E n) F x) := by
  obtain ⟨e,h,hx'⟩ := he ⟨x,hx⟩
  have hd : e.MDifferentiable 𝓘(ℂ, E n) 𝓘(ℂ, E n) :=
    mdifferentiable_of_mem_atlas ((ha e).mpr h)
  have eq : F =ᶠ[𝓝 x] e.symm := (e.open_target.eventually_mem hx').mono fun _ hy => h.2 hy
  refine ⟨(hd.mdifferentiableAt_symm hx').congr_of_eventuallyEq eq, ?_⟩
  rw [eq.mfderiv_eq]
  exact hd.symm.mfderiv_injective hx'


private lemma liftDisc {p : Ball n → N} (hp : IsCoveringMap p)
    {F : E n → N} (hF : ∀ z : Ball n, F z = p z)
    (ha : ∀ e, e ∈ atlas (E n) N ↔ Good F e)
    (he : ∀ z : Ball n, ∃ e, Good F e ∧ (z : E n) ∈ e.target)
    {K : Set (Ball n)} (hs : p '' K = univ)
    {f : ℂ → N} (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E n) f (ball (0 : ℂ) 1)) :
    ∃ u : ℂ → E n, DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧ MapsTo u (ball (0 : ℂ) 1) (ball (0 : E n) 1) ∧
      u 0 ∈ Subtype.val '' K ∧ EqOn (F ∘ u) f (ball (0 : ℂ) 1) := by
  classical
  have hz : (0 : ℂ) ∈ (ball (0 : ℂ) 1) := mem_ball_self one_pos
  let : ContractibleSpace (↥(ball (0 : ℂ) 1)) := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0,hz⟩
  let : LocallyPathConnectedSpace (↥(ball (0 : ℂ) 1)) := isOpen_ball.locallyPathConnectedSpace
  let d : C(↥(ball (0 : ℂ) 1), N) := ⟨(ball (0 : ℂ) 1).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  obtain ⟨z,hzK,hpz⟩ := show f 0 ∈ p '' K by rw [hs]; trivial
  obtain ⟨l,⟨hl0,hl⟩,_⟩ := hp.existsUnique_continuousMap_lifts d ⟨0,hz⟩ z hpz
  let u : ℂ → E n := fun w => if hw : w ∈ (ball (0 : ℂ) 1) then l ⟨w,hw⟩ else 0
  have hu (w) (hw : w ∈ (ball (0 : ℂ) 1)) : u w = (l ⟨w,hw⟩ : E n) := dif_pos hw
  have hcomp : EqOn (F ∘ u) f (ball (0 : ℂ) 1) := by
    intro w hw
    exact (congrArg F (hu w hw)).trans ((hF _).trans (congrFun hl ⟨w,hw⟩))
  refine ⟨u, ?_, fun w hw => (hu w hw).symm ▸ (l ⟨w,hw⟩).property,
    ⟨z,hzK, by rw [hu 0 hz, hl0]⟩, hcomp⟩
  have hc : ContinuousOn u (ball (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp l.continuous).congr fun w => (hu w w.property).symm
  intro w hw
  obtain ⟨e,h,hx⟩ := he (l ⟨w,hw⟩)
  have hwu : u w ∈ e.target := (hu w hw).symm ▸ hx
  have hwe : f w ∈ e.source := by
    rw [← hcomp hw, Function.comp_apply, h.2 hwu]
    exact e.map_target hwu
  have hed : e.MDifferentiable 𝓘(ℂ, E n) 𝓘(ℂ, E n) :=
    mdifferentiable_of_mem_atlas ((ha e).mpr h)
  have hw' := isOpen_ball.mem_nhds hw
  have hd := (hed.mdifferentiableAt hwe).comp w (hf.mdifferentiableAt hw')
  apply DifferentiableAt.differentiableWithinAt
  apply (mdifferentiableAt_iff_differentiableAt.mp hd).congr_of_eventuallyEq
  filter_upwards [hw', (hc.continuousAt hw').preimage_mem_nhds (e.open_target.mem_nhds hwu)]
    with y hy hy'
  change u y = e (f y)
  rw [← hcomp hy, Function.comp_apply, h.2 hy', e.right_inv hy']

end Projection

private lemma normalFamily (u : ℕ → ℂ → E n)
    (hd : ∀ j, DifferentiableOn ℂ (u j) (ball (0 : ℂ) 1)) (hm : ∀ j, MapsTo (u j) (ball (0 : ℂ) 1) (ball (0 : E n) 1)) :
    ∃ a : ℕ → ℕ, ∃ H : ℂ → E n, StrictMono a ∧
      TendstoLocallyUniformlyOn (u ∘ a) H atTop (ball (0 : ℂ) 1) := by
  classical
  let : LocallyCompactSpace (↥(ball (0 : ℂ) 1)) := isOpen_ball.locallyCompactSpace
  let U : ℕ → C(↥(ball (0 : ℂ) 1), E n) := fun j =>
    ⟨(ball (0 : ℂ) 1).domRestrict (u j), continuousOn_iff_continuous_domRestrict.mp (hd j).continuousOn⟩
  let S := range U
  have eqc : Equicontinuous (fun i : S => (i.val : ↥(ball (0 : ℂ) 1) → E n)) := by
    intro x
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds x.property)
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨min r (ε / (2/r)), by positivity, ?_⟩
    rintro y hy ⟨_,j,rfl⟩
    have hxy : (y : ℂ) ∈ ball (x : ℂ) r := mem_ball.mpr (lt_min_iff.mp hy).1
    have hmaps : MapsTo (u j) (ball (x : ℂ) r) (closedBall (u j x) 2) := by
      intro z hz
      refine mem_closedBall.mpr ((dist_triangle_right _ _ 0).trans ?_)
      have hx := mem_ball.mp (hm j x.property)
      have hz' := mem_ball.mp (hm j (hb hz))
      linarith
    change dist (u j x) (u j y) < ε
    rw [dist_comm]
    exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hd j).mono hb) hmaps hxy).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < 2/r)).mp (lt_min_iff.mp hy).2)
  let : T2Space (UniformOnFun (↥(ball (0 : ℂ) 1)) (E n) {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion.mpr ⟨{x}, isCompact_singleton, mem_singleton x⟩)
  have hK : IsCompact (closure S) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun i : C(↥(ball (0 : ℂ) 1), E n) => (i : ↥(ball (0 : ℂ) 1) → E n)) (𝔖 := {K | IsCompact K})
      (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => eqc.equicontinuousOn K) ?_
    intro K _ x _
    refine ⟨closedBall 0 1, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact ball_subset_closedBall (hm j x.property)
  obtain ⟨h,_,a,ha,ht⟩ := hK.tendsto_subseq (x := U) (fun j => subset_closure (mem_range_self j))
  let H := fun z => if hz : z ∈ (ball (0 : ℂ) 1) then h ⟨z,hz⟩ else 0
  refine ⟨a,H,ha,tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr ?_⟩
  have he : (H ∘ ((↑) : ↥(ball (0 : ℂ) 1) → ℂ)) = h := funext fun z => dif_pos z.property
  rw [he]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht


private lemma projectLimit {u : ℕ → ℂ → E n} {H : ℂ → E n} {F : E n → N}
    (hu : TendstoLocallyUniformlyOn u H atTop (ball (0 : ℂ) 1))
    (hc : ContinuousOn H (ball (0 : ℂ) 1)) (hm : MapsTo H (ball (0 : ℂ) 1) (ball (0 : E n) 1)) (hF : ContinuousOn F (ball (0 : E n) 1)) :
    TendstoLocallyUniformlyOn (fun j => F ∘ u j) (F ∘ H) atTop (ball (0 : ℂ) 1) := by
  rw [isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto] at hu ⊢
  intro z hz
  have h : Tendsto (fun p : ℕ × ℂ => H p.2) (atTop ×ˢ 𝓝 z) (𝓝 (H z)) :=
    (hc.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp tendsto_snd
  have h' : Tendsto (fun p : ℕ × ℂ => u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (H z)) :=
    h.congr_uniformity (hu z hz)
  have hf := (hF.continuousAt (isOpen_ball.mem_nhds (hm hz))).tendsto
  exact ((hf.comp h).prodMk_nhds (hf.comp h')).mono_right (nhds_le_uniformity _)

private lemma taut [ChartedSpace (E n) N] [IsManifold 𝓘(ℂ, E n) ∞ N]
    {p : Ball n → N} (hp : IsCoveringMap p)
    {F : E n → N} (hF : ∀ z : Ball n, F z = p z)
    (ha : ∀ e, e ∈ atlas (E n) N ↔ Good F e)
    (he : ∀ z : Ball n, ∃ e, Good F e ∧ (z : E n) ∈ e.target)
    {K : Set (Ball n)} (hK : IsCompact K) (hs : p '' K = univ)
    (hdF : MDifferentiableOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) F (ball (0 : E n) 1)) :
    TautIn (m := n) (univ : Set N) := by
  intro f hf
  choose u hd hm h0 hu using fun j => liftDisc hp hF ha he hs (hf j).1
  obtain ⟨a,H,hmono,hlim⟩ := normalFamily u hd hm
  have hH := hlim.differentiableOn (Eventually.of_forall fun j => hd (a j)) isOpen_ball
  have hz : (0 : ℂ) ∈ (ball (0 : ℂ) 1) := mem_ball_self one_pos
  have hzero : ‖H 0‖ < 1 := by
    obtain ⟨x,_,hx⟩ := (hK.image continuous_subtype_val).isClosed.mem_of_tendsto
      (hlim.tendsto_at hz) (Eventually.of_forall fun j => h0 (a j))
    rw [← hx]
    exact mem_ball_zero_iff.mp x.property
  have hle (w) (hw : w ∈ (ball (0 : ℂ) 1)) : ‖H w‖ ≤ 1 :=
    le_of_tendsto (hlim.tendsto_at hw).norm
      (Eventually.of_forall fun j => (mem_ball_zero_iff.mp (hm (a j) hw)).le)
  have hmap : MapsTo H (ball (0 : ℂ) 1) (ball (0 : E n) 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    by_contra! h
    have hmax : IsMaxOn (norm ∘ H) (ball (0 : ℂ) 1) w := fun y hy => (hle y hy).trans h
    have heq : ‖H 0‖ = ‖H w‖ := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hH hw hmax hz
    exact hzero.not_ge (heq.symm ▸ h)
  refine ⟨a,F ∘ H,hmono,hdF.comp (mdifferentiableOn_iff_differentiableOn.mpr hH) hmap,
    fun _ _ => subset_closure (mem_univ _), ?_⟩
  have hconv : TendstoLocallyUniformlyOn (f ∘ a) (F ∘ H) atTop (ball (0 : ℂ) 1) :=
    (projectLimit hlim hH.continuousOn hmap hdF.continuousOn).congr fun j => hu (a j)
  exact fun L hL hsub => (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    hconv L hsub hL

private lemma conclude {Γ : Subgroup (Equiv.Perm (Ball n))}
    (hΓ : FreeDiscreteHolomorphic Γ)
    {p : Ball n → N} (hp : IsCoveringMap p)
    (horb : ∀ x y : Ball n, p x = p y ↔ ∃ g : Γ, g.val x = y)
    {K : Set (Ball n)} (hK : IsCompact K) (hs : p '' K = univ) :
    ∃ (_ : ChartedSpace (E n) N) (_ : IsManifold 𝓘(ℂ, E n) ∞ N)
      (F : E n → N), IsCompact (univ : Set N) ∧ F '' (ball (0 : E n) 1) = univ ∧
        EmbedsQuotient (m := n) Γ F ∧ TautIn (m := n) (univ : Set N) := by
  classical
  let F : E n → N := fun x => if hx : x ∈ (ball (0 : E n) 1) then p ⟨x,hx⟩ else p ⟨0,mem_ball_self one_pos⟩
  have hF (z : Ball n) : F z = p z := dif_pos z.property
  have hr : range (fun z : Ball n => F z) = univ := by
    rw [funext hF]
    exact eq_univ_of_univ_subset (hs ▸ image_subset_range p K)
  have him : F '' (ball (0 : E n) 1) = univ := by
    rw [← hr]
    exact Set.ext fun y => ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩, fun ⟨x,h⟩ => ⟨x,x.property,h⟩⟩
  have ho (x y : Ball n) : F x = F y ↔ ∃ g : Γ, g.val x = y := by
    rw [hF, hF, horb]
  have he := sheets hp.isLocalHomeomorph hF
  obtain ⟨c,ha⟩ := charts him he
  have hi := manifold hΓ ho ha
  have hd : MDifferentiableOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) F (ball (0 : E n) 1) :=
    fun x hx => (projection ha he x hx).1.mdifferentiableWithinAt
  refine ⟨c,hi,F, hs ▸ hK.image hp.continuous, him, ⟨hd,fun x hx =>
    (projection ha he x hx).2,ho,?_⟩, taut hp hF ha he hK hs hd⟩
  intro V hV
  refine ⟨p '' V, hp.isLocalHomeomorph.isOpenMap V hV, ?_⟩
  rw [hr, inter_univ, funext hF]

end BallProof

theorem OMA.solution : OMA.R_mo_258103_R1.H1 := by
  classical
  intro n _ Γ hΓ h
  obtain ⟨K,hK,hm⟩ := h
  let : LocallyCompactSpace (Ball n) := isOpen_ball.locallyCompactSpace
  let : ContinuousConstSMul Γ (Ball n) := by
    constructor
    intro g
    obtain ⟨A,hA,ha⟩ := hΓ.1 g
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp hA.continuousOn).congr ha
  let : IsCancelSMul Γ (Ball n) := isCancelSMul_iff_eq_one_of_smul_eq.mpr hΓ.2.1
  let : ProperlyDiscontinuousSMul Γ (Ball n) := by
    constructor
    intro A B hA hB
    apply (hΓ.2.2 _ (hA.union hB)).subset
    rintro g ⟨_,⟨z,hz,rfl⟩,hw⟩
    exact ⟨z,Or.inl hz,Or.inr hw⟩
  let N := Quotient (MulAction.orbitRel Γ (Ball n))
  let p : Ball n → N := Quotient.mk _
  have hp : IsQuotientCoveringMap p Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hs : p '' K = univ := by
    apply eq_univ_iff_forall.mpr
    intro q
    obtain ⟨z,rfl⟩ := hp.surjective q
    obtain ⟨g,hg⟩ := hm z
    exact ⟨g.val z,hg,hp.apply_eq_iff_mem_orbit.mpr ⟨g,rfl⟩⟩
  have : CompactSpace N := isCompact_univ_iff.mp (hs ▸ hK.image hp.continuous)
  have : SecondCountableTopology N :=
    hp.toIsQuotientMap.secondCountableTopology hp.isCoveringMap.isLocalHomeomorph.isOpenMap
  let : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  refine ⟨N, inferInstance, inferInstance, BallProof.conclude hΓ hp.isCoveringMap ?_ hK hs⟩
  intro x y
  exact eq_comm.trans hp.apply_eq_iff_mem_orbit

