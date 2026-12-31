import OMAReductions.R_mo_78026_R2
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zbU (p:M) (r:ℝ):Set SM.Base:=
  {x | zcn (ccV p p) x≤ r^2}
public def zcf (p:M) (r:ℝ):Set M:=
  (ccV p).source ∩
    (ccV p) ⁻¹' {x | zcn (ccV p p) x < r^2}
public def zdW (p:M) (r:ℝ):Set M:=
  (ccV p).symm '' zbU p r
public def zea (p:M) (r:ℝ):M→ ℝ:=
  (ccV p).source.indicator
    (fun x=>zhc (ccV p p) r (ccV p x))
lemma zIM (p:M) (r:ℝ):
    IsCompact (zbU p r):=by
  apply (isCompact_closedBall (ccV p p) |r|).of_isClosed_subset
    (isClosed_le (zlP _).continuous continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact zyP hx
lemma zCX (p x:M) (r:ℝ):
    0≤ zea p r x:=by
  classical
  by_cases hx:x∈ (ccV p).source
  · rw [zea,indicator_of_mem hx]
    exact Znj _ _ _
  · rw [zea,indicator_of_notMem hx]
lemma zoB (p x:M) (r:ℝ):
    0 < zea p r x↔x∈ zcf p r:=by
  classical
  by_cases hx:x∈ (ccV p).source
  · simp only [zea,indicator_of_mem hx,zcf,
      mem_inter_iff,hx,true_and,mem_preimage,Set.mem_ofPred_eq,Znk]
  · simp only [zea,indicator_of_notMem hx,zcf,
      mem_inter_iff,hx,false_and,lt_self_iff_false]
variable [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zvU (p:M) (r:ℝ):
    IsOpen (zcf p r):=by
  exact (ccV p).continuousOn.isOpen_inter_preimage
    (ccV p).open_source
    (isOpen_lt (zlP _).continuous continuous_const)
omit [IsManifold pM ∞ M] in
lemma ZEN (p:M) {r:ℝ} (hr:0 < r):
    p∈ zcf p r:=by
  refine ⟨?_,?_⟩
  · rw [zcD]
    exact mem_chart_source Plane p
  · change zcn (ccV p p) (ccV p p) < r^2
    simpa only [zcn,sub_self,zero_pow (by decide:2≠ 0),zero_add] using
      sq_pos_of_pos hr
variable [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zru (p:M) (r:ℝ)
    (hregion:zbU p r ⊆ (ccV p).target):
    IsCompact (zdW p r):=
  (zIM p r).image_of_continuousOn
    ((ccV p).continuousOn_symm.mono hregion)
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zyO (p:M) (r:ℝ)
    (hregion:zbU p r ⊆ (ccV p).target):
    zdW p r ⊆ (ccV p).source:=by
  rintro x ⟨y,hy,rfl⟩
  exact (ccV p).map_target (hregion hy)
lemma zoC (p:M) (r:ℝ)
    (hregion:zbU p r ⊆ (ccV p).target):
    ContMDiff pM 𝓘(ℝ) ∞ (zea p r)∧
      tsupport (zea p r) ⊆ zdW p r:=by
  apply zJF (ccV p).open_source
    (zru p r hregion).isClosed
    (zyO p r hregion)
    ((zSk _ r).contMDiff.comp_contMDiffOn (zoO p))
  intro x hx hnot
  apply (zvW _ r _).mpr
  by_contra hlt
  apply hnot
  refine ⟨ccV p x,?_,(ccV p).left_inv hx⟩
  exact (not_le.mp hlt).le
omit [IsManifold pM ∞ M] [T2Space M] in
lemma Zv2 (p:M) {V:Set M}
    (hV:IsOpen V) (hpV:p∈ V):
    ∃ r:ℝ,0 < r∧
      zbU p r ⊆ (ccV p).target∧
      zdW p r ⊆ V:=by
  let e:=ccV p
  have hpS:p∈ e.source:=by rw [zcD]; exact mem_chart_source Plane p
  have hU:IsOpen (e.target ∩ e.symm ⁻¹' V):=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  have hc:e p∈ e.target ∩ e.symm ⁻¹' V:=
    ⟨e.map_source hpS,by simpa only [mem_preimage,e.left_inv hpS] using hpV⟩
  obtain ⟨eps,heps,hball⟩:=Metric.isOpen_iff.mp hU (e p) hc
  have hsmall: ∀ x∈ zbU p (eps/2),
      x∈ e.target ∩ e.symm ⁻¹' V:=by
    intro x hx
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    have hb:=zyP hx
    rw [abs_of_pos (half_pos heps)] at hb
    exact hb.trans_lt (by linarith)
  refine ⟨eps/2,half_pos heps,fun x hx=>(hsmall x hx).1,?_⟩
  rintro x ⟨y,hy,rfl⟩
  exact (hsmall y hy).2
variable [CompactSpace M]
lemma Zwe (V:M→ Set M)
    (hV: ∀ p,IsOpen (V p)) (hpV: ∀ p,p∈ V p):
    ∃ (t:Finset M) (r:t→ ℝ),
      (∀ i:t,0 < r i)∧
      (∀ i:t,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)∧
      (∀ i:t,zdW (i:M) (r i) ⊆ V i)∧
      (∀ x:M,∃ i:t,x∈ zcf (i:M) (r i))∧
      (∀ i:t,ContMDiff pM 𝓘(ℝ) ∞ (zea (i:M) (r i)))∧
      (∀ i:t,tsupport (zea (i:M) (r i)) ⊆ V i):=by
  classical
  choose r hr ht hv using fun p=>Zv2 p (hV p) (hpV p)
  have hc:(univ:Set M) ⊆ ⋃ p,zcf p (r p):=by
    intro p _
    exact mem_iUnion.mpr ⟨p,ZEN p (hr p)⟩
  obtain ⟨t,hcover⟩:=isCompact_univ.elim_finite_subcover
    (fun p=>zcf p (r p))
    (fun p=>zvU p (r p)) hc
  refine ⟨t,fun i=>r i,fun i=>hr i,fun i=>ht i,fun i=>hv i,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp (hcover (mem_univ x))
    exact ⟨⟨i,hi⟩,hxi⟩
  · intro i
    exact (zoC (i:M) (r i) (ht i)).1
  · intro i
    exact (zoC (i:M) (r i) (ht i)).2.trans (hv i)
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma ZaZ {ι:Type*} [Fintype ι]
    (f:ι→ M→ ℝ) (hf: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (f i))
    (hnon: ∀ i x,0≤ f i x) (hcover: ∀ x,∃ i,0 < f i x):
    ∃ w:ι→ M→ ℝ,
      (∀ i,ContMDiff pM 𝓘(ℝ) ∞ (w i))∧
      (∀ i x,0≤ w i x)∧(∀ i x,0 < w i x↔0 < f i x)∧
      (∀ i,tsupport (w i)=tsupport (f i))∧
      ∀ x,∑ i,(w i x)^2=1:=by
  classical
  let sigma:M→ ℝ:=fun x=> ∑ i,(f i x)^2
  have hpos (x:M):0 < sigma x:=by
    obtain ⟨i,hi⟩:=hcover x
    exact (sq_pos_of_pos hi).trans_le
      (Finset.single_le_sum (fun j _=>sq_nonneg (f j x)) (Finset.mem_univ i))
  have hsigma:ContMDiff pM 𝓘(ℝ) ∞ sigma:=
    contMDiff_finsetSum (fun i _=>(hf i).pow 2)
  have hsqrt:ContMDiff pM 𝓘(ℝ) ∞ (fun x=>Real.sqrt (sigma x)):=by
    intro x
    exact (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hsigma x)
  let w:ι→ M→ ℝ:=fun i x=>f i x / Real.sqrt (sigma x)
  have hwpos (i:ι) (x:M):0 < w i x↔0 < f i x:=
    div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (hpos x))
  refine ⟨w,fun i=>(hf i).div₀ hsqrt (fun x=>(Real.sqrt_pos.mpr (hpos x)).ne'),
    fun i x=>div_nonneg (hnon i x) (Real.sqrt_nonneg _),hwpos,?_,?_⟩
  · intro i
    change closure (Function.support (w i))=closure (Function.support (f i))
    congr 1
    ext x
    change w i x≠ 0↔f i x≠ 0
    change f i x / Real.sqrt (sigma x)≠ 0↔f i x≠ 0
    rw [div_ne_zero_iff]
    exact and_iff_left (Real.sqrt_pos.mpr (hpos x)).ne'
  · intro x
    calc
      ∑ i,(w i x)^2=(∑ i,(f i x)^2) / (Real.sqrt (sigma x))^2:=by
        simp only [w,div_pow,Finset.sum_div]
      _=sigma x / sigma x:=by rw [Real.sq_sqrt (hpos x).le]
      _=1:=div_self (hpos x).ne'
lemma Zv3 (V:M→ Set M)
    (hV: ∀ p,IsOpen (V p)) (hpV: ∀ p,p∈ V p):
    ∃ (A:SmoothingAtlas M) (r:A.centers→ ℝ),
      (∀ i:A.centers,0 < r i)∧
      (∀ i:A.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)∧
      (∀ i:A.centers,zdW (i:M) (r i) ⊆ V i)∧
      (∀ i x,0≤ A.weight i x)∧
      (∀ i x,0 < A.weight i x↔x∈ zcf (i:M) (r i))∧
      (∀ i,tsupport (A.weight i) ⊆ V i)∧
      ∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1):=by
  classical
  obtain ⟨t,r,hr,hregion,hinside,hcover,hsmooth,hsupport⟩:=
    Zwe V hV hpV
  let f:t→ M→ ℝ:=fun i=>zea (i:M) (r i)
  obtain ⟨w,hw,hwnon,hwpos,hwsupport,hpart⟩:=ZaZ f hsmooth
    (fun i x=>zCX (i:M) x (r i)) (fun x=>by
      obtain ⟨i,hi⟩:=hcover x
      exact ⟨i,(zoB (i:M) x (r i)).mpr hi⟩)
  have hwchart (i:t):tsupport (w i) ⊆ (chart (i:M)).source:=by
    rw [hwsupport i]
    intro x hx
    have hxC:=(zoC (i:M) (r i) (hregion i)).2 hx
    have hxS:=zyO (i:M) (r i) (hregion i) hxC
    simpa only [zcD,chart_source] using hxS
  have hwV (i:t):tsupport (w i) ⊆ V i:=by
    rw [hwsupport i]
    exact hsupport i
  have hout: ∀ i:t,∃ chi:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ chi∧
      tsupport chi ⊆ (chart (i:M)).source∧
      ∀ x∈ tsupport (w i),chi=ᶠ[𝓝 x] (fun _=>1):=by
    intro i
    have hc:IsCompact (tsupport (w i)):=(isClosed_tsupport _).isCompact
    obtain ⟨B,hB,hKB,hBc⟩:=hc.exists_isOpen_closure_subset
      ((chart (i:M)).open_source.mem_nhdsSet.mpr (hwchart i))
    obtain ⟨O,hO,hKO,hOc⟩:=hc.exists_isOpen_closure_subset (hB.mem_nhdsSet.mpr hKB)
    obtain ⟨chi,hchi,_,hchis,hchione⟩:=
      exists_contMDiff_support_eq_eq_one_iff (I:=pM) (n:=(⊤ :ℕ∞))
        hB isClosed_closure hOc
    refine ⟨chi,hchi,?_,?_⟩
    · change closure (Function.support chi) ⊆ _
      rw [hchis]
      exact hBc
    · intro x hx
      filter_upwards [hO.mem_nhds (hKO hx)] with y hy
      exact (hchione y).mp (subset_closure hy)
  choose chi hchi hchis hchione using hout
  let A:SmoothingAtlas M:=
    ⟨t,w,chi,hw,hwchart,hchi,hchis,fun i x hx=>(hchione i x hx).eq_of_nhds,hpart⟩
  refine ⟨A,r,hr,hregion,hinside,hwnon,?_,hwV,hchione⟩
  intro i x
  exact (hwpos i x).trans (zoB (i:M) x (r i))
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma ztx (p:M) {r R:ℝ} (h:r^2≤ R^2):
    zbU p r ⊆ zbU p R:=by
  intro x hx
  exact hx.trans h
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zSh (p:M) {r R:ℝ} (h:r^2≤ R^2):
    zdW p r ⊆ zdW p R:=
  image_mono (ztx p h)
omit [IsManifold pM ∞ M] [T2Space M] in
lemma Znq (p:M) {r R:ℝ} (hr:r^2≤ R^2)
    {x:M} (hx:x ∉ zdW p R):zea p r x=0:=by
  classical
  by_cases hs:x∈ (ccV p).source
  · rw [zea,indicator_of_mem hs]
    apply (zvW _ _ _).mpr
    by_contra hn
    apply hx
    exact ⟨ccV p x,(not_le.mp hn).le.trans hr,
      (ccV p).left_inv hs⟩
  · simp only [zea,indicator_of_notMem hs]
omit [IsManifold pM ∞ M] in
lemma Zno (p:M) {R r:ℝ}
    (hregion:zbU p R ⊆ (ccV p).target)
    (hr: |r| < R) (x:M):
    ContinuousAt (fun z:ℝ × M=>zea p z.1 z.2) (r,x):=by
  classical
  by_cases hs:x∈ (ccV p).source
  · have hc:=((ccV p).continuousOn.continuousAt
      ((ccV p).open_source.mem_nhds hs)).comp (x:=(r,x))
        continuous_snd.continuousAt
    have hg:ContinuousAt (fun z:ℝ × M=>
        ((ccV p p,z.1),ccV p z.2)) (r,x):=
      (continuousAt_const.prodMk continuous_fst.continuousAt).prodMk hc
    have hf:=zvV.continuous.continuousAt.comp (x:=(r,x)) hg
    apply hf.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      ((ccV p).open_source.mem_nhds hs)] with z hz
    exact indicator_of_mem hz _
  · have hK:=zru p R hregion
    have hx:x ∉ zdW p R:=fun hx=>
      hs (zyO p R hregion hx)
    have hrad:r^2 < R^2:=by
      have hR:0 < R:=(abs_nonneg r).trans_lt hr
      nlinarith [sq_abs r,abs_nonneg r]
    have hn: ∀ᶠ z:ℝ × M in 𝓝 (r,x),z.1^2 < R^2:=
      ((continuous_fst.pow 2).continuousAt).eventually (gt_mem_nhds hrad)
    have hk: ∀ᶠ z:ℝ × M in 𝓝 (r,x),z.2 ∉ zdW p R:=
      (show ContinuousAt (Prod.snd:ℝ × M→ M) (r,x) from continuous_snd.continuousAt).eventually
        (hK.isClosed.isOpen_compl.mem_nhds hx)
    apply (continuousAt_const:ContinuousAt (fun _:ℝ × M=>(0:ℝ)) (r,x)).congr_of_eventuallyEq
    filter_upwards [hn,hk] with z hz hzK
    exact Znq p hz.le hzK
variable [CompactSpace M]
lemma Xda (p:M) {R r:ℝ}
    (hregion:zbU p R ⊆ (ccV p).target)
    (hr: |r| < R) {eps:ℝ} (heps:0 < eps):
    ∃ delta:ℝ,0 < delta∧ ∀ r':ℝ,|r'-r| < delta→
      |r'| < R∧ContMDiff pM 𝓘(ℝ) ∞ (zea p r')∧
      tsupport (zea p r') ⊆ zdW p R∧
      ∀ x:M,|zea p r' x-zea p r x| < eps:=by
  have hR:0 < R:=(abs_nonneg r).trans_lt hr
  have hsq:r^2≤ R^2:=by nlinarith [sq_abs r,abs_nonneg r]
  have hreg:=(ztx p hsq).trans hregion
  have hb:=(zoC p r hreg).1.continuous
  have hv: ∀ᶠ r' in 𝓝 r,∀ x:M,
      |zea p r' x-zea p r x| < eps:=by
    have hv': ∀ᶠ r' in 𝓝 r,∀ x∈ (univ:Set M),
        |zea p r' x-zea p r x| < eps:=by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hc:=((Zno p hregion hr x).sub
        (hb.comp continuous_snd).continuousAt).abs
      have hzero: |zea p r x-zea p r x| < eps:=by
        simpa only [sub_self,abs_zero] using heps
      exact hc.eventually (gt_mem_nhds hzero)
    exact hv'.mono (fun r' hh x=>hh x (mem_univ x))
  have hrad: ∀ᶠ r' in 𝓝 r,|r'| < R:=
    continuous_abs.continuousAt.eventually (gt_mem_nhds hr)
  obtain ⟨delta,hdelta,hnear⟩:=Metric.eventually_nhds_iff.mp (hrad.and hv)
  refine ⟨delta,hdelta,fun r' hr'=> ?_⟩
  have hh:=hnear (y:=r') (by simpa only [Real.dist_eq] using hr')
  have hsq':r'^2≤ R^2:=by nlinarith [sq_abs r',abs_nonneg r',hh.1]
  have hreg':=(ztx p hsq').trans hregion
  have hs:=zoC p r' hreg'
  exact ⟨hh.1,hs.1,hs.2.trans (zSh p hsq'),hh.2⟩
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zSl (p x:M) {r R:ℝ} (h:r^2≤ R^2):
    zea p r x≤ zea p R x:=by
  classical
  by_cases hx:x∈ (ccV p).source
  · simp only [zea,indicator_of_mem hx,zhc]
    exact expNegInvGlue.monotone (sub_le_sub_right h _)
  · simp only [zea,indicator_of_notMem hx,le_refl]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zSi (p:M) {r R:ℝ} (h:r^2 < R^2)
    (hreg:zbU p r ⊆ (ccV p).target):
    zdW p r ⊆ zcf p R:=by
  rintro x ⟨y,hy,rfl⟩
  refine ⟨(ccV p).map_target (hreg hy),?_⟩
  change zcn (ccV p p)
    (ccV p ((ccV p).symm y)) < R^2
  rw [(ccV p).right_inv (hreg hy)]
  exact hy.trans_lt h
public def zd5 (p:M) (w:M→ ℝ) (r0 r:ℝ) (x:M):ℝ:=
  w x * (zea p r x / zea p r0 x)
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zOR (p:M) (w:M→ ℝ)
    (hw: ∀ x,0≤ w x) {r0 r:ℝ} (hr:r^2≤ r0^2) (x:M):
    0≤ zd5 p w r0 r x∧zd5 p w r0 r x≤ w x:=by
  have hb:=zSl p x hr
  have hn:=zCX p x r
  have hd:=zCX p x r0
  refine ⟨mul_nonneg (hw x) (div_nonneg hn hd),?_⟩
  by_cases hp:0 < zea p r0 x
  · exact mul_le_of_le_one_right (hw x) ((div_le_one hp).mpr hb)
  · have hz:zea p r0 x=0:=le_antisymm (not_lt.mp hp) hd
    simpa only [zd5,hz,div_zero,mul_zero] using hw x
omit [IsManifold pM ∞ M] [T2Space M] in
lemma ZfG (p:M) (w:M→ ℝ) (r0:ℝ)
    (hw: ∀ x,0≤ w x)
    (hpos: ∀ x,0 < w x↔x∈ zcf p r0):
    zd5 p w r0 r0=w:=by
  funext x
  by_cases hb:zea p r0 x=0
  · have hz:w x=0:=le_antisymm (le_of_not_gt (fun hp=>
      ((zoB p x r0).mpr ((hpos x).mp hp)).ne' hb)) (hw x)
    simp only [zd5,hz,zero_mul]
  · simp only [zd5,div_self hb,mul_one]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma ZQZ (p:M) (w:M→ ℝ)
    (_hw: ∀ x,0≤ w x) {r0 r:ℝ} (hr:r^2≤ r0^2)
    (hpos: ∀ x,0 < w x↔x∈ zcf p r0) (x:M):
    0 < zd5 p w r0 r x↔x∈ zcf p r:=by
  constructor
  · intro h
    apply (zoB p x r).mp
    apply lt_of_le_of_ne (zCX p x r)
    intro hb
    have hz:zd5 p w r0 r x=0:=by
      simp only [zd5,← hb,zero_div,mul_zero]
    exact h.ne' hz
  · intro hx
    have hb:=(zoB p x r).mpr hx
    have hb0:=hb.trans_le (zSl p x hr)
    have hw0:=(hpos x).mpr ((zoB p x r0).mp hb0)
    exact mul_pos hw0 (div_pos hb hb0)
omit [IsManifold pM ∞ M] [T2Space M] in
lemma ZQ0 (p:M) (w:M→ ℝ) (r0 r:ℝ):
    tsupport (zd5 p w r0 r) ⊆ tsupport (zea p r):=by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support,not_not] at hx ⊢
  simp only [zd5,hx,zero_div,mul_zero]
lemma ZfH (p:M) (w:M→ ℝ)
    (hw:ContMDiff pM 𝓘(ℝ) ∞ w) {r0 r:ℝ}
    (hreg0:zbU p r0 ⊆ (ccV p).target)
    (hr:r^2 < r0^2):
    ContMDiff pM 𝓘(ℝ) ∞ (zd5 p w r0 r)∧
      tsupport (zd5 p w r0 r) ⊆ zdW p r:=by
  have hreg:=(ztx p hr.le).trans hreg0
  have hb:=zoC p r hreg
  have hb0:=zoC p r0 hreg0
  have hs:=(ZQ0 p w r0 r).trans hb.2
  refine ⟨?_,hs⟩
  apply contMDiff_of_tsupport
  intro x hx
  have hd:=(zSi p hr hreg) (hs hx)
  have hp:=(zoB p x r0).mpr hd
  exact (hw x).mul ((hb.1 x).div₀ (hb0.1 x) hp.ne')
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma Znp (p:M) (r:ℝ) {x:M}
    (hx:x∈ (ccV p).source):
    ContinuousAt (fun z:ℝ × M=>zea p z.1 z.2) (r,x):=by
  classical
  have hc:=((ccV p).continuousOn.continuousAt
    ((ccV p).open_source.mem_nhds hx)).comp (x:=(r,x))
      continuous_snd.continuousAt
  have hg:ContinuousAt (fun z:ℝ × M=>
      ((ccV p p,z.1),ccV p z.2)) (r,x):=
    (continuousAt_const.prodMk continuous_fst.continuousAt).prodMk hc
  have hf:=zvV.continuous.continuousAt.comp (x:=(r,x)) hg
  apply hf.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    ((ccV p).open_source.mem_nhds hx)] with z hz
  exact indicator_of_mem hz _
public def zly (r0 r:ℝ):ℝ:=max 0 (min r0 r)
lemma ZfI {r0:ℝ} (hr0:0≤ r0) (r:ℝ):
    0≤ zly r0 r∧zly r0 r≤ r0:=by
  exact ⟨le_max_left _ _,max_le hr0 (min_le_left _ _)⟩
lemma zOU {r0 r:ℝ} (hr:0≤ r) (hr0:r≤ r0):
    zly r0 r=r:=by
  simp only [zly,min_eq_right hr0,max_eq_right hr]
lemma ZQ4 (r0:ℝ):Continuous (zly r0):=
  continuous_const.max (continuous_const.min continuous_id)
lemma ZQY (p:M) (w:M→ ℝ)
    (hw:ContMDiff pM 𝓘(ℝ) ∞ w) (hnon: ∀ x,0≤ w x) {r0:ℝ}
    (hr0:0 < r0)
    (hreg0:zbU p r0 ⊆ (ccV p).target)
    (hpos: ∀ x,0 < w x↔x∈ zcf p r0) (x:M):
    ContinuousAt (fun z:ℝ × M=>
      zd5 p w r0 (zly r0 z.1) z.2) (r0,x):=by
  have hclip:=zOU hr0.le (le_refl r0)
  have href:=congrFun (ZfG p w r0 hnon hpos) x
  have hb:=(zoC p r0 hreg0).1.continuous
  by_cases hp:0 < zea p r0 x
  · have hx:=((zoB p x r0).mp hp).1
    have hc:ContinuousAt (fun z:ℝ × M=>(zly r0 z.1,z.2)) (r0,x):=
      (((ZQ4 r0).comp continuous_fst).prodMk continuous_snd).continuousAt
    have ho:ContinuousAt (fun z:ℝ × M=>zea p z.1 z.2)
        (zly r0 r0,x):=by
      rw [hclip]
      exact Znp p r0 hx
    have hn:=ho.comp (x:=(r0,x)) hc
    exact (hw.continuous.comp continuous_snd).continuousAt.mul
      (hn.div (hb.comp continuous_snd).continuousAt hp.ne')
  · have hz:w x=0:=le_antisymm (le_of_not_gt (fun hwx=>hp
      ((zoB p x r0).mpr ((hpos x).mp hwx)))) (hnon x)
    have hu:Tendsto (fun z:ℝ × M=>w z.2) (𝓝 (r0,x)) (𝓝 0):=by
      have hc:ContinuousAt (fun z:ℝ × M=>w z.2) (r0,x):=
        (hw.continuous.comp continuous_snd).continuousAt
      change Tendsto (fun z:ℝ × M=>w z.2) (𝓝 (r0,x)) (𝓝 (w x)) at hc
      rw [hz] at hc
      exact hc
    have hs:Tendsto (fun z:ℝ × M=>
        zd5 p w r0 (zly r0 z.1) z.2)
        (𝓝 (r0,x)) (𝓝 0):=by
      apply tendsto_const_nhds.squeeze hu
      · intro z
        have hc:=ZfI hr0.le z.1
        exact (zOR p w hnon
          (show (zly r0 z.1)^2≤ r0^2 by nlinarith) z.2).1
      · intro z
        have hc:=ZfI hr0.le z.1
        exact (zOR p w hnon
          (show (zly r0 z.1)^2≤ r0^2 by nlinarith) z.2).2
    simpa only [ContinuousAt,hclip,href,hz] using hs
variable [CompactSpace M]
lemma ZQ1 (p:M) (w:M→ ℝ)
    (hw:ContMDiff pM 𝓘(ℝ) ∞ w) (hnon: ∀ x,0≤ w x) {r0:ℝ}
    (hr0:0 < r0)
    (hreg0:zbU p r0 ⊆ (ccV p).target)
    (hpos: ∀ x,0 < w x↔x∈ zcf p r0)
    {eps:ℝ} (heps:0 < eps):
    ∃ delta:ℝ,0 < delta∧delta≤ r0 / 2∧ ∀ r:ℝ,
      r0-delta < r→ r < r0→
      ContMDiff pM 𝓘(ℝ) ∞ (zd5 p w r0 r)∧
      (∀ x,0 < zd5 p w r0 r x↔x∈ zcf p r)∧
      tsupport (zd5 p w r0 r) ⊆ zdW p r∧
      ∀ x,|zd5 p w r0 r x-w x| < eps:=by
  have hv: ∀ᶠ r in 𝓝 r0,∀ x:M,
      |zd5 p w r0 (zly r0 r) x-w x| < eps:=by
    have hv': ∀ᶠ r in 𝓝 r0,∀ x∈ (univ:Set M),
        |zd5 p w r0 (zly r0 r) x-w x| < eps:=by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hc:=((ZQY
        p w hw hnon hr0 hreg0 hpos x).sub
        (hw.continuous.comp continuous_snd).continuousAt).abs
      have hz: |zd5 p w r0 (zly r0 r0) x-w x| < eps:=by
        rw [zOU hr0.le le_rfl,
          ZfG p w r0 hnon hpos,sub_self,abs_zero]
        exact heps
      exact hc.eventually (gt_mem_nhds hz)
    exact hv'.mono (fun r hh x=>hh x (mem_univ x))
  obtain ⟨d,hd,hnear⟩:=Metric.eventually_nhds_iff.mp hv
  refine ⟨min d (r0/2),lt_min hd (half_pos hr0),min_le_right _ _,?_⟩
  intro r hr hrmax
  have hrpos:0 < r:=by have:=min_le_right d (r0/2); linarith
  have hs:r^2 < r0^2:=by nlinarith
  have hsm:=ZfH p w hw hreg0 hs
  refine ⟨hsm.1,ZQZ p w hnon hs.le hpos,hsm.2,?_⟩
  have habs: |r-r0| < d:=by
    rw [abs_of_neg (sub_neg.mpr hrmax)]
    have:=min_le_left d (r0/2)
    linarith
  simpa only [zOU hrpos.le hrmax.le] using
    hnear (y:=r) (by simpa only [Real.dist_eq] using habs)
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
variable {ι:Type*} [Fintype ι]
lemma ZBe (p:ι→ M) (w:ι→ M→ ℝ) (r0:ι→ ℝ)
    (hw: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (w i))
    (hnon: ∀ i x,0≤ w i x) (hr0: ∀ i,0 < r0 i)
    (hreg: ∀ i,zbU (p i) (r0 i) ⊆ (ccV (p i)).target)
    (hpos: ∀ i x,0 < w i x↔x∈ zcf (p i) (r0 i))
    {eps:ℝ} (heps:0 < eps):
    ∃ delta:ℝ,0 < delta∧(∀ i,delta≤ r0 i / 2)∧ ∀ r:ι→ ℝ,
      (∀ i,r0 i-delta < r i∧r i < r0 i)→
      (∀ i,0 < r i)∧
      (∀ i,ContMDiff pM 𝓘(ℝ) ∞ (zd5 (p i) (w i) (r0 i) (r i)))∧
      (∀ i x,0 < zd5 (p i) (w i) (r0 i) (r i) x↔
        x∈ zcf (p i) (r i))∧
      (∀ i,tsupport (zd5 (p i) (w i) (r0 i) (r i)) ⊆
        zdW (p i) (r i))∧
      (∀ i x,|zd5 (p i) (w i) (r0 i) (r i) x-w i x| < eps):=by
  classical
  choose d hd hdR hnear using fun i=>ZQ1
    (p i) (w i) (hw i) (hnon i) (hr0 i) (hreg i) (hpos i) heps
  obtain ⟨delta,hdelta,_,hsmall⟩:=zgo d hd
  refine ⟨delta,hdelta,(fun i=>(hsmall i).trans (hdR i)),?_⟩
  intro r hr
  have hri (i:ι):r0 i-d i < r i:=by
    have:=hsmall i
    linarith [(hr i).1]
  have hres (i:ι):=hnear i (r i) (hri i) (hr i).2
  refine ⟨?_,fun i=>(hres i).1,fun i=>(hres i).2.1,
    fun i=>(hres i).2.2.1,fun i=>(hres i).2.2.2⟩
  intro i
  linarith [hdR i,hr0 i,hri i]
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma ZwT (p:M) (w:M→ ℝ)
    (hw:ContMDiff pM 𝓘(ℝ) ∞ w) {r0 R:ℝ}
    (hreg0:zbU p r0 ⊆ (ccV p).target)
    (hR:R^2 < r0^2):
    ∃ a:M→ ℝ,ContMDiff pM 𝓘(ℝ) ∞ a∧
      tsupport a ⊆ zcf p r0∧
      ∀ r:ℝ,r^2≤ R^2→ zd5 p w r0 r=
        fun x=>a x * zea p r x:=by
  have hreg:=(ztx p hR.le).trans hreg0
  have hK:=zru p R hreg
  have hKO:=zSi p hR hreg
  obtain ⟨B,hB,hKB,hBc⟩:=hK.exists_isOpen_closure_subset
    ((zvU p r0).mem_nhdsSet.mpr hKO)
  obtain ⟨chi,hchi,_,hsupp,hchiK⟩:=
    exists_contMDiff_support_eq_eq_one_iff (I:=pM) (n:=(⊤ :ℕ∞))
      hB hK.isClosed hKB
  let a:M→ ℝ:=fun x=>chi x * (w x / zea p r0 x)
  have haS:tsupport a ⊆ zcf p r0:=by
    apply Subset.trans (b:=tsupport chi)
    · apply closure_mono
      intro x hx hzero
      exact hx (by simp only [a,hzero,zero_mul])
    · change closure (Function.support chi) ⊆ _
      rw [hsupp]
      exact hBc
  have ha:ContMDiff pM 𝓘(ℝ) ∞ a:=by
    apply contMDiff_of_tsupport
    intro x hx
    have hp:=(zoB p x r0).mpr (haS hx)
    exact (hchi x).mul ((hw x).div₀
      ((zoC p r0 hreg0).1 x) hp.ne')
  refine ⟨a,ha,haS,?_⟩
  intro r hr
  funext x
  by_cases hz:zea p r x=0
  · simp only [zd5,hz,zero_div,mul_zero]
  · have hreg':=(ztx p hr).trans hreg
    have hx:=(zoC p r hreg').2 (subset_tsupport _ hz)
    have hchi1:=(hchiK x).mp (zSh p hr hx)
    simp only [a,hchi1,one_mul,zd5]
    ring
end SR.FS
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace SR.zax
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zjM {K U:Set E} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ V:Set E,IsOpen V∧K ⊆ V∧IsCompact (closure V)∧closure V ⊆ U:=by
  obtain ⟨r,hr⟩:=hK.isBounded.subset_ball (0:E)
  obtain ⟨V,hV,hKV,hVU⟩:=hK.exists_isOpen_closure_subset
    ((hU.inter isOpen_ball).mem_nhdsSet.mpr (subset_inter hKU hr))
  refine ⟨V,hV,hKV,?_,fun x hx=>(hVU hx).1⟩
  exact (isCompact_closedBall (0:E) r).of_isClosed_subset isClosed_closure
    (fun x hx=>ball_subset_closedBall (hVU hx).2)
lemma zky {K U:Set E} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ χ:E→ ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ∧
      (∀ x,χ x∈ Icc (0:ℝ) 1)∧tsupport χ ⊆ U∧ ∀ x∈ K,χ x=1:=by
  obtain ⟨V,hV,hKV,hVc,hVU⟩:=zjM hK hU hKU
  have hχex: ∃ χ:E→ ℝ,ContDiff ℝ (⊤ :ℕ∞) χ∧range χ ⊆ Icc 0 1∧
      Function.support χ=V∧ ∀ x,χ x=1↔x∈ K:=by
    obtain ⟨f₀,hf₀s,hf₀,hf₀r⟩:=hV.exists_contDiff_support_eq (n:=(⊤ :ℕ∞))
    obtain ⟨g₀,hg₀s,hg₀,hg₀r⟩:=hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n:=(⊤ :ℕ∞))
    have hpos: ∀ x,f₀ x + g₀ x≠ 0:=fun x hx=>by
      have hf0:f₀ x=0:=by linarith [(hf₀r ⟨x,rfl⟩).1,(hg₀r ⟨x,rfl⟩).1]
      have hg0:g₀ x=0:=by linarith [(hf₀r ⟨x,rfl⟩).1,(hg₀r ⟨x,rfl⟩).1]
      have hnv:x ∉ V:=by rw [← hf₀s]; exact not_not.mpr hf0
      have hnk:x ∉ Kᶜ:=by rw [← hg₀s]; exact not_not.mpr hg0
      exact hnv (hKV (not_not.mp hnk))
    refine ⟨fun x=>f₀ x / (f₀ x + g₀ x),hf₀.div (hf₀.add hg₀) hpos,?_,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      have ha:0 < f₀ x + g₀ x:=lt_of_le_of_ne (add_nonneg (hf₀r ⟨x,rfl⟩).1 (hg₀r ⟨x,rfl⟩).1) (Ne.symm (hpos x))
      exact ⟨div_nonneg (hf₀r ⟨x,rfl⟩).1 ha.le,(div_le_one ha).mpr (le_add_of_nonneg_right (hg₀r ⟨x,rfl⟩).1)⟩
    · ext x
      simp only [Function.mem_support,ne_eq,div_eq_zero_iff,hpos x,or_false]
      exact (hf₀s ▸ Iff.rfl:x∈ Function.support f₀↔x∈ V)
    · intro x
      constructor
      · intro h1
        have hfg:f₀ x=f₀ x + g₀ x:=(div_eq_one_iff_eq (hpos x)).mp h1
        have hg0:g₀ x=0:=by linarith
        have hnk:x ∉ Kᶜ:=by rw [← hg₀s]; exact not_not.mpr hg0
        exact not_not.mp hnk
      · intro hx
        have hg0:g₀ x=0:=by by_contra h; exact (hg₀s ▸ h:x∈ Kᶜ) hx
        simp only [hg0,add_zero]
        exact div_self (by simpa [hg0] using hpos x)
  obtain ⟨χ,hχ,hχr,hχs,hχone⟩:=hχex
  have hs:tsupport χ=closure V:=by
    change closure (Function.support χ)=closure V
    rw [hχs]
  refine ⟨χ,hχ,?_,fun x=>hχr (mem_range_self x),?_,?_⟩
  · change IsCompact (tsupport χ)
    rw [hs]
    exact hVc
  · rw [hs]
    exact hVU
  · exact fun x hx=>(hχone x).mpr hx
lemma zE3 {K U:Set E} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ W:Set E,IsOpen W∧K ⊆ W∧W ⊆ U∧
      ∃ φ χ:E→ ℝ,ContDiff ℝ ∞ φ∧ContDiff ℝ ∞ χ∧
        HasCompactSupport φ∧HasCompactSupport χ∧
        (∀ x,φ x∈ Icc (0:ℝ) 1)∧(∀ x,χ x∈ Icc (0:ℝ) 1)∧
        tsupport χ ⊆ U∧tsupport φ ⊆ U∧
        (∀ x∈ W,φ x=1)∧(∀ x∈ tsupport φ,χ x=1):=by
  obtain ⟨V,hV,hKV,hVc,hVU⟩:=zjM hK hU hKU
  obtain ⟨W,hW,hKW,hWc,hWV⟩:=zjM hK hV hKV
  obtain ⟨φ,hφ,hφc,hφr,hφs,hφone⟩:=zky hWc hV hWV
  obtain ⟨χ,hχ,hχc,hχr,hχs,hχone⟩:=zky hVc hU hVU
  refine ⟨W,hW,hKW,?_,φ,χ,hφ,hχ,hφc,hχc,hφr,hχr,hχs,
    hφs.trans (subset_closure.trans hVU),?_,?_⟩
  · exact subset_closure.trans (hWV.trans (subset_closure.trans hVU))
  · exact fun x hx=>hφone x (subset_closure hx)
  · exact fun x hx=>hχone x (subset_closure (hφs hx))
omit [FiniteDimensional ℝ E] in
lemma ZgQ {χ f:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hχ:ContDiff ℝ ∞ χ)
    (hf:ContDiffOn ℝ ∞ f U) (hs:tsupport χ ⊆ U):
    ContDiff ℝ ∞ (fun x=>χ x * f x):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ U
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have hn:x ∉ tsupport χ:=fun h=>hx (hs h)
    have hz:=notMem_tsupport_iff_eventuallyEq.mp hn
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    exact (congrArg (fun t:ℝ=>t * f y) hy).trans (zero_mul _)
omit [FiniteDimensional ℝ E] in
lemma ZgR {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ:E→ ℝ} {f:E→ F} {U:Set E}
    (hU:IsOpen U) (hχ:ContDiff ℝ ∞ χ)
    (hf:ContDiffOn ℝ ∞ f U) (hs:tsupport χ ⊆ U):
    ContDiff ℝ ∞ (fun x=>χ x • f x):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hn:x ∉ tsupport χ:=fun h=>hx (hs h)
    have hz:=notMem_tsupport_iff_eventuallyEq.mp hn
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    exact (congrArg (fun t:ℝ=>t • f y) hy).trans (zero_smul ℝ _)
lemma zfT {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U:Set E} (hK:IsCompact K) (hU:IsOpen U) (hKU:K ⊆ U)
    {f:E→ F} (hf:ContDiffOn ℝ ∞ f U):
    ∃ W:Set E,IsOpen W∧K ⊆ W∧W ⊆ U∧
      ∃ g:E→ F,ContDiff ℝ ∞ g∧EqOn g f W:=by
  obtain ⟨W,hW,hKW,hWU,φ,χ,hφ,_,_,_,_,_,_,hφs,hφone,_⟩:=
    zE3 hK hU hKU
  exact ⟨W,hW,hKW,hWU,fun x=>φ x • f x,
    ZgR hU hφ hf hφs,fun x hx=>by simp only [hφone x hx,one_smul]⟩
end SR.zax
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def localize (p:M) (ψ:M→ ℝ) (f:M→ V):Base→ V:=
  (chart p).target.indicator (fun x=>(ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x))
lemma zsh (p:M) (ψ:M→ ℝ) (f:M→ V) {x:M}
    (hx:x∈ (chart p).source):
    localize p ψ f (chart p x)=(ψ x) ^ 2 • f x:=by
  rw [localize,indicator_of_mem ((chart p).map_source hx),(chart p).left_inv hx]
lemma ZDK (p:M) (ψ:M→ ℝ) (f:M→ V) {x:Base}
    (hx:x ∉ (chart p) '' tsupport ψ):localize p ψ f x=0:=by
  by_cases ht:x∈ (chart p).target
  · have hψ:ψ ((chart p).symm x)=0:=by
      apply image_eq_zero_of_notMem_tsupport
      intro hp
      exact hx ⟨(chart p).symm x,hp,(chart p).right_inv ht⟩
    simp only [localize,indicator_of_mem ht,hψ,zero_pow (by decide:2≠ 0),zero_smul]
  · exact indicator_of_notMem ht _
variable [CompactSpace M]
lemma zAb (p:M) {ψ:M→ ℝ} (hψ:tsupport ψ ⊆ (chart p).source)
    (f:M→ V):tsupport (localize p ψ f) ⊆ (chart p) '' tsupport ψ:=by
  have hK:IsCompact ((chart p) '' tsupport ψ):=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn ((chart p).continuousOn.mono hψ)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (ZDK p ψ f hn)
lemma zjW (p:M) {ψ:M→ ℝ} (hψ:tsupport ψ ⊆ (chart p).source)
    (f:M→ V):HasCompactSupport (localize p ψ f):=
  ((isClosed_tsupport ψ).isCompact.image_of_continuousOn
    ((chart p).continuousOn.mono hψ)).of_isClosed_subset (isClosed_tsupport _) (zAb p hψ f)
lemma zsi (p:M) {ψ:M→ ℝ}
    (hψ:tsupport ψ ⊆ (chart p).source) (f:M→ V):
    tsupport (localize p ψ f) ⊆ (chart p) '' (tsupport ψ ∩ tsupport f):=by
  have hsub:tsupport ψ ∩ tsupport f ⊆ (chart p).source:=fun _ hx=>hψ hx.1
  have hK:IsCompact ((chart p) '' (tsupport ψ ∩ tsupport f)):=
    ((isClosed_tsupport ψ).inter (isClosed_tsupport f)).isCompact.image_of_continuousOn
      ((chart p).continuousOn.mono hsub)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_cases ht:x∈ (chart p).target
  · by_contra hn
    have heq:localize p ψ f x=0:=by
      by_cases ha:ψ ((chart p).symm x)=0
      · simp [localize,ht,ha]
      by_cases hb:f ((chart p).symm x)=0
      · simp [localize,ht,hb]
      exact False.elim (hn ⟨(chart p).symm x,
        ⟨subset_tsupport ψ ha,subset_tsupport f hb⟩,(chart p).right_inv ht⟩)
    exact hx heq
  · exact False.elim (hx (indicator_of_notMem ht _))
variable [IsManifold pM ∞ M]
lemma zdf (p:M) {ψ:M→ ℝ} (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart p).source) {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f):ContDiff ℝ ∞ (localize p ψ f):=by
  have hlocal:ContDiffOn ℝ ∞
      (fun x=>(ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target:=by
    exact (((hψ.comp_contMDiffOn (zd1 p)).pow 2).smul
      (hf.comp_contMDiffOn (zd1 p))).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport (localize p ψ f)
  case neg=>exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hxI:=zAb p hsupp f hx
  obtain ⟨y,hy,hxy⟩:=hxI
  have hxT:x∈ (chart p).target:=hxy ▸ (chart p).map_source (hsupp hy)
  apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
  filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
  exact indicator_of_mem hz _
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def restore (p:M) (χ:M→ ℝ) (h:Base→ V):M→ V:=
  (chart p).source.indicator (fun x=>χ x • h (chart p x))
lemma ze2 (p:M) {χ:M→ ℝ}
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (hs:tsupport χ ⊆ (chart p).source) {h:Base→ V} (hh:ContDiff ℝ ∞ h):
    ContMDiff pM 𝓘(ℝ,V) ∞ (restore p χ h):=by
  apply (zJF (chart p).open_source
    (isClosed_tsupport χ) hs
    (hχ.contMDiffOn.smul (hh.contMDiff.comp_contMDiffOn (chart_smooth p))) ?_).1
  intro x _ hx
  change χ x • h (chart p x)=0
  rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
omit [IsManifold pM ∞ M] in
lemma ZeM (p:M) (χ:M→ ℝ) (h k:Base→ V):
    restore p χ (h - k)=restore p χ h - restore p χ k:=by
  funext x
  by_cases hx:x∈ (chart p).source <;>
    simp [restore,hx,smul_sub]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def smooth (r:ℕ) (s:ℝ) (f:M→ V):M→ V:=
  ∑ i:A.centers,restore (i:M) (A.outer i) (zd3 r s (localize (i:M) (A.weight i) f))
public def error (r:ℕ) (s:ℝ) (f:M→ V):M→ V:=
  ∑ i:A.centers,restore (i:M) (A.outer i) (residual s r (localize (i:M) (A.weight i) f))
variable [CompactSpace M]
lemma zol (r:ℕ) {s:ℝ} (hs:0 < s) {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f):
    ContMDiff pM 𝓘(ℝ,V) ∞ (A.smooth r s f):=by
  have heq:A.smooth r s f=fun x=> ∑ i:A.centers,
      restore (i:M) (A.outer i) (zd3 r s (localize (i:M) (A.weight i) f)) x:=by
    funext x
    simp only [smooth,Finset.sum_apply]
  rw [heq]
  apply ContMDiff.sum
  intro i _
  exact ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (zr1 r hs (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf))
omit [CompactSpace M] in
lemma ZPh (i:A.centers) (f:M→ V) (x:M):
    restore (i:M) (A.outer i) (localize (i:M) (A.weight i) f) x=
      (A.weight i x) ^ 2 • f x:=by
  by_cases hx:x∈ (chart (i:M)).source
  · rw [restore,indicator_of_mem hx,zsh _ _ _ hx]
    by_cases hzero:A.weight i x=0
    · simp only [hzero,zero_pow (by decide:2≠ 0),zero_smul,smul_zero]
    · rw [A.outer_one i x (subset_tsupport _ hzero),one_smul]
  · have hz:A.weight i x=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hx (A.weight_support i h))
    simp only [restore,indicator_of_notMem hx,hz,zero_pow (by decide:2≠ 0),zero_smul]
omit [CompactSpace M] in
lemma zGT (f:M→ V):
    (∑ i:A.centers,restore (i:M) (A.outer i) (localize (i:M) (A.weight i) f))=f:=by
  funext x
  simp only [Finset.sum_apply,A.ZPh]
  rw [← Finset.sum_smul,A.partition,one_smul]
omit [CompactSpace M] in
lemma ZgG (r:ℕ) (s:ℝ) (f:M→ V):
    f - A.smooth r s f=A.error r s f:=by
  conv_lhs=>lhs; rw [← A.zGT f]
  unfold smooth error
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ZeM,zrW]
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zZR (p:M) {ψ:M→ ℝ} (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart p).source) {f:M→ V}
    (hf:ContMDiffOn pM 𝓘(ℝ,V) ∞ f (chart p).source):
    ContDiff ℝ ∞ (localize p ψ f):=by
  have hfc:=hf.comp (zd1 p) (chart p).mapsTo_symm
  have hlocal:ContDiffOn ℝ ∞
      (fun x=>(ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target:=
    (((hψ.comp_contMDiffOn (zd1 p)).pow 2).smul hfc).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport (localize p ψ f)
  case neg=>exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  obtain ⟨y,hy,hxy⟩:=zAb p hsupp f hx
  have hxT:x∈ (chart p).target:=hxy ▸ (chart p).map_source (hsupp hy)
  apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
  filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
  exact indicator_of_mem hz _
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
public def zdm (i:A.centers) (u: ∀ x,E x) (x:M):F:=
  (e i).continuousLinearMapAt ℝ x (u x)
public def zcd (i:A.centers) (u: ∀ x,E x):Base→ F:=
  localize (i:M) (A.weight i) (A.zdm e i u)
public def zaL (i:A.centers) (h:Base→ F) (x:M):E x:=
  A.outer i x • (e i).symmL ℝ x (h (chart (i:M) x))
public def ziZ (r:ℕ) (s:ℝ) (u: ∀ x,E x) (x:M):E x:=
  ∑ i:A.centers,A.zaL e i (zd3 r s (A.zcd e i u)) x
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma ztt (i:A.centers) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ContMDiffOn pM 𝓘(ℝ,F) ∞ (A.zdm e i u) (chart (i:M)).source:=by
  have h:=((e i).contMDiffOn_section_iff (chart (i:M)).open_source (hdomain i)).mp
    hu.contMDiffOn
  apply h.congr
  intro x hx
  exact (e i).continuousLinearMapAt_apply_of_mem ℝ (hdomain i hx) (u x)
variable [CompactSpace M]
lemma zgW (i:A.centers) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ContDiff ℝ ∞ (A.zcd e i u):=
  zZR (i:M) (A.weight_smooth i) (A.weight_support i)
    (A.ztt e hdomain i hu)
omit [CompactSpace M] in
lemma zmy (i:A.centers) {h:Base→ F} (hh:ContDiff ℝ ∞ h):
    ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (A.zaL e i h x)):=by
  have hsec:ContMDiffOn pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x ((e i).symmL ℝ x (h (chart (i:M) x))))
      (chart (i:M)).source:=by
    apply ((e i).contMDiffOn_section_iff (chart (i:M)).open_source (hdomain i)).mpr
    apply (hh.contMDiff.comp_contMDiffOn (chart_smooth (i:M))).congr
    intro x hx
    rw [← (e i).continuousLinearMapAt_apply_of_mem ℝ (hdomain i hx),
      (e i).continuousLinearMapAt_symmL (hdomain i hx)]
    rfl
  exact (A.outer_smooth i).contMDiffOn.smul_section_of_tsupport
    (chart (i:M)).open_source (A.outer_support i) hsec
lemma Zl4 (r:ℕ) {s:ℝ} (hs:0 < s) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (A.ziZ e r s u x)):=by
  apply ContMDiff.sum_section
  intro i _
  exact A.zmy e hdomain i
    (zr1 r hs (A.zgW e hdomain i hu))
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
lemma Zl3 (i:A.centers) (f g:Base→ F) (x:M):
    A.zaL e i (f - g) x=A.zaL e i f x - A.zaL e i g x:=by
  simp only [zaL,Pi.sub_apply,map_sub,smul_sub]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma Zl2 (i:A.centers) (u: ∀ x,E x) (x:M):
    A.zaL e i (A.zcd e i u) x=(A.weight i x) ^ 2 • u x:=by
  by_cases hx:x∈ (chart (i:M)).source
  · rw [zaL,zcd,zsh _ _ _ hx,zdm,map_smul,
      (e i).symmL_continuousLinearMapAt (hdomain i hx)]
    by_cases hz:A.weight i x=0
    · simp [hz]
    · rw [A.outer_one i x (subset_tsupport _ hz),one_smul]
  · have ho:A.outer i x=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hx (A.outer_support i h))
    have hw:A.weight i x=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hx (A.weight_support i h))
    simp only [zaL,ho,hw,zero_smul,zero_pow (by decide:2≠ 0)]
lemma zyF (u: ∀ x,E x) (x:M):
    (∑ i:A.centers,A.zaL e i (A.zcd e i u) x)=u x:=by
  simp_rw [A.Zl2 e hdomain]
  rw [← Finset.sum_smul,A.partition x,one_smul]
lemma Zl8 (r:ℕ) (s:ℝ) (u: ∀ x,E x) (x:M):
    u x - A.ziZ e r s u x=
      ∑ i:A.centers,A.zaL e i (residual s r (A.zcd e i u)) x:=by
  rw [← A.zyF e hdomain u x]
  unfold ziZ
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← A.Zl3,← zrW]
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zwS (p:M) (ψ:M→ ℝ) (f g:M→ V):
    localize p ψ (f + g)=localize p ψ f + localize p ψ g:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,smul_add]
lemma zuk (p:M) (ψ:M→ ℝ) (a:ℝ) (f:M→ V):
    localize p ψ (a • f)=a • localize p ψ f:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,smul_smul,mul_comm]
lemma ZPf (p:M) (χ:M→ ℝ) (f g:Base→ V):
    restore p χ (f + g)=restore p χ f + restore p χ g:=by
  funext x
  by_cases hx:x∈ (chart p).source <;> simp [restore,hx,smul_add]
lemma ZeL (p:M) (χ:M→ ℝ) (a:ℝ) (f:Base→ V):
    restore p χ (a • f)=a • restore p χ f:=by
  funext x
  by_cases hx:x∈ (chart p).source <;> simp [restore,hx,smul_smul,mul_comm]
variable [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zgj (r:ℕ) (s a:ℝ) (f:M→ V):
    A.smooth r s (a • f)=a • A.smooth r s f:=by
  unfold smooth
  simp_rw [zuk,zWX,ZeL]
  rw [Finset.smul_sum]
variable [CompactSpace M]
lemma Zf7 (r:ℕ) {s:ℝ} (hs:0 < s) {f g:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f) (hg:ContMDiff pM 𝓘(ℝ,V) ∞ g):
    A.smooth r s (f + g)=A.smooth r s f + A.smooth r s g:=by
  unfold smooth
  simp_rw [zwS]
  have heq (i:A.centers):=zWU r hs
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hg)
  simp_rw [heq,ZPf]
  rw [Finset.sum_add_distrib]
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Topology
namespace SR.FS
open Set WE
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zC3 {O K:Set Base}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hχK:tsupport χ ⊆ K)
    {T:Base→ Base} (hT:ContDiffOn ℝ ∞ T O) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WB Set.univ s m C f→
      WB Set.univ s m (D * C) (fun x=>χ x • f (T x)):=by
  obtain ⟨U,hU,hKU,hUO,hUc⟩:=exists_open_between_and_isCompact_closure hK hO hKO
  have hsub:U ⊆ O:=subset_closure.trans hUO
  obtain ⟨A,hA,hbA⟩:=zjm hO.uniqueDiffOn hUc hUO hχ.contDiffOn m
  obtain ⟨B,hB,hbB⟩:=zjm hO.uniqueDiffOn hUc hUO hT m
  refine ⟨2 ^ m * A * ((m.factorial:ℝ) * B ^ m),by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hTj: ∀ j,1≤ j→ j≤ m→ ∀ x∈ U,
      ‖iteratedFDerivWithin ℝ j T U x‖ ≤ B:=by
    intro j _ hj x hx
    have ht:ContDiffAt ℝ (j:ℕ∞ω) T x:=
      (hT.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hsub hx))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h:=hbB j hj x (subset_closure hx)
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
  have hχb:WB U s m A χ:=by
    intro j hj x hx
    have ht:ContDiffAt ℝ (j:ℕ∞ω) χ x:=(hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h:=hbA j hj x (subset_closure hx)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs1)).trans h
  have hc:=hb.zgY hU.uniqueDiffOn uniqueDiffOn_univ hs hs1 hB hC
    (hT.mono hsub) hf.contDiffOn (fun _ _=>mem_univ _) hTj
  have hcomp:ContDiffOn ℝ ∞ (fun x=>f (T x)) U:=
    hf.contDiffOn.comp (hT.mono hsub) (fun _ _=>mem_univ _)
  have hp:=hχb.smul_real hU.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (by positivity) hχ.contDiffOn hcomp hc
  have hlocal:ContDiffOn ℝ ∞ (fun x=>χ x • f (T x)) U:=hχ.contDiffOn.smul hcomp
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx:x∈ U
  · have ht:ContDiffAt ℝ (j:ℕ∞ω) (fun x=>χ x • f (T x)) x:=
      (hlocal.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hU.mem_nhds hx)
    have h:=hp j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx] at h
    convert h using 1
    ring
  · have hxK:x ∉ K:=fun hk=>hx (hKU hk)
    have hxχ:x ∉ tsupport χ:=fun hx'=>hxK (hχK hx')
    have heq:(fun y=>χ y • f (T y))=ᶠ[𝓝 x] (fun _=>(0:V)):=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy,zero_smul]
    have hd:=(heq.iteratedFDeriv ℝ j).self_of_nhds
    rw [hd]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def transition (p q:M):OpenPartialHomeomorph Base Base:=(chart p).symm.trans (chart q)
lemma zjd (p q:M):
    ContDiffOn ℝ ∞ (transition p q) (transition p q).source:=by
  apply ContMDiffOn.contDiffOn
  exact (chart_smooth q).comp
    ((zd1 p).mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpa (i j:A.centers):Base→ ℝ:=localize (i:M) (A.weight i) (A.outer j)
public def zAC (i j:A.centers):Set Base:=
  (chart (i:M)) '' (tsupport (A.weight i) ∩ tsupport (A.outer j))
variable [CompactSpace M]
lemma zFl (i j:A.centers):ContDiff ℝ ∞ (A.zpa i j):=
  zdf (i:M) (A.weight_smooth i) (A.weight_support i) (A.outer_smooth j)
lemma zFm (i j:A.centers):tsupport (A.zpa i j) ⊆ A.zAC i j:=
  zsi (i:M) (A.weight_support i) (A.outer j)
lemma zxb (i j:A.centers):IsCompact (A.zAC i j):=
  ((isClosed_tsupport (A.weight i)).inter (isClosed_tsupport (A.outer j))).isCompact.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (fun _ hx=>A.weight_support i hx.1))
omit [CompactSpace M] in
lemma zxc (i j:A.centers):
    A.zAC i j ⊆ (transition (i:M) (j:M)).source:=by
  rintro x ⟨p,⟨hp,hq⟩,rfl⟩
  have hp':=A.weight_support i hp
  refine ⟨(chart (i:M)).map_source hp',?_⟩
  change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
  rw [(chart (i:M)).left_inv hp']
  exact A.outer_support j hq
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [CompactSpace M] in
lemma zL6 (i j:A.centers) (h:Base→ V):
    localize (i:M) (A.weight i) (restore (j:M) (A.outer j) h)=
      fun x=>A.zpa i j x • h (transition (i:M) (j:M) x):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · simp only [localize,restore,zpa,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [localize,restore,zpa,indicator_of_mem hi,indicator_of_notMem hj,
        hz,smul_zero,zero_smul]
  · simp only [localize,zpa,indicator_of_notMem hi,zero_smul]
lemma Zbv (i j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→ WB Set.univ s m C h→
      WB Set.univ s m (D * C)
        (localize (i:M) (A.weight i) (restore (j:M) (A.outer j) h)):=by
  obtain ⟨D,hD,hb⟩:=zC3 (V:=V)
    (transition (i:M) (j:M)).open_source (A.zxb i j)
    (A.zxc i j) (A.zFl i j) (A.zFm i j)
    (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hbh
  rw [A.zL6]
  exact hb h s C hs hs1 hC hh hbh
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Topology
namespace SR.FS
open Set WE
open JP (Base)
variable {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
private lemma ZeS {U O:Set Base} (hU:IsOpen U)
    (hO:IsOpen O) (hUO:closure U ⊆ O) {f:Base→ V}
    (hf:ContDiffOn ℝ ∞ f O) {m:ℕ} {A:ℝ}
    (hb: ∀ j≤ m,∀ x∈ closure U,‖iteratedFDerivWithin ℝ j f O x‖ ≤ A)
    {s:ℝ} (hs:0 < s) (hs1:s≤ 1):WB U s m A f:=by
  intro j hj x hx
  have ht:ContDiffAt ℝ (j:ℕ∞ω) f x:=
    (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hUO (subset_closure hx)))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
  have h:=hb j hj x (subset_closure hx)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht
    (hUO (subset_closure hx))] at h
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs1)).trans h
lemma zJb {O K:Set Base}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hχK:tsupport χ ⊆ K)
    {L:Base→ V→L[ℝ] W} (hL:ContDiffOn ℝ ∞ L O)
    {T:Base→ Base} (hT:ContDiffOn ℝ ∞ T O) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WB Set.univ s m C f→
      WB Set.univ s m (D * C) (fun x=>χ x • L x (f (T x))):=by
  obtain ⟨U,hU,hKU,hUO,hUc⟩:=exists_open_between_and_isCompact_closure hK hO hKO
  have hsub:U ⊆ O:=subset_closure.trans hUO
  obtain ⟨A,hA,hbA⟩:=zjm hO.uniqueDiffOn hUc hUO hχ.contDiffOn m
  obtain ⟨B,hB,hbB⟩:=zjm hO.uniqueDiffOn hUc hUO hL m
  obtain ⟨E,hE,hbE⟩:=zjm hO.uniqueDiffOn hUc hUO hT m
  refine ⟨2 ^ m * A * (2 ^ m * B * ((m.factorial:ℝ) * E ^ m)),by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hTj: ∀ j,1≤ j→ j≤ m→ ∀ x∈ U,
      ‖iteratedFDerivWithin ℝ j T U x‖ ≤ E:=by
    intro j _ hj x hx
    have ht:ContDiffAt ℝ (j:ℕ∞ω) T x:=
      (hT.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hsub hx))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h:=hbE j hj x (subset_closure hx)
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
  have hχb:=ZeS hU hO hUO hχ.contDiffOn hbA hs hs1
  have hLb:=ZeS hU hO hUO hL hbB hs hs1
  have hc:=hb.zgY hU.uniqueDiffOn uniqueDiffOn_univ hs hs1 hE hC
    (hT.mono hsub) hf.contDiffOn (fun _ _=>mem_univ _) hTj
  have hcomp:ContDiffOn ℝ ∞ (fun x=>f (T x)) U:=
    hf.contDiffOn.comp (hT.mono hsub) (fun _ _=>mem_univ _)
  have hlc:=hLb.clm_apply hU.uniqueDiffOn hs.le (zero_le_one.trans hB)
    (by positivity) (hL.mono hsub) hcomp hc
  have hlcs:ContDiffOn ℝ ∞ (fun x=>L x (f (T x))) U:=
    (hL.mono hsub).clm_apply hcomp
  have hp:=hχb.smul_real hU.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (by positivity) hχ.contDiffOn hlcs hlc
  have hlocal:=hχ.contDiffOn.smul hlcs
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx:x∈ U
  · have ht:ContDiffAt ℝ (j:ℕ∞ω) (fun x=>χ x • L x (f (T x))) x:=
      (hlocal.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hU.mem_nhds hx)
    have h:=hp j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx] at h
    convert h using 1
    ring
  · have hxχ:x ∉ tsupport χ:=fun h=>hx (hKU (hχK h))
    have heq:(fun y=>χ y • L y (f (T y)))=ᶠ[𝓝 x] (fun _=>(0:W)):=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy,zero_smul]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
public def zpK (i j:A.centers) (x:Base):F→L[ℝ] F:=
  (e j).coordChangeL ℝ (e i) ((chart (i:M)).symm x)
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma zIw (i j:A.centers):
    ContDiffOn ℝ ∞ (A.zpK e i j) (transition (i:M) (j:M)).source:=by
  apply ContMDiffOn.contDiffOn
  apply (contMDiffOn_coordChangeL (e j) (e i)).comp
    ((zd1 (i:M)).mono (fun _ hx=>hx.1))
  intro x hx
  exact ⟨hdomain j hx.2,hdomain i ((chart (i:M)).map_target hx.1)⟩
omit [ContMDiffVectorBundle ∞ F E pM] in
lemma Zl1 (i j:A.centers) (h:Base→ F):
    A.zcd e i (A.zaL e j h)=
      fun x=>A.zpa i j x • A.zpK e i j x
        (h (transition (i:M) (j:M) x)):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · have hbi:=hdomain i ((chart (i:M)).map_target hi)
      have hbj:=hdomain j hj
      simp only [zcd,zdm,localize,indicator_of_mem hi,
        zaL,map_smul,zpa,zpK]
      rw [(e i).continuousLinearMapAt_apply_of_mem ℝ hbi,
        (e j).symmL_apply (R:=ℝ) hbj,← (e j).coordChangeL_apply (R:=ℝ) (e i) ⟨hbj,hbi⟩,smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [zcd,zdm,localize,indicator_of_mem hi,
        zaL,hz,zero_smul,map_zero,smul_zero,zpa]
  · simp only [zcd,localize,zpa,indicator_of_notMem hi,zero_smul]
variable [CompactSpace M]
lemma Zl6 (i j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ F) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→ WB Set.univ s m C h→
      WB Set.univ s m (D * C)
        (A.zcd e i (A.zaL e j h)):=by
  obtain ⟨D,hD,hb⟩:=zJb
    (transition (i:M) (j:M)).open_source (A.zxb i j)
    (A.zxc i j) (A.zFl i j) (A.zFm i j)
    (A.zIw e hdomain i j) (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hbh
  rw [A.Zl1 e hdomain]
  exact hb h s C hs hs1 hC hh hbh
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
public def znu (s:ℝ) (m:ℕ) (C:ℝ) (u: ∀ x,E x):Prop:=
  ∀ i:A.centers,WB univ s m C (A.zcd e i u)
lemma zIv {ι:Type*} (b:Finset ι) (i:A.centers) (u:ι→ ∀ x,E x):
    A.zcd e i (fun x=> ∑ k∈ b,u k x)=
      fun x=> ∑ k∈ b,A.zcd e i (u k) x:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target <;>
    simp [zcd,localize,zdm,hx,Finset.smul_sum]
variable [ContMDiffVectorBundle ∞ F E pM] [CompactSpace M]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma zCN (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:A.centers→ Base→ F) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (h i))→
      (∀ i,WB univ s m C (h i))→
      A.znu e s m (D * C)
        (fun x=> ∑ i:A.centers,A.zaL e i (h i) x):=by
  classical
  choose D hD hbound using fun i j:A.centers=>A.Zl6 e hdomain i j m
  refine ⟨∑ i:A.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro h s C hs hs1 hC hh hb i
  have hf (j:A.centers):ContDiff ℝ ∞
      (A.zcd e i (A.zaL e j (h j))):=
    A.zgW e hdomain i (A.zmy e hdomain j (hh j))
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j * C)
    (fun j=>A.zcd e i (A.zaL e j (h j)))
    (fun j _=>(hf j).contDiffOn)
    (fun j _=>hbound i j (h j) s C hs hs1 hC (hh j) (hb j))
  rw [A.zIv]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum
    (fun k _=>Finset.sum_nonneg (fun j _=>hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory WE
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zWY (n m:ℕ) {s t C:ℝ}
    (hs:0 < s) (ht:0 < t) {f:Base→ E}
    (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hb:WB Set.univ t m C f):
    WB Set.univ t m ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ n) * C)
      (zd3 n s f):=by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  have h:=zK8 n j hs hf hfc (C:=C / t ^ j)
    (fun y=>by simpa only [iteratedFDerivWithin_univ] using hb.zgn ht hj (Set.mem_univ y)) x
  calc
    _≤ t ^ j * ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ n) * (C / t ^ j)):=
      mul_le_mul_of_nonneg_left h (pow_nonneg ht.le _)
    _=_:=by field_simp
public def ziX (n m:ℕ):ℝ:=
  ∑ j∈ Finset.range (m + 1),zoY n j
lemma ztj (n m:ℕ):0≤ ziX n m:=
  Finset.sum_nonneg (fun j _=>zLp n j)
lemma zWZ (n m:ℕ) {s C:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hb: ∀ x,‖f x‖ ≤ C):
    WB Set.univ s m (ziX n m * C) (zd3 n s f):=by
  have hC:0≤ C:=(norm_nonneg (f 0)).trans (hb 0)
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  have h:=zWW n j hs hf hb x
  have hsum:zoY n j≤ ziX n m:=
    Finset.single_le_sum (fun i _=>zLp n i) (Finset.mem_range.mpr (by omega))
  calc
    _≤ s ^ j * ((s ^ j)⁻¹ * zoY n j * C):=
      mul_le_mul_of_nonneg_left h (pow_nonneg hs.le _)
    _=zoY n j * C:=by field_simp
    _≤ _:=mul_le_mul_of_nonneg_right hsum hC
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory WE
open JP (Base)
public def ze3 (r:ℕ):ℝ:=
  (∑ j∈ Finset.range (r + 1),zkt r j) +
    (1 + ∫ y,‖kernel 0 y‖) ^ r
lemma zH4 {r j:ℕ} (hj:j≤ r):
    zkt r j≤ ze3 r:=by
  have h:zkt r j≤
      ∑ i∈ Finset.range (r + 1),zkt r i:=
    Finset.single_le_sum (fun i _=>zyy r i)
      (Finset.mem_range.mpr (by omega))
  exact h.trans (le_add_of_nonneg_right (pow_nonneg
    (add_nonneg zero_le_one (integral_nonneg fun _=>norm_nonneg _)) r))
lemma ZeA (r:ℕ):
    (1 + ∫ y,‖kernel 0 y‖) ^ r≤ ze3 r:=
  le_add_of_nonneg_left (Finset.sum_nonneg fun i _=>zyy r i)
lemma ziz (r:ℕ):0≤ ze3 r:=
  (zyy r 0).trans (zH4 (Nat.zero_le r))
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma Zjh (r m:ℕ) {s t τ B C:ℝ}
    (hτ:0 < τ) (hτs:τ≤ s) (hst:s≤ t)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hBr:WB Set.univ t r B f)
    (hCm:WB Set.univ t m C f):
    WB Set.univ τ m
      (ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r))
      (f - zd3 r s f):=by
  have hs:0 < s:=hτ.trans_le hτs
  have ht:0 < t:=hs.trans_le hst
  have hτt:τ≤ t:=hτs.trans hst
  have hB:0≤ B:=(norm_nonneg (f 0)).trans (hBr.norm_le (Set.mem_univ 0))
  have hC:0≤ C:=(norm_nonneg (f 0)).trans (hCm.norm_le (Set.mem_univ 0))
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hjr:j≤ r
  · have hbr: ∀ y,‖iteratedFDeriv ℝ r f y‖ ≤ B / t ^ r:=fun y=>by
      simpa only [iteratedFDerivWithin_univ] using hBr.zgn ht le_rfl (Set.mem_univ y)
    have h:=zWV r 0 j hjr hs hf hfc
      (fun y=>by rw [Nat.zero_add]; exact hbr y) x
    rw [Nat.zero_add] at h
    have hp:τ ^ j * s ^ (r - j)≤ s ^ r:=by
      calc
        _≤ s ^ j * s ^ (r - j):=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le hτs j) (pow_nonneg hs.le _)
        _=_:=by rw [← pow_add,Nat.add_sub_of_le hjr]
    calc
      _≤ τ ^ j * (zkt r j * s ^ (r - j) * (B / t ^ r)):=
        mul_le_mul_of_nonneg_left h (pow_nonneg hτ.le _)
      _=(zkt r j * B / t ^ r) * (τ ^ j * s ^ (r - j)):=by ring
      _≤ (zkt r j * B / t ^ r) * s ^ r:=
        mul_le_mul_of_nonneg_left hp (div_nonneg
          (mul_nonneg (zyy _ _) hB) (pow_nonneg ht.le _))
      _=zkt r j * (B * (s / t) ^ r):=by rw [div_pow]; ring
      _≤ ze3 r * (B * (s / t) ^ r):=
        mul_le_mul_of_nonneg_right (zH4 hjr)
          (mul_nonneg hB (pow_nonneg (div_nonneg hs.le ht.le) _))
      _≤ _:=mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hC (pow_nonneg (div_nonneg hτ.le ht.le) _)))
        (ziz r)
  · have hrj:r≤ j:=by omega
    have hbc: ∀ y,‖iteratedFDeriv ℝ j f y‖ ≤ C / t ^ j:=fun y=>by
      simpa only [iteratedFDerivWithin_univ] using hCm.zgn ht hj (Set.mem_univ y)
    have h:=zEG hs r j hf hfc hbc x
    rw [zrW]
    have hp:(τ / t) ^ j≤ (τ / t) ^ r:=
      pow_le_pow_of_le_one (div_nonneg hτ.le ht.le) ((div_le_one ht).mpr hτt) hrj
    calc
      _≤ τ ^ j * ((1 + ∫ y,‖kernel 0 y‖) ^ r * (C / t ^ j)):=
        mul_le_mul_of_nonneg_left h (pow_nonneg hτ.le _)
      _=(1 + ∫ y,‖kernel 0 y‖) ^ r * C * (τ / t) ^ j:=by rw [div_pow]; ring
      _≤ (1 + ∫ y,‖kernel 0 y‖) ^ r * C * (τ / t) ^ r:=
        mul_le_mul_of_nonneg_left hp (mul_nonneg
          (pow_nonneg (add_nonneg zero_le_one (integral_nonneg fun _=>norm_nonneg _)) _) hC)
      _≤ ze3 r * (C * (τ / t) ^ r):=by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (ZeA r)
          (mul_nonneg hC (pow_nonneg (div_nonneg hτ.le ht.le) _))
      _≤ _:=mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hB (pow_nonneg (div_nonneg hs.le ht.le) _)))
        (ziz r)
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle MeasureTheory
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma Zl7 (r m:ℕ):
    ∃ D:ℝ,0≤ D∧
      (∀ (u: ∀ x,E x) (s t C:ℝ),0 < s→ 0 < t→ t≤ 1→ 0≤ C→
        ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
          (fun x=>TotalSpace.mk' F x (u x))→ A.znu e t m C u→
        A.znu e t m (D * (1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C)
          (A.ziZ e r s u))∧
      (∀ (u: ∀ x,E x) (s t C:ℝ),0 < s→ s≤ 1→ 0≤ C→
        ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
          (fun x=>TotalSpace.mk' F x (u x))→ A.znu e t 0 C u→
        A.znu e s m (D * ziX r m * C)
          (A.ziZ e r s u)):=by
  obtain ⟨D,hD,hd⟩:=A.zCN e hdomain m
  refine ⟨D,hD,?_,?_⟩
  · intro u s t C hs ht ht1 hC hu hb
    have hnon:0≤ (1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C:=by positivity
    have h:=hd (fun i=>zd3 r s (A.zcd e i u)) t
      ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C) ht ht1 hnon
      (fun i=>zr1 r hs (A.zgW e hdomain i hu))
      (fun i=>zWY r m hs ht
        (A.zgW e hdomain i hu)
        (zjW (i:M) (A.weight_support i) _) (hb i))
    rw [show A.ziZ e r s u=(fun x=> ∑ i:A.centers,
      A.zaL e i (zd3 r s (A.zcd e i u)) x) from rfl]
    simpa only [mul_assoc] using h
  · intro u s t C hs hs1 hC hu hb
    have h:=hd (fun i=>zd3 r s (A.zcd e i u)) s
      (ziX r m * C) hs hs1
      (mul_nonneg (ztj r m) hC)
      (fun i=>zr1 r hs (A.zgW e hdomain i hu))
      (fun i=>zWZ r m hs
        (A.zgW e hdomain i hu) (fun x=>(hb i).norm_le (mem_univ x)))
    rw [show A.ziZ e r s u=(fun x=> ∑ i:A.centers,
      A.zaL e i (zd3 r s (A.zcd e i u)) x) from rfl]
    simpa only [mul_assoc] using h
variable [CompleteSpace F]
lemma Zl9 (r m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ x,E x) (s t τ B C:ℝ),
      0 < τ→ τ≤ s→ s≤ t→ t≤ 1→ 0≤ B→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
        (fun x=>TotalSpace.mk' F x (u x))→
      A.znu e t r B u→ A.znu e t m C u→
      A.znu e τ m
        (D * ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (fun x=>u x - A.ziZ e r s u x):=by
  obtain ⟨D,hD,hd⟩:=A.zCN e hdomain m
  refine ⟨D,hD,?_⟩
  intro u s t τ B C hτ hτs hst ht1 hB hC hu hb hc
  have hs:0 < s:=hτ.trans_le hτs
  have ht:0 < t:=hs.trans_le hst
  have hτ1:τ≤ 1:=hτs.trans (hst.trans ht1)
  have hsize:0≤ ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r):=
    mul_nonneg (ziz r) (by positivity)
  have h:=hd (fun i=>residual s r (A.zcd e i u)) τ
    (ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r)) hτ hτ1 hsize
    (fun i=>zlx hs r (A.zgW e hdomain i hu))
    (fun i=>by
      rw [← zrW]
      exact Zjh r m hτ hτs hst
        (A.zgW e hdomain i hu)
        (zjW (i:M) (A.weight_support i) _) (hb i) (hc i))
  have heq:(fun x=>u x - A.ziZ e r s u x)=
      fun x=> ∑ i:A.centers,A.zaL e i
        (residual s r (A.zcd e i u)) x:=
    funext (A.Zl8 e hdomain r s u)
  rw [heq]
  simpa only [mul_assoc] using h
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [IsManifold pM ∞ M] in
lemma zul {ι:Type*} (b:Finset ι) (p:M) (ψ:M→ ℝ) (f:ι→ M→ V):
    localize p ψ (∑ i∈ b,f i)=fun x=> ∑ i∈ b,localize p ψ (f i) x:=by
  funext x
  by_cases hx:x∈ (chart p).target <;>
    simp [localize,hx,Finset.sum_apply,Finset.smul_sum]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def WB (t:ℝ) (m:ℕ) (C:ℝ) (f:M→ V):Prop:=
  ∀ i:A.centers,WE.WB Set.univ t m C
    (localize (i:M) (A.weight i) f)
variable [CompactSpace M]
lemma zxB (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:A.centers→ Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (h i))→
      (∀ i,WE.WB Set.univ s m C (h i))→
      A.WB s m (D * C) (∑ i:A.centers,restore (i:M) (A.outer i) (h i)):=by
  classical
  choose D hD hbound using fun i j:A.centers=>A.Zbv (V:=V) i j m
  refine ⟨∑ i:A.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro h s C hs hs1 hC hh hb i
  have hf (j:A.centers):ContDiff ℝ ∞
      (localize (i:M) (A.weight i) (restore (j:M) (A.outer j) (h j))):=
    zdf (i:M) (A.weight_smooth i) (A.weight_support i)
      (ze2 (j:M) (A.outer_smooth j) (A.outer_support j) (hh j))
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j * C)
    (fun j=>localize (i:M) (A.weight i) (restore (j:M) (A.outer j) (h j)))
    (fun j _=>(hf j).contDiffOn)
    (fun j _=>hbound i j (h j) s C hs hs1 hC (hh j) (hb j))
  rw [zul]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum
    (fun k _=>Finset.sum_nonneg (fun j _=>hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold MeasureTheory
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma XEV (r m:ℕ):
    ∃ D:ℝ,0≤ D∧
      (∀ (f:M→ V) (s t C:ℝ),0 < s→ 0 < t→ t≤ 1→ 0≤ C→
        ContMDiff pM 𝓘(ℝ,V) ∞ f→ A.WB t m C f→
        A.WB t m (D * (1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C) (A.smooth r s f))∧
      (∀ (f:M→ V) (s t C:ℝ),0 < s→ s≤ 1→ 0≤ C→
        ContMDiff pM 𝓘(ℝ,V) ∞ f→ A.WB t 0 C f→
        A.WB s m (D * ziX r m * C) (A.smooth r s f)):=by
  obtain ⟨D,hD,hd⟩:=A.zxB (V:=V) m
  refine ⟨D,hD,?_,?_⟩
  · intro f s t C hs ht ht1 hC hf hb
    have hnon:0≤ (1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C:=by positivity
    have h:=hd (fun i=>zd3 r s (localize (i:M) (A.weight i) f)) t
      ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C) ht ht1 hnon
      (fun i=>zr1 r hs
        (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf))
      (fun i=>zWY r m hs ht
        (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
        (zjW (i:M) (A.weight_support i) f) (hb i))
    simpa only [smooth,mul_assoc] using h
  · intro f s t C hs hs1 hC hf hb
    have h:=hd (fun i=>zd3 r s (localize (i:M) (A.weight i) f)) s
      (ziX r m * C) hs hs1
      (mul_nonneg (ztj r m) hC)
      (fun i=>zr1 r hs
        (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf))
      (fun i=>zWZ r m hs
        (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
        (fun x=>(hb i).norm_le (mem_univ x)))
    simpa only [smooth,mul_assoc] using h
variable [CompleteSpace V]
lemma XEX (r m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:M→ V) (s t τ B C:ℝ),
      0 < τ→ τ≤ s→ s≤ t→ t≤ 1→ 0≤ B→ 0≤ C→
      ContMDiff pM 𝓘(ℝ,V) ∞ f→
      A.WB t r B f→ A.WB t m C f→
      A.WB τ m
        (D * ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (f - A.smooth r s f):=by
  obtain ⟨D,hD,hd⟩:=A.zxB (V:=V) m
  refine ⟨D,hD,?_⟩
  intro f s t τ B C hτ hτs hst ht1 hB hC hf hb hc
  have hs:0 < s:=hτ.trans_le hτs
  have ht:0 < t:=hs.trans_le hst
  have hτ1:τ≤ 1:=hτs.trans (hst.trans ht1)
  have hsize:0≤ ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r):=
    mul_nonneg (ziz r) (add_nonneg
      (mul_nonneg hB (pow_nonneg (div_nonneg hs.le ht.le) _))
      (mul_nonneg hC (pow_nonneg (div_nonneg hτ.le ht.le) _)))
  have h:=hd (fun i=>residual s r (localize (i:M) (A.weight i) f)) τ
    (ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r)) hτ hτ1 hsize
    (fun i=>zlx hs r
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf))
    (fun i=>by
      rw [← zrW]
      exact Zjh r m hτ hτs hst
        (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
        (zjW (i:M) (A.weight_support i) f) (hb i) (hc i))
  rw [A.ZgG]
  simpa only [error,mul_assoc] using h
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open WE MeasureTheory
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def za1 (q m:ℕ) (s C:ℝ) (f:Base→ V):Prop:=
  ∀ j≤ q + m,∀ x,s ^ (j - q) * ‖iteratedFDeriv ℝ j f x‖ ≤ C
lemma za1.zgn {q m:ℕ} {s C:ℝ} {f:Base→ V}
    (h:za1 q m s C f) (hs:0 < s) {j:ℕ} (hj:j≤ q + m) (x:Base):
    ‖iteratedFDeriv ℝ j f x‖ ≤ C / s ^ (j - q):=by
  apply (le_div_iff₀ (pow_pos hs _)).mpr
  simpa only [mul_comm] using h j hj x
lemma za1.pfx {q m:ℕ} {s C:ℝ} {f:Base→ V}
    (h:za1 q m s C f) (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    {j:ℕ} (hj:j≤ q + m):
    WB Set.univ 1 j (C / s ^ (j - q)) f:=by
  intro i hi x _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  apply (h.zgn hs (hi.trans hj) x).trans
  exact div_le_div_of_nonneg_left hC (pow_pos hs _)
    (pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le_sub_right hi q))
lemma ZxQ (r q m:ℕ) {s C:ℝ} (hs:0 < s)
    (hC:0≤ C) {f:Base→ V} (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f)
    (hb:WB Set.univ 1 q C f):
    za1 q m s
      (((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) + ziX r m) * C)
      (zd3 r s f):=by
  intro j hj x
  by_cases hjq:j≤ q
  · have hi: ∀ y,‖iteratedFDeriv ℝ j f y‖ ≤ C:=fun y=>by
      simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hb j hjq y (Set.mem_univ y)
    have h:=zK8 r j hs hf hc hi x
    rw [Nat.sub_eq_zero_of_le hjq,pow_zero,one_mul]
    apply h.trans
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (ztj r m)) hC
  · have hi: ∀ y,‖iteratedFDeriv ℝ q f y‖ ≤ C:=fun y=>by
      simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hb q le_rfl y (Set.mem_univ y)
    have h:=ZxO r q (j - q) hs hf hc hi x
    rw [Nat.add_sub_of_le (by omega:q≤ j)] at h
    have hsum:zoY r (j - q)≤ ziX r m:=
      Finset.single_le_sum (fun i _=>zLp r i) (Finset.mem_range.mpr (by omega))
    calc
      _≤ s ^ (j - q) * ((s ^ (j - q))⁻¹ * zoY r (j - q) * C):=
        mul_le_mul_of_nonneg_left h (pow_nonneg hs.le _)
      _=zoY r (j - q) * C:=by field_simp
      _≤ (((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) + ziX r m) * C):=by
        apply mul_le_mul_of_nonneg_right _ hC
        exact hsum.trans (le_add_of_nonneg_left (by positivity))
lemma ZxP (r q m:ℕ) {s t C:ℝ}
    (hs:0 < s) (ht:0 < t) {f:Base→ V}
    (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f)
    (hb:za1 q m t C f):
    za1 q m t ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C)
      (zd3 r s f):=by
  intro j hj x
  have h:=zK8 r j hs hf hc (fun y=>hb.zgn ht hj y) x
  calc
    _≤ t ^ (j - q) * ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) *
        (C / t ^ (j - q))):=mul_le_mul_of_nonneg_left h (pow_nonneg ht.le _)
    _=_:=by field_simp
variable [CompleteSpace V]
lemma ZQV (r q m:ℕ) {s t τ B C:ℝ}
    (hτ:0 < τ) (hτs:τ≤ s) (hst:s≤ t) (ht1:t≤ 1)
    (hB:0≤ B) (hC:0≤ C) {f:Base→ V}
    (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hBr:za1 q r t B f) (hCm:za1 q m t C f):
    za1 q m τ
      (ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r))
      (f - zd3 r s f):=by
  have hs:0 < s:=hτ.trans_le hτs
  have ht:0 < t:=hs.trans_le hst
  have hτt:τ≤ t:=hτs.trans hst
  have hprefix:=hBr.pfx ht ht1 hB (j:=q + r) le_rfl
  intro j hj x
  by_cases hjr:j - q≤ r
  · have hbr: ∀ y,‖iteratedFDeriv ℝ (min j q + r) f y‖ ≤ B / t ^ r:=fun y=>by
      have h:=hprefix.zgn (by norm_num) (show min j q + r≤ q + r by omega)
        (Set.mem_univ y)
      simpa only [one_pow,div_one,iteratedFDerivWithin_univ,Nat.add_sub_cancel_left] using h
    have h:=zWV r (min j q) (j - q) hjr hs hf hfc hbr x
    rw [show min j q + (j - q)=j by omega] at h
    have hp:τ ^ (j - q) * s ^ (r - (j - q))≤ s ^ r:=by
      calc
        _≤ s ^ (j - q) * s ^ (r - (j - q)):=mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hτ.le hτs _) (pow_nonneg hs.le _)
        _=_:=by rw [← pow_add,Nat.add_sub_of_le hjr]
    calc
      _≤ τ ^ (j - q) * (zkt r (j - q) *
          s ^ (r - (j - q)) * (B / t ^ r)):=
        mul_le_mul_of_nonneg_left h (pow_nonneg hτ.le _)
      _=(zkt r (j - q) * B / t ^ r) *
          (τ ^ (j - q) * s ^ (r - (j - q))):=by ring
      _≤ (zkt r (j - q) * B / t ^ r) * s ^ r:=
        mul_le_mul_of_nonneg_left hp (div_nonneg
          (mul_nonneg (zyy _ _) hB) (pow_nonneg ht.le _))
      _=zkt r (j - q) * (B * (s / t) ^ r):=by rw [div_pow]; ring
      _≤ ze3 r * (B * (s / t) ^ r):=
        mul_le_mul_of_nonneg_right (zH4 hjr) (by positivity)
      _≤ _:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (ziz r)
  · have hbc:=fun y=>hCm.zgn ht hj y
    have h:=zEG hs r j hf hfc hbc x
    rw [zrW]
    have hp:(τ / t) ^ (j - q)≤ (τ / t) ^ r:=
      pow_le_pow_of_le_one (by positivity) ((div_le_one ht).mpr hτt) (by omega)
    calc
      _≤ τ ^ (j - q) * ((1 + ∫ y,‖kernel 0 y‖) ^ r * (C / t ^ (j - q))):=
        mul_le_mul_of_nonneg_left h (pow_nonneg hτ.le _)
      _=(1 + ∫ y,‖kernel 0 y‖) ^ r * C * (τ / t) ^ (j - q):=by rw [div_pow]; ring
      _≤ (1 + ∫ y,‖kernel 0 y‖) ^ r * C * (τ / t) ^ r:=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _≤ ze3 r * (C * (τ / t) ^ r):=by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (ZeA r) (by positivity)
      _≤ _:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
        (ziz r)
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold MeasureTheory
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def za1 (q m:ℕ) (s C:ℝ) (f:M→ V):Prop:=
  ∀ i:A.centers,FS.za1 q m s C
    (localize (i:M) (A.weight i) f)
lemma zOw (q m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:A.centers→ Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (h i))→
      (∀ i,FS.za1 q m s C (h i))→
      A.za1 q m s (D * C)
        (∑ i:A.centers,restore (i:M) (A.outer i) (h i)):=by
  classical
  choose D hD hd using fun j:ℕ=>A.zxB (V:=V) j
  refine ⟨∑ j∈ Finset.range (q + m + 1),D j,
    Finset.sum_nonneg (fun j _=>hD j),?_⟩
  intro h s C hs hs1 hC hh hb i j hj x
  have he:0 < s ^ (j - q):=pow_pos hs _
  have ho:=hd j h 1 (C / s ^ (j - q)) zero_lt_one le_rfl
    (div_nonneg hC he.le) hh (fun k=>(hb k).pfx hs hs1 hC hj)
  have hi:=ho i j le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ] at hi
  calc
    _≤ s ^ (j - q) * (D j * (C / s ^ (j - q))):=
      mul_le_mul_of_nonneg_left hi he.le
    _=D j * C:=by field_simp
    _≤ (∑ k∈ Finset.range (q + m + 1),D k) * C:=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _=>hD k) (Finset.mem_range.mpr (by omega))) hC
lemma Zgo (r q m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ f→
      A.za1 q 0 1 C f→ A.za1 q m s
        (D * ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) + ziX r m) * C)
        (A.smooth r s f):=by
  obtain ⟨D,hD,hd⟩:=A.zOw (V:=V) q m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  have hg:=ztj r m
  have h:=hd (fun i=>zd3 r s (localize (i:M) (A.weight i) f)) s
    (((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) + ziX r m) * C)
    hs hs1 (by positivity)
    (fun i=>zr1 r hs
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf))
    (fun i=>ZxQ r q m hs hC
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
      (zjW (i:M) (A.weight_support i) f)
      (by simpa using (hb i).pfx zero_lt_one le_rfl hC (j:=q) (by omega)))
  simpa only [smooth,mul_assoc] using h
lemma XEW (r q m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:M→ V) (s t C:ℝ),
      0 < s→ 0 < t→ t≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ f→
      A.za1 q m t C f→ A.za1 q m t
        (D * (1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C) (A.smooth r s f):=by
  obtain ⟨D,hD,hd⟩:=A.zOw (V:=V) q m
  refine ⟨D,hD,?_⟩
  intro f s t C hs ht ht1 hC hf hb
  have h:=hd (fun i=>zd3 r s (localize (i:M) (A.weight i) f)) t
    ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C) ht ht1 (by positivity)
    (fun i=>zr1 r hs
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf))
    (fun i=>ZxP r q m hs ht
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
      (zjW (i:M) (A.weight_support i) f) (hb i))
  simpa only [smooth,mul_assoc] using h
variable [CompleteSpace V]
lemma ZSb (r q m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:M→ V) (s t τ B C:ℝ),
      0 < τ→ τ≤ s→ s≤ t→ t≤ 1→ 0≤ B→ 0≤ C→
      ContMDiff pM 𝓘(ℝ,V) ∞ f→
      A.za1 q r t B f→ A.za1 q m t C f→
      A.za1 q m τ
        (D * ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (f - A.smooth r s f):=by
  obtain ⟨D,hD,hd⟩:=A.zOw (V:=V) q m
  refine ⟨D,hD,?_⟩
  intro f s t τ B C hτ hτs hst ht1 hB hC hf hb hc
  have hs:0 < s:=hτ.trans_le hτs
  have ht:0 < t:=hs.trans_le hst
  have hτ1:τ≤ 1:=hτs.trans (hst.trans ht1)
  have hsize:0≤ ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r):=
    mul_nonneg (ziz r) (by positivity)
  have h:=hd (fun i=>residual s r (localize (i:M) (A.weight i) f)) τ
    (ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r)) hτ hτ1 hsize
    (fun i=>zlx hs r
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf))
    (fun i=>by
      rw [← zrW]
      exact ZQV r q m hτ hτs hst ht1 hB hC
        (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
        (zjW (i:M) (A.weight_support i) f) (hb i) (hc i))
  rw [A.ZgG]
  simpa only [error,mul_assoc] using h
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle WE
open JP (Base)
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zoH {f:Base→ F} (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (m:ℕ):
    ∃ C:ℝ,0≤ C∧WB univ 1 m C f:=by
  classical
  have hb (j:ℕ): ∃ C:ℝ,∀ x,‖iteratedFDeriv ℝ j f x‖ ≤ C:=
    (hc.iteratedFDeriv j).exists_bound_of_continuous (hf.continuous_iteratedFDeriv (by first | simp | exact WithTop.coe_le_coe.mpr le_top))
  choose C hC using hb
  refine ⟨∑ j∈ Finset.range (m + 1),|C j|,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro j hj x _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  exact ((hC j x).trans (le_abs_self _)).trans
    (Finset.single_le_sum (s:=Finset.range (m + 1)) (a:=j)
      (fun k _=>abs_nonneg (C k)) (Finset.mem_range.mpr (by omega)))
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zp7 (q m:ℕ) {f:M→ F}
    (hf:ContMDiff pM 𝓘(ℝ,F) ∞ f):
    ∃ C:ℝ,0≤ C∧A.za1 q m 1 C f:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
    (zjW (i:M) (A.weight_support i) f) (q + m)
  refine ⟨∑ i:A.centers,C i,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro i j hj x
  have h:=hb i j hj x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ] at h ⊢
  exact h.trans (Finset.single_le_sum (fun i _=>hC i) (Finset.mem_univ i))
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma zlW (m:ℕ) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ∃ C:ℝ,0≤ C∧A.znu e 1 m C u:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (A.zgW e hdomain i hu)
    (zjW (i:M) (A.weight_support i) _) m
  refine ⟨∑ i:A.centers,C i,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro i
  exact (hb i).mono_const (Finset.single_le_sum (fun i _=>hC i) (Finset.mem_univ i))
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai WE
private lemma Zpl {F:ℝ × SM.Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) {K:Set ℝ} {Q:Set SM.Base}
    (hK:IsCompact K) (hQ:IsCompact Q)
    (hs: ∀ r∈ K,tsupport (fun x=>F (r,x)) ⊆ Q) (m:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ r∈ K,
      WB univ 1 m C (fun x=>F (r,x)):=by
  obtain ⟨C,hC,hbound⟩:=zjm uniqueDiffOn_univ
    (hK.prod hQ) (subset_univ _) hF.contDiffOn m
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro r hr j hj x _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  by_cases hx:x∈ Q
  · let L:SM.Base→L[ℝ] ℝ × SM.Base:=ContinuousLinearMap.inr ℝ ℝ SM.Base
    let G:ℝ × SM.Base→ ℝ:=fun y=>F (y+(r,0))
    have hG:ContDiff ℝ ∞ G:=hF.comp (contDiff_id.add contDiff_const)
    have he:(fun x=>F (r,x))=G ∘ L:=by
      funext y
      simp only [G,L,Function.comp_apply,ContinuousLinearMap.inr_apply,
        Prod.mk_add_mk,zero_add,add_zero]
    rw [he,L.iteratedFDeriv_comp_right hG x (by first | simp | exact WithTop.coe_le_coe.mpr le_top)]
    have hn:=(iteratedFDeriv ℝ j G (L x)).norm_compContinuousLinearMap_le
      (fun _:Fin j=>L)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hn
    have hder:iteratedFDeriv ℝ j G (L x)=iteratedFDeriv ℝ j F (r,x):=by
      simpa only [G,L,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
        using iteratedFDeriv_comp_add_right j (r,0) (L x) (f:=F)
    rw [hder] at hn
    have hbase:‖iteratedFDeriv ℝ j F (r,x)‖ ≤ C:=by
      simpa only [iteratedFDerivWithin_univ] using hbound j hj (r,x) ⟨hr,hx⟩
    rw [hder]
    calc
      _≤ ‖iteratedFDeriv ℝ j F (r,x)‖ * ‖L‖^j:=hn
      _≤ C * 1:=mul_le_mul hbase
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ SM.Base))
        (pow_nonneg (norm_nonneg _) _) (zero_le_one.trans hC)
      _=C:=mul_one C
  · have hzero:iteratedFDeriv ℝ j (fun x=>F (r,x)) x=0:=by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hh=>hx (hs r hr (tsupport_iteratedFDeriv_subset j hh))
    simp only [hzero,norm_zero]
    exact zero_le_one.trans hC
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma ZQ5 (p:M) (w:M→ ℝ)
    (hw:ContMDiff pM 𝓘(ℝ) ∞ w) {r0 R:ℝ}
    (hreg0:zbU p r0 ⊆ (ccV p).target)
    (hR:R^2 < r0^2):
    ∃ a:SM.Base→ ℝ,ContDiff ℝ ∞ a∧
      (∀ r:ℝ,r^2≤ R^2→ ∀ x∈ (ccV p).target,
        zd5 p w r0 r ((ccV p).symm x)=
          a x * zhc (ccV p p) r x)∧
      ∃ C:ℕ→ ℝ,(∀ m,0≤ C m)∧ ∀ r:ℝ,r^2≤ R^2→
        ∀ m,WB univ 1 m (C m)
          (fun x=>a x * zhc (ccV p p) r x):=by
  obtain ⟨b,hb,hbs,hbeq⟩:=ZwT p w hw hreg0 hR
  have hreg:=(ztx p hR.le).trans hreg0
  have hlocal:ContDiffOn ℝ ∞ (fun x=>b ((ccV p).symm x))
      (ccV p).target:=by
    exact (hb.comp_contMDiffOn (zJJ p)).contDiffOn
  obtain ⟨U,hU,hKU,_,a,ha,heq⟩:=zax.zfT
    (zIM p R) (ccV p).open_target hreg hlocal
  let F:ℝ × SM.Base→ ℝ:=fun z=>a z.2 *
    zhc (ccV p p) z.1 z.2
  have hF:ContDiff ℝ ∞ F:=(ha.comp contDiff_snd).mul
    (zvV.comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
  have hs (r:ℝ) (hr:r∈ Icc (-|R|) |R|):
      tsupport (fun x=>F (r,x)) ⊆ zbU p R:=by
    have hr2:r^2≤ R^2:=by
      have h:=(sq_le_sq₀ (abs_nonneg r) (abs_nonneg R)).2 (abs_le.mpr hr)
      simpa only [sq_abs] using h
    apply closure_minimal _ (isClosed_le (zlP _).continuous continuous_const)
    intro x hx
    by_contra hxQ
    have hzero:=(zvW (ccV p p) r x).mpr
      (hr2.trans (le_of_not_ge hxQ))
    exact hx (by simp only [F,hzero,mul_zero])
  choose C hC hbound using fun m=>Zpl hF
    (isCompact_Icc:IsCompact (Icc (-|R|) |R|))
    (zIM p R) hs m
  refine ⟨a,ha,?_,C,hC,?_⟩
  · intro r hr x hx
    rw [congrFun (hbeq r hr) ((ccV p).symm x)]
    have hsx:=(ccV p).map_target hx
    simp only [zea,indicator_of_mem hsx,
      (ccV p).right_inv hx]
    by_cases hmem:x∈ zbU p R
    · rw [heq (hKU hmem)]
    · have hz:=(zvW (ccV p p) r x).mpr
        (hr.trans (le_of_not_ge hmem))
      simp only [hz,mul_zero]
  · intro r hr m
    have habs: |r| ≤ |R| :=(sq_le_sq₀ (abs_nonneg r) (abs_nonneg R)).1
      (by simpa only [sq_abs] using hr)
    exact hbound m r (abs_le.mp habs)
end SR.FS
end
section
namespace SR.JP
open WE
lemma Zwz (w:List (Fin 2)) (hw:w.length≤ 2):
    ∃ i:Fin 7,lowWord i=w:=by
  cases w with
  | nil=>exact ⟨0,rfl⟩
  | cons a w=>
    cases w with
    | nil=>
      fin_cases a
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    | cons b w=>
      have he:w=[]:=List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at hw
        omega)
      subst w
      fin_cases a <;> fin_cases b
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩
lemma ZSB (w:List (Fin 2)):
    ∃ v:List (Fin 2),∃ i:Fin 7,w=v ++ lowWord i∧v.length=w.length - 2:=by
  obtain ⟨i,hi⟩:=Zwz (w.drop (w.length - 2)) (by
    rw [List.length_drop]
    omega)
  refine ⟨w.take (w.length - 2),i,?_,?_⟩
  · rw [hi,List.take_append_drop]
  · rw [List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
lemma ZCe {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v w:List A) (f:A→ E):
    zcw (v ++ w) f=zcw v (zcw w f):=by
  induction v with
  | nil=>rfl
  | cons a v ih=>
    simp only [List.cons_append,zcw,ih]
lemma ZCE (w:List (Fin 2)) (a:Fin 4):
    ∃ v:List (Fin 2),∃ i:Fin 7,v.length=w.length - 2∧
      ∀ (G:Base→ Space),jet G w a=
        zcw (v.map cvV) (fun p=>lowJet G p (Sum.inr (i,a))):=by
  obtain ⟨v,i,hw,hv⟩:=ZSB w
  refine ⟨v,i,hv,?_⟩
  intro G
  change zcw (w.map cvV) (fun p=>G p a)=_
  rw [hw,List.map_append,ZCe]
  rfl
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma zsq (v:Fin 2):‖cvV v‖ ≤ 1:=by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  by_cases h:i=v
  · subst i
    simp [cvV]
  · simp [cvV,h]
lemma zB5 {U:Set Base} (hU:IsOpen U) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) {s B:ℝ} (hs:0 < s) (hB:0≤ B)
    (m:ℕ) (w:List (Fin 2)) (a:Fin 4)
    (hb:WB U s (m + (w.length - 2)) B (lowJet G)):
    WB U s m (B / s ^ (w.length - 2)) (jet G w a):=by
  obtain ⟨v,i,hv,he⟩:=ZCE w a
  rw [he G]
  have hQ:=(zep hG).contDiffOn (s:=U)
  have hcomp:=hb.component hU.uniqueDiffOn hs.le hB hQ (Sum.inr (i,a))
  have hf:ContDiffOn ℝ ∞ (fun p=>lowJet G p (Sum.inr (i,a))) U:=
    (contDiff_pi.mp (zep hG) (Sum.inr (i,a))).contDiffOn
  have hvnorm: ∀ x∈ v.map cvV,‖x‖ ≤ 1:=by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact zsq j
  have hcomp':WB U s (m + (v.map cvV).length) B
      (fun p=>lowJet G p (Sum.inr (i,a))):=by
    simpa only [List.length_map,hv] using hcomp
  have hd:=hcomp'.zcw hU hs hB hf (v.map cvV) hvnorm m
  simpa only [List.length_map,hv] using hd
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma zVO {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:A→ E}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (w:List A):
    zcw w (fun x=>f x + g x)=
      fun x=>zcw w f x + zcw w g x:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    simp only [zcw,ih]
    funext x
    have hfs:=contDiffOn_univ.mp (znH isOpen_univ hf.contDiffOn w)
    have hgs:=contDiffOn_univ.mp (znH isOpen_univ hg.contDiffOn w)
    rw [fderiv_fun_add (hfs.differentiable (by simp) x) (hgs.differentiable (by simp) x),
      add_apply]
lemma ZuE {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f:A→ E}
    (hf:ContDiff ℝ ∞ f) (c:ℝ) (w:List A):
    zcw w (fun x=>c • f x)=fun x=>c • zcw w f x:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    simp only [zcw,ih]
    funext x
    have hfs:=contDiffOn_univ.mp (znH isOpen_univ hf.contDiffOn w)
    exact congrArg (fun L:A→L[ℝ] E=>L v)
      (((hfs.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv)
lemma jet_add {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet (fun q=>G q + H q) w a p=jet G w a p + jet H w a p:=
  congrFun (zVO (contDiff_pi.mp hG a) (contDiff_pi.mp hH a)
    (w.map cvV)) p
lemma zui {H:Base→ Space} (hH:ContDiff ℝ ∞ H)
    (c:ℝ) (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet (fun q=>c • H q) w a p=c * jet H w a p:=
  congrFun (ZuE (contDiff_pi.mp hH a) c (w.map cvV)) p
public def zeE (H:Base→ Space) (p:Base):LowJet
  | .inl _=>0
  | .inr (i,a)=>jet H (lowWord i) a p
lemma ztb {H:Base→ Space} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (zeE H):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>exact contDiff_const
  | inr i=>exact zim hH (lowWord i.1) i.2
lemma zwX {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (t:ℝ) (p:Base):
    lowJet (fun q=>G q + t • H q) p=lowJet G p + t • zeE H p:=by
  funext i
  cases i with
  | inl i=>simp [lowJet,zeE]
  | inr i=>
    change jet (fun q=>G q + t • H q) (lowWord i.1) i.2 p=_
    rw [jet_add (H:=fun q=>t • H q) hG (ContDiff.const_smul t hH),zui hH]
    rfl
lemma ZEm {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (p:Base) (t:ℝ):
    HasDerivAt (fun s:ℝ=>lowJet (fun q=>G q + s • H q) p) (zeE H p) t:=by
  have he:(fun s:ℝ=>lowJet (fun q=>G q + s • H q) p)=
      (fun s:ℝ=>lowJet G p + s • zeE H p):=
    funext (fun s=>zwX hG hH s p)
  rw [he]
  simpa only [one_smul,id_eq] using
    ((hasDerivAt_id t).smul_const (zeE H p)).const_add (lowJet G p)
lemma zCd {U:Set Base} (hU:IsOpen U)
    {H:Base→ Space} (hH:ContDiff ℝ ∞ H) {s C:ℝ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C) (m:ℕ)
    (hb:WB U s (m + 2) C H):
    WB U s m (C / s ^ 2) (zeE H):=by
  apply WB.pi hU.uniqueDiffOn hs (div_nonneg hC (sq_nonneg s))
    (fun i=>(contDiff_pi.mp (ztb hH) i).contDiffOn)
  intro i
  cases i with
  | inl i=>
    change WB U s m (C / s ^ 2) (fun _=>(0:ℝ))
    exact (zyi U s m (0:ℝ)).mono_const
      (by simpa only [norm_zero] using div_nonneg hC (sq_nonneg s))
  | inr i=>
    obtain ⟨w,a⟩:=i
    have hlen:(lowWord w).length≤ 2:=by fin_cases w <;> simp [lowWord]
    have hc:=hb.component hU.uniqueDiffOn hs.le hC hH.contDiffOn a
    have hbc:WB U s (m + ((lowWord w).map cvV).length) C
        (fun p=>H p a):=by
      simpa only [List.length_map] using hc.zaH (Nat.add_le_add_left hlen m)
    have hd:=hbc.zcw hU hs hC
      (contDiff_pi.mp hH a).contDiffOn ((lowWord w).map cvV)
      (fun v hv=>by
        obtain ⟨j,_,rfl⟩:=List.mem_map.mp hv
        exact zsq j) m
    apply hd.mono_const
    apply div_le_div_of_nonneg_left hC (pow_pos hs 2)
    exact pow_le_pow_of_le_one hs.le hs1 (by simpa only [List.length_map] using hlen)
end SR.JP
end
section
open TopologicalSpace
open scoped Distributions NNReal
namespace SR.JP
open WE
variable {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
public abbrev zah (K:Compacts A):=ContDiffMapSupportedIn A F ⊤ K
public def zal (K:Compacts A) (s:ℝ≥0) (m:ℕ):
    Seminorm ℝ (zah (F:=F) K):=
  (Finset.range (m + 1)).sup fun j=>
    s ^ j • ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j
lemma ZgP {K:Compacts A} (s:ℝ≥0) (m j:ℕ)
    (hj:j≤ m) (f:zah (F:=F) K):
    (s:ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f≤
      zal K s m f:=by
  let q:ℕ→ Seminorm ℝ (zah (F:=F) K):=
    fun j=>s ^ j • ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j
  have h:q j f≤ (Finset.range (m + 1)).sup q f:=
    Seminorm.le_finset_sup_apply (show j∈ Finset.range (m + 1) by simpa using hj)
  simpa only [q,zal,smul_apply,NNReal.smul_def,
    NNReal.coe_pow,smul_eq_mul] using h
lemma zdl {K:Compacts A} (s:ℝ≥0) (m:ℕ)
    (f:zah (F:=F) K):
    WB Set.univ s m (zal K s m f) f:=by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  calc
    (s:ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖ ≤
        (s:ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f:=
      mul_le_mul_of_nonneg_left (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
        (pow_nonneg s.coe_nonneg _)
    _≤ _:=ZgP s m j hj f
lemma zdL {K:Compacts A} {s:ℝ≥0} (hs:0 < (s:ℝ))
    {m:ℕ} {C:ℝ} (hC:0≤ C) (f:zah (F:=F) K)
    (hb:WB Set.univ s m C f):zal K s m f≤ C:=by
  apply Seminorm.finset_sup_apply_le hC
  intro j hj
  have hjm:j≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change (s:ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f≤ C
  have hn:ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f≤ C / (s:ℝ) ^ j:=by
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (div_nonneg hC (pow_nonneg s.coe_nonneg _)) j f).2
    intro x _
    simpa only [iteratedFDerivWithin_univ] using hb.zgn hs hjm (Set.mem_univ x)
  calc
    _≤ (s:ℝ) ^ j * (C / (s:ℝ) ^ j):=mul_le_mul_of_nonneg_left hn (pow_nonneg s.coe_nonneg _)
    _=C:=by field_simp [ne_of_gt hs]
lemma XFz {K:Compacts A} {s:ℝ≥0} (hs:0 < (s:ℝ))
    {m:ℕ} {C:ℝ} (hC:0≤ C) (f:zah (F:=F) K):
    zal K s m f≤ C↔WB Set.univ s m C f:=by
  constructor
  · exact fun h=>(zdl s m f).mono_const h
  · exact zdL hs hC f
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE
variable {A B F:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zeF (e:A ≃ₗᵢ[ℝ] B) {f:B→ F}
    (hf:ContDiff ℝ ∞ f) {s C:ℝ} {m:ℕ}
    (hb:WB Set.univ s m C f):
    WB Set.univ s m C (f ∘ e):=by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  change s ^ j * ‖iteratedFDeriv ℝ j
    (f ∘ (e.toContinuousLinearEquiv.toContinuousLinearMap:A→ B)) x‖ ≤ C
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
  change s ^ j * ‖iteratedFDeriv ℝ j f (e x)‖ ≤ C
  simpa only [iteratedFDerivWithin_univ] using hb j hj (e x) (Set.mem_univ _)
public def zuV (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A) (f:zah (F:=F) K):
    zah (F:=F) (K.map e e.continuous):=
  ⟨f ∘ e.symm,f.contDiff.comp e.symm.contDiff,fun y hy=>by
    apply f.zero_on_compl
    intro hx
    exact hy ⟨e.symm y,hx,e.apply_symm_apply y⟩⟩
public def Zdu (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A)
    (f:zah (F:=F) (K.map e e.continuous)):zah (F:=F) K:=
  ⟨f ∘ e,f.contDiff.comp e.contDiff,fun x hx=>by
    apply f.zero_on_compl
    rintro ⟨z,hz,hzx⟩
    exact hx (e.injective hzx ▸ hz)⟩
public def zke (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A):
    zah (F:=F) K ≃ₗ[ℝ] zah (F:=F) (K.map e e.continuous) where
  toFun:=zuV e K
  invFun:=Zdu e K
  left_inv f:=by
    apply DFunLike.ext
    intro x
    change f (e.symm (e x))=f x
    rw [e.symm_apply_apply]
  right_inv f:=by
    apply DFunLike.ext
    intro x
    change f (e (e.symm x))=f x
    rw [e.apply_symm_apply]
  map_add' f g:=by
    apply DFunLike.ext
    intro x
    rfl
  map_smul' c f:=by
    apply DFunLike.ext
    intro x
    rfl
lemma zPe (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A)
    {s:ℝ≥0} (hs:0 < (s:ℝ)) (m:ℕ) (f:zah (F:=F) K):
    zal (K.map e e.continuous) s m (zke e K f)=
      zal K s m f:=by
  apply le_antisymm
  · apply zdL hs (apply_nonneg _ _)
    exact zeF e.symm f.contDiff (zdl s m f)
  · have hb:=zeF e (zke e K f).contDiff
      (zdl s m (zke e K f))
    have hid:(zke e K f:B→ F) ∘ e=(f:A→ F):=by
      funext x
      change f (e.symm (e x))=f x
      rw [e.symm_apply_apply]
    rw [hid] at hb
    exact zdL hs (apply_nonneg _ _) f hb
public def pI:(Fin 2→ ℝ) ≃ₗᵢ[ℝ] ℝ × ℝ where
  toLinearEquiv:=LinearEquiv.finTwoArrow ℝ ℝ
  norm_map' x:=by
    change max ‖x 0‖ ‖x 1‖ =‖x‖
    apply le_antisymm
    · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)
    · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
end SR.JP
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold
open JP (Base pI zeF)
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zff (f:A.centers→ SM.Base→ V):M→ V:=
  ∑ i:A.centers,restore (i:M) (A.outer i) (f i ∘ pI)
lemma ztg (f:A.centers→ SM.Base→ V)
    (hf: ∀ i,ContDiff ℝ ∞ (f i)):ContMDiff pM 𝓘(ℝ,V) ∞ (A.zff f):=by
  have hh:ContMDiff pM 𝓘(ℝ,V) ∞
      (fun x=> ∑ i:A.centers,restore (i:M) (A.outer i) (f i ∘ pI) x):=
    ContMDiff.sum (fun i _=>ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
      ((hf i).comp pI.contDiff))
  convert hh using 1
  funext x
  simp only [zff,Finset.sum_apply]
variable [CompactSpace M]
lemma ztf (m:ℕ): ∃ D:ℝ,0≤ D∧
    ∀ (f:A.centers→ SM.Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,WE.WB univ s m C (f i))→
      A.WB s m (D*C) (A.zff f):=by
  obtain ⟨D,hD,hd⟩:=A.zxB (V:=V) m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  exact hd (fun i=>f i ∘ pI) s C hs hs1 hC
    (fun i=>(hf i).comp pI.contDiff)
    (fun i=>zeF pI (hf i) (hb i))
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zai
open JP (pI zeF)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZQ6 (i:A.centers) {r0 R:ℝ}
    (hreg0:zbU (i:M) r0 ⊆ (ccV (i:M)).target)
    (hR:R^2 < r0^2):
    ∃ C:ℕ→ ℝ,(∀ m,0≤ C m)∧ ∀ r:ℝ,r^2≤ R^2→
      ∀ m,A.WB 1 m (C m) (zd5 (i:M) (A.weight i) r0 r):=by
  classical
  obtain ⟨a,ha,heq,B,hB,hbound⟩:=ZQ5
    (i:M) (A.weight i) (A.weight_smooth i) hreg0 hR
  let f:ℝ→ SM.Base→ ℝ:=fun r x=>
    a x * zhc (ccV (i:M) (i:M)) r x
  have hf (r:ℝ):ContDiff ℝ ∞ (f r):=
    ha.mul (zSk _ r)
  have hrestore (r:ℝ) (hr:r^2≤ R^2):
      zd5 (i:M) (A.weight i) r0 r=
        restore (i:M) (A.outer i) (f r ∘ pI):=by
    funext x
    by_cases hx:x∈ (chart (i:M)).source
    · have hx':x∈ (ccV (i:M)).source:=by
        simpa only [zcD,chart_source] using hx
      have hval:=heq r hr (ccV (i:M) x)
        ((ccV (i:M)).map_source hx')
      rw [(ccV (i:M)).left_inv hx'] at hval
      have hval':zd5 (i:M) (A.weight i) r0 r x=
          f r (pI (chart (i:M) x)):=hval
      rw [restore,indicator_of_mem hx,Function.comp_apply,← hval']
      by_cases hz:A.weight i x=0
      · simp only [zd5,hz,zero_mul,smul_zero]
      · rw [A.outer_one i x (subset_tsupport _ hz),one_smul]
    · have hw:A.weight i x=0:=image_eq_zero_of_notMem_tsupport
        (fun hh=>hx (A.weight_support i hh))
      simp only [restore,indicator_of_notMem hx,zd5,hw,zero_mul]
  choose D hD hlocal using fun m j=>A.Zbv (V:=ℝ) j i m
  refine ⟨fun m=>(∑ j:A.centers,D m j)*B m,?_,?_⟩
  · intro m
    exact mul_nonneg (Finset.sum_nonneg (fun j _=>hD m j)) (hB m)
  · intro r hr m j
    rw [hrestore r hr]
    exact (hlocal m j (f r ∘ pI) 1 (B m) zero_lt_one le_rfl (hB m) ( (hf r).comp pI.contDiff)
      (zeF pI (hf r) (hbound r hr m))).mono_const (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _=>hD m k) (Finset.mem_univ j)) (hB m))
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
variable {ι:Type*} [Fintype ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZBd (index:ι→ A.centers) (r0:ι→ ℝ)
    (hnon: ∀ a x,0≤ A.weight (index a) x) (hr0: ∀ a,0 < r0 a)
    (hreg: ∀ a,zbU (index a:M) (r0 a) ⊆
      (ccV (index a:M)).target)
    (hpos: ∀ a x,0 < A.weight (index a) x↔
      x∈ zcf (index a:M) (r0 a))
    {eps:ℝ} (heps:0 < eps):
    ∃ (delta:ℝ) (C:ℕ→ ℝ),0 < delta∧(∀ a,delta≤ r0 a/2)∧
      (∀ m,0≤ C m)∧ ∀ r:ι→ ℝ,
      (∀ a,r0 a-delta < r a∧r a < r0 a-delta/2)→
      (∀ a,0 < r a)∧
      (∀ a,ContMDiff pM 𝓘(ℝ) ∞
        (zd5 (index a:M) (A.weight (index a)) (r0 a) (r a)))∧
      (∀ a x,0 < zd5 (index a:M) (A.weight (index a)) (r0 a) (r a) x↔
        x∈ zcf (index a:M) (r a))∧
      (∀ a,tsupport (zd5 (index a:M) (A.weight (index a)) (r0 a) (r a)) ⊆
        zdW (index a:M) (r a))∧
      (∀ a x,|zd5 (index a:M) (A.weight (index a)) (r0 a) (r a) x-
        A.weight (index a) x| < eps)∧
      ∀ a m,A.WB 1 m (C m)
        (zd5 (index a:M) (A.weight (index a)) (r0 a) (r a)):=by
  classical
  obtain ⟨delta,hdelta,hdeltaR,hnear⟩:=ZBe
    (fun a=>(index a:M)) (fun a=>A.weight (index a)) r0
    (fun a=>A.weight_smooth (index a)) hnon hr0 hreg hpos heps
  have hR (a:ι):(r0 a-delta/2)^2 < (r0 a)^2:=by
    have:=hdeltaR a
    have:=hr0 a
    nlinarith
  choose B hB hb using fun a=>A.ZQ6 (index a) (hreg a) (hR a)
  refine ⟨delta,fun m=> ∑ a:ι,B a m,hdelta,hdeltaR,
    (fun m=>Finset.sum_nonneg (fun a _=>hB a m)),?_⟩
  intro r hr
  have hr': ∀ a,r0 a-delta < r a∧r a < r0 a:=by
    intro a
    exact ⟨(hr a).1,lt_trans (hr a).2 (by linarith)⟩
  obtain ⟨hrpos,hsmooth,hpositive,hsupport,hclose⟩:=hnear r hr'
  refine ⟨hrpos,hsmooth,hpositive,hsupport,hclose,?_⟩
  intro a m
  have hr2:(r a)^2≤ (r0 a-delta/2)^2:=by
    have:=hrpos a
    have:=(hr a).2
    nlinarith
  intro i
  exact (hb a (r a) hr2 m i).mono_const
    (Finset.single_le_sum (fun b _=>hB b m) (Finset.mem_univ a))
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
public def zhr (i:A.centers) (ψ:M→ ℝ) (u: ∀ x,E x):Base→ F:=
  localize (i:M) ψ (A.zdm e i u)
include hdomain
omit [ContMDiffVectorBundle ∞ F E pM] in
lemma zRK (i j:A.centers) (ψ:M→ ℝ) (h:Base→ F):
    A.zhr e i ψ (A.zaL e j h)=
      fun x=>localize (i:M) ψ (A.outer j) x • A.zpK e i j x
        (h (transition (i:M) (j:M) x)):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · have hbi:=hdomain i ((chart (i:M)).map_target hi)
      have hbj:=hdomain j hj
      simp only [zhr,zdm,localize,indicator_of_mem hi,
        zaL,map_smul,zpK]
      rw [(e i).continuousLinearMapAt_apply_of_mem ℝ hbi,
        (e j).symmL_apply (R:=ℝ) hbj,
        ← (e j).coordChangeL_apply (R:=ℝ) (e i) ⟨hbj,hbi⟩,smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [zhr,zdm,localize,indicator_of_mem hi,
        zaL,hz,zero_smul,map_zero,smul_zero]
  · simp only [zhr,localize,indicator_of_notMem hi,zero_smul]
variable [CompactSpace M]
lemma zIs (i:A.centers) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart (i:M)).source) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ContDiff ℝ ∞ (A.zhr e i ψ u):=
  zZR (i:M) hψ hsupp (A.ztt e hdomain i hu)
lemma Zl0 (i:A.centers) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart (i:M)).source) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ x,E x) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
        (fun x=>TotalSpace.mk' F x (u x))→ A.znu e s m C u→
      WE.WB univ s m (D * C) (A.zhr e i ψ u):=by
  classical
  have hb (j:A.centers): ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ F) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ WE.WB univ s m C f→
      WE.WB univ s m (D * C) (A.zhr e i ψ (A.zaL e j f)):=by
    let K:Set Base:=(chart (i:M)) '' (tsupport ψ ∩ tsupport (A.outer j))
    have hK:IsCompact K:=
      ((isClosed_tsupport ψ).inter (isClosed_tsupport (A.outer j))).isCompact.image_of_continuousOn
        ((chart (i:M)).continuousOn.mono (fun _ hx=>hsupp hx.1))
    have hKO:K ⊆ (transition (i:M) (j:M)).source:=by
      rintro x ⟨p,⟨hp,hq⟩,rfl⟩
      refine ⟨(chart (i:M)).map_source (hsupp hp),?_⟩
      change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
      rw [(chart (i:M)).left_inv (hsupp hp)]
      exact A.outer_support j hq
    obtain ⟨D,hD,hd⟩:=zJb
      (transition (i:M) (j:M)).open_source hK hKO
      (zdf (i:M) hψ hsupp (A.outer_smooth j))
      (zsi (i:M) hsupp (A.outer j))
      (A.zIw e hdomain i j) (zjd (i:M) (j:M)) m
    refine ⟨D,hD,?_⟩
    intro f s C hs hs1 hC hf hbf
    rw [A.zRK e hdomain]
    exact hd f s C hs hs1 hC hf hbf
  choose D hD hd using hb
  refine ⟨∑ j:A.centers,D j,Finset.sum_nonneg (fun j _=>hD j),?_⟩
  intro u s C hs hs1 hC hu hbu
  have heq:A.zhr e i ψ u=fun x=> ∑ j:A.centers,
      A.zhr e i ψ (A.zaL e j (A.zcd e j u)) x:=by
    have hu':u=(fun p=> ∑ j:A.centers,
        A.zaL e j (A.zcd e j u) p):=
      (funext (A.zyF e hdomain u)).symm
    funext x
    conv_lhs=>rw [hu']
    by_cases hx:x∈ (chart (i:M)).target <;>
      simp [zhr,zdm,localize,hx,Finset.smul_sum]
  rw [heq,Finset.sum_mul]
  apply WB.finset_sum uniqueDiffOn_univ hs.le
  · intro j _
    exact (A.zIs e hdomain i hψ hsupp
      (A.zmy e hdomain j (A.zgW e hdomain j hu))).contDiffOn
  · intro j _
    exact hd j (A.zcd e j u) s C hs hs1 hC
      (A.zgW e hdomain j hu) (hbu j)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle MeasureTheory
open JP (Base)
public abbrev TF:=Plane→L[ℝ] Plane→L[ℝ] ℝ
local instance XGh:NormedAddCommGroup TF:=inferInstance
local instance XGi:NormedSpace ℝ TF:=inferInstance
local instance XGg:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public abbrev CT (p:M):=
  TangentSpace pM p→L[ℝ] TangentSpace pM p→L[ℝ] ℝ
local instance XF8: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XF9: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zap (i:A.centers):
    Trivialization TF (TotalSpace.proj:TotalSpace TF
      (CT (M:=M))→ M):=
  trivializationAt TF (CT (M:=M)) (i:M)
public instance XGy (i:A.centers):MemTrivializationAtlas (A.zap i):=by
  unfold zap
  infer_instance
lemma zb1 (i:A.centers):
    (chart (i:M)).source ⊆ (A.zap i).baseSet:=by
  intro x hx
  unfold zap CT TF
  rw [hom_trivializationAt_baseSet,hom_trivializationAt_baseSet]
  simp only [TangentBundle.trivializationAt_baseSet,mem_inter_iff]
  exact ⟨by simpa only [chart_source] using hx,
    by simpa only [chart_source] using hx,mem_univ x⟩
public def zdD (r:ℕ) (s:ℝ) (u: ∀ p:M,CT p):
    ∀ p:M,CT p:=A.ziZ (F:=TF) (E:=CT (M:=M)) A.zap r s u
public def TW (s:ℝ) (m:ℕ) (C:ℝ)
    (u: ∀ p:M,CT p):Prop:=
  A.znu (F:=TF) (E:=CT (M:=M)) A.zap s m C u
variable [CompactSpace M]
lemma zBO (r:ℕ) {s:ℝ} (hs:0 < s)
    {u: ∀ p:M,CT p}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zdD r s u p)):=
  A.Zl4 (F:=TF) (E:=CT (M:=M)) A.zap A.zb1 r hs hu
lemma ZhJ (r m:ℕ):
    ∃ D:ℝ,0≤ D∧
      (∀ (u: ∀ p:M,CT p) (s t C:ℝ),
        0 < s→ 0 < t→ t≤ 1→ 0≤ C→
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun p=>TotalSpace.mk' TF p (u p))→ A.TW t m C u→
        A.TW t m
          (D * (1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) * C) (A.zdD r s u))∧
      (∀ (u: ∀ p:M,CT p) (s t C:ℝ),
        0 < s→ s≤ 1→ 0≤ C→
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun p=>TotalSpace.mk' TF p (u p))→ A.TW t 0 C u→
        A.TW s m (D * ziX r m * C) (A.zdD r s u)):=
  A.Zl7 (F:=TF) (E:=CT (M:=M))
    A.zap A.zb1 r m
lemma ZUP (r m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ p:M,CT p) (s t τ B C:ℝ),
      0 < τ→ τ≤ s→ s≤ t→ t≤ 1→ 0≤ B→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (u p))→
      A.TW t r B u→ A.TW t m C u→
      A.TW τ m
        (D * ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (fun p=>u p - A.zdD r s u p):=
  A.Zl9 (F:=TF) (E:=CT (M:=M)) A.zap A.zb1 r m
end SmoothingAtlas
end SR.FS
end
section
namespace SR.FS
open zae
local instance Zrv:NormedAddCommGroup TF:=inferInstance
local instance Xfq:NormedSpace ℝ TF:=inferInstance
local instance Xfn:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance Xfo:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance Xfp:AddCommGroup (Plane→L[ℝ] Plane→L[ℝ] ℝ):=
  Zrv.toAddCommGroup
public def zAR:Plane→L[ℝ] ℝ:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp za9.toContinuousLinearMap
public def zAT:Plane→L[ℝ] ℝ:=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp za9.toContinuousLinearMap
public def zdx:TF→L[ℝ] Tensor:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun B k=>B (za9.symm (zbV k))
      (za9.symm (zbW k))
    map_add':=by intros; rfl
    map_smul':=by intros; rfl }
lemma zK3 (B:TF) (k:Fin 3):
    zdx B k=B (za9.symm (zbV k))
      (za9.symm (zbW k)):=rfl
public def zaU:Tensor→L[ℝ] TF:=
  (ContinuousLinearMap.proj 0).smulRight (zAR.smulRight zAR) +
  (ContinuousLinearMap.proj 1).smulRight
    (zAR.smulRight zAT + zAT.smulRight zAR) +
  (ContinuousLinearMap.proj 2).smulRight (zAT.smulRight zAT)
lemma zlY (H:Tensor) (v w:Plane):
    zaU H v w=evaluate H (za9 v) (za9 w):=by
  simp [zaU,zAR,zAT,evaluate]
  ring
lemma zzB (H:Tensor):zdx (zaU H)=H:=by
  ext k
  change zaU H (za9.symm (zbV k))
    (za9.symm (zbW k))=H k
  rw [zlY]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases k <;> simp [evaluate,zbV,zbW,SM.dx,SM.dy]
lemma ZcF (v:Plane):
    v=(za9 v).1 • za9.symm SM.dx +
      (za9 v).2 • za9.symm SM.dy:=by
  apply za9.injective
  simp only [map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply]
  exact RM.zvH (za9 v)
lemma ztZ (B:TF) (hB: ∀ v w,B v w=B w v):
    zaU (zdx B)=B:=by
  ext v w
  rw [zlY]
  have hcross:=hB (za9.symm SM.dy) (za9.symm SM.dx)
  conv_rhs=>rw [ZcF v,ZcF w]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul]
  simp only [evaluate,zK3]
  simp only [zbV,zbW,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead]
  dsimp
  rw [hcross]
  ring
lemma zWI (H:Tensor) (v w:Plane):
    zaU H v w=zaU H w v:=by
  rw [zlY,zlY]
  simp only [evaluate]
  ring
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
lemma zIt (i:A.centers) (u v: ∀ x,E x):
    A.zcd e i (u + v)=A.zcd e i u + A.zcd e i v:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target <;>
    simp [zcd,localize,zdm,hx,smul_add]
lemma zIu (i:A.centers) (a:ℝ) (u: ∀ x,E x):
    A.zcd e i (a • u)=a • A.zcd e i u:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target <;>
    simp [zcd,localize,zdm,hx,smul_smul,mul_comm]
lemma zvJ (i:A.centers) (f g:Base→ F):
    A.zaL e i (f + g)=A.zaL e i f + A.zaL e i g:=by
  funext x
  simp only [zaL,Pi.add_apply,map_add,smul_add]
lemma zCM (i:A.centers) (a:ℝ) (f:Base→ F):
    A.zaL e i (a • f)=a • A.zaL e i f:=by
  funext x
  simp only [zaL,Pi.smul_apply,map_smul,smul_smul]
  rw [mul_comm]
lemma Xcp (r:ℕ) (s a:ℝ) (u: ∀ x,E x):
    A.ziZ e r s (a • u)=a • A.ziZ e r s u:=by
  funext x
  simp only [ziZ,A.zIu,zWX,
    A.zCM,Pi.smul_apply,Finset.smul_sum]
variable [ContMDiffVectorBundle ∞ F E pM] [CompactSpace M]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma Xco (r:ℕ) {s:ℝ} (hs:0 < s) {u v: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x)))
    (hv:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (v x))):
    A.ziZ e r s (u + v)=A.ziZ e r s u + A.ziZ e r s v:=by
  funext x
  simp only [ziZ,A.zIt]
  have hi (i:A.centers):=zWU r hs
    (A.zgW e hdomain i hu) (A.zgW e hdomain i hv)
  simp only [hi,A.zvJ,Pi.add_apply,Finset.sum_add_distrib]
  rfl
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle WE
open JP (Base)
local instance Xrp:NormedAddCommGroup TF:=inferInstance
local instance Xrq:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xrn: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xro: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDL (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDM (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zaC (u: ∀ x:M,CT x):Base→ A.centers→ TF:=
  fun x i=>A.zcd A.zap i u x
public def zdt (f:Base→ A.centers→ TF): ∀ x:M,CT x:=
  fun x=> ∑ i:A.centers,A.zaL A.zap i (fun y=>f y i) x
lemma zlC (u: ∀ x:M,CT x):
    A.zdt (A.zaC u)=u:=by
  funext x
  exact A.zyF A.zap A.zb1 u x
lemma zPH (u v: ∀ x:M,CT x):
    A.zaC (u + v)=A.zaC u + A.zaC v:=by
  funext x i
  exact congrFun (A.zIt A.zap i u v) x
lemma zHc (a:ℝ) (u: ∀ x:M,CT x):
    A.zaC (a • u)=a • A.zaC u:=by
  funext x i
  exact congrFun (A.zIu A.zap i a u) x
lemma ZUc (f g:Base→ A.centers→ TF):
    A.zdt (f + g)=A.zdt f + A.zdt g:=by
  funext x
  simp only [zdt,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.zvJ A.zap i (fun y=>f y i) (fun y=>g y i)) x
lemma ZUe (a:ℝ) (f:Base→ A.centers→ TF):
    A.zdt (a • f)=a • A.zdt f:=by
  funext x
  simp only [zdt,Pi.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.zCM A.zap i a (fun y=>f y i)) x
lemma zq4 (u v: ∀ x:M,CT x):
    A.zaC (u - v)=A.zaC u - A.zaC v:=by
  funext x i
  change A.zcd A.zap i (u - v) x=
    A.zcd A.zap i u x - A.zcd A.zap i v x
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [zcd,localize,indicator_of_mem hx,zdm,
      Pi.sub_apply,map_sub,smul_sub]
  · simp only [zcd,localize,indicator_of_notMem hx,sub_self]
lemma Zhv (f g:Base→ A.centers→ TF):
    A.zdt (f - g)=A.zdt f - A.zdt g:=by
  funext x
  simp only [zdt,Pi.sub_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zaL,map_sub,smul_sub]
public def zBM (f:Base→ A.centers→ TF):Base→ A.centers→ TF:=
  A.zaC (A.zdt f)
lemma zHl (u: ∀ x:M,CT x):
    A.zBM (A.zaC u)=A.zaC u:=by
  unfold zBM
  rw [A.zlC]
lemma XGk (f:Base→ A.centers→ TF):
    A.zBM (A.zBM f)=A.zBM f:=
  A.zHl _
variable [CompactSpace M]
lemma zop {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x))):ContDiff ℝ ∞ (A.zaC u):=by
  apply contDiff_pi.mpr
  intro i
  exact A.zgW A.zap A.zb1 i hu
omit [CompactSpace M] in
lemma zxX {f:Base→ A.centers→ TF} (hf:ContDiff ℝ ∞ f):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zdt f x)):=by
  apply ContMDiff.sum_section
  intro i _
  exact A.zmy A.zap A.zb1 i (contDiff_pi.mp hf i)
lemma zk1 {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C) (hb:A.TW s m C u):
    SR.WE.WB univ s m C (A.zaC u):=
  WB.pi uniqueDiffOn_univ hs hC
    (contDiffOn_pi.mp (A.zop hu).contDiffOn) hb
omit [CompactSpace M] in
lemma zG9 {u: ∀ x:M,CT x}
    (hu:ContDiff ℝ ∞ (A.zaC u)) {s C:ℝ} {m:ℕ}
    (hs:0≤ s) (hC:0≤ C) (hb:SR.WE.WB univ s m C (A.zaC u)):
    A.TW s m C u:=
  fun i=>hb.component uniqueDiffOn_univ hs hC hu.contDiffOn i
lemma ZUd (m:ℕ): ∃ D:ℝ,0≤ D∧
    ∀ (f:Base→ A.centers→ TF) (s C:ℝ),0 < s→ s≤ 1→ 0≤ C→
      ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      A.TW s m (D * C) (A.zdt f):=by
  obtain ⟨D,hD,hd⟩:=A.zCN A.zap A.zb1 m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  exact hd (fun i x=>f x i) s C hs hs1 hC (fun i=>contDiff_pi.mp hf i)
    (fun i=>hb.component uniqueDiffOn_univ hs.le hC hf.contDiffOn i)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Convolution
namespace SR.FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
lemma ZRC (r:ℕ) {s:ℝ} (hs:0 < s) (L:E→L[ℝ] F)
    {f:Base→ E} (hf:LocallyIntegrable f volume):
    smooth r s (fun x=>L (f x))=fun x=>L (smooth r s f x):=by
  funext x
  have hi:=(zmA (zn5 r) hs.ne').convolutionExists_left
    (lsmul ℝ ℝ) (zpq (zo4 r) s).continuous hf x
  change (∫ y,dilate (kernel r) s y • L (f (x - y)))=
    L (∫ y,dilate (kernel r) s y • f (x - y))
  simp_rw [← L.map_smul]
  exact L.integral_comp_comm hi
lemma ZO6 (n:ℕ) {s:ℝ} (hs:0 < s) (L:E→L[ℝ] F)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f):
    residual s n (fun x=>L (f x))=fun x=>L (residual s n f x):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [residual,ih]
    rw [ZRC 0 hs L (zlx hs n hf).continuous.locallyIntegrable]
    ext x
    simp only [Pi.sub_apply,L.map_sub]
lemma ZxN (n:ℕ) {s:ℝ} (hs:0 < s) (L:E→L[ℝ] F)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f):
    zd3 n s (fun x=>L (f x))=fun x=>L (zd3 n s f x):=by
  simp only [zp9,ZO6 n hs L hf]
  ext x
  simp only [Pi.sub_apply,L.map_sub]
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle
open JP (Base)
local instance XFU:NormedAddCommGroup TF:=inferInstance
local instance XFV:NormedSpace ℝ TF:=inferInstance
local instance XFT:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XFR: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XFS: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
public def zmp {p:M} (u:CT p):CT p:=
  (show TF from u).flip
omit [IsManifold pM ∞ M] in
@[simp] lemma ZUI {p:M} (u:CT p)
    (v w:TangentSpace pM p):zmp u v w=u w v:=rfl
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zhr (i:A.centers) (u: ∀ p:M,CT p)
    {p:M} (hp:p∈ (chart (i:M)).source):
    A.zdm A.zap i (fun p=>zmp (u p)) p=
      (A.zdm A.zap i u p).flip:=by
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  have hs:p∈ (trivializationAt ℝ (fun _:M=>ℝ) (i:M)).baseSet:=mem_univ p
  unfold zdm
  rw [(A.zap i).continuousLinearMapAt_apply_of_mem ℝ (A.zb1 i hp),
    (A.zap i).continuousLinearMapAt_apply_of_mem ℝ (A.zb1 i hp)]
  unfold zap
  simp only [hom_trivializationAt_apply]
  ext v w
  simp only [ContinuousLinearMap.flip_apply]
  rw [inCoordinates_apply_eq₂ ht ht hs,inCoordinates_apply_eq₂ ht ht hs]
  rfl
lemma zPJ (i:A.centers) (u: ∀ p:M,CT p):
    A.zcd A.zap i (fun p=>zmp (u p))=
      fun x=>(A.zcd A.zap i u x).flip:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target
  · unfold zcd localize
    rw [indicator_of_mem hx,indicator_of_mem hx,
      A.Zhr i u ((chart (i:M)).map_target hx)]
    ext v w
    rfl
  · simp only [zcd,localize,indicator_of_notMem hx]
    rfl
lemma ZhF (i:A.centers) (h:Base→ TF):
    A.zaL A.zap i (fun x=>(h x).flip)=
      fun p=>zmp (A.zaL A.zap i h p):=by
  funext p
  by_cases hp:p∈ (chart (i:M)).source
  · have hd:=A.zb1 i hp
    have hinj:Function.Injective ((A.zap i).continuousLinearMapAt ℝ p):=by
      intro v w heq
      have heq':=congrArg ((A.zap i).symmL ℝ p) heq
      simpa only [(A.zap i).symmL_continuousLinearMapAt hd] using heq'
    apply hinj
    have hflip:=A.Zhr i (A.zaL A.zap i h) hp
    change (A.zap i).continuousLinearMapAt ℝ p
        (zmp (A.zaL A.zap i h p))=
      ((A.zap i).continuousLinearMapAt ℝ p (A.zaL A.zap i h p)).flip at hflip
    have hcoord (f:Base→ TF):
        (A.zap i).continuousLinearMapAt ℝ p (A.zaL A.zap i f p)=
          A.outer i p • f (chart (i:M) p):=by
      change (A.zap i).continuousLinearMapAt ℝ p
        (A.outer i p • (A.zap i).symmL ℝ p (f (chart (i:M) p)))=_
      rw [(A.zap i).continuousLinearMapAt ℝ p |>.map_smul]
      rw [(A.zap i).continuousLinearMapAt_symmL hd]
    rw [hflip,hcoord,hcoord]
    ext v w
    rfl
  · have ho:A.outer i p=0:=
      image_eq_zero_of_notMem_tsupport (fun hh=>hp (A.outer_support i hh))
    simp only [zaL,ho,zero_smul]
    rfl
variable [CompactSpace M]
lemma ZUE (r:ℕ) {s:ℝ} (hs:0 < s)
    {u: ∀ p:M,CT p}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    A.zdD r s (fun p=>zmp (u p))=
      fun p=>zmp (A.zdD r s u p):=by
  have hflip (i:A.centers):
      zd3 r s (fun x=>(A.zcd A.zap i u x).flip)=
        fun x=>(zd3 r s (A.zcd A.zap i u) x).flip:=
    ZxN r hs
      (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
      (A.zgW A.zap A.zb1 i hu)
  funext p
  simp only [zdD,ziZ,A.zPJ,hflip]
  calc
    _= ∑ i:A.centers,zmp
        (A.zaL A.zap i (zd3 r s (A.zcd A.zap i u)) p):=by
      apply Finset.sum_congr rfl
      intro i _
      exact congrFun (A.ZhF i _) p
    _=_:=by
      ext v w
      simp only [ZUI,sum_apply]
lemma zPS (r:ℕ) {s:ℝ} (hs:0 < s)
    {u: ∀ p:M,CT p}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (hsymm: ∀ p v w,u p v w=u p w v):
    ∀ p v w,A.zdD r s u p v w=A.zdD r s u p w v:=by
  have heq:(fun p=>zmp (u p))=u:=by
    funext p
    ext v w
    exact (hsymm p v w).symm
  have h:=A.ZUE r hs hu
  rw [heq] at h
  intro p v w
  exact congrArg (fun b:CT p=>b v w) (congrFun h p)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae zai
open JP (Base)
local instance XvJ:NormedAddCommGroup TF:=inferInstance
local instance XvK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XvB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XvC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XvR (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XvS (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zHd {u: ∀ x:M,CT x}
    (hu: ∀ p v w,u p v w=u p w v):
    ∀ x i v w,A.zaC u x i v w=A.zaC u x i w v:=by
  have ht:(fun p=>zmp (u p))=u:=by
    funext p
    ext v w
    exact (hu p w v)
  intro x i v w
  have hh:=A.zPJ i u
  rw [ht] at hh
  exact congrArg (fun b:TF=>b v w) (congrFun hh x)
lemma ZUf {f:Base→ A.centers→ TF}
    (hf: ∀ x i v w,f x i v w=f x i w v):
    ∀ p v w,A.zdt f p v w=A.zdt f p w v:=by
  have ht (i:A.centers):(fun x=>(f x i).flip)=(fun x=>f x i):=by
    funext x
    ext v w
    exact hf x i w v
  intro p v w
  simp only [zdt,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hh:=A.ZhF i (fun x=>f x i)
  rw [ht] at hh
  exact congrArg (fun b:CT p=>b v w) (congrFun hh p)
public def zM8 (P:A.centers→ zaT) (u: ∀ x:M,CT x)
    (i:A.centers) (j:Fin 3) (y:Base):ℝ:=
  (P i).Q j (zdx (A.zaC u y i))
public def zAO (P:A.centers→ zaT) (u: ∀ x:M,CT x)
    (i:A.centers) (j:Fin 3):Base→ TF:=
  fun y=>A.zM8 P u i j y • zaU (zdC ((P i).ξ j))
lemma ZSW (P:A.centers→ zaT) {u: ∀ x:M,CT x}
    (hu: ∀ p v w,u p v w=u p w v) (y:Base) (i:A.centers):
    ∑ j:Fin 3,A.zAO P u i j y=A.zaC u y i:=by
  change (∑ j:Fin 3,(P i).Q j (zdx (A.zaC u y i)) •
    zaU (zdC ((P i).ξ j)))=_
  calc
    _= ∑ j:Fin 3,zaU
        ((P i).Q j (zdx (A.zaC u y i)) • zdC ((P i).ξ j)):=by
      apply Finset.sum_congr rfl
      intro j _
      exact (zaU.map_smul _ _).symm
    _=zaU (∑ j:Fin 3,
        (P i).Q j (zdx (A.zaC u y i)) • zdC ((P i).ξ j)):=
      (map_sum zaU _ _).symm
    _=_:=by
      rw [(P i).decomposition,ztZ _ (A.zHd hu y i)]
lemma Zz6 (P:A.centers→ zaT)
    {u: ∀ x:M,CT x} (hu: ∀ p v w,u p v w=u p w v) (p:M):
    (∑ i:A.centers,∑ j:Fin 3,A.zaL A.zap i (A.zAO P u i j) p)=u p:=by
  have hi (i:A.centers):
      (∑ j:Fin 3,A.zaL A.zap i (A.zAO P u i j) p)=
        A.zaL A.zap i (fun y=>A.zaC u y i) p:=by
    simp only [zaL,← Finset.smul_sum,← map_sum]
    rw [A.ZSW P hu]
  simp_rw [hi]
  exact congrFun (A.zlC u) p
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle WE zae
open JP (Base)
local instance XcV:NormedAddCommGroup TF:=inferInstance
local instance XcW:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XcT: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XcU: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XcX (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XcY (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zbw (i:A.centers) (u: ∀ x:M,CT x):Base→ Tensor:=
  zdx ∘ A.zhr A.zap i (A.outer i) u
lemma zpu (i:A.centers) (u: ∀ x:M,CT x)
    {p:M} (hp:p∈ tsupport (A.weight i)):
    A.zbw i u (chart (i:M) p)=zdx (A.zdm A.zap i u p):=by
  change zdx (localize (i:M) (A.outer i)
    (A.zdm A.zap i u) (chart (i:M) p))=_
  rw [zsh _ _ _ (A.weight_support i hp),A.outer_one i p hp]
  simp only [one_pow,one_smul]
lemma zHb (i:A.centers) (u: ∀ x:M,CT x)
    {p:M} (hp:p∈ (chart (i:M)).source):
    zdx (A.zaC u (chart (i:M) p) i)=
      (A.weight i p)^2 • A.zbw i u (chart (i:M) p):=by
  change zdx (localize (i:M) (A.weight i)
    (A.zdm A.zap i u) (chart (i:M) p))=_
  rw [zsh _ _ _ hp,map_smul]
  by_cases hz:A.weight i p=0
  · simp only [hz,zero_pow (by decide:2≠ 0),zero_smul]
  · rw [A.zpu i u (subset_tsupport _ hz)]
variable [CompactSpace M]
lemma zq3 (i:A.centers) {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x))):
    ContDiff ℝ ∞ (A.zbw i u):=
  zdx.contDiff.comp (A.zIs A.zap A.zb1 i
    (A.outer_smooth i) (A.outer_support i) hu)
lemma zPB (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ x:M,CT x) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→ A.TW s m C u→
      SR.WE.WB univ s m (D * C) (A.zbw i u):=by
  obtain ⟨D,hD,hd⟩:=A.Zl0 A.zap A.zb1 i
    (A.outer_smooth i) (A.outer_support i) m
  refine ⟨‖zdx‖ * D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro u s C hs hs1 hC hu hbu
  have hh:=(hd u s C hs hs1 hC hu hbu).linear uniqueDiffOn_univ hs.le
    (A.zIs A.zap A.zb1 i
      (A.outer_smooth i) (A.outer_support i) hu).contDiffOn zdx
  simpa only [zbw,mul_assoc] using hh
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma zyh {A B F:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:A ≃ₗᵢ[ℝ] B) {U:Set B} (hU:IsOpen U) {f:B→ F}
    (hf:ContDiff ℝ ∞ f) {s C:ℝ} {m:ℕ}
    (hb:WB U s m C f):
    WB (e ⁻¹' U) s m C (f ∘ e):=by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j (hU.preimage e.continuous) hx]
  change s ^ j * ‖iteratedFDeriv ℝ j
    (f ∘ (e.toContinuousLinearEquiv.toContinuousLinearMap:A→ B)) x‖ ≤ C
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
  change s ^ j * ‖iteratedFDeriv ℝ j f (e x)‖ ≤ C
  have hh:=hb j hj (e x) hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at hh
  exact hh
end SR.JP
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae WE RM
open JP (Base pI zeF)
local instance Xv4:NormedAddCommGroup TF:=inferInstance
local instance Xv5:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xv2: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xv3: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xv6 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xv7 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zaw (i:A.centers) (u: ∀ x:M,CT x):SM.Base→ Tensor:=
  A.zbw i u ∘ pI.symm
public def zba (f:A.centers→ SM.Base→ Tensor): ∀ x:M,CT x:=
  fun p=> ∑ i:A.centers,A.zaL A.zap i
    (fun y=>zaU (f i (pI y))) p
lemma ZhA (i:A.centers) (u v: ∀ x:M,CT x):
    A.zaw i (u - v)=A.zaw i u - A.zaw i v:=by
  funext x
  change zdx (localize (i:M) (A.outer i) (A.zdm A.zap i (u-v))
    (pI.symm x))=_
  by_cases hx:pI.symm x∈ (chart (i:M)).target
  · simp only [zaw,zbw,Function.comp_apply,zhr,localize,
      indicator_of_mem hx,zdm,Pi.sub_apply,map_sub,smul_sub]
  · simp only [zaw,zbw,Function.comp_apply,zhr,localize,
      indicator_of_notMem hx,map_zero,Pi.sub_apply,sub_self]
lemma zPP (f g:A.centers→ SM.Base→ Tensor):
    A.zba (f-g)=A.zba f - A.zba g:=by
  funext p
  simp only [zba,Pi.sub_apply,map_sub,zaL,smul_sub,
    Finset.sum_sub_distrib]
lemma zmn {f:A.centers→ SM.Base→ Tensor}
    (hf: ∀ i,ContDiff ℝ ∞ (f i)):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zba f p)):=by
  apply ContMDiff.sum_section
  intro i _
  exact A.zmy A.zap A.zb1 i
    (zaU.contDiff.comp ((hf i).comp pI.contDiff))
lemma zvm (f:A.centers→ SM.Base→ Tensor):
    ∀ p v w,A.zba f p v w=A.zba f p w v:=by
  apply A.ZUf
  intro x i v w
  exact zWI _ _ _
variable [CompactSpace M]
lemma zkg (i:A.centers) {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    ContDiff ℝ ∞ (A.zaw i u):=
  (A.zq3 i hu).comp pI.symm.contDiff
lemma zq6 (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ x:M,CT x) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→ A.TW s m C u→
      SR.WE.WB univ s m (D * C) (A.zaw i u):=by
  obtain ⟨D,hD,hd⟩:=A.zPB i m
  refine ⟨D,hD,?_⟩
  intro u s C hs hs1 hC hu hb
  exact zeF pI.symm (A.zq3 i hu)
    (hd u s C hs hs1 hC hu hb)
lemma zk3 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:A.centers→ SM.Base→ Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,SR.WE.WB univ s m C (f i))→
      A.TW s m (D*C) (A.zba f):=by
  obtain ⟨D,hD,hd⟩:=A.zCN A.zap A.zb1 m
  refine ⟨D * ‖zaU‖,mul_nonneg hD (norm_nonneg _),?_⟩
  intro f s C hs hs1 hC hf hb
  have hh:=hd (fun i y=>zaU (f i (pI y))) s
    (‖zaU‖ * C) hs hs1 (mul_nonneg (norm_nonneg _) hC)
    (fun i=>zaU.contDiff.comp ((hf i).comp pI.contDiff))
    (fun i=>(zeF pI (hf i) (hb i)).linear
      uniqueDiffOn_univ hs.le ((hf i).comp pI.contDiff).contDiffOn zaU)
  have hout:A.TW s m (D * (‖zaU‖ * C))
      (A.zba f):=hh
  convert hout using 1
  ring
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae
open JP (Base pI)
local instance XBS:NormedAddCommGroup TF:=inferInstance
local instance XBT:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XBQ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XBR: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XBU (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XBV (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zq5 (u: ∀ x:M,CT x) (i:A.centers):SM.Base→ Tensor:=
  fun y=>zdx (A.zaC u (pI.symm y) i)
lemma zHj (u: ∀ x:M,CT x)
    (hu: ∀ p v w,u p v w=u p w v):A.zba (A.zq5 u)=u:=by
  have he:(fun x i=>zaU (A.zq5 u i (pI x)))=
      A.zaC u:=by
    funext x i
    simp only [zq5,LinearIsometryEquiv.symm_apply_apply]
    exact ztZ _ (A.zHd hu x i)
  change A.zdt (fun x i=>zaU (A.zq5 u i (pI x)))=u
  rw [he,A.zlC]
lemma zh9 (f g:A.centers→ SM.Base→ Tensor):
    A.zba (f+g)=A.zba f + A.zba g:=by
  funext p
  simp only [zba,Pi.add_apply,map_add,zaL,smul_add,
    Finset.sum_add_distrib]
lemma zx0 (a:ℝ) (f:A.centers→ SM.Base→ Tensor):
    A.zba (a • f)=a • A.zba f:=by
  funext p
  simp only [zba,Pi.smul_apply,map_smul,zaL,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae WE
open JP (Base pI)
local instance XIF:NormedAddCommGroup TF:=inferInstance
local instance XIG:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XID: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XIE: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XIH (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XII (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zbk (i:A.centers):Base→ ℝ:=
  (chart (i:M)).target.indicator (fun x=>A.weight i ((chart (i:M)).symm x))
public def zaY (i:A.centers):SM.Base→ ℝ:=
  A.zbk i ∘ pI.symm
lemma zHg (i:A.centers) (u: ∀ x:M,CT x)
    (y:SM.Base):
    A.zq5 u i y=(A.zaY i y)^2 • A.zaw i u y:=by
  let x:=pI.symm y
  change zdx (A.zaC u x i)=(A.zbk i x)^2 • A.zbw i u x
  by_cases hx:x∈ (chart (i:M)).target
  · have hp:=(chart (i:M)).map_target hx
    have hh:=A.zHb i u hp
    rw [(chart (i:M)).right_inv hx] at hh
    simpa only [zbk,indicator_of_mem hx] using hh
  · simp only [zaC,zcd,localize,indicator_of_notMem hx,map_zero,
      zbk,zero_pow (by decide:2≠ 0),zero_smul]
variable [CompactSpace M]
lemma zjk (i:A.centers):ContDiff ℝ ∞ (A.zbk i):=by
  let K:Set Base:=(chart (i:M)) '' tsupport (A.weight i)
  have hK:IsCompact K:=(isClosed_tsupport (A.weight i)).isCompact.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (A.weight_support i))
  have hKU:K ⊆ (chart (i:M)).target:=by
    rintro x ⟨p,hp,rfl⟩
    exact (chart (i:M)).map_source (A.weight_support i hp)
  apply zmD (chart (i:M)).open_target hK.isClosed hKU
    ((A.weight_smooth i).comp_contMDiffOn (zd1 (i:M))).contDiffOn
  intro x hx hnot
  by_contra hz
  exact hnot ⟨(chart (i:M)).symm x,subset_tsupport (A.weight i) hz,(chart (i:M)).right_inv hx⟩
lemma zjy (i:A.centers):ContDiff ℝ ∞ (A.zaY i):=
  (A.zjk i).comp pI.symm.contDiff
end SmoothingAtlas
end SR.FS
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE
variable {A B F:Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def zbv (e:OpenPartialHomeomorph A B) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source):Compacts B:=
  ⟨e '' K,K.isCompact.image_of_continuousOn (e.continuousOn.mono hK)⟩
omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma zgG (e:OpenPartialHomeomorph A B) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source):(zbv e K hK:Set B) ⊆ e.target:=by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (hK hx)
omit [NormedSpace ℝ B] in
lemma zCR (e:OpenPartialHomeomorph A B) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K):
    ∀ y∈ e.target,y ∉ (zbv e K hK:Set B)→ f (e.symm y)=0:=by
  intro y hy hn
  apply f.zero_on_compl
  intro hx
  exact hn ⟨e.symm y,hx,e.right_inv hy⟩
public def zla (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K):
    zah (F:=F) (zbv e K hK):=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_target (zbv e K hK).isCompact.isClosed
      (zgG e K hK) (f.contDiff.comp_contDiffOn he) (zCR e K hK f))
    (subset_closure.trans (zlF (zbv e K hK).isCompact.isClosed
      (zCR e K hK f)))
@[simp] lemma zvQ (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K) (y:B):
    zla e he K hK f y=e.target.indicator (f ∘ e.symm) y:=rfl
public def zR0 (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) (zbv e K hK) where
  toFun:=zla e he K hK
  map_add' f g:=by
    apply DFunLike.ext
    intro y
    by_cases hy:y∈ e.target <;> simp [zvQ,hy]
  map_smul' c f:=by
    apply DFunLike.ext
    intro y
    by_cases hy:y∈ e.target <;> simp [zvQ,hy]
lemma zIG (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K)
    {x:A} (hx:x∈ e.source):zla e he K hK f (e x)=f x:=by
  rw [zvQ,Set.indicator_of_mem (e.map_source hx)]
  simp only [Function.comp_apply,e.left_inv hx]
lemma ZmJ (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) {s:ℝ≥0} {J:ℝ} {m:ℕ}
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hJ:1≤ J)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ y∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J)
    (f:zah (F:=F) K):
    zal (zbv e K hK) s m (zla e he K hK f)≤
      (m.factorial:ℝ) * zal K s m f * J ^ m:=by
  have hf:=(zdl s m f).zcr e.open_source
  have hb:=hf.zgY e.open_target.uniqueDiffOn e.open_source.uniqueDiffOn hs hs1 hJ
    (apply_nonneg _ _) he f.contDiff.contDiffOn (fun _ hy=>e.map_target hy) hderiv
  apply zdL hs (by positivity)
  exact hb.zl1 e.open_target (zbv e K hK).isCompact.isClosed
    (zgG e K hK) (by positivity) (zCR e K hK f)
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE
variable {A B F:Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ A] in
lemma zvP (e:OpenPartialHomeomorph A B) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) (zbv e K hK)):
    ∀ x∈ e.source,x ∉ (K:Set A)→ f (e x)=0:=by
  intro x hx hn
  apply f.zero_on_compl
  rintro ⟨z,hz,hez⟩
  have hzx:z=x:=by
    have hh:=congrArg e.symm hez
    simpa only [e.left_inv (hK hz),e.left_inv hx] using hh
  exact hn (hzx ▸ hz)
public def zfi (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) (zbv e K hK)):
    zah (F:=F) K:=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_source K.isCompact.isClosed hK
      (f.contDiff.comp_contDiffOn he) (zvP e K hK f))
    (subset_closure.trans (zlF K.isCompact.isClosed (zvP e K hK f)))
@[simp] lemma zyK (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) (zbv e K hK)) (x:A):
    zfi e he K hK f x=e.source.indicator (f ∘ e) x:=rfl
lemma ZmI (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K):
    zfi e he K hK (zla e hi K hK f)=f:=by
  apply DFunLike.ext
  intro x
  by_cases hx:x∈ e.source
  · rw [zyK,Set.indicator_of_mem hx]
    exact zIG e hi K hK f hx
  · rw [zyK,Set.indicator_of_notMem hx]
    exact (f.zero_on_compl (fun hk=>hx (hK hk))).symm
lemma ZmK (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) (zbv e K hK)):
    zla e hi K hK (zfi e he K hK f)=f:=by
  apply DFunLike.ext
  intro y
  by_cases hy:y∈ e.target
  · rw [zvQ,Set.indicator_of_mem hy]
    change zfi e he K hK f (e.symm y)=f y
    rw [zyK,Set.indicator_of_mem (e.map_target hy)]
    simp only [Function.comp_apply,e.right_inv hy]
  · rw [zvQ,Set.indicator_of_notMem hy]
    exact (f.zero_on_compl (fun hk=>hy (zgG e K hK hk))).symm
public def zRY (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source):
    zah (F:=F) K ≃ₗ[ℝ] zah (F:=F) (zbv e K hK) where
  toFun:=zla e hi K hK
  invFun:=zfi e he K hK
  left_inv:=ZmI e he hi K hK
  right_inv:=ZmK e he hi K hK
  map_add':=(zR0 e hi K hK).map_add
  map_smul':=(zR0 e hi K hK).map_smul
lemma zRZ (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) {s:ℝ≥0} {J:ℝ} {m:ℕ}
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hJ:1≤ J)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (f:zah (F:=F) (zbv e K hK)):
    zal K s m (zfi e he K hK f)≤
      (m.factorial:ℝ) * zal (zbv e K hK) s m f * J ^ m:=by
  have hf:=(zdl s m f).zcr e.open_target
  have hb:=hf.zgY e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hs hs1 hJ
    (apply_nonneg _ _) he f.contDiff.contDiffOn (fun _ hx=>e.map_source hx) hderiv
  apply zdL hs (by positivity)
  exact hb.zl1 e.open_source K.isCompact.isClosed hK (by positivity)
    (zvP e K hK f)
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE zae
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
lemma zPz (f:zah (F:=zbg) K):
    ∀ y∈ e.target,y ∉ (zbv e K hK:Set SM.Base)→
      zfu e.symm f y=0:=by
  intro y hy hn
  simp only [zfu,zCR e K hK f y hy hn,map_zero]
public def zkf (f:zah (F:=zbg) K):
    zah (F:=zbg) (zbv e K hK):=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_target (zbv e K hK).isCompact.isClosed
      (zgG e K hK)
      (zDe e.open_target f.contDiff.contDiffOn hi (fun _ _=>Set.mem_univ _))
      (zPz e K hK f))
    (subset_closure.trans (zlF (zbv e K hK).isCompact.isClosed
      (zPz e K hK f)))
@[simp] lemma zvi (f:zah (F:=zbg) K) (y:SM.Base):
    zkf e hi K hK f y=e.target.indicator (zfu e.symm f) y:=rfl
public def Zhn:
    zah (F:=zbg) K→ₗ[ℝ] zah (F:=zbg) (zbv e K hK) where
  toFun:=zkf e hi K hK
  map_add' f g:=by
    apply DFunLike.ext
    intro y
    by_cases hy:y∈ e.target <;>
      simp [zvi,hy,zfu,map_add]
  map_smul' c f:=by
    apply DFunLike.ext
    intro y
    by_cases hy:y∈ e.target <;>
      simp [zvi,hy,zfu]
lemma zPy (f:zah (F:=zbg) (zbv e K hK)):
    ∀ x∈ e.source,x ∉ (K:Set SM.Base)→ zfu e f x=0:=by
  intro x hx hn
  simp only [zfu,zvP e K hK f x hx hn,map_zero]
public def zxW (f:zah (F:=zbg) (zbv e K hK)):
    zah (F:=zbg) K:=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_source K.isCompact.isClosed hK
      (zDe e.open_source f.contDiff.contDiffOn he (fun _ _=>Set.mem_univ _))
      (zPy e K hK f))
    (subset_closure.trans (zlF K.isCompact.isClosed
      (zPy e K hK f)))
@[simp] lemma zPx (f:zah (F:=zbg) (zbv e K hK))
    (x:SM.Base):
    zxW e he K hK f x=e.source.indicator (zfu e f) x:=rfl
lemma ZT3 (f:zah (F:=zbg) K):
    zxW e he K hK (zkf e hi K hK f)=f:=by
  apply DFunLike.ext
  intro x
  by_cases hx:x∈ e.source
  · rw [zPx,Set.indicator_of_mem hx]
    change zjn e x (zkf e hi K hK f (e x))=f x
    rw [zvi,Set.indicator_of_mem (e.map_source hx)]
    change zjn e x (zjn e.symm (e x) (f (e.symm (e x))))=f x
    rw [e.left_inv hx]
    apply zC5
    · exact (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
    · exact (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
    · filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
  · rw [zPx,Set.indicator_of_notMem hx]
    exact (f.zero_on_compl (fun hk=>hx (hK hk))).symm
lemma ZT4 (f:zah (F:=zbg) (zbv e K hK)):
    zkf e hi K hK (zxW e he K hK f)=f:=by
  apply DFunLike.ext
  intro y
  by_cases hy:y∈ e.target
  · rw [zvi,Set.indicator_of_mem hy]
    change zjn e.symm y (zxW e he K hK f (e.symm y))=f y
    rw [zPx,Set.indicator_of_mem (e.map_target hy)]
    change zjn e.symm y (zjn e (e.symm y) (f (e (e.symm y))))=f y
    rw [e.right_inv hy]
    apply zC5
    · exact (hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    · exact (he.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt (by simp)
    · filter_upwards [e.open_target.mem_nhds hy] with z hz using e.right_inv hz
  · rw [zvi,Set.indicator_of_notMem hy]
    exact (f.zero_on_compl (fun hk=>hy (zgG e K hK hk))).symm
public def ZT2:
    zah (F:=zbg) K ≃ₗ[ℝ] zah (F:=zbg) (zbv e K hK) where
  toFun:=zkf e hi K hK
  invFun:=zxW e he K hK
  left_inv:=ZT3 e he hi K hK
  right_inv:=ZT4 e he hi K hK
  map_add':=(Zhn e hi K hK).map_add
  map_smul':=(Zhn e hi K hK).map_smul
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE zae
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
public def zd6 (m:ℕ) (J D:ℝ):ℝ:=
  4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) * J ^ m) * D) * D)
lemma zjc (m:ℕ) {J D:ℝ} (hJ:0≤ J) (hD:0≤ D):
    0≤ zd6 m J D:=by unfold zd6; positivity
lemma Zho (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {s:ℝ≥0} {J D:ℝ} {m:ℕ} (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (hJ:1≤ J) (hD:0≤ D)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ y∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.target s m D
      (SM.zaa v e.symm)) (f:zah (F:=zbg) K):
    zal (zbv e K hK) s m (zkf e hi K hK f)≤
      zd6 m J D * zal K s m f:=by
  have hN:0≤ zal K s m f:=apply_nonneg _ _
  have hb:=((zdl s m f).zcr e.open_source).zgY
    e.open_target.uniqueDiffOn e.open_source.uniqueDiffOn hs hs1 hJ hN hi
    f.contDiff.contDiffOn (fun _ hy=>e.map_target hy) hderiv
  have ht:=zB7 e.open_target hs (by positivity) hD
    (f.contDiff.comp_contDiffOn hi) hi hb hfield
  have hg:=ht.zl1 e.open_target (zbv e K hK).isCompact.isClosed
    (zgG e K hK) (by positivity) (zPz e K hK f)
  apply zdL hs
    (mul_nonneg (zjc m (zero_le_one.trans hJ) hD) hN)
  convert hg using 1 <;> first | rfl | (unfold zd6; ring)
lemma XFZ (he:ContDiffOn ℝ ∞ e e.source)
    {s:ℝ≥0} {J D:ℝ} {m:ℕ} (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (hJ:1≤ J) (hD:0≤ D)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.source s m D
      (SM.zaa v e)) (f:zah (F:=zbg) (zbv e K hK)):
    zal K s m (zxW e he K hK f)≤
      zd6 m J D * zal (zbv e K hK) s m f:=by
  have hN:0≤ zal (zbv e K hK) s m f:=apply_nonneg _ _
  have hb:=((zdl s m f).zcr e.open_target).zgY
    e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hs hs1 hJ hN he
    f.contDiff.contDiffOn (fun _ hx=>e.map_source hx) hderiv
  have ht:=zB7 e.open_source hs (by positivity) hD
    (f.contDiff.comp_contDiffOn he) he hb hfield
  have hg:=ht.zl1 e.open_source K.isCompact.isClosed hK
    (by positivity) (zPy e K hK f)
  apply zdL hs
    (mul_nonneg (zjc m (zero_le_one.trans hJ) hD) hN)
  convert hg using 1 <;> first | rfl | (unfold zd6; ring)
public def zCS (he:ContDiffOn ℝ ∞ e e.source)
    (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (R:zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=zbg) K):
    zah (F:=Fin 4→ ℂ) (zbv e K hK)→ₗ[ℝ]
      zah (F:=zbg) (zbv e K hK):=
  (ZT2 e he hi K hK).toLinearMap.comp
    (R.comp (zRY e he hi K hK).symm.toLinearMap)
lemma ZmN (he:ContDiffOn ℝ ∞ e e.source)
    (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (R:zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=zbg) K)
    {s:ℝ≥0} {J I D C:ℝ} {m r:ℕ} (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (hJ:1≤ J) (hI:1≤ I) (hD:0≤ D) (hC:0≤ C)
    (hebound: ∀ j,1≤ j→ j≤ r→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hibound: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.target s m D
      (SM.zaa v e.symm))
    (hR: ∀ f,zal K s m (R f)≤ C * zal K s r f)
    (f:zah (F:=Fin 4→ ℂ) (zbv e K hK)):
    zal (zbv e K hK) s m (zCS e K hK he hi R f)≤
      (zd6 m I D * C * ((r.factorial:ℝ) * J ^ r)) *
        zal (zbv e K hK) s r f:=by
  have hbudget:=zjc m (zero_le_one.trans hI) hD
  have hpush:=Zho e K hK hi hs hs1 hI hD hibound hfield (R (zfi e he K hK f))
  have hpull:=zRZ e he K hK hs hs1 hJ hebound f
  change zal _ s m (zkf e hi K hK (R (zfi e he K hK f)))≤ _
  calc
    _≤ zd6 m I D * (C * zal K s r (zfi e he K hK f)):=
      hpush.trans (mul_le_mul_of_nonneg_left (hR _) hbudget)
    _≤ zd6 m I D * (C * ((r.factorial:ℝ) *
        zal (zbv e K hK) s r f * J ^ r)):=by gcongr
    _=_:=by ring
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open zae WE
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts SM.Base)
    (hK:(K:Set SM.Base) ⊆ e.source)
lemma zOd (f:zah (F:=Tensor) (zbv e K hK)):
    ∀ x∈ e.source,x ∉ (K:Set SM.Base)→ zcS e x (f (e x))=0:=by
  intro x hx hn
  rw [zvP e K hK f x hx hn,map_zero]
public def zqJ (f:zah (F:=Tensor) (zbv e K hK)):
    zah (F:=Tensor) K:=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_source K.isCompact.isClosed hK
      (ZqX e.open_source (f.contDiff.comp_contDiffOn he) he)
      (zOd e K hK f))
    (subset_closure.trans (zlF K.isCompact.isClosed
      (zOd e K hK f)))
@[simp] lemma zBk
    (f:zah (F:=Tensor) (zbv e K hK)) (x:SM.Base):
    zqJ e he K hK f x=
      e.source.indicator (fun x=>zcS e x (f (e x))) x:=rfl
lemma ZNN (f g:zah (F:=Tensor) (zbv e K hK)):
    zqJ e he K hK (f - g)=
      zqJ e he K hK f - zqJ e he K hK g:=by
  apply DFunLike.ext
  intro x
  by_cases hx:x∈ e.source <;> simp [zBk,hx,map_sub]
lemma Zee {s:ℝ≥0} {J D:ℝ} {m:ℕ}
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hJ:1≤ J) (hD:0≤ D)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.source s m D (SM.zaa v e))
    (f:zah (F:=Tensor) (zbv e K hK)):
    zal K s m (zqJ e he K hK f)≤
      zd6 m J D * zal (zbv e K hK) s m f:=by
  have hN:0≤ zal (zbv e K hK) s m f:=apply_nonneg _ _
  have hb:=((zdl s m f).zcr e.open_target).zgY
    e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hs hs1 hJ hN he
    f.contDiff.contDiffOn (fun _ hx=>e.map_source hx) hderiv
  have ht:=zHO e.open_source hs (by positivity) hD
    (f.contDiff.comp_contDiffOn he) he hb hfield
  have hg:=ht.zl1 e.open_source K.isCompact.isClosed hK
    (by positivity) (zOd e K hK f)
  apply zdL hs
    (mul_nonneg (zjc m (zero_le_one.trans hJ) hD) hN)
  convert hg using 1 <;> first | rfl | (unfold zd6; ring)
end SR.JP
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx Set
public def zws (U:Set Base) (δ s:ℝ) (F:RField 4) (ψ:Base→ ℝ)
    (Q:Base→ Tensor→L[ℝ] ℝ) (χ e:Base→ Base) (q:ℕ)
    (η:ℝ) (A:Base→ Tensor):Base→ Tensor:=
  U.indicator (zj0 δ s F ψ Q χ e q η A)
lemma ZEH {U K:Set Base} {χ:Base→ Base} {ψ:Base→ ℝ}
    (hsp: ∀ p∈ U,χ p∈ tsupport ψ→ p∈ K)
    (δ s:ℝ) (F:RField 4) (Q:Base→ Tensor→L[ℝ] ℝ) (e:Base→ Base)
    (q:ℕ) (η:ℝ) (A:Base→ Tensor):
    ∀ p∈ U,p ∉ K→ zj0 δ s F ψ Q χ e q η A p=0:=by
  intro p hp hn
  have hz:χ p ∉ tsupport (zhP δ (η * s) F (zb0 ψ (coefficient Q e A)) q):=
    fun hh=>hn (hsp p hp (zZ8 δ (η * s) F ψ (coefficient Q e A) q hh))
  unfold zj0
  rw [image_eq_zero_of_notMem_tsupport hz,map_zero]
lemma ZjI {U V S:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
    {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
    (h:zdu U V s r ρ R reference F ψ Q χ e)
    (d:Budgets U V s F ψ Q χ e) (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ)
    (hS:IsClosed S) (hSU:S ⊆ U) (hsp: ∀ p∈ U,χ p∈ tsupport ψ→ p∈ S)
    {δ:ℝ} (hδ:0 < δ) (q:ℕ):
    ∃ B K:ℕ→ ℝ→ ℝ,zdd univ s reference r (q + 2)
      (zws U δ s F ψ Q χ e q) B K:=by
  classical
  obtain ⟨B,K,hT⟩:=ZjL h d hs hs1 hρ hδ q
  have hb {A:Base→ Tensor} (hA:zaW univ reference r A):
      zaW U reference r A:=fun p hp=>hA p (mem_univ p)
  have hz:=ZEH hsp δ s F Q e q
  refine ⟨B,K,?_⟩
  constructor
  · exact hT.B_pos
  · exact hT.K_pos
  · intro η hη hη1 A hA hball
    exact (zmD h.openU hS hSU
      (hT.smooth η hη hη1 A (hA.mono (subset_univ U)) (hb hball)) (hz η A)).contDiffOn
  · intro η hη hη1 m C A hC hA hball hAB
    have hm:=hT.value η hη hη1 m C A hC (hA.mono (subset_univ U)) (hb hball)
      (hAB.zcr h.openU)
    exact hm.zl1 h.openU hS hSU
      (mul_nonneg hη.le (le_trans zero_le_one (hT.B_pos m C hC))) (hz η A)
  · intro η hη hη1 m C D A A' hC hD hA hA' hball hball' hbA hbA' hbD
    have hm:=hT.difference η hη hη1 m C D A A' hC hD
      (hA.mono (subset_univ U)) (hA'.mono (subset_univ U)) (hb hball) (hb hball')
      (hbA.zcr h.openU) (hbA'.zcr h.openU) (hbD.zcr h.openU)
    have hzero: ∀ p∈ U,p ∉ S→
        (zj0 δ s F ψ Q χ e q η A - zj0 δ s F ψ Q χ e q η A') p=0:=by
      intro p hp hn
      simp only [Pi.sub_apply,hz η A p hp hn,hz η A' p hp hn,sub_self]
    have hh:=hm.zl1 h.openU hS hSU
      (mul_nonneg (mul_nonneg (le_trans zero_le_one (hT.K_pos m C hC)) hη.le) hD) hzero
    apply hh.congr
    intro p hp
    by_cases hpU:p∈ U
    · simp [zws,indicator_of_mem hpU]
    · simp [zws,indicator_of_notMem hpU]
end SR.zae
namespace SR.zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx Set
public def zpE {ι:Type*} (a:Finset ι) (U:ι→ Set Base) (δ s:ℝ)
    (F:ι→ RField 4) (ψ:ι→ Base→ ℝ) (Q:ι→ Base→ Tensor→L[ℝ] ℝ)
    (χ e:ι→ Base→ Base) (q:ℕ) (η:ℝ) (A:Base→ Tensor):Base→ Tensor:=
  fun p=> ∑ i∈ a,zws (U i) δ s (F i) (ψ i) (Q i) (χ i) (e i) q η A p
lemma zRk {ι:Type*} (a:Finset ι)
    {U V S:ι→ Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
    {F:ι→ RField 4} {ψ:ι→ Base→ ℝ} {Q:ι→ Base→ Tensor→L[ℝ] ℝ}
    {χ e:ι→ Base→ Base}
    (h: ∀ i∈ a,zdu (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (d: ∀ i∈ a,Budgets (U i) (V i) s (F i) (ψ i) (Q i) (χ i) (e i))
    (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ)
    (hS: ∀ i∈ a,IsClosed (S i)) (hSU: ∀ i∈ a,S i ⊆ U i)
    (hsp: ∀ i∈ a,∀ p∈ U i,χ i p∈ tsupport (ψ i)→ p∈ S i)
    {δ:ℝ} (hδ:0 < δ) (q:ℕ):
    ∃ B K:ℕ→ ℝ→ ℝ,zdd univ s reference r (q + 2)
      (zpE a U δ s F ψ Q χ e q) B K:=by
  classical
  have he (i:{i // i∈ a}):=ZjI (h i i.2) (d i i.2)
    hs hs1 hρ (hS i i.2) (hSU i i.2) (hsp i i.2) hδ q
  choose B K hT using he
  let B':ι→ ℕ→ ℝ→ ℝ:=fun i=>if hi:i∈ a then B ⟨i,hi⟩ else fun _ _=>1
  let K':ι→ ℕ→ ℝ→ ℝ:=fun i=>if hi:i∈ a then K ⟨i,hi⟩ else fun _ _=>1
  refine ⟨fun m C=>1 + ∑ i∈ a,B' i m C,fun m C=>1 + ∑ i∈ a,K' i m C,?_⟩
  apply zdd.finset_sum uniqueDiffOn_univ hs.le a
    (fun i=>zws (U i) δ s (F i) (ψ i) (Q i) (χ i) (e i) q) B' K'
  intro i hi
  simpa only [B',K',dif_pos hi] using hT ⟨i,hi⟩
lemma ZkJ {ι:Type*} (a:Finset ι)
    {U V S:ι→ Set Base} {s r₀ r₁ ρ R:ℝ} {reference H:Base→ Tensor}
    {F:ι→ RField 4} {ψ:ι→ Base→ ℝ} {Q:ι→ Base→ Tensor→L[ℝ] ℝ}
    {χ e:ι→ Base→ Base}
    (h: ∀ i∈ a,zdu (U i) (V i) s r₁ ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (d: ∀ i∈ a,Budgets (U i) (V i) s (F i) (ψ i) (Q i) (χ i) (e i))
    (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ) (hgap:r₀ < r₁)
    (hS: ∀ i∈ a,IsClosed (S i)) (hSU: ∀ i∈ a,S i ⊆ U i)
    (hsp: ∀ i∈ a,∀ p∈ U i,χ i p∈ tsupport (ψ i)→ p∈ S i)
    {δ:ℝ} (hδ:0 < δ) (q n:ℕ) {C:ℕ→ ℝ}
    (hC: ∀ m,1≤ C m) (hH:ContDiff ℝ ∞ H)
    (hH0: ∀ p,‖H p - reference p‖ ≤ r₀)
    (hbH: ∀ m,SR.WE.WB univ s m (C m) H):
    ∃ B K:ℕ→ ℝ→ ℝ,∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧
      ∀ η,0 < η→ η≤ η₀→ ∀ j≤ n,
        ContDiff ℝ ∞ (trial H (zpE a U δ s F ψ Q χ e q) η j)∧
        zaW univ reference r₁ (trial H (zpE a U δ s F ψ Q χ e q) η j)∧
        (∀ m,SR.WE.WB univ s m (zdy (q + 2) C B j m)
          (trial H (zpE a U δ s F ψ Q χ e q) η j))∧
        (∀ m,SR.WE.WB univ s m (zdR (q + 2) C B K j m * η ^ (j + 1))
          (trial H (zpE a U δ s F ψ Q χ e q) η j +
            zpE a U δ s F ψ Q χ e q η
              (trial H (zpE a U δ s F ψ Q χ e q) η j) - H)):=by
  obtain ⟨B,K,hT⟩:=zRk a h d hs hs1 hρ hS hSU hsp hδ q
  obtain ⟨η₀,hη₀,hη₁,htrial⟩:=ZyC uniqueDiffOn_univ hs.le hgap hT hC
    hH.contDiffOn (fun p _=>hH0 p) hbH n
  refine ⟨B,K,η₀,hη₀,hη₁,?_⟩
  intro η hη hsmall j hj
  obtain ⟨hsmooth,hball,hsize,hrest⟩:=htrial η hη hsmall j hj
  exact ⟨contDiffOn_univ.mp hsmooth,hball,hsize,hrest⟩
end SR.zae
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.zdV
open SR.WE SR.zbx Set
public def zi8 {ι:Type*} (U:ι→ Set Base) (δ τ:ℝ)
    (F:ι→ RField 4) (ψ:ι→ Base→ ℝ) (Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ)
    (χ e:ι→ Base→ Base) (q:ℕ) (A:Base→ zae.Tensor):ι→ Field 4:=
  fun i=>(U i).indicator (zkv δ τ (F i)
    (zb0 (ψ i) (coefficient (Q i) (e i) A)) q (χ i))
lemma zXc {ι:Type*} (a:Finset ι)
    {U V S:ι→ Set Base} {s r ρ R:ℝ} {reference A:Base→ zae.Tensor}
    {F:ι→ RField 4} {ψ:ι→ Base→ ℝ} {Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ}
    {χ e:ι→ Base→ Base}
    (h: ∀ i∈ a,zdu (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (hρ:0 < ρ) (hA:ContDiff ℝ ∞ A) (hball:zaW univ reference r A)
    (hS: ∀ i∈ a,IsClosed (S i)) (hSU: ∀ i∈ a,S i ⊆ U i)
    (hsp: ∀ i∈ a,∀ p∈ U i,χ i p∈ tsupport (ψ i)→ p∈ S i)
    (hdecomp: ∀ p,(∑ i∈ a,(U i).indicator
      (zpM (zb0 (ψ i) (coefficient (Q i) (e i) A)) (χ i)) p)=A p)
    {δ η:ℝ} (hδ:δ≠ 0) (hηs:η * s≠ 0) (q:ℕ):
    (fun p=> ∑ i∈ a,zcz (η * s) (fun p=>(χ i p).1)
        (zi8 U δ (η * s) F ψ Q χ e q A i) p)=
      fun p=>δ ^ 2 • (A p + zpE a U δ s F ψ Q χ e q η A p):=by
  classical
  have he (i:ι) (hi:i∈ a):=Zxk (h i hi).openU
    (hS i hi) (hSU i hi) (h i hi).smoothF (h i hi).domain
    ((h i hi).zgh hρ hA.contDiffOn (fun p _=>hball p (mem_univ p)))
    (h i hi).smoothChi (h i hi).chiInto (hsp i hi) hδ hηs q
  funext p
  calc
    _= ∑ i∈ a,(δ ^ 2 • (U i).indicator
          (zpM (zb0 (ψ i) (coefficient (Q i) (e i) A)) (χ i)) p +
        δ ^ 2 • zws (U i) δ s (F i) (ψ i) (Q i) (χ i) (e i) q η A p):=by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrFun (he i hi) p
    _=_:=by
      rw [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,hdecomp p,← smul_add]
      rfl
lemma zNf {ι:Type*} (a:Finset ι)
    {U V S:ι→ Set Base} {s r ρ R:ℝ} {reference A:Base→ zae.Tensor}
    {F:ι→ RField 4} {ψ:ι→ Base→ ℝ} {Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ}
    {χ e:ι→ Base→ Base}
    (h: ∀ i∈ a,zdu (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (hρ:0 < ρ) (hA:ContDiff ℝ ∞ A) (hball:zaW univ reference r A)
    (hS: ∀ i∈ a,IsClosed (S i)) (hSU: ∀ i∈ a,S i ⊆ U i)
    (hsp: ∀ i∈ a,∀ p∈ U i,χ i p∈ tsupport (ψ i)→ p∈ S i)
    (δ τ:ℝ) (q:ℕ):
    ∀ i∈ a,ContDiff ℝ ∞ (zi8 U δ τ F ψ Q χ e q A i)∧
      tsupport (zi8 U δ τ F ψ Q χ e q A i) ⊆ S i:=by
  intro i hi
  have hz:=zvO (hsp i hi) δ τ (F i) (coefficient (Q i) (e i) A) q
  constructor
  · exact zmD (h i hi).openU (hS i hi) (hSU i hi)
      (zTO (h i hi).smoothF (h i hi).domain
        ((h i hi).zgh hρ hA.contDiffOn (fun p _=>hball p (mem_univ p)))
        (h i hi).smoothChi (h i hi).chiInto δ τ q) hz
  · exact zlF (hS i hi) hz
end SR.RM
namespace SR.RM
open SR.SM SR.zae SR.zdV
open SR.WE SR.zbx Set
lemma Zyl {ι:Type*} (a:Finset ι)
    {U V S:ι→ Set Base} {s r₀ r₁ ρ R:ℝ} {reference H:Base→ zae.Tensor}
    {F:ι→ RField 4} {ψ:ι→ Base→ ℝ} {Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ}
    {χ e:ι→ Base→ Base}
    (h: ∀ i∈ a,zdu (U i) (V i) s r₁ ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (d: ∀ i∈ a,Budgets (U i) (V i) s (F i) (ψ i) (Q i) (χ i) (e i))
    (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ) (hgap:r₀ < r₁)
    (hS: ∀ i∈ a,IsClosed (S i)) (hSU: ∀ i∈ a,S i ⊆ U i)
    (hsp: ∀ i∈ a,∀ p∈ U i,χ i p∈ tsupport (ψ i)→ p∈ S i)
    (hdecomp: ∀ A:Base→ zae.Tensor,zaW univ reference r₁ A→
      ∀ p,(∑ i∈ a,(U i).indicator
        (zpM (zb0 (ψ i) (coefficient (Q i) (e i) A)) (χ i)) p)=A p)
    {δ:ℝ} (hδ:0 < δ) (q n:ℕ) {C:ℕ→ ℝ}
    (hC: ∀ m,1≤ C m) (hH:ContDiff ℝ ∞ H)
    (hH0: ∀ p,‖H p - reference p‖ ≤ r₀)
    (hbH: ∀ m,SR.WE.WB univ s m (C m) H):
    ∃ B K:ℕ→ ℝ→ ℝ,∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧
      ∀ η,0 < η→ η≤ η₀→ ∀ j≤ n,∃ A:Base→ zae.Tensor,
        ContDiff ℝ ∞ A∧zaW univ reference r₁ A∧
        (∀ i∈ a,ContDiff ℝ ∞ (zi8 U δ (η * s) F ψ Q χ e q A i)∧
          tsupport (zi8 U δ (η * s) F ψ Q χ e q A i) ⊆ S i)∧
        (∀ m,SR.WE.WB univ s m (zdy (q + 2) C B j m) A)∧
        (∀ m,SR.WE.WB univ s m (zdR (q + 2) C B K j m * η ^ (j + 1))
          (fun p=>(δ ^ 2)⁻¹ • (∑ i∈ a,zcz (η * s) (fun p=>(χ i p).1)
            (zi8 U δ (η * s) F ψ Q χ e q A i) p) - H p)):=by
  obtain ⟨B,K,η₀,hη₀,hη₁,ht⟩:=ZkJ a h d hs hs1 hρ hgap
    hS hSU hsp hδ q n hC hH hH0 hbH
  refine ⟨B,K,η₀,hη₀,hη₁,?_⟩
  intro η hη hηsmall j hj
  obtain ⟨hA,hball,hsize,hres⟩:=ht η hη hηsmall j hj
  let A:=trial H (zpE a U δ s F ψ Q χ e q) η j
  have he:=zXc a h hρ hA hball hS hSU hsp (hdecomp A hball)
    hδ.ne' (mul_ne_zero hη.ne' hs.ne') q
  refine ⟨A,hA,hball,zNf a h hρ hA hball hS hSU hsp δ (η * s) q,
    hsize,?_⟩
  intro m
  apply (hres m).congr
  intro p _
  dsimp only [A]
  rw [congrFun he p,inv_smul_smul₀ (pow_ne_zero 2 hδ.ne')]
  rfl
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.SM
lemma ZHR {n:ℕ} (a:ℂ) {Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (v:Base):
    zaa v (fun q=>a • Z q) p=a • zaa v Z p:=by
  rw [ZbF (differentiableAt_const a) hZ]
  simp [zaa]
lemma ZN2 {n:ℕ} (a:ℂ) (G V:Field n) (f g:Scalar):
    zgx G (fun p=>a • V p) (fun p=>a * f p) (fun p=>a * g p)=
      fun p=>a * zgx G V f g p:=by
  funext p
  simp only [zgx,dotProduct_smul,smul_eq_mul]
  ring
lemma ZN5 {n:ℕ} (a:ℂ) (G V:Field n) (f g:Scalar):
    zf2 G (fun p=>a • V p) (fun p=>a * f p) (fun p=>a * g p)=
      fun p=>a * zf2 G V f g p:=by
  funext p
  simp only [zf2,dotProduct_smul,smul_eq_mul]
  ring
lemma Zqo (a:ℂ) (f:Tensor) (i:Fin 3):
    component (fun p=>a • f p) i=fun p=>a * component f i p:=rfl
lemma Zj8 {n:ℕ} (a:ℂ) {G V:Field n} {f:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hf:ContDiffAt ℝ ∞ f p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zkr G (fun q=>a • V q) (fun q=>a • f q) p=
      a • zkr G V f p:=by
  have hy:=zoJ hG hV (contDiffAt_pi.mp hf 1) (contDiffAt_pi.mp hf 2) hD hb
  change ContDiffAt ℝ ∞ (zf2 G V (component f 1) (component f 2)) p at hy
  simp only [zkr,Zqo]
  rw [ZN2,ZN5,zsB (a:=a) (hy.differentiableAt (by simp)) dy,
    ztD]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zYC {n:ℕ} (τ:ℝ) (a:ℂ) {G V:Field n} {f:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hf:ContDiffAt ℝ ∞ f p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zeu τ G (fun q=>a • V q) (fun q=>a • f q) p=
      a • zeu τ G V f p:=by
  rw [zud τ hG (hV.const_smul a) (hf.const_smul a) hD hb,
    zud τ hG hV hf hD hb,
    Zj8 a hG hV hf hD hb]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma Zqv {n:ℕ} (τ:ℝ) (a:ℂ) (G:Field n) {Z:Field n}
    {p:Base} (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    zgm τ G (fun q=>a • Z q) v w p=a * zgm τ G Z v w p:=by
  simp only [zgm,zlo,ZHR a hZ,
    covector,dotProduct_smul,smul_eq_mul]
  ring
lemma zTw {n:ℕ} (τ:ℝ) (a:ℂ) (G:Field n) {Z:Field n}
    {p:Base} (hZ:DifferentiableAt ℝ Z p):
    zfj τ G (fun q=>a • Z q) p=a • zfj τ G Z p:=by
  ext i
  fin_cases i <;> simp [zfj,zlD,Zqv τ a G hZ]
lemma zMr {n:ℕ} (τ:ℝ) (a:ℂ) {G V:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U) (hV:ContDiffOn ℝ ∞ V U)
    {f:Tensor} (hf:ContDiffOn ℝ ∞ f U) (q:ℕ):
    EqOn (zbR τ G (fun p=>a • V p) (fun p=>a • f p) q)
      (fun p=>a • zbR τ G V f q p) U:=by
  have atU {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b:Base→ E} (hb:ContDiffOn ℝ ∞ b U) {p:Base} (hp:p∈ U):
      ContDiffAt ℝ ∞ b p:=(hb p hp).contDiffAt (h.isOpen.mem_nhds hp)
  induction q with
  | zero=>
    intro p hp
    exact zYC τ a hG.contDiffAt (atU hV hp) (atU hf hp)
      (h.determinant p hp) (h.good p hp)
  | succ q ih=>
    have hZ:=zgZ τ h hV hf q
    have he:EqOn
        (residual τ G (fun p=>a • f p)
          (zbR τ G (fun p=>a • V p) (fun p=>a • f p) q))
        (fun p=>a • residual τ G f (zbR τ G V f q) p) U:=by
      intro p hp
      have hei:=Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz=>ih hz)
      unfold residual
      rw [zC8 τ G hei,
        zTw τ a G ((atU hZ hp).differentiableAt (by simp))]
      exact (smul_sub a _ _).symm
    intro p hp
    have hee:=Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz=>he hz)
    change zbR τ G _ _ q p - zeu τ G (fun _=>0) _ p=_
    rw [ih hp,zEA τ G (Filter.EventuallyEq.refl _ _) hee]
    have hh:=zYC τ a hG.contDiffAt (contDiffAt_const (c:=(0:Ambient n)))
      (ztE τ hG.contDiffAt (atU hZ hp) (atU hf hp))
      (h.determinant p hp) (h.good p hp)
    simp only [smul_zero] at hh
    rw [hh]
    simp only [zbR,zlH,smul_sub]
end SR.SM
namespace SR.RM
open SR.SM SR.zae SR.zdV
open SR.WE SR.zbx Set
open SR.zav (zdo zca)
lemma Zzv (δ τ:ℝ) (b:Base→ ℝ) (F:RField 4):
    zc1 δ τ b F=fun p=>(δ:ℂ) • zc1 1 τ b F p:=by
  funext p
  ext i
  simp only [zc1,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_one]
  ring
lemma ZmF {F:RField 4} {U V:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V) {b:Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ b V) {χ:Base→ Base} (hχV:MapsTo χ U V)
    (δ τ:ℝ) (q:ℕ):
    EqOn (zkv δ τ F b q χ)
      (fun p=>δ • zkv 1 τ F b q χ p) U:=by
  have hseed:=zmO hF h 1 τ hb
  have hFc:ContDiff ℝ ∞ (fun p=>complexify (F p)):=(zlQ 4).contDiff.comp hF
  have hh:=zMr τ (δ:ℂ) hFc
    (h.zet hF) hseed.smooth (f:=fun _=>0) contDiffOn_const q
  intro p hp
  change zbR τ _ (zc1 δ τ b F) _ q (χ p)=_
  rw [Zzv]
  have he:=hh (hχV hp)
  simpa only [smul_zero,zkv,Function.comp_apply,Complex.coe_smul] using he
lemma ZIA {ι:Type*} (a:Finset ι)
    {U V:ι→ Set Base} {s r ρ R:ℝ} {reference A:Base→ zae.Tensor}
    {F:ι→ RField 4} {ψ:ι→ Base→ ℝ} {Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ}
    {χ e:ι→ Base→ Base}
    (h: ∀ i∈ a,zdu (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (hρ:0 < ρ) (hA:ContDiff ℝ ∞ A) (hball:zaW univ reference r A)
    (δ τ:ℝ) (q:ℕ) (i:ι) (hi:i∈ a):
    zi8 U δ τ F ψ Q χ e q A i=
      fun p=>δ • zi8 U 1 τ F ψ Q χ e q A i p:=by
  funext p
  by_cases hp:p∈ U i
  · simp only [zi8,indicator_of_mem hp]
    exact ZmF (h i hi).smoothF (h i hi).domain
      ((h i hi).zgh hρ hA.contDiffOn (fun p _=>hball p (mem_univ p)))
      (h i hi).chiInto δ τ q hp
  · simp [zi8,hp]
lemma Zuq {n:ℕ} {Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (τ a:ℝ) (φ:Base→ ℝ) (v:Base):
    zdo τ φ (fun p=>a • Z p) v p=a • zdo τ φ Z v p:=by
  have hh:=fderiv_const_smul hZ a
  change fderiv ℝ (fun p=>a • Z p) p=_ at hh
  rw [zdo,hh]
  simp only [smul_apply,zdo,smul_add]
  congr 1
  exact smul_comm _ _ _
lemma ZIY {n:ℕ} {Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (τ a:ℝ) (φ:Base→ ℝ):
    zcz τ φ (fun p=>a • Z p) p=a ^ 2 • zcz τ φ Z p:=by
  ext i
  simp only [zcz,Zuq hZ,
    zav.zQI,zav.zQJ,Pi.smul_apply,smul_eq_mul]
  ring
lemma ZIB {ι:Type*} (a:Finset ι)
    {U V S:ι→ Set Base} {s r ρ R:ℝ} {reference A:Base→ zae.Tensor}
    {F:ι→ RField 4} {ψ:ι→ Base→ ℝ} {Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ}
    {χ e:ι→ Base→ Base}
    (h: ∀ i∈ a,zdu (U i) (V i) s r ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (hρ:0 < ρ) (hA:ContDiff ℝ ∞ A) (hball:zaW univ reference r A)
    (hS: ∀ i∈ a,IsClosed (S i)) (hSU: ∀ i∈ a,S i ⊆ U i)
    (hsp: ∀ i∈ a,∀ p∈ U i,χ i p∈ tsupport (ψ i)→ p∈ S i)
    (δ τ:ℝ) (q:ℕ):
    (fun p=> ∑ i∈ a,zcz τ (fun p=>(χ i p).1)
      (zi8 U δ τ F ψ Q χ e q A i) p)=
    fun p=>δ ^ 2 • (∑ i∈ a,zcz τ (fun p=>(χ i p).1)
      (zi8 U 1 τ F ψ Q χ e q A i) p):=by
  funext p
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ZIA a h hρ hA hball δ τ q i hi]
  exact ZIY
    (((zNf a h hρ hA hball hS hSU hsp 1 τ q i hi).1).differentiable (by simp) p)
    τ δ _
end SR.RM
end
section
open TopologicalSpace Set
open scoped ContDiff
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZVt (τ:ℝ) (G Z:Field n):
    tsupport (zfj τ G Z) ⊆ tsupport Z:=by
  apply closure_minimal _ (isClosed_tsupport Z)
  intro p hp
  by_contra hn
  have hz:Z=ᶠ[nhds p] 0:=notMem_tsupport_iff_eventuallyEq.mp hn
  exact hp (by rw [zC8 τ G hz]; exact congrFun (zTx τ G) p)
public def zgl (τ:ℝ) (hG:ContDiff ℝ ∞ G) (K:Compacts Base):
    zah (F:=Ambient n) K→ₗ[ℂ] zah (F:=Fin 3→ ℂ) K where
  toFun Z:=ContDiffMapSupportedIn.of_support_subset
    (contDiff_iff_contDiffAt.mpr (fun _=>zTH τ hG.contDiffAt Z.contDiff.contDiffAt))
    (subset_closure.trans ((ZVt τ G Z).trans Z.tsupport_subset))
  map_add' Z W:=by
    apply DFunLike.ext
    intro p
    change zfj τ G (fun q=>Z q + W q) p=
      zfj τ G Z p + zfj τ G W p
    have hh:=zJo τ G ((Z.contDiff.add W.contDiff).differentiable (by simp) p)
      (W.contDiff.differentiable (by simp) p)
    have he:(fun q=>(Z q + W q) - W q)=(Z:Field n):=by
      funext q
      exact add_sub_cancel_right _ _
    rw [he] at hh
    exact sub_eq_iff_eq_add.mp hh.symm
  map_smul' c Z:=by
    apply DFunLike.ext
    intro p
    exact zTw τ c G (Z.contDiff.differentiable (by simp) p)
lemma Xer (τ:ℝ) (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
    (Z:zah (F:=Ambient n) K) (p:Base):
    zgl τ hG K Z p=zfj τ G Z p:=rfl
public def zkF (τ:ℝ) (h:zbD G U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (q:ℕ) (f:zah (F:=Fin 3→ ℂ) K):
    zah (F:=Ambient n) K:=
  ContDiffMapSupportedIn.of_support_subset
    (zoM h.isOpen
      ((zEj τ G f q).trans (f.tsupport_subset.trans hKU))
      (zgZ τ h contDiffOn_const f.contDiff.contDiffOn q))
    (subset_closure.trans ((zEj τ G f q).trans f.tsupport_subset))
lemma Xkl (τ:ℝ) (h:zbD G U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (q:ℕ) (f:zah (F:=Fin 3→ ℂ) K) (p:Base):
    zkF τ h K hKU q f p=zbR τ G (fun _=>0) f q p:=rfl
lemma Zzi (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (q:ℕ)
    (f g:zah (F:=Fin 3→ ℂ) K):
    zkF τ h K hKU q (f - g)=
      zkF τ h K hKU q f - zkF τ h K hKU q g:=by
  apply DFunLike.ext
  intro p
  by_cases hp:p∈ U
  · have hh:=zMs τ hG h (V:=fun _=>0) (W:=fun _=>0)
      contDiffOn_const contDiffOn_const f.contDiff.contDiffOn g.contDiff.contDiffOn q hp
    change zbR τ G (fun _=>0) (fun p=>f p - g p) q p=
      zbR τ G (fun _=>0) f q p - zbR τ G (fun _=>0) g q p
    simpa only [sub_self] using hh
  · have hk:p ∉ (K:Set Base):=fun hmem=>hp (hKU hmem)
    change zkF τ h K hKU q (f - g) p=
      zkF τ h K hKU q f p - zkF τ h K hKU q g p
    rw [(zkF τ h K hKU q (f - g)).zero_on_compl hk,
      (zkF τ h K hKU q f).zero_on_compl hk,
      (zkF τ h K hKU q g).zero_on_compl hk]
    exact (sub_self _).symm
public def zhw (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (q:ℕ):
    zah (F:=Fin 3→ ℂ) K→ₗ[ℂ] zah (F:=Ambient n) K where
  toFun:=zkF τ h K hKU q
  map_add' f g:=by
    have hh:=Zzi τ hG h K hKU q (f + g) g
    rw [add_sub_cancel_right] at hh
    exact sub_eq_iff_eq_add.mp hh.symm
  map_smul' c f:=by
    apply DFunLike.ext
    intro p
    by_cases hp:p∈ U
    · have hh:=zMr τ c hG h (V:=fun _=>0)
        contDiffOn_const f.contDiff.contDiffOn q hp
      change zbR τ G (fun _=>0) (fun p=>c • f p) q p=
        c • zbR τ G (fun _=>0) f q p
      simpa only [smul_zero] using hh
    · have hk:p ∉ (K:Set Base):=fun hmem=>hp (hKU hmem)
      change zkF τ h K hKU q (c • f) p=c • zkF τ h K hKU q f p
      rw [(zkF τ h K hKU q (c • f)).zero_on_compl hk,
        (zkF τ h K hKU q f).zero_on_compl hk]
      simp only [Pi.zero_apply,smul_zero]
lemma Xkk (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (q:ℕ)
    (f:zah (F:=Fin 3→ ℂ) K) (p:Base):
    zhw τ hG h K hKU q f p=zbR τ G (fun _=>0) f q p:=rfl
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma zLf (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zbX G U s (m + 1) B)
    (f:zah (F:=Fin 3→ ℂ) K):
    zal K s m (zhw τ hG h K hKU 0 f)≤
      zb7 n m B * zal K s (m + 1) f:=by
  let C:=zal K s (m + 1) f
  have hC:0≤ C:=apply_nonneg _ _
  have hb:=(zdl s (m + 1) f).zcr h.isOpen
  have hv:=zCa hτ h hs hτs hs1 hB hC hc
    f.contDiff.contDiffOn (V:=fun _=>0) contDiffOn_const hb
    ((zdF U s (m + 1)).mono_const hC)
  have hg:SR.WE.WB Set.univ s m (zb7 n m B * C)
      (zhw τ hG h K hKU 0 f):=
    hv.zeO h.isOpen
      ((zhw τ hG h K hKU 0 f).tsupport_subset.trans hKU)
      (mul_nonneg (zh2 _ _ hB) hC)
  exact zdL hs
    (mul_nonneg (zh2 _ _ hB) hC) _ hg
lemma ZzM (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zmu G U s (m + 1) B)
    (f:zah (F:=Fin 3→ ℂ) K):
    zal K s m
      (zgl τ hG K (zhw τ hG h K hKU 0 f) - f)≤
      (τ / s) * zcO m B * zal K s (m + 1) f:=by
  let C:=zal K s (m + 1) f
  have hC:0≤ C:=apply_nonneg _ _
  have hb:=(zdl s (m + 1) f).zcr h.isOpen
  have hv:=ZXZ hτ hG h hs hs1 hB hC
    f.contDiff.contDiffOn 0 m hc hb
  have hn:0≤ zcO m B * (τ / s) * C:=
    mul_nonneg (mul_nonneg (zhv _ hB) (div_nonneg hτ.le hs.le)) hC
  have hg:SR.WE.WB Set.univ s m (zcO m B * (τ / s) * C)
      (zgl τ hG K (zhw τ hG h K hKU 0 f) - f):=by
    apply (show WB U s m (zcO m B * (τ / s) * C)
      (zgl τ hG K (zhw τ hG h K hKU 0 f) - f) by
        change WB U s m (zcO m B * (τ / s) * C)
          (residual τ G f (zbR τ G (fun _=>0) f 0))
        simpa only [Nat.add_zero,zero_add,pow_one] using hv).zeO h.isOpen
      ((zgl τ hG K (zhw τ hG h K hKU 0 f) - f).tsupport_subset.trans hKU) hn
  have hh:=zdL hs hn
    (zgl τ hG K (zhw τ hG h K hKU 0 f) - f) hg
  convert hh using 1
  dsimp only [C]
  ring
end SR.SM
end
section
namespace SR.zch
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
public def improve (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E):ℕ→ E
  | 0=>z
  | j + 1=>improve A S b z j - S (A (improve A S b z j) - b)
public def residual (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E) (j:ℕ):F:=
  A (improve A S b z j) - b
public def defect (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E):F→ₗ[ℝ] F:=
  A.comp S - LinearMap.id
lemma ZPb (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E) (j:ℕ):
    residual A S b z (j + 1)= -defect A S (residual A S b z j):=by
  simp only [residual,improve,map_sub,defect,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.id_apply]
  abel
lemma zYq (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E) (j:ℕ):
    improve A S b z (j + 1) - improve A S b z j= -S (residual A S b z j):=by
  simp only [improve,residual]
  abel
public def zdi (L:ℕ) (K C:ℕ→ ℝ):ℕ→ ℕ→ ℝ
  | 0,m=>C m
  | j + 1,m=>K m * zdi L K C j (m + L)
lemma zoy {L:ℕ} {K C:ℕ→ ℝ}
    (hK: ∀ m,0≤ K m) (hC: ∀ m,0≤ C m) (j m:ℕ):
    0≤ zdi L K C j m:=by
  induction j generalizing m with
  | zero=>exact hC m
  | succ j ih=>exact mul_nonneg (hK m) (ih (m + L))
lemma zBt (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (L:ℕ) (K C:ℕ→ ℝ) {η:ℝ}
    (hη:0≤ η) (hK: ∀ m,0≤ K m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ C m) (j m:ℕ):
    p m (residual A S b z j)≤ η ^ j * zdi L K C j m:=by
  induction j generalizing m with
  | zero=>simpa only [residual,improve,zdi,pow_zero,one_mul] using hinit m
  | succ j ih=>
    rw [ZPb,map_neg_eq_map]
    calc
      _≤ η * K m * p (m + L) (residual A S b z j):=hdef m _
      _≤ η * K m * (η ^ j * zdi L K C j (m + L)):=
        mul_le_mul_of_nonneg_left (ih (m + L)) (mul_nonneg hη (hK m))
      _=_:=by simp only [zdi,pow_succ]; ring
lemma XmP (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (q:ℕ→ Seminorm ℝ E) (L:ℕ) (K C B:ℕ→ ℝ)
    {η:ℝ} (hη:0≤ η) (hK: ∀ m,0≤ K m) (hB: ∀ m,0≤ B m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hS: ∀ m f,q m (S f)≤ B m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ C m) (j m:ℕ):
    q m (improve A S b z (j + 1) - improve A S b z j)≤
      B m * η ^ j * zdi L K C j (m + L):=by
  rw [zYq,map_neg_eq_map]
  calc
    _≤ B m * p (m + L) (residual A S b z j):=hS m _
    _≤ B m * (η ^ j * zdi L K C j (m + L)):=
      mul_le_mul_of_nonneg_left (zBt A S b z p L K C hη hK hdef hinit j (m + L)) (hB m)
    _=_:=by ring
end SR.zch
end
section
open scoped BigOperators
namespace SR.zch
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma Zuc (A R:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (f:F):
    defect (A + R) S f=defect A S f + R (S f):=by
  simp only [defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.id_apply]
  abel
lemma ZbR (A R:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E)
    (p:ℕ→ Seminorm ℝ F) (L:ℕ) (K₀ K₁:ℕ→ ℝ) {a b:ℝ}
    (ha:0≤ a) (hb:0≤ b)
    (h₀: ∀ m f,p m (defect A S f)≤ a * K₀ m * p (m + L) f)
    (h₁: ∀ m f,p m (R (S f))≤ b * K₁ m * p (m + L) f)
    (m:ℕ) (f:F):
    p m (defect (A + R) S f)≤ (a + b) * max (K₀ m) (K₁ m) * p (m + L) f:=by
  rw [Zuc]
  calc
    _≤ p m (defect A S f) + p m (R (S f)):=map_add_le_add _ _ _
    _≤ a * K₀ m * p (m + L) f + b * K₁ m * p (m + L) f:=add_le_add (h₀ m f) (h₁ m f)
    _≤ a * max (K₀ m) (K₁ m) * p (m + L) f +
        b * max (K₀ m) (K₁ m) * p (m + L) f:=by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (apply_nonneg _ _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          (apply_nonneg _ _)
    _=_:=by ring
lemma Xvh (A R:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (f:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (L:ℕ) (K₀ K₁ C:ℕ→ ℝ) {a b:ℝ}
    (ha:0≤ a) (hb:0≤ b) (hK: ∀ m,0≤ K₀ m)
    (h₀: ∀ m g,p m (defect A S g)≤ a * K₀ m * p (m + L) g)
    (h₁: ∀ m g,p m (R (S g))≤ b * K₁ m * p (m + L) g)
    (hinit: ∀ m,p m ((A + R) z - f)≤ C m) (j m:ℕ):
    p m (residual (A + R) S f z j)≤
      (a + b) ^ j * zdi L (fun r=>max (K₀ r) (K₁ r)) C j m:=by
  exact zBt (A + R) S f z p L _ C (add_nonneg ha hb)
    (fun m=>(hK m).trans (le_max_left _ _))
    (ZbR A R S p L K₀ K₁ ha hb h₀ h₁) hinit j m
end SR.zch
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP
open WE
variable {A F E ι:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup E] [Module ℝ E]
  [Fintype ι]
lemma zfq {K:Compacts A} (s:ℝ≥0) {m r:ℕ} (hmr:m≤ r)
    (f:zah (F:=F) K):
    zal K s m f≤ zal K s r f:=by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro j hj
  have hjm:j≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact ZgP s r j (hjm.trans hmr) f
public def zHw (K:Compacts A) (L:ι→ E→ₗ[ℝ] zah (F:=F) K):
    E→ₗ[ℝ] zah (F:=ι→ F) K where
  toFun z:=⟨fun p i=>L i z p,
    contDiff_pi.mpr (fun i=>(L i z).contDiff),fun p hp=>by
      funext i
      exact (L i z).zero_on_compl hp⟩
  map_add' z w:=by
    apply DFunLike.ext
    intro p
    funext i
    exact congrArg (fun f:zah (F:=F) K=>f p) ((L i).map_add z w)
  map_smul' c z:=by
    apply DFunLike.ext
    intro p
    funext i
    exact congrArg (fun f:zah (F:=F) K=>f p) ((L i).map_smul c z)
lemma XGX (K:Compacts A) (L:ι→ E→ₗ[ℝ] zah (F:=F) K)
    (z:E) (p:A) (i:ι):zHw K L z p i=L i z p:=rfl
lemma ZVu (K:Compacts A) (L:ι→ E→ₗ[ℝ] zah (F:=F) K)
    {s:ℝ≥0} (hs:0 < (s:ℝ)) (m:ℕ) (z:E):
    zal K s m (zHw K L z)≤
      ∑ i,zal K s m (L i z):=by
  have hn:0≤ ∑ i,zal K s m (L i z):=
    Finset.sum_nonneg fun i _=>apply_nonneg _ _
  apply zdL hs hn
  apply WB.pi uniqueDiffOn_univ hs hn
  · intro i
    exact (L i z).contDiff.contDiffOn
  · intro i
    exact (zdl s m (L i z)).mono_const
      (Finset.single_le_sum (f:=fun j=>zal K s m (L j z))
        (fun j _=>apply_nonneg _ _) (Finset.mem_univ i))
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
public def zxd (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (f:zah (F:=Fin 3→ ℂ) K) (q:ℕ):zah (F:=Ambient n) K:=
  zch.improve ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) f
    (zhw τ hG h K hKU 0 f) q
lemma zAE (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (m:ℕ) (f:zah (F:=Fin 3→ ℂ) K):
    zal K s m
      (zch.defect ((zgl τ hG K).restrictScalars ℝ + R)
        ((zhw τ hG h K hKU 0).restrictScalars ℝ) f)≤
      (τ / s + ε / τ ^ p) *
        max (zcO m (B m)) (D m * zb7 n (m + L) (B (m + L))) *
        zal K s (m + (L + 1)) f:=by
  apply zch.ZbR
    ((zgl τ hG K).restrictScalars ℝ) R
    ((zhw τ hG h K hKU 0).restrictScalars ℝ)
    (fun r=>zal K s r) (L + 1)
    (fun r=>zcO r (B r))
    (fun r=>D r * zb7 n (r + L) (B (r + L)))
    (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  · intro r g
    have hh:=ZzM τ hG h K hKU hτ hs hs1 (hB r) r
      (hc r).tozpB.tozmu g
    calc
      _≤ (τ / s) * zcO r (B r) * zal K s (r + 1) g:=hh
      _≤ _:=mul_le_mul_of_nonneg_left
        (zfq s (by omega) g)
        (mul_nonneg (div_nonneg hτ.le hs.le) (zhv _ (hB r)))
  · intro r g
    calc
      _≤ ε / τ ^ p * D r * zal K s (r + L)
          (zhw τ hG h K hKU 0 g):=hR r _
      _≤ ε / τ ^ p * D r * (zb7 n (r + L) (B (r + L)) *
          zal K s (r + L + 1) g):=
        mul_le_mul_of_nonneg_left
          (zLf τ hG h K hKU hτ hs hτs hs1 (hB (r + L)) (r + L) (hc (r + L)) g)
          (mul_nonneg (div_nonneg hε (pow_nonneg hτ.le _)) (hD r))
      _=_:=by rw [Nat.add_assoc]; ring
lemma ZIb (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (f:zah (F:=Fin 3→ ℂ) K) (q m:ℕ):
    let η:=τ / s + ε / τ ^ p
    let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    zal K s m
      (((zgl τ hG K).restrictScalars ℝ + R)
        (zxd τ hG h K hKU R f q) - f)≤
      η ^ q * zch.zdi (L + 1) κ
        (fun r=>η * κ r * zal K s (r + (L + 1)) f) q m:=by
  dsimp only
  let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ: ∀ r,0≤ κ r:=fun r=>(zhv _ (hB r)).trans (le_max_left _ _)
  have hd:=zAE τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  exact zch.zBt
    ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) f
    (zhw τ hG h K hKU 0 f) (fun r=>zal K s r)
    (L + 1) κ _ hη hκ hd (fun r=>hd r f) q m
end SR.SM
end
section
open TopologicalSpace
open scoped NNReal
namespace SR.JP
variable {A B F G:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public def zx7 (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A)
    (L:zah (F:=F) K→ₗ[ℝ] zah (F:=G) K):
    zah (F:=F) (K.map e e.continuous)→ₗ[ℝ]
      zah (F:=G) (K.map e e.continuous):=
  (zke e K).toLinearMap.comp
    (L.comp (zke e K).symm.toLinearMap)
lemma ZhU (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A)
    (L:zah (F:=F) K→ₗ[ℝ] zah (F:=G) K)
    {s:ℝ≥0} (hs:0 < (s:ℝ)) (m r:ℕ) (C:ℝ)
    (hL: ∀ f,zal K s m (L f)≤ C * zal K s r f)
    (f:zah (F:=F) (K.map e e.continuous)):
    zal (K.map e e.continuous) s m (zx7 e K L f)≤
      C * zal (K.map e e.continuous) s r f:=by
  change zal (K.map e e.continuous) s m
    (zke e K (L ((zke e K).symm f)))≤ _
  rw [zPe e K hs]
  calc
    _≤ C * zal K s r ((zke e K).symm f):=hL _
    _=_:=by
      have he:=zPe e K hs r ((zke e K).symm f)
      rw [LinearEquiv.apply_symm_apply] at he
      rw [he]
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.WE
variable {A J E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zo0 {ι:Type*} {U:Set A} {V K:Set J}
    (hU:IsOpen U) (hV:IsOpen V) (hK:IsCompact K) (hKV:K ⊆ V)
    {c:J→ E} (hc:ContDiffOn ℝ ∞ c V) (a:Finset ι) (vs:ι→ List A) (m:ℕ):
    ∃ D:ℝ,1≤ D∧
      ∀ (Q:A→ J) (f:ι→ A→ ℝ) (s B:ℝ) (C:ι→ ℝ),
      0 < s→ 1≤ B→ (∀ i∈ a,0≤ C i)→
      (∀ i∈ a,∀ v∈ vs i,‖v‖ ≤ 1)→
      ContDiffOn ℝ ∞ Q U→ Set.MapsTo Q U K→ WB U s m B Q→
      (∀ i∈ a,ContDiffOn ℝ ∞ (f i) U)→
      (∀ i∈ a,WB U s (m + (vs i).length) (C i) (f i))→
      WB U s m
        ((2 ^ m * ((2 ^ m) ^ a.card * ∏ i∈ a,C i) *
          ((m.factorial:ℝ) * D * B ^ m)) / s ^ (∑ i∈ a,(vs i).length))
        (fun x=>(∏ i∈ a,zcw (vs i) (f i) x) • c (Q x)):=by
  obtain ⟨D,hD,hd⟩:=zvb hU.uniqueDiffOn hV.uniqueDiffOn hK hKV hc m
  refine ⟨D,hD,?_⟩
  intro Q f s B C hs hB hC hv hQ hQK hbQ hf hbf
  have hp:=ZXE hU hs a C vs f m hC hv hf hbf
  have hcs:=hc.comp hQ (fun x hx=>hKV (hQK hx))
  have hcb:=hd Q s B hs hB hQ hQK hbQ
  have hps:ContDiffOn ℝ ∞ (fun x=> ∏ i∈ a,zcw (vs i) (f i) x) U:=
    contDiffOn_prod (fun i hi=>znH hU (hf i hi) (vs i))
  have hCn:0≤ (2 ^ m) ^ a.card * ∏ i∈ a,C i:=
    mul_nonneg (by positivity) (Finset.prod_nonneg hC)
  have hDn:0≤ (m.factorial:ℝ) * D * B ^ m:=by positivity
  have h:=hp.smul_real hU.uniqueDiffOn hs.le
    (div_nonneg hCn (pow_nonneg hs.le _)) hDn hps hcs hcb
  convert h using 1 <;> (first | rfl | ring)
end SR.WE
end
section
open scoped ContDiff BigOperators
namespace SR.WE
variable {A J E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Xd9 {ι τ:Type*} {U:Set A} {V K:Set J}
    (hU:IsOpen U) (hV:IsOpen V) (hK:IsCompact K) (hKV:K ⊆ V)
    (c:τ→ J→ E) (hc: ∀ j,ContDiffOn ℝ ∞ (c j) V)
    (b:Finset τ) (a:τ→ Finset ι) (vs:τ→ ι→ List A) (P m:ℕ)
    (hP: ∀ j∈ b,(∑ i∈ a j,(vs j i).length)≤ P):
    ∃ D:τ→ ℝ,(∀ j,1≤ D j)∧
      ∀ (Q:A→ J) (f:τ→ ι→ A→ ℝ) (s B:ℝ) (C:τ→ ι→ ℝ),
      0 < s→ s≤ 1→ 1≤ B→ (∀ j∈ b,∀ i∈ a j,0≤ C j i)→
      (∀ j∈ b,∀ i∈ a j,∀ v∈ vs j i,‖v‖ ≤ 1)→
      ContDiffOn ℝ ∞ Q U→ Set.MapsTo Q U K→ WB U s m B Q→
      (∀ j∈ b,∀ i∈ a j,ContDiffOn ℝ ∞ (f j i) U)→
      (∀ j∈ b,∀ i∈ a j,
        WB U s (m + (vs j i).length) (C j i) (f j i))→
      WB U s m
        ((∑ j∈ b,2 ^ m * ((2 ^ m) ^ (a j).card * ∏ i∈ a j,C j i) *
          ((m.factorial:ℝ) * D j * B ^ m)) / s ^ P)
        (fun x=> ∑ j∈ b,(∏ i∈ a j,zcw (vs j i) (f j i) x) • c j (Q x)):=by
  choose D hD hd using fun j=>
    Zo0 hU hV hK hKV (hc j) (a j) (vs j) m
  refine ⟨D,hD,?_⟩
  intro Q f s B C hs hs1 hB hC hv hQ hQK hbQ hf hbf
  apply WB.ZyK hU.uniqueDiffOn hs hs1 b
    (fun j=>2 ^ m * ((2 ^ m) ^ (a j).card * ∏ i∈ a j,C j i) *
      ((m.factorial:ℝ) * D j * B ^ m))
    (fun j=> ∑ i∈ a j,(vs j i).length)
  · intro j hj
    have hprod:0≤ ∏ i∈ a j,C j i:=Finset.prod_nonneg (hC j hj)
    have hDj:0≤ D j:=zero_le_one.trans (hD j)
    positivity
  · exact hP
  · intro j hj
    exact (contDiffOn_prod (fun i hi=>znH hU (hf j hj i hi)
      (vs j i))).smul (hc j |>.comp hQ (fun x hx=>hKV (hQK hx)))
  · intro j hj
    exact hd j Q (f j) s B (C j) hs hB (hC j hj) (hv j hj) hQ hQK hbQ (hf j hj) (hbf j hj)
end SR.WE
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma Zi1 {U:Set Base} (hU:IsOpen U) {Q:Base→ LowJet}
    (hQ:ContDiffOn ℝ ∞ Q U) {s B:ℝ} (hs:0 < s) (hB:1≤ B) (m:ℕ)
    (hb:WB U s m B Q) {t:ℝ} (ht:t∈ Set.Icc 0 1):
    WB U s m (2 * B) (fun p=>(Q p,t)):=by
  have hleft:WB U s m B (fun p=>(Q p,(0:ℝ))):=by
    simpa only [ContinuousLinearMap.norm_inl,one_mul,Function.comp_def,
      ContinuousLinearMap.inl_apply] using
      hb.linear hU.uniqueDiffOn hs.le hQ (ContinuousLinearMap.inl ℝ LowJet ℝ)
  have hc:‖((0:LowJet),t)‖ ≤ 1:=by
    rw [Prod.norm_def,norm_zero,Real.norm_of_nonneg ht.1]
    exact max_le (by norm_num) ht.2
  have hright:WB U s m 1 (fun _:Base=>((0:LowJet),t)):=
    (zyi U s m ((0:LowJet),t)).mono_const hc
  have hsum:=hleft.add hU.uniqueDiffOn hs.le (hQ.prodMk contDiffOn_const) contDiffOn_const hright
  have hp:WB U s m (B + 1) (fun p=>(Q p,t)):=by
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using hsum
  exact hp.mono_const (by linarith)
lemma zSS {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {c:LowJet × ℝ→ ℝ} (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ))
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (Q:Base→ LowJet) (s:ℝ),0 < s→
      ContDiffOn ℝ ∞ Q U→ Set.MapsTo Q U K→ WB U s m B Q→
      ∀ t∈ Set.Icc (0:ℝ) 1,WB U s m D (fun p=>c (Q p,t)):=by
  have hcompact:IsCompact (K ×ˢ Set.Icc (0:ℝ) 1):=hK.prod isCompact_Icc
  have hsub:K ×ˢ Set.Icc (0:ℝ) 1 ⊆ O ×ˢ Set.univ:=
    fun _ hz=>⟨hKO hz.1,Set.mem_univ _⟩
  obtain ⟨D,hD,hb⟩:=zvb hU.uniqueDiffOn
    (hO.prod isOpen_univ).uniqueDiffOn hcompact hsub hc m
  refine ⟨(m.factorial:ℝ) * D * (2 * B) ^ m,by positivity,?_⟩
  intro Q s hs hQ hQK hQB t ht
  exact hb (fun p=>(Q p,t)) s (2 * B) hs (by linarith)
    (hQ.prodMk contDiffOn_const) (fun p hp=>⟨hQK hp,ht⟩)
    (Zi1 hU hQ hs hB m hQB ht)
end SR.JP
end
section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
universe u
namespace SR.zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def zkO (F:P × ℝ→ E) (z:P × ℝ):P→L[ℝ] E:=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P ℝ)
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zy6 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zkO F):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_comp contDiff_const
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zM1 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p:P) (t:ℝ):
    HasFDerivAt (fun q=>F (q,t)) (zkO F (p,t)) p:=by
  have hi:HasFDerivAt (fun q:P=>(q,t)) (ContinuousLinearMap.inl ℝ P ℝ) p:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x:=p)).add_const (0,t)
  exact (hF.differentiable (by simp) (p,t)).hasFDerivAt.comp p hi
omit [CompleteSpace E] in
lemma zzQ {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (a b:ℝ) (p₀:P):
    HasFDerivAt (fun p=> ∫ t in a..b,F (p,t))
      (∫ t in a..b,zkO F (p₀,t)) p₀:=by
  have hDs:=zy6 hF
  have hK:IsCompact (closedBall p₀ 1 ×ˢ uIcc a b):=
    (isCompact_closedBall p₀ 1).prod isCompact_uIcc
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hDs.continuous.continuousOn
  have hcF (p:P):Continuous (fun t=>F (p,t)):=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hcD (p:P):Continuous (fun t=>zkO F (p,t)):=
    hDs.continuous.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s:=ball p₀ 1) (bound:=fun _=>C) (ball_mem_nhds p₀ zero_lt_one)
  · exact Eventually.of_forall (fun p=>(hcF p).aestronglyMeasurable)
  · exact (hcF p₀).intervalIntegrable a b
  · exact (hcD p₀).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro p hp
    exact hC (p,t) ⟨ball_subset_closedBall hp,uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun t p _=>zM1 hF p t)
lemma Zq7 (a b:ℝ) (n:ℕ):
    ∀ (E:Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F:P × ℝ→ E),ContDiff ℝ ∞ F→
      ContDiff ℝ n (fun p=> ∫ t in a..b,F (p,t)):=by
  induction n with
  | zero=>
    intro E _ _ _ F hF
    apply contDiff_zero.mpr
    exact (show Differentiable ℝ (fun p=> ∫ t in a..b,F (p,t)) from
      fun p=>(zzQ hF a b p).differentiableAt).continuous
  | succ n ih=>
    intro E _ _ _ F hF
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨fun p=> ∫ t in a..b,zkO F (p,t),
      ih (P→L[ℝ] E) (zkO F) (zy6 hF),
      fun p=>zzQ hF a b p⟩
lemma zoL {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (a b:ℝ):
    ContDiff ℝ ∞ (fun p=> ∫ t in a..b,F (p,t)):=by
  apply contDiff_infty.mpr
  intro n
  exact Zq7 a b n E F hF
end SR.zfg
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.zbT
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def zit (f:ℝ→ E) (x:ℝ):E:= ∫ t in 0..x,f t
public def primitive (f:ℝ→ E) (x:ℝ):E:=
  zit f x - ∫ t in 0..1,zit f t
lemma zBb {f:ℝ→ E} (hf:Continuous f) (x:ℝ):
    HasDerivAt (zit f) (f x) x:=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
lemma zxs {f:ℝ→ E} (hf:Continuous f):
    Continuous (zit f):=
  (show Differentiable ℝ (zit f) from
    fun x=>(zBb hf x).differentiableAt).continuous
lemma ZdR {f:ℝ→ E} (hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (zit f):=by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x=>(zBb hf.continuous x).differentiableAt,?_⟩
  have he:deriv (zit f)=f:=by
    funext x
    exact (zBb hf.continuous x).deriv
  rwa [he]
omit [CompleteSpace E] in
lemma ZNe {f:ℝ→ E} (hf:Continuous f)
    (hperiod:Function.Periodic f 1) (hmean:(∫ t in 0..1,f t)=0):
    Function.Periodic (zit f) 1:=by
  intro x
  unfold zit
  rw [hperiod.intervalIntegral_add_eq_add 0 x (fun a b=>hf.intervalIntegrable a b)]
  simp only [zero_add,hmean,add_zero]
lemma zFV {f:ℝ→ E} (hf:Continuous f) (x:ℝ):
    HasDerivAt (primitive f) (f x) x:=
  (zBb hf x).sub_const _
lemma XAq {f:ℝ→ E} (hf:Continuous f):
    Continuous (primitive f):=
  (zxs hf).sub continuous_const
lemma ZLL {f:ℝ→ E} (hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (primitive f):=
  (ZdR hf).sub contDiff_const
omit [CompleteSpace E] in
lemma zFX {f:ℝ→ E} (hf:Continuous f)
    (hperiod:Function.Periodic f 1) (hmean:(∫ t in 0..1,f t)=0):
    Function.Periodic (primitive f) 1:=by
  intro x
  simp only [primitive,ZNe hf hperiod hmean x]
lemma zuS {f:ℝ→ E} (hf:Continuous f):
    (∫ t in 0..1,primitive f t)=0:=by
  unfold primitive
  rw [intervalIntegral.integral_sub
    ((zxs hf).intervalIntegrable 0 1) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const,sub_zero,one_smul,sub_self]
lemma Zw2 {f:ℝ→ E} (hf:ContDiff ℝ ∞ f)
    (hperiod:Function.Periodic f 1) (hmean:(∫ t in 0..1,f t)=0):
    ∃ F:ℝ→ E,ContDiff ℝ ∞ F∧Function.Periodic F 1∧
      (∀ x,HasDerivAt F (f x) x)∧(∫ t in 0..1,F t)=0:=
  ⟨primitive f,ZLL hf,zFX hf.continuous hperiod hmean,
    zFV hf.continuous,zuS hf.continuous⟩
omit [CompleteSpace E] in
lemma zfJ (f:UnitAddCircle→ E):
    (∫ t in 0..1,f (t:UnitAddCircle))= ∫ t,f t ∂AddCircle.haarAddCircle:=by
  calc
    _= ∫ t:UnitAddCircle,f t:=by
      simpa only [zero_add] using UnitAddCircle.intervalIntegral_preimage 0 f
    _=_:=by simpa only [inv_one,one_smul] using
      (AddCircle.integral_haarAddCircle (f:=f)).symm
lemma Zw3 {f:UnitAddCircle→ E}
    (hf:ContDiff ℝ ∞ (fun t:ℝ=>f (t:UnitAddCircle)))
    (hmean:(∫ t,f t ∂AddCircle.haarAddCircle)=0):
    ∃ F:ℝ→ E,ContDiff ℝ ∞ F∧Function.Periodic F 1∧
      (∀ x:ℝ,HasDerivAt F (f (x:UnitAddCircle)) x)∧(∫ t in 0..1,F t)=0:=by
  apply Zw2 hf
  · intro x
    change f ((x + 1:ℝ):UnitAddCircle)=f (x:UnitAddCircle)
    rw [AddCircle.coe_add_period]
  · rw [zfJ,hmean]
end SR.zbT
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR.zbT
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma zT0 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (fun z:P × ℝ=>zit (fun t=>F (z.1,t)) z.2):=by
  let A:(P × ℝ) × ℝ→ E:=fun z=>F (z.1.1,z.1.2 * z.2)
  have hA:ContDiff ℝ ∞ A:=hF.comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have hi:=zfg.zoL hA 0 1
  have hs:=contDiff_snd.smul hi
  convert hs using 1
  funext z
  change (∫ t in 0..z.2,F (z.1,t))=
    z.2 • (∫ t in 0..1,F (z.1,z.2 * t))
  simpa only [A,zit,mul_zero,mul_one,Pi.smul_apply] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
      (fun t=>F (z.1,t)) z.2).symm
lemma zDl {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (fun z:P × ℝ=>primitive (fun t=>F (z.1,t)) z.2):=by
  have hraw:=zT0 hF
  have hmean:=zfg.zoL hraw 0 1
  exact hraw.sub (hmean.comp contDiff_fst)
omit [CompleteSpace E] in
lemma zF0 (x:ℝ):primitive (fun _:ℝ=>(0:E)) x=0:=by
  simp [primitive,zit]
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace E] in
lemma XAu {F:P × ℝ→ E} {p:P}
    (hz: ∀ t,F (p,t)=0) (x:ℝ):
    primitive (fun t=>F (p,t)) x=0:=by
  simp only [hz]
  exact zF0 x
end SR.zbT
end
section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
universe u
namespace SR.zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zT3 {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)) {χ:P→ ℝ}
    (hχ:ContDiff ℝ ∞ χ) (hsupp:tsupport χ ⊆ S):
    ContDiff ℝ ∞ (fun z:P × ℝ=>χ z.1 • F z):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z.1∈ S
  · exact (hχ.comp contDiff_fst).contDiffAt.smul
      ((hF z ⟨hz,mem_univ z.2⟩).contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hz,mem_univ z.2⟩))
  · have hn:z.1 ∉ tsupport χ:=fun h=>hz (hsupp h)
    have he:χ=ᶠ[𝓝 z.1] fun _=>0:=by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with p hp
      exact image_eq_zero_of_notMem_tsupport hp
    have he':=he.comp_tendsto (continuous_fst.continuousAt:
      Tendsto Prod.fst (𝓝 z) (𝓝 z.1))
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [he'] with w hw
    exact (congrArg (fun a:ℝ=>a • F w) hw).trans (zero_smul ℝ (F w))
omit [CompleteSpace E] in
lemma zEa {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)) {p:P} (hp:p∈ S):
    ∃ G:P × ℝ→ E,ContDiff ℝ ∞ G∧
      ∀ᶠ q in 𝓝 p,∀ t:ℝ,G (q,t)=F (q,t):=by
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hS p hp
  let χ:ContDiffBump p:=⟨ε / 4,ε / 2,by positivity,by linarith⟩
  have hsupp:tsupport (χ:P→ ℝ) ⊆ S:=by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
  refine ⟨fun z=>χ z.1 • F z,zT3 hS hF χ.contDiff hsupp,?_⟩
  filter_upwards [χ.eventuallyEq_one] with q hq
  intro t
  rw [show χ q=1 from hq,one_smul]
lemma zy2 {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)) (a b:ℝ):
    ContDiffOn ℝ ∞ (fun p=> ∫ t in a..b,F (p,t)) S:=by
  apply hS.contDiffOn_iff.mpr
  intro p hp
  obtain ⟨G,hG,he⟩:=zEa hS hF hp
  apply (zoL hG a b).contDiffAt.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact intervalIntegral.integral_congr (fun t _=>(hq t).symm)
omit [CompleteSpace E] in
lemma ZAL {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)) (a b:ℝ) {p:P} (hp:p∈ S):
    HasFDerivAt (fun q=> ∫ t in a..b,F (q,t))
      (∫ t in a..b,zkO F (p,t)) p:=by
  obtain ⟨G,hG,he⟩:=zEa hS hF hp
  have hd:(fun t=>zkO G (p,t))=
      fun t=>zkO F (p,t):=by
    funext t
    have he':G=ᶠ[𝓝 (p,t)] F:=by
      filter_upwards [(continuous_fst.continuousAt:
        Tendsto Prod.fst (𝓝 (p,t)) (𝓝 p)).eventually he] with z hz
      exact hz z.2
    simp only [zkO,he'.fderiv_eq]
  have h:=zzQ hG a b p
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact intervalIntegral.integral_congr (fun t _=>(hq t).symm)
end SR.zfg
end
section
open MeasureTheory Set Filter
open scoped ContDiff Topology
universe u
namespace SR.zbT
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma zJC {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>primitive (fun t=>F (z.1,t)) z.2) (S ×ˢ univ):=by
  apply (hS.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  obtain ⟨G,hG,he⟩:=zfg.zEa hS hF hz.1
  apply (zDl hG).contDiffAt.congr_of_eventuallyEq
  have he':=(continuous_fst.continuousAt:
    Tendsto Prod.fst (𝓝 z) (𝓝 z.1)).eventually he
  filter_upwards [he'] with w hw
  have hf:(fun t=>F (w.1,t))=fun t=>G (w.1,t):=funext (fun t=>(hw t).symm)
  rw [hf]
end SR.zbT
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.zaR
public abbrev Period:=UnitAddCircle
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def average (f:Period→ E):E:= ∫ t,f t ∂AddCircle.haarAddCircle
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma zn3 {f:Period→ E} (hf:Continuous f):
    Integrable f AddCircle.haarAddCircle:=by
  simpa only [IntegrableOn,Measure.restrict_univ] using
    hf.continuousOn.integrableOn_compact isCompact_univ
omit [CompleteSpace E] in
lemma zlM {f g:Period→ E} (hf:Continuous f) (hg:Continuous g):
    average (fun t=>f t + g t)=average f + average g:=
  integral_add (zn3 hf) (zn3 hg)
omit [CompleteSpace E] in
lemma znA {f g:Period→ E} (hf:Continuous f) (hg:Continuous g):
    average (fun t=>f t - g t)=average f - average g:=
  integral_sub (zn3 hf) (zn3 hg)
@[simp] lemma average_const (v:E):average (fun _:Period=>v)=v:=by
  simp [average]
omit [CompleteSpace E] in
lemma zpH (c:ℝ) (f:Period→ E):
    average (fun t=>c • f t)=c • average f:=integral_smul c f
lemma Zlt (f:Period→ ℝ) (v:E):
    average (fun t=>f t • v)=average f • v:=integral_smul_const f v
lemma zCC {f:Period→ E} (hf:Continuous f) (m:E):
    average (fun t=>inner ℝ (f t) m)=inner ℝ (average f) m:=by
  calc
    _=average (fun t=>inner ℝ m (f t)):=by
      congr 1
      funext t
      exact real_inner_comm _ _
    _=inner ℝ m (average f):=by
      simpa only [average,innerSL_apply_apply] using
        (innerSL ℝ m).integral_comp_comm (zn3 hf)
    _=_:=real_inner_comm _ _
public def covariance (V:Period→ E) (v m:E):E:=
  average (fun t=>inner ℝ (V t - v) m • (V t - v))
public def zii (V:Period→ E) (v:E) (q:ℝ)
    (r:Period→ ℝ) (m:E):Period→ ℝ:=
  fun t=>r t + inner ℝ (V t - v) m / q
public def znN (V:Period→ E) (v:E) (q:ℝ)
    (r:Period→ ℝ) (m:E):Period→ E:=
  fun t=>q⁻¹ • (zii V v q r m t • V t - m)
public def fluctuation (r:Period→ ℝ):Period→ ℝ:=fun t=>r t - average r
lemma zRx {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) (m:E):
    average (fun t=>inner ℝ (V t - v) m)=0:=by
  rw [zCC (f:=fun t=>V t - v) (hV.sub continuous_const),
    znA (f:=V) (g:=fun _=>v) hV continuous_const,
    average_const,hv,sub_self,inner_zero_left]
lemma Zlr {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) (m:E):
    average (fun t=>inner ℝ (V t - v) m • V t)=covariance V v m:=by
  have hi:Continuous (fun t=>inner ℝ (V t - v) m):=
    (hV.sub continuous_const).inner continuous_const
  calc
    _=average (fun t=>inner ℝ (V t - v) m • (V t - v) +
          inner ℝ (V t - v) m • v):=by
      congr 1
      funext t
      rw [← smul_add,sub_add_cancel]
    _=covariance V v m + average (fun t=>inner ℝ (V t - v) m • v):=
      zlM (hi.smul (hV.sub continuous_const)) (hi.smul continuous_const)
    _=covariance V v m:=by
      rw [Zlt,zRx hV hv,zero_smul,add_zero]
lemma XbV {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) {r:Period→ ℝ} (hr:Continuous r)
    (hr0:average r=0) (q:ℝ) (m:E):
    average (zii V v q r m)=0:=by
  have hi:Continuous (fun t=>inner ℝ (V t - v) m):=
    (hV.sub continuous_const).inner continuous_const
  change average (fun t=>r t + inner ℝ (V t - v) m * q⁻¹)=0
  rw [zlM (f:=r) (g:=fun t=>inner ℝ (V t - v) m * q⁻¹)
    hr (hi.mul continuous_const)]
  have he:average (fun t=>inner ℝ (V t - v) m * q⁻¹)=
      q⁻¹ * average (fun t=>inner ℝ (V t - v) m):=by
    simpa only [smul_eq_mul,mul_comm] using
      zpH q⁻¹ (fun t=>inner ℝ (V t - v) m)
  rw [he,zRx hV hv,hr0,mul_zero,add_zero]
lemma Zlu {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) {r:Period→ ℝ} (hr:Continuous r)
    (q:ℝ) (m:E)
    (hsolve:m - q⁻¹ • covariance V v m=average (fun t=>r t • V t)):
    average (fun t=>zii V v q r m t • V t)=m:=by
  have hi:Continuous (fun t=>inner ℝ (V t - v) m):=
    (hV.sub continuous_const).inner continuous_const
  calc
    _=average (fun t=>r t • V t +
          q⁻¹ • (inner ℝ (V t - v) m • V t)):=by
      congr 1
      funext t
      simp only [zii,add_smul,div_eq_mul_inv,smul_smul]
      rw [mul_comm]
    _=average (fun t=>r t • V t) +
          q⁻¹ • average (fun t=>inner ℝ (V t - v) m • V t):=by
      rw [zlM (f:=fun t=>r t • V t)
          (g:=fun t=>q⁻¹ • (inner ℝ (V t - v) m • V t))
          (hr.smul hV) (continuous_const.smul (hi.smul hV)),
        zpH]
    _=average (fun t=>r t • V t) + q⁻¹ • covariance V v m:=by
      rw [Zlr hV hv]
    _=m:=(sub_eq_iff_eq_add.mp hsolve).symm
lemma zCA {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) {r:Period→ ℝ} (hr:Continuous r)
    (q:ℝ) (m:E)
    (hsolve:m - q⁻¹ • covariance V v m=average (fun t=>r t • V t)):
    average (znN V v q r m)=0:=by
  have hh:Continuous (zii V v q r m):=
    hr.add (((hV.sub continuous_const).inner continuous_const).div_const q)
  change average (fun t=>q⁻¹ • (zii V v q r m t • V t - m))=0
  rw [zpH,
    znA (f:=fun t=>zii V v q r m t • V t)
      (g:=fun _=>m) (hh.smul hV) continuous_const,average_const,
    Zlu hV hv hr q m hsolve,sub_self,smul_zero]
omit [CompleteSpace E] in
lemma zDx (V:Period→ E)
    (v:E) {r:Period→ ℝ} (hr:Continuous r) (hr0:average r=0)
    {q:ℝ} (hq:q≠ 0) (hcircle: ∀ t,inner ℝ (V t) (V t)=q) (m:E):
    fluctuation (fun t=>inner ℝ (V t) (znN V v q r m t))=r:=by
  have he: ∀ t,inner ℝ (V t) (znN V v q r m t)=
      r t - inner ℝ v m / q:=by
    intro t
    simp only [znN,zii,inner_smul_right,inner_sub_right,
      inner_sub_left,hcircle t]
    field_simp [hq]
    ring
  have hav:average (fun t=>inner ℝ (V t) (znN V v q r m t))=
      -inner ℝ v m / q:=by
    simp_rw [he]
    rw [znA hr continuous_const,average_const,hr0]
    ring
  funext t
  rw [fluctuation,he,hav]
  ring
lemma Zv9 {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) {r:Period→ ℝ} (hr:Continuous r)
    (hr0:average r=0) {q:ℝ} (hq:q≠ 0)
    (hcircle: ∀ t,inner ℝ (V t) (V t)=q)
    (hsurj:Function.Surjective (fun m:E=>m - q⁻¹ • covariance V v m)):
    ∃ W:Period→ E,Continuous W∧average W=0∧
      fluctuation (fun t=>inner ℝ (V t) (W t))=r:=by
  obtain ⟨m,hm⟩:=hsurj (average (fun t=>r t • V t))
  refine ⟨znN V v q r m,?_,
    zCA hV hv hr q m hm,
    zDx V v hr hr0 hq hcircle m⟩
  have hh:Continuous (zii V v q r m):=
    hr.add (((hV.sub continuous_const).inner continuous_const).div_const q)
  exact continuous_const.smul ((hh.smul hV).sub continuous_const)
lemma ZqC {a:Period→ ℝ} (ha:Continuous a)
    (hsq: ∀ t,a t ^ 2=a 0 ^ 2):a=fun _=>a 0:=by
  have hfinite:(Set.range a).Finite:=by
    apply ((Set.finite_singleton (-a 0)).insert (a 0)).subset
    rintro _ ⟨t,rfl⟩
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq t))
  have hsub:(Set.range a).Subsingleton:=
    (isPreconnected_range ha).isDiscrete_iff_subsingleton.mp hfinite.isDiscrete
  funext t
  exact hsub ⟨t,rfl⟩ ⟨0,rfl⟩
public def ZsD (V:Period→ E) (hV:Continuous V) (v:E):E→ₗ[ℝ] E where
  toFun:=covariance V v
  map_add' m n:=by
    change average (fun t=>inner ℝ (V t - v) (m + n) • (V t - v))=_
    simp_rw [inner_add_right,add_smul]
    exact zlM
      (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const))
      (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const))
  map_smul' c m:=by
    change average (fun t=>inner ℝ (V t - v) (c • m) • (V t - v))=_
    simp_rw [inner_smul_right,mul_smul]
    exact zpH c _
public def ziP (V:Period→ E) (hV:Continuous V) (v:E) (q:ℝ):E→ₗ[ℝ] E:=
  LinearMap.id - q⁻¹ • ZsD V hV v
omit [CompleteSpace E] in
@[simp] lemma ZEC (V:Period→ E) (hV:Continuous V)
    (v:E) (q:ℝ) (m:E):
    ziP V hV v q m=m - q⁻¹ • covariance V v m:=rfl
lemma ZsE {V:Period→ E} (hV:Continuous V) (v m:E):
    inner ℝ (covariance V v m) m=average (fun t=>(inner ℝ (V t - v) m) ^ 2):=by
  rw [covariance,← zCC
    (f:=fun t=>inner ℝ (V t - v) m • (V t - v))
    (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const)) m]
  congr 1
  funext t
  rw [real_inner_smul_left,pow_two]
lemma Zlq {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) (m:E):
    average (fun t=>(inner ℝ (V t - v) m) ^ 2)=
      average (fun t=>(inner ℝ (V t) m) ^ 2) - (inner ℝ v m) ^ 2:=by
  let a:Period→ ℝ:=fun t=>inner ℝ (V t) m
  let c:ℝ:=inner ℝ v m
  have ha:Continuous a:=hV.inner continuous_const
  have hav:average a=c:=(zCC hV m).trans (congrArg (fun w=>inner ℝ w m) hv)
  have he:(fun t=>(inner ℝ (V t - v) m) ^ 2)=
      (fun t=>a t ^ 2 - (2 * c) * a t + c ^ 2):=by
    funext t
    dsimp [a,c]
    rw [inner_sub_left]
    ring
  have hasq:Continuous (fun t=>a t ^ 2):=by fun_prop
  have hscale:Continuous (fun t=>(2 * c) * a t):=continuous_const.mul ha
  have hscaled:average (fun t=>(2 * c) * a t)=(2 * c) * average a:=by
    simpa only [smul_eq_mul] using zpH (2 * c) a
  rw [he,zlM (f:=fun t=>a t ^ 2 - (2 * c) * a t)
      (g:=fun _=>c ^ 2) (hasq.sub hscale) continuous_const,
    znA (f:=fun t=>a t ^ 2) (g:=fun t=>(2 * c) * a t)
      hasq hscale,hscaled,average_const,hav]
  change average (fun t=>a t ^ 2) - (2 * c) * c + c ^ 2=
    average (fun t=>a t ^ 2) - c ^ 2
  ring
lemma zZ5 {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) {q:ℝ} (hq:0 < q)
    (hcircle: ∀ t,inner ℝ (V t) (V t)=q)
    (m:E) (hm:ziP V hV v q m=0):m=0:=by
  let a:Period→ ℝ:=fun t=>inner ℝ (V t) m
  let c:ℝ:=inner ℝ v m
  let gap:Period→ ℝ:=fun t=>q * inner ℝ m m - a t ^ 2
  have ha:Continuous a:=hV.inner continuous_const
  have hgap:Continuous gap:=continuous_const.sub (ha.pow 2)
  have hgapnonneg: ∀ t,0≤ gap t:=by
    intro t
    have hcauchy:=real_inner_mul_inner_self_le (V t) m
    rw [hcircle t] at hcauchy
    dsimp [gap,a]
    nlinarith only [hcauchy]
  have hmean:average gap=q * inner ℝ m m - average (fun t=>a t ^ 2):=by
    exact (znA (f:=fun _=>q * inner ℝ m m)
      (g:=fun t=>a t ^ 2) continuous_const (by fun_prop)).trans (by rw [average_const])
  have hkernel:inner ℝ (covariance V v m) m=q * inner ℝ m m:=by
    have he:=congrArg (fun w=>inner ℝ w m) hm
    simp only [ZEC,inner_sub_left,real_inner_smul_left,inner_zero_left] at he
    have hi:q⁻¹ * inner ℝ (covariance V v m) m=inner ℝ m m:=by linarith
    have he':=congrArg (fun x:ℝ=>q * x) hi
    simpa only [← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul] using he'
  have hvariance:=(ZsE hV v m).trans (Zlq hV hv m)
  have hsum:average gap + c ^ 2=0:=by
    dsimp [c,a] at hmean ⊢
    linarith [hmean,hkernel,hvariance]
  have hnonneg:0≤ average gap:=integral_nonneg hgapnonneg
  have havzero:average gap=0:=by nlinarith [sq_nonneg c]
  have hczero:c=0:=by nlinarith [sq_nonneg c]
  have hae:gap=ᵐ[AddCircle.haarAddCircle] 0:=
    (integral_eq_zero_iff_of_nonneg hgapnonneg (zn3 hgap)).mp havzero
  have hgapzero:gap=0:=
    (hgap.ae_eq_iff_eq AddCircle.haarAddCircle continuous_zero).mp hae
  have hsq: ∀ t,a t ^ 2=q * inner ℝ m m:=by
    intro t
    have h:=congrFun hgapzero t
    dsimp [gap] at h
    linarith
  have haconst:a=fun _=>a 0:=
    ZqC ha (fun t=>(hsq t).trans (hsq 0).symm)
  have hav:average a=c:=
    (zCC hV m).trans (congrArg (fun w=>inner ℝ w m) hv)
  have ha0:a 0=0:=by
    rw [haconst,average_const,hczero] at hav
    exact hav
  have hmm:inner ℝ m m=0:=by
    have he:=hsq 0
    rw [ha0,zero_pow (by decide:2≠ 0)] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hq.ne'
  exact (inner_self_eq_zero.mp hmm)
lemma zZ6 [FiniteDimensional ℝ E]
    {V:Period→ E} (hV:Continuous V) {v:E} (hv:average V=v)
    {q:ℝ} (hq:0 < q) (hcircle: ∀ t,inner ℝ (V t) (V t)=q):
    Function.Surjective (fun m:E=>m - q⁻¹ • covariance V v m):=by
  have hinj:Function.Injective (ziP V hV v q):=by
    intro m n hmn
    apply sub_eq_zero.mp
    apply zZ5 hV hv hq hcircle
    rw [map_sub,hmn,sub_self]
  exact LinearMap.surjective_of_injective hinj
lemma Xit [FiniteDimensional ℝ E]
    {V:Period→ E} (hV:Continuous V) {v:E} (hv:average V=v)
    {r:Period→ ℝ} (hr:Continuous r) (hr0:average r=0)
    {q:ℝ} (hq:0 < q) (hcircle: ∀ t,inner ℝ (V t) (V t)=q):
    ∃ W:Period→ E,Continuous W∧average W=0∧
      fluctuation (fun t=>inner ℝ (V t) (W t))=r:=
  Zv9 hV hv hr hr0 hq.ne' hcircle
    (zZ6 hV hv hq hcircle)
lemma Zw1 [FiniteDimensional ℝ E]
    {V:Period→ E} (hV:Continuous V) {v:E} (hv:average V=v)
    {r:Period→ ℝ} (hr:Continuous r) (hr0:average r=0)
    (hVsmooth:ContDiff ℝ ∞ (fun t:ℝ=>V (t:Period)))
    (hrsmooth:ContDiff ℝ ∞ (fun t:ℝ=>r (t:Period)))
    {q:ℝ} (hq:0 < q) (hcircle: ∀ t,inner ℝ (V t) (V t)=q):
    ∃ W:Period→ E,Continuous W∧
      ContDiff ℝ ∞ (fun t:ℝ=>W (t:Period))∧average W=0∧
      fluctuation (fun t=>inner ℝ (V t) (W t))=r:=by
  obtain ⟨m,hm⟩:=zZ6 hV hv hq hcircle
    (average (fun t=>r t • V t))
  have hh:Continuous (zii V v q r m):=
    hr.add (((hV.sub continuous_const).inner continuous_const).div_const q)
  refine ⟨znN V v q r m,
    continuous_const.smul ((hh.smul hV).sub continuous_const),?_,
    zCA hV hv hr q m hm,
    zDx V v hr hr0 hq.ne' hcircle m⟩
  have hs:ContDiff ℝ ∞ (fun t:ℝ=>zii V v q r m (t:Period)):=
    hrsmooth.add (((hVsmooth.sub contDiff_const).inner ℝ contDiff_const).div_const q)
  exact contDiff_const.smul ((hs.smul hVsmooth).sub contDiff_const)
end SR.zaR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.zCj
open zaR zbT
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma Zv1 {f:Period→ E}
    (hf:ContDiff ℝ ∞ (fun t:ℝ=>f (t:Period)))
    (hm:(∫ t,f t ∂AddCircle.haarAddCircle)=0):
    ∃ F:Period→ E,Continuous F∧
      ContDiff ℝ ∞ (fun t:ℝ=>F (t:Period))∧
      (∫ t,F t ∂AddCircle.haarAddCircle)=0∧
      ∀ t:ℝ,HasDerivAt (fun s:ℝ=>F (s:Period)) (f (t:Period)) t:=by
  obtain ⟨F,hF,hp,hd,hmF⟩:=Zw3 hf hm
  refine ⟨hp.lift,continuous_coinduced_dom.mpr hF.continuous,?_,?_,?_⟩
  · simpa only [Function.Periodic.lift_coe] using hF
  · rw [← zfJ]
    simpa only [Function.Periodic.lift_coe] using hmF
  · simpa only [Function.Periodic.lift_coe] using hd
omit [CompleteSpace E] in
lemma zM4 {f:ℝ→ E} (hp:Function.Periodic f 1):
    Function.Periodic (deriv f) 1:=by
  intro x
  have he:(fun t=>f (t + 1))=f:=funext hp
  have hd:=congrArg (fun g:ℝ→ E=>deriv g x) he
  simpa only [deriv_comp_add_const] using hd
lemma Xis {f:Period→ E}
    (hf:ContDiff ℝ ∞ (fun t:ℝ=>f (t:Period))):
    ∃ D:Period→ E,Continuous D∧
      ContDiff ℝ ∞ (fun t:ℝ=>D (t:Period))∧
      (∫ t,D t ∂AddCircle.haarAddCircle)=0∧
      ∀ t:ℝ,HasDerivAt (fun s:ℝ=>f (s:Period)) (D (t:Period)) t:=by
  let g:ℝ→ E:=fun t=>f (t:Period)
  have hg:ContDiff ℝ ∞ g:=hf
  have hp:Function.Periodic g 1:=by
    intro x
    change f ((x + 1:ℝ):Period)=f (x:Period)
    rw [AddCircle.coe_add_period]
  have hD:ContDiff ℝ ∞ (deriv g):=(contDiff_infty_iff_deriv.mp hg).2
  let D:Period→ E:=(zM4 hp).lift
  have hDc:Continuous D:=continuous_coinduced_dom.mpr hD.continuous
  have hd (t:ℝ):HasDerivAt g (D (t:Period)) t:=
    (hg.differentiable (by simp) t).hasDerivAt
  refine ⟨D,hDc,?_,?_,hd⟩
  · simpa only [D,Function.Periodic.lift_coe] using hD
  · rw [← zfJ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t)
      ((hD.continuous).intervalIntegrable 0 1)]
    exact sub_eq_zero.mpr (by simpa using hp 0)
end SR.zCj
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR.zha
open zaR zbT zCj
variable {A E:Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zhZ (F:A × ℝ→ E) (z:A × ℝ):E:=
  fderiv ℝ F z (0,1)
lemma zJD {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zhZ F):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
lemma zji {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p:A) (t:ℝ):
    HasDerivAt (fun s=>F (p,s)) (zhZ F (p,t)) t:=by
  have hi:HasFDerivAt (fun s:ℝ=>(p,s)) (ContinuousLinearMap.inr ℝ A ℝ) t:=by
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inr ℝ A ℝ).hasFDerivAt (x:=t)).add_const (p,0)
  have hd:=((hF.differentiable (by simp) (p,t)).hasFDerivAt.comp t hi).hasDerivAt
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
    zhZ] using hd
public def bundle (f:ℝ→ E) (hp:Function.Periodic f 1) (hc:Continuous f):C(Period,E):=
  ⟨hp.lift,continuous_coinduced_dom.mpr hc⟩
omit [NormedSpace ℝ E] in
@[simp] lemma Zl5 (f:ℝ→ E) (hp:Function.Periodic f 1) (hc:Continuous f)
    (t:ℝ):bundle f hp hc (t:Period)=f t:=rfl
public def zCL (F:A × ℝ→ E) (hF:ContDiff ℝ ∞ F)
    (hp: ∀ p,Function.Periodic (fun t=>F (p,t)) 1):A→ C(Period,E):=
  fun p=>bundle (fun t=>F (p,t)) (hp p)
    (hF.continuous.comp (continuous_const.prodMk continuous_id))
@[simp] lemma Xcn (F:A × ℝ→ E) (hF:ContDiff ℝ ∞ F)
    (hp: ∀ p,Function.Periodic (fun t=>F (p,t)) 1) (p:A) (t:ℝ):
    zCL F hF hp p (t:Period)=F (p,t):=rfl
lemma ZH2 {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (hp: ∀ p,Function.Periodic (fun t=>F (p,t)) 1) (p:A):
    Function.Periodic (fun t=>zhZ F (p,t)) 1:=by
  have he:(fun t=>zhZ F (p,t))=deriv (fun t=>F (p,t)):=
    funext (fun t=>(zji hF p t).deriv.symm)
  rw [he]
  exact zM4 (hp p)
omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ E] in
lemma zsC (F:A→ C(Period,E)) (p:A):
    Function.Periodic (fun t:ℝ=>F p (t:Period)) 1:=by
  intro t
  change F p ((t + 1:ℝ):Period)=_
  rw [AddCircle.coe_add_period]
public def zrS (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))):A→ C(Period,E):=
  zCL (zhZ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (zJD hF) (ZH2 hF (zsC F))
lemma zzq (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))) (p:A) (t:ℝ):
    HasDerivAt (fun s:ℝ=>F p (s:Period)) (zrS F hF p (t:Period)) t:=
  zji hF p t
lemma zVF (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))):
    ContDiff ℝ ∞ (fun z:A × ℝ=>zrS F hF z.1 (z.2:Period)):=
  zJD hF
variable [CompleteSpace E]
lemma Xhn (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))) (p:A):
    (∫ t,zrS F hF p t ∂AddCircle.haarAddCircle)=0:=by
  rw [← zfJ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>zzq F hF p t)
    (((zrS F hF p).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1)]
  exact sub_eq_zero.mpr (by simpa using zsC F p 0)
variable [FiniteDimensional ℝ A]
public def zpe (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0):A→ C(Period,E):=
  zCL (fun z:A × ℝ=>primitive (fun t:ℝ=>F z.1 (t:Period)) z.2)
    (zDl hF) (fun p=>zFX
      ((F p).continuous.comp (AddCircle.continuous_mk' 1)) (zsC F p)
      ((zfJ (F p)).trans (hm p)))
@[simp] lemma ZLt (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0) (p:A) (t:ℝ):
    zpe F hF hm p (t:Period)=primitive (fun s:ℝ=>F p (s:Period)) t:=rfl
lemma zxo (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0):
    ContDiff ℝ ∞ (fun z:A × ℝ=>zpe F hF hm z.1 (z.2:Period)):=
  zDl hF
lemma zNF (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0) (p:A) (t:ℝ):
    HasDerivAt (fun s:ℝ=>zpe F hF hm p (s:Period)) (F p (t:Period)) t:=
  zFV ((F p).continuous.comp (AddCircle.continuous_mk' 1)) t
lemma zFQ (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0) (p:A):
    (∫ t,zpe F hF hm p t ∂AddCircle.haarAddCircle)=0:=by
  rw [← zfJ]
  exact zuS ((F p).continuous.comp (AddCircle.continuous_mk' 1))
lemma Zur (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0):
    zrS (zpe F hF hm) (zxo F hF hm)=F:=by
  funext p
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  exact (zzq _ (zxo F hF hm) p x).unique
    (zNF F hF hm p x)
end SR.zha
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def ziT (F:A × ℝ→ E) (v:A) (z:A × ℝ):E:=
  fderiv ℝ F z (v,0)
lemma zT1 {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (v:A):
    ContDiff ℝ ∞ (ziT F v):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
lemma ziL {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p v:A) (t:ℝ):
    fderiv ℝ (fun q=>F (q,t)) p v=ziT F v (p,t):=by
  rw [(zfg.zM1 hF p t).fderiv]
  rfl
lemma ZH4 {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (hp: ∀ p,Function.Periodic (fun t=>F (p,t)) 1) (v p:A):
    Function.Periodic (fun t=>ziT F v (p,t)) 1:=by
  intro t
  have he:(fun q=>F (q,t + 1))=fun q=>F (q,t):=funext (fun q=>hp q t)
  have hd:=congrArg (fun f:A→ E=>fderiv ℝ f p v) he
  simpa only [ziL hF] using hd
public def zBC (F:A→ C(zaR.Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:zaR.Period))) (v:A):
    A→ C(zaR.Period,E):=
  zCL (ziT (fun z:A × ℝ=>F z.1 (z.2:zaR.Period)) v)
    (zT1 hF v) (ZH4 hF (zsC F) v)
lemma ZfS (F:A→ C(zaR.Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:zaR.Period))) (v:A):
    ContDiff ℝ ∞ (fun z:A × ℝ=>zBC F hF v z.1
      (z.2:zaR.Period)):=zT1 hF v
variable [FiniteDimensional ℝ A]
lemma ZfR (F:A→ C(zaR.Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:zaR.Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0) (v p:A):
    (∫ t,zBC F hF v p t ∂AddCircle.haarAddCircle)=0:=by
  let f:A × ℝ→ E:=fun z=>F z.1 (z.2:zaR.Period)
  have hzero:(fun p=> ∫ t in 0..1,f (p,t))=fun _=>(0:E):=by
    funext q
    exact (zbT.zfJ (F q)).trans (hm q)
  have hd:=(zfg.zzQ hF 0 1 p).fderiv
  change fderiv ℝ (fun q=> ∫ t in 0..1,f (q,t)) p=_ at hd
  rw [hzero,fderiv_const_apply] at hd
  have he:=congrArg (fun L:A→L[ℝ] E=>L v) hd.symm
  have hi:=ContinuousLinearMap.intervalIntegral_apply (μ:=volume)
    (φ:=fun t=>zfg.zkO f (p,t))
    ((zfg.zy6 hF).continuous.comp
      (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 1) v
  rw [← zbT.zfJ]
  change (∫ t in 0..1,ziT f v (p,t))=0
  calc
    _=(∫ t in 0..1,zfg.zkO f (p,t)) v:=hi.symm
    _=0:=he
end SR.zha
namespace SR.zeH
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZuD {Y U:A→ E} {H:A→ ℝ}
    {p v:A} {C:E} {j:ℝ}
    (hY:DifferentiableAt ℝ Y p) (hU:DifferentiableAt ℝ U p)
    (hH:DifferentiableAt ℝ H p) (he: ∀ q,inner ℝ (Y q) (U q)=H q)
    (hC:fderiv ℝ Y p v=C)
    (hK:inner ℝ C (U p)=fderiv ℝ H p v - j):
    inner ℝ (Y p) (fderiv ℝ U p v)=j:=by
  have hd:=hY.hasFDerivAt.inner ℝ hU.hasFDerivAt
  have hid:(fun q=>inner ℝ (Y q) (U q))=H:=funext he
  rw [hid] at hd
  have hv:=congrArg (fun L:A→L[ℝ] ℝ=>L v) (hd.unique hH.hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hv
  rw [hC] at hv
  linarith
end SR.zeH
end
section
open MeasureTheory
open scoped ContDiff Topology
namespace SR.zeT
open zaR zha
variable {P E:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in
lemma zjb [NormedSpace ℝ E] {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p:P} (hp:p∈ S):
    ContDiff ℝ ∞ (fun t=>F (p,t)):=by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp t
    (contDiff_const.prodMk contDiff_id).contDiffAt
public def zpJ (F:P × ℝ→ E) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper: ∀ p∈ S,Function.Periodic (fun t=>F (p,t)) 1):P→ C(Period,E):=by
  classical
  exact fun p=>if hp:p∈ S then
    bundle (fun t=>F (p,t)) (hper p hp) (zjb hS hF hp).continuous else 0
lemma ztu (F:P × ℝ→ E) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper: ∀ p∈ S,Function.Periodic (fun t=>F (p,t)) 1)
    {p:P} (hp:p∈ S) (t:ℝ):zpJ F S hS hF hper p (t:Period)=F (p,t):=by
  simp only [zpJ,dif_pos hp,Zl5]
lemma zyE (F:P × ℝ→ E) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper: ∀ p∈ S,Function.Periodic (fun t=>F (p,t)) 1):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zpJ F S hS hF hper z.1 (z.2:Period))
      (S ×ˢ Set.univ):=by
  apply hF.congr
  intro z hz
  exact ztu F S hS hF hper hz.1 z.2
lemma zH3 {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (zhZ F) (S ×ˢ Set.univ):=
  (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
lemma ZfX {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) (v:P):
    ContDiffOn ℝ ∞ (ziT F v) (S ×ˢ Set.univ):=
  (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
lemma zji {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p:P} (hp:p∈ S) (t:ℝ):
    HasDerivAt (fun s=>F (p,s)) (zhZ F (p,t)) t:=by
  have hi:HasFDerivAt (fun s:ℝ=>(p,s)) (ContinuousLinearMap.inr ℝ P ℝ) t:=by
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inr ℝ P ℝ).hasFDerivAt (x:=t)).add_const (p,0)
  have hd:=((hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp t hi
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
    zhZ] using hd.hasDerivAt
lemma ziL {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p:P} (hp:p∈ S) (v:P) (t:ℝ):
    fderiv ℝ (fun q=>F (q,t)) p v=ziT F v (p,t):=by
  have hi:HasFDerivAt (fun q:P=>(q,t)) (ContinuousLinearMap.inl ℝ P ℝ) p:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x:=p)).add_const (0,t)
  have hd:=((hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp p hi
  change fderiv ℝ (F ∘ fun q=>(q,t)) p v=_
  rw [hd.fderiv]
  rfl
lemma ZH1 {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper: ∀ p∈ S,Function.Periodic (fun t=>F (p,t)) 1) {p:P} (hp:p∈ S):
    Function.Periodic (fun t=>zhZ F (p,t)) 1:=by
  have he:(fun t=>zhZ F (p,t))=deriv (fun t=>F (p,t)):=
    funext (fun t=>(zji hS hF hp t).deriv.symm)
  rw [he]
  exact zCj.zM4 (hper p hp)
lemma ZH3 (F:P→ C(Period,E)) {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (v:P) {p:P} (hp:p∈ S):
    Function.Periodic (fun t=>ziT (fun z:P × ℝ=>F z.1 (z.2:Period)) v (p,t)) 1:=by
  intro t
  have he:(fun q=>F q ((t + 1:ℝ):Period))=fun q=>F q (t:Period):=
    funext (fun q=>zsC F q t)
  have hd:=congrArg (fun f:P→ E=>fderiv ℝ f p v) he
  simpa only [ziL hS hF hp] using hd
public def angleOn (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    P→ C(Period,E):=
  zpJ (zhZ (fun z:P × ℝ=>F z.1 (z.2:Period))) S hS
    (zH3 hS hF) (fun _ hp=>ZH1 hS hF (fun p _=>zsC F p) hp)
lemma zCv (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    {p:P} (hp:p∈ S) (t:ℝ):
    HasDerivAt (fun s:ℝ=>F p (s:Period)) (angleOn F S hS hF p (t:Period)) t:=by
  rw [angleOn,ztu _ _ _ _ _ hp]
  exact zji hS hF hp t
lemma zRe (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>angleOn F S hS hF z.1 (z.2:Period))
      (S ×ˢ Set.univ):=zyE _ _ _ _ _
lemma Zkt (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    {p:P} (hp:p∈ S) (hz:F p=0):angleOn F S hS hF p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  have hd:=zCv F S hS hF hp t
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const t (0:E))
public def slowOn (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (v:P):P→ C(Period,E):=
  zpJ (ziT (fun z:P × ℝ=>F z.1 (z.2:Period)) v) S hS
    (ZfX hS hF v) (fun _ hp=>ZH3 F hS hF v hp)
lemma zBD (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (v:P) {p:P} (hp:p∈ S) (t:ℝ):
    slowOn F S hS hF v p (t:Period)=
      ziT (fun z:P × ℝ=>F z.1 (z.2:Period)) v (p,t):=
  ztu _ _ _ _ _ hp t
lemma ZfU (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ)) (v:P):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>slowOn F S hS hF v z.1 (z.2:Period))
      (S ×ˢ Set.univ):=zyE _ _ _ _ _
lemma ZfV (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    {O:Set P} (hO:IsOpen O) (hz: ∀ p∈ O,F p=0) (v:P)
    {p:P} (hp:p∈ S) (hpO:p∈ O):slowOn F S hS hF v p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  rw [zBD F S hS hF v hp,← ziL hS hF hp]
  have he:(fun q=>F q (t:Period))=ᶠ[𝓝 p] fun _=>(0:E):=by
    filter_upwards [hO.mem_nhds hpO] with q hq
    rw [hz q hq]
    rfl
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply]
  rfl
variable [FiniteDimensional ℝ P] [CompleteSpace E]
public def zm9 (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0):P→ C(Period,E):=
  zpJ (fun z:P × ℝ=>zbT.primitive (fun t=>F z.1 (t:Period)) z.2)
    S hS (zbT.zJC hS hF)
    (fun p hp=>zbT.zFX
      ((F p).continuous.comp (AddCircle.continuous_mk' 1)) (zsC F p)
      ((zbT.zfJ (F p)).trans (hm p hp)))
lemma zog (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) {p:P} (hp:p∈ S) (t:ℝ):
    zm9 F S hS hF hm p (t:Period)=
      zbT.primitive (fun s=>F p (s:Period)) t:=
  ztu _ _ _ _ _ hp t
lemma zFS (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zm9 F S hS hF hm z.1 (z.2:Period))
      (S ×ˢ Set.univ):=zyE _ _ _ _ _
lemma zNJ (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) {p:P} (hp:p∈ S) (t:ℝ):
    HasDerivAt (fun s:ℝ=>zm9 F S hS hF hm p (s:Period)) (F p (t:Period)) t:=by
  simp only [zog F S hS hF hm hp]
  exact zbT.zFV ((F p).continuous.comp (AddCircle.continuous_mk' 1)) t
lemma zFR (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) {p:P} (hp:p∈ S):
    average (zm9 F S hS hF hm p)=0:=by
  rw [zaR.average,← zbT.zfJ]
  simp only [zog F S hS hF hm hp]
  exact zbT.zuS
    ((F p).continuous.comp (AddCircle.continuous_mk' 1))
lemma zFT (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) {p:P} (hp:p∈ S) (hz:F p=0):
    zm9 F S hS hF hm p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  rw [zog F S hS hF hm hp,hz]
  exact zbT.zF0 t
omit [CompleteSpace E] in
lemma ZfT (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) (v:P) {p:P} (hp:p∈ S):
    average (slowOn F S hS hF v p)=0:=by
  let f:P × ℝ→ E:=fun z=>F z.1 (z.2:Period)
  have hzero:(fun q=> ∫ t in 0..1,f (q,t))=ᶠ[𝓝 p] fun _=>(0:E):=by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact (zbT.zfJ (F q)).trans (hm q hq)
  have hd:=(zfg.ZAL hS hF 0 1 hp).fderiv
  change fderiv ℝ (fun q=> ∫ t in 0..1,f (q,t)) p=_ at hd
  rw [hzero.fderiv_eq,fderiv_const_apply] at hd
  have he:=congrArg (fun L:P→L[ℝ] E=>L v) hd.symm
  have hi:=ContinuousLinearMap.intervalIntegral_apply (μ:=volume)
    (φ:=fun t=>zfg.zkO f (p,t))
    ((zjb hS (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)) hp).continuous
      |>.clm_comp continuous_const |>.intervalIntegrable 0 1) v
  rw [zaR.average,← zbT.zfJ]
  simp only [zBD F S hS hF v hp]
  exact hi.symm.trans he
end SR.zeT
end
section
open scoped ContDiff
namespace SR.JP
public inductive Expression where
  | coeff (c:LowJet × ℝ→ ℝ)
  | atom (word:List (Fin 2)) (component:Fin 4) (tail:Expression)
  | add (left right:Expression)
namespace Expression
public def eval:Expression→ (Base→ Space)→ Base × ℝ→ ℝ
  | .coeff c,G,z=>c (lowJet G z.1,z.2)
  | .atom w a e,G,z=>jet G w a z.1 * eval e G z
  | .add e f,G,z=>eval e G z + eval f G z
public def mapCoeff (f:(LowJet × ℝ→ ℝ)→ (LowJet × ℝ→ ℝ)):Expression→ Expression
  | .coeff c=> .coeff (f c)
  | .atom w a e=> .atom w a (mapCoeff f e)
  | .add e g=> .add (mapCoeff f e) (mapCoeff f g)
public def mul:Expression→ Expression→ Expression
  | .coeff c,f=>mapCoeff (fun d z=>c z * d z) f
  | .atom w a e,f=> .atom w a (mul e f)
  | .add e g,f=> .add (mul e f) (mul g f)
public def order:Expression→ ℕ
  | .coeff _=>2
  | .atom w _ e=>max w.length e.order
  | .add e f=>max e.order f.order
public def loss:Expression→ ℕ
  | .coeff _=>0
  | .atom w _ e=>(w.length - 2) + e.loss
  | .add e f=>max e.loss f.loss
public def zam (O:Set LowJet):Expression→ Prop
  | .coeff c=>ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)
  | .atom _ _ e=>e.zam O
  | .add e f=>e.zam O∧f.zam O
lemma zKL (e:Expression) (G:Base→ Space) (c:LowJet × ℝ→ ℝ)
    (z:Base × ℝ):
    (e.mapCoeff (fun d x=>c x * d x)).eval G z=c (lowJet G z.1,z.2) * e.eval G z:=by
  induction e with
  | coeff d=>rfl
  | atom w a e ih=>simp only [mapCoeff,eval,ih]; ring
  | add e f ihe ihf=>simp only [mapCoeff,eval,ihe,ihf]; ring
lemma eval_mul (e f:Expression) (G:Base→ Space) (z:Base × ℝ):
    (e.mul f).eval G z=e.eval G z * f.eval G z:=by
  induction e with
  | coeff c=>exact zKL f G c z
  | atom w a e ih=>simp only [mul,eval,ih]; ring
  | add e g ihe ihg=>simp only [mul,eval,ihe,ihg]; ring
@[simp] lemma zsx (e:Expression) (f):(e.mapCoeff f).order=e.order:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [mapCoeff,order,ih]
  | add e g ihe ihg=>simp only [mapCoeff,order,ihe,ihg]
@[simp] lemma zsl (e:Expression) (f):(e.mapCoeff f).loss=e.loss:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [mapCoeff,loss,ih]
  | add e g ihe ihg=>simp only [mapCoeff,loss,ihe,ihg]
lemma zsy (e f:Expression):(e.mul f).order≤ max e.order f.order:=by
  induction e with
  | coeff c=>simp only [mul,zsx,order]; exact le_max_right _ _
  | atom w a e ih=>simp only [mul,order] at *; omega
  | add e g ihe ihg=>simp only [mul,order] at *; omega
lemma zun (e f:Expression):(e.mul f).loss≤ e.loss + f.loss:=by
  induction e with
  | coeff c=>simp only [mul,zsl,loss,zero_add,le_refl]
  | atom w a e ih=>simp only [mul,loss] at *; omega
  | add e g ihe ihg=>simp only [mul,loss] at *; omega
lemma zu7 {O:Set LowJet} (e:Expression) (f)
    (hf: ∀ c,ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)→ ContDiffOn ℝ ∞ (f c) (O ×ˢ Set.univ))
    (he:e.zam O):(e.mapCoeff f).zam O:=by
  induction e with
  | coeff c=>exact hf c he
  | atom w a e ih=>exact ih he
  | add e g ihe ihg=>exact ⟨ihe he.1,ihg he.2⟩
lemma zlA {O:Set LowJet} {e f:Expression}
    (he:e.zam O) (hf:f.zam O):(e.mul f).zam O:=by
  induction e with
  | coeff c=>exact zu7 f _ (fun d hd=>he.mul hd) hf
  | atom w a e ih=>exact ih he
  | add e g ihe ihg=>exact ⟨ihe he.1,ihg he.2⟩
lemma zmJ {O:Set LowJet} {S:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {e:Expression} (he:e.zam O):
    ContDiffOn ℝ ∞ (e.eval G) (S ×ˢ Set.univ):=by
  induction e with
  | coeff c=>
    exact he.comp (((zep hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz=>⟨hQ hz.1,Set.mem_univ _⟩)
  | atom w a e ih=>
    exact (((zim hG w a).comp contDiff_fst).contDiffOn).mul (ih he)
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
end Expression
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.Expression
open WE
public def variation:Expression→ (Base→ Space)→ (Base→ Space)→ Base × ℝ→ ℝ
  | .coeff c,G,H,z=>
      fderiv ℝ c (lowJet G z.1,z.2) (zeE H z.1,0)
  | .atom w a e,G,H,z=>
      jet H w a z.1 * e.eval G z + jet G w a z.1 * e.variation G H z
  | .add e f,G,H,z=>e.variation G H z + f.variation G H z
lemma zBZ {O:Set LowJet} (hO:IsOpen O)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {e:Expression} (he:e.zam O) (z:Base × ℝ)
    (hQ:lowJet G z.1∈ O):
    HasDerivAt (fun s:ℝ=>e.eval (fun p=>G p + s • H p) z) (e.variation G H z) 0:=by
  induction e with
  | coeff c=>
    have hmem:(lowJet G z.1,z.2)∈ O ×ˢ Set.univ:=⟨hQ,Set.mem_univ z.2⟩
    have hc:DifferentiableAt ℝ c (lowJet G z.1,z.2):=
      (he.contDiffAt ((hO.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
    have hj:=(ZEm hG hH z.1 0).prodMk (hasDerivAt_const 0 z.2)
    have hd:=hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 hj (by simp)
    simpa only [Function.comp_def,zero_smul,add_zero,eval,variation] using hd
  | atom w a e ih=>
    have hj:HasDerivAt (fun s:ℝ=>jet (fun p=>G p + s • H p) w a z.1)
        (jet H w a z.1) 0:=by
      have hpath:(fun s:ℝ=>jet (fun p=>G p + s • H p) w a z.1)=
          (fun s:ℝ=>jet G w a z.1 + s * jet H w a z.1):=by
        funext s
        rw [jet_add (H:=fun p=>s • H p) hG (ContDiff.const_smul s hH),zui hH]
      rw [hpath]
      simpa only [one_mul,id_eq] using
        ((hasDerivAt_id (0:ℝ)).mul_const (jet H w a z.1)).const_add (jet G w a z.1)
    have hzero:(fun p=>G p + (0:ℝ) • H p)=G:=by funext p; simp
    simpa only [eval,variation,hzero,Pi.mul_apply] using hj.fun_mul (ih he)
  | add e f ihe ihf=>
    exact (ihe he.1).add (ihf he.2)
lemma zra {O:Set LowJet} (hO:IsOpen O) {U:Set Base}
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hQ:Set.MapsTo (lowJet G) U O) {e:Expression} (he:e.zam O):
    ContDiffOn ℝ ∞ (e.variation G H) (U ×ˢ Set.univ):=by
  induction e with
  | coeff c=>
    have hc:ContDiffOn ℝ ∞ (fderiv ℝ c) (O ×ˢ Set.univ):=
      he.fderiv_of_isOpen (hO.prod isOpen_univ) (m:= ∞) (by simp)
    exact (hc.comp (((zep hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz=>⟨hQ hz.1,hz.2⟩)).clm_apply
        (((ztb hH).comp contDiff_fst).prodMk contDiff_const).contDiffOn
  | atom w a e ih=>
    exact (((zim hH w a).comp contDiff_fst).contDiffOn.mul (zmJ (e:=e) hG hQ he)).add
      (((zim hG w a).comp contDiff_fst).contDiffOn.mul (ih he))
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma zST {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {c:LowJet × ℝ→ E} (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ))
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (Q:Base→ LowJet) (s:ℝ),0 < s→
      ContDiffOn ℝ ∞ Q U→ Set.MapsTo Q U K→ WB U s m B Q→
      ∀ t∈ Set.Icc (0:ℝ) 1,WB U s m D (fun p=>c (Q p,t)):=by
  have hsub:K ×ˢ Set.Icc (0:ℝ) 1 ⊆ O ×ˢ Set.univ:=
    fun _ hz=>⟨hKO hz.1,Set.mem_univ _⟩
  obtain ⟨D,hD,hb⟩:=zvb hU.uniqueDiffOn
    (hO.prod isOpen_univ).uniqueDiffOn (hK.prod isCompact_Icc) hsub hc m
  refine ⟨(m.factorial:ℝ) * D * (2 * B) ^ m,by positivity,?_⟩
  intro Q s hs hQ hQK hQB t ht
  exact hb (fun p=>(Q p,t)) s (2 * B) hs (by linarith)
    (hQ.prodMk contDiffOn_const) (fun p hp=>⟨hQK hp,ht⟩)
    (Zi1 hU hQ hs hB m hQB ht)
lemma Zoz {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {c:LowJet × ℝ→ ℝ} (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ))
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G H:Base→ Space) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→
      Set.MapsTo (lowJet G) U K→ WB U s m B (lowJet G)→
      WB U s (m + 2) C H→ ∀ t∈ Set.Icc (0:ℝ) 1,
      WB U s m (D * C / s ^ 2)
        (fun p=>fderiv ℝ c (lowJet G p,t) (zeE H p,0)):=by
  have hdc:ContDiffOn ℝ ∞ (fderiv ℝ c) (O ×ˢ Set.univ):=
    hc.fderiv_of_isOpen (hO.prod isOpen_univ) (m:= ∞) (by simp)
  obtain ⟨D,hD,hb⟩:=zST hU hO hK hKO hdc m B hB
  refine ⟨2 ^ m * D,by positivity,?_⟩
  intro G H s C hs hs1 hC hG hH hGK hGb hHb t ht
  have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
  have hdb:=hb (lowJet G) s hs (zep hG).contDiffOn hGK hGb t ht
  have hvb:=zCd hU hH hs hs1 hC m hHb
  have hpair:WB U s m (C / s ^ 2)
      (fun p=>(zeE H p,(0:ℝ))):=by
    simpa only [ContinuousLinearMap.norm_inl,one_mul,Function.comp_def,
      ContinuousLinearMap.inl_apply] using
      hvb.linear hU.uniqueDiffOn hs.le (ztb hH).contDiffOn
        (ContinuousLinearMap.inl ℝ LowJet ℝ)
  have hds:ContDiffOn ℝ ∞ (fun p=>fderiv ℝ c (lowJet G p,t)) U:=
    hdc.comp ((zep hG).contDiffOn.prodMk contDiffOn_const)
      (fun p hp=>⟨hQ hp,Set.mem_univ t⟩)
  have hvar:=hdb.clm_apply hU.uniqueDiffOn hs.le hD (div_nonneg hC (sq_nonneg s)) hds
    ((ztb hH).contDiffOn.prodMk contDiffOn_const) hpair
  convert hvar using 1
  ring
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.Expression
open WE
lemma zkN {O:Set LowJet} {U:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    {e:Expression} (he:e.zam O) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>e.eval G (p,t)) U:=
  (zmJ hG hQ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp=>⟨hp,Set.mem_univ t⟩)
lemma ZoJ {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s:ℝ),0 < s→ s≤ 1→
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) U K→
      WB U s (m + e.order) B (lowJet G)→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (D / s ^ e.loss) (fun p=>e.eval G (p,t)):=by
  induction e with
  | coeff c=>
    obtain ⟨D,hD,hd⟩:=zSS hU hO hK hKO he m B hB
    refine ⟨D,hD,?_⟩
    intro G s hs _ hG hGK hb t ht
    simpa only [loss,pow_zero,div_one,eval] using
      hd (lowJet G) s hs (zep hG).contDiffOn hGK (hb.zaH (by omega)) t ht
  | atom w a e ih=>
    obtain ⟨D,hD,hd⟩:=ih he
    refine ⟨2 ^ m * B * D,by positivity,?_⟩
    intro G s hs hs1 hG hGK hb t ht
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
    have hj:=zB5 hU hG hs (zero_le_one.trans hB) m w a
      (hb.zaH (by simp only [order]; omega))
    have hb':=hd G s hs hs1 hG hGK (hb.zaH (by simp only [order]; omega)) t ht
    have hp:=hj.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (zim hG w a).contDiffOn (zkN hG hQ (e:=e) he t) hb'
    convert hp using 1 <;> first | rfl | simp only [loss,pow_add]; ring
  | add e f ihe ihf=>
    obtain ⟨D,hD,hd⟩:=ihe he.1
    obtain ⟨C,hC,hc⟩:=ihf he.2
    refine ⟨D + C,add_nonneg hD hC,?_⟩
    intro G s hs hs1 hG hGK hb t ht
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
    have hd':=hd G s hs hs1 hG hGK (hb.zaH (by simp only [order]; omega)) t ht
    have hc':=hc G s hs hs1 hG hGK (hb.zaH (by simp only [order]; omega)) t ht
    have hd'':WB U s m (D / s ^ max e.loss f.loss) (fun p=>e.eval G (p,t)):=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_left _ _)))
    have hc'':WB U s m (C / s ^ max e.loss f.loss) (fun p=>f.eval G (p,t)):=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_right _ _)))
    simpa only [loss,add_div,eval] using hd''.add hU.uniqueDiffOn hs.le
      (zkN hG hQ (e:=e) he.1 t) (zkN hG hQ (e:=f) he.2 t) hc''
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma Zi8 {U:Set Base} (hU:IsOpen U) {H:Base→ Space}
    (hH:ContDiff ℝ ∞ H) {s C:ℝ} (hs:0 < s) (hC:0≤ C)
    (m:ℕ) (w:List (Fin 2)) (a:Fin 4)
    (hb:WB U s (m + w.length) C H):
    WB U s m (C / s ^ w.length) (jet H w a):=by
  have hc:=hb.component hU.uniqueDiffOn hs.le hC hH.contDiffOn a
  have hcw:WB U s (m + (w.map cvV).length) C (fun p=>H p a):=by
    simpa only [List.length_map] using hc
  change WB U s m (C / s ^ w.length)
    (zcw (w.map cvV) (fun x=>H x a))
  simpa only [List.length_map] using hcw.zcw hU hs hC
    (contDiff_pi.mp hH a).contDiffOn (w.map cvV)
    (fun v hv=>by
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv
      exact zsq i) m
namespace Expression
lemma Zbk (e:Expression):2≤ e.order:=by
  induction e with
  | coeff=>rfl
  | atom _ _ _ ih=>exact ih.trans (le_max_right _ _)
  | add _ _ ih _=>exact ih.trans (le_max_left _ _)
private lemma zEy {U:Set Base} {s D:ℝ} {m d p:ℕ} {f:Base→ ℝ}
    (hs:0 < s) (hs1:s≤ 1) (hD:0≤ D) (hdp:d≤ p)
    (hb:WB U s m (D / s ^ d) f):WB U s m (D / s ^ p) f:=
  hb.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs p)
    (pow_le_pow_of_le_one hs.le hs1 hdp))
lemma Zp5 {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G H:Base→ Space) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→
      Set.MapsTo (lowJet G) U K→
      WB U s (m + e.order) B (lowJet G)→
      WB U s (m + e.order) C H→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (D * C / s ^ (e.loss + e.order))
          (fun p=>e.variation G H (p,t)):=by
  induction e with
  | coeff c=>
    obtain ⟨D,hD,hb⟩:=Zoz hU hO hK hKO he m B hB
    refine ⟨D,hD,?_⟩
    intro G H s C hs hs1 hC hG hH hGK hGb hHb t ht
    exact hb G H s C hs hs1 hC hG hH hGK (hGb.zaH (by simp [order])) hHb t ht
  | atom w a e ih=>
    obtain ⟨D,hD,hb⟩:=ih he
    obtain ⟨A,hA,ha⟩:=ZoJ hU hO hK hKO e he m B hB
    refine ⟨2 ^ m * A + 2 ^ m * B * D,by positivity,?_⟩
    intro G H s C hs hs1 hC hG hH hGK hGb hHb t ht
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
    have htail:=ha G s hs hs1 hG hGK (hGb.zaH (by simp only [order]; omega)) t ht
    have hvar:=hb G H s C hs hs1 hC hG hH hGK
      (hGb.zaH (by simp only [order]; omega)) (hHb.zaH (by simp only [order]; omega)) t ht
    have hhjet:=Zi8 hU hH hs hC m w a
      (hHb.zaH (by simp only [order]; omega))
    have hgjet:=zB5 hU hG hs (zero_le_one.trans hB) m w a
      (hGb.zaH (by simp only [order]; omega))
    have hfirst:=hhjet.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (zim hH w a).contDiffOn (zkN (e:=e) hG hQ he t) htail
    have hsecond:=hgjet.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (zim hG w a).contDiffOn
      ((zra (e:=e) hO hG hH hQ he).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp=>⟨hp,Set.mem_univ t⟩)) hvar
    have hfirst':WB U s m ((2 ^ m * A * C) / s ^ (w.length + e.loss))
        (fun p=>jet H w a p * e.eval G (p,t)):=by
      convert hfirst using 1
      rw [pow_add]
      ring
    have hsecond':WB U s m
        ((2 ^ m * B * D * C) / s ^ ((w.length - 2) + (e.loss + e.order)))
        (fun p=>jet G w a p * e.variation G H (p,t)):=by
      convert hsecond using 1 <;> first | rfl | rw [pow_add]; ring
    have hp1:=zEy hs hs1 (by positivity:0≤ 2 ^ m * A * C)
      (show w.length + e.loss≤ (atom w a e).loss + (atom w a e).order by
        have hn:=Zbk e
        simp only [loss,order]
        omega) hfirst'
    have hp2:=zEy hs hs1 (by positivity:0≤ 2 ^ m * B * D * C)
      (show (w.length - 2) + (e.loss + e.order)≤ (atom w a e).loss + (atom w a e).order by
        simp only [loss,order]
        omega) hsecond'
    have hsum:=hp1.add hU.uniqueDiffOn hs.le
      ((zim hH w a).contDiffOn.mul (zkN (e:=e) hG hQ he t))
      ((zim hG w a).contDiffOn.mul
        ((zra (e:=e) hO hG hH hQ he).comp
          (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp=>⟨hp,Set.mem_univ t⟩))) hp2
    convert hsum using 1 <;> first | rfl | ring
  | add e f ihe ihf=>
    obtain ⟨D,hD,hd⟩:=ihe he.1
    obtain ⟨A,hA,ha⟩:=ihf he.2
    refine ⟨D + A,add_nonneg hD hA,?_⟩
    intro G H s C hs hs1 hC hG hH hGK hGb hHb t ht
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
    have hd':=hd G H s C hs hs1 hC hG hH hGK
      (hGb.zaH (by simp only [order]; omega)) (hHb.zaH (by simp only [order]; omega)) t ht
    have ha':=ha G H s C hs hs1 hC hG hH hGK
      (hGb.zaH (by simp only [order]; omega)) (hHb.zaH (by simp only [order]; omega)) t ht
    have hd'':=zEy hs hs1 (mul_nonneg hD hC)
      (show e.loss + e.order≤ (add e f).loss + (add e f).order by simp only [loss,order]; omega) hd'
    have ha'':=zEy hs hs1 (mul_nonneg hA hC)
      (show f.loss + f.order≤ (add e f).loss + (add e f).order by simp only [loss,order]; omega) ha'
    have hsum:=hd''.add hU.uniqueDiffOn hs.le
      ((zra (e:=e) hO hG hH hQ he.1).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp=>⟨hp,Set.mem_univ t⟩))
      ((zra (e:=f) hO hG hH hQ he.2).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp=>⟨hp,Set.mem_univ t⟩)) ha''
    convert hsum using 1 <;> first | rfl | ring
end Expression
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
public inductive zbi where
  | coeff (c:LowJet × ℝ→ ℝ)
  | atom (tag:Fin 4) (word:List (Fin 2)) (component:Fin 4) (tail:zbi)
  | add (left right:zbi)
namespace zbi
public def eval:zbi→ (Fin 4→ Base→ Space)→ Base × ℝ→ ℝ
  | .coeff c,G,z=>c (lowJet (G 0) z.1,z.2)
  | .atom i w a e,G,z=>jet (G i) w a z.1 * e.eval G z
  | .add e f,G,z=>e.eval G z + f.eval G z
public def loss:zbi→ ℕ
  | .coeff _=>0
  | .atom i w _ e=>(if i=0 then w.length - 2 else w.length) + e.loss
  | .add e f=>max e.loss f.loss
public def zam (O:Set LowJet):zbi→ Prop
  | .coeff c=>ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)
  | .atom _ _ _ e=>e.zam O
  | .add e f=>e.zam O∧f.zam O
public def zdS:Expression→ zbi
  | .coeff c=> .coeff c
  | .atom w a e=> .atom 0 w a (zdS e)
  | .add e f=> .add (zdS e) (zdS f)
lemma zMO (e:Expression) (G:Fin 4→ Base→ Space) (z:Base × ℝ):
    (zdS e).eval G z=e.eval (G 0) z:=by
  induction e with
  | coeff=>rfl
  | atom _ _ _ ih=>simp only [zdS,eval,Expression.eval,ih]
  | add _ _ ihe ihf=>simp only [zdS,eval,Expression.eval,ihe,ihf]
lemma Zbc (e:Expression):(zdS e).loss=e.loss:=by
  induction e with
  | coeff=>rfl
  | atom _ _ _ ih=>simp only [zdS,loss,↓reduceIte,Expression.loss,ih]
  | add _ _ ihe ihf=>simp only [zdS,loss,Expression.loss,ihe,ihf]
public def sumList {ι:Type*}:List ι→ (ι→ zbi)→ zbi
  | [],_=> .coeff (fun _=>0)
  | i::l,f=> .add (f i) (sumList l f)
lemma zwW {ι:Type*} (l:List ι) (f:ι→ zbi) (N:ℕ)
    (h: ∀ i∈ l,(f i).loss≤ N):(sumList l f).loss≤ N:=by
  induction l with
  | nil=>exact Nat.zero_le _
  | cons i l ih=>
    exact max_le (h i (List.mem_cons_self ..))
      (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
public def zlf (c:LowJet × ℝ→ ℝ) (i:Fin 7 × Fin 4):LowJet × ℝ→ ℝ:=
  fun z=>fderiv ℝ c z (zn9 (.inr i),0)
public def differentiate (j:Fin 3):zbi→ zbi
  | .coeff c=>sumList Finset.univ.toList (fun i:Fin 7 × Fin 4=>
      .atom j.succ (lowWord i.1) i.2 (.coeff (zlf c i)))
  | .atom i w a e=>if i=0 then
      .add (.atom j.succ w a e) (.atom i w a (differentiate j e))
    else .atom i w a (differentiate j e)
  | .add e f=> .add (differentiate j e) (differentiate j f)
lemma zwV (j:Fin 3) (e:zbi):
    (e.differentiate j).loss≤ e.loss + 2:=by
  induction e with
  | coeff c=>
    apply zwW
    intro i _
    have hl:(lowWord i.1).length≤ 2:=by
      obtain ⟨i,a⟩:=i
      fin_cases i <;> simp [lowWord]
    simpa only [loss,Fin.succ_ne_zero,↓reduceIte,Nat.add_zero] using hl
  | atom i w a e ih=>
    by_cases hi:i=0
    · subst i
      simp only [differentiate,loss,Fin.succ_ne_zero,↓reduceIte]
      omega
    · simp only [differentiate,hi,↓reduceIte,loss]
      omega
  | add e f ihe ihf=>
    simp only [differentiate,loss]
    omega
lemma ZEc (e:Expression):
    ((((zdS e).differentiate 0).differentiate 1).differentiate 2).loss≤ e.loss + 6:=by
  have h₁:=zwV 0 (zdS e)
  have h₂:=zwV 1 ((zdS e).differentiate 0)
  have h₃:=zwV 2 (((zdS e).differentiate 0).differentiate 1)
  rw [Zbc] at h₁
  omega
end zbi
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.zbi
public def order:zbi→ ℕ
  | .coeff _=>2
  | .atom _ w _ e=>max w.length e.order
  | .add e f=>max e.order f.order
lemma Zbk (e:zbi):2≤ e.order:=by
  induction e with
  | coeff=>rfl
  | atom _ _ _ _ ih=>exact ih.trans (le_max_right _ _)
  | add _ _ ih _=>exact ih.trans (le_max_left _ _)
lemma zw9 {ι:Type*} (l:List ι) (f:ι→ zbi) (N:ℕ)
    (hN:2≤ N) (h: ∀ i∈ l,(f i).order≤ N):(sumList l f).order≤ N:=by
  induction l with
  | nil=>exact hN
  | cons i l ih=>
    exact max_le (h i (List.mem_cons_self ..))
      (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
lemma zMR (j:Fin 3) (e:zbi):
    (e.differentiate j).order≤ e.order:=by
  induction e with
  | coeff c=>
    apply zw9 _ _ 2 (le_refl 2)
    intro i _
    have hl:(lowWord i.1).length≤ 2:=by
      obtain ⟨i,a⟩:=i
      fin_cases i <;> simp [lowWord]
    exact max_le hl (le_refl 2)
  | atom i w a e ih=>
    by_cases hi:i=0
    · simp only [differentiate,hi,↓reduceIte,order]
      omega
    · simp only [differentiate,hi,↓reduceIte,order]
      omega
  | add e f ihe ihf=>
    simp only [differentiate,order]
    omega
lemma ZHb (e:Expression):(zdS e).order=e.order:=by
  induction e with
  | coeff=>rfl
  | atom _ _ _ ih=>simp only [zdS,order,Expression.order,ih]
  | add _ _ ihe ihf=>simp only [zdS,order,Expression.order,ihe,ihf]
lemma zGI {O:Set LowJet} {e:Expression} (he:e.zam O):
    (zdS e).zam O:=by
  induction e with
  | coeff=>exact he
  | atom _ _ _ ih=>exact ih he
  | add _ _ ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
lemma zmJ {O:Set LowJet} {U:Set Base} {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hQ:Set.MapsTo (lowJet (G 0)) U O)
    {e:zbi} (he:e.zam O):
    ContDiffOn ℝ ∞ (e.eval G) (U ×ˢ Set.univ):=by
  induction e with
  | coeff c=>
    exact he.comp (((zep (hG 0)).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz=>⟨hQ hz.1,hz.2⟩)
  | atom i w a e ih=>
    exact (((zim (hG i) w a).comp contDiff_fst).contDiffOn.mul (ih he))
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
lemma zkN {O:Set LowJet} {U:Set Base} {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hQ:Set.MapsTo (lowJet (G 0)) U O)
    {e:zbi} (he:e.zam O) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>e.eval G (p,t)) U:=
  (zmJ hG hQ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp=>⟨hp,Set.mem_univ t⟩)
end SR.JP.zbi
end
section
open scoped ContDiff
namespace SR.JP.zbi
open WE
lemma Zpd {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:zbi) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Fin 4→ Base→ Space) (s:ℝ),0 < s→ s≤ 1→
      (∀ i,ContDiff ℝ ∞ (G i))→ Set.MapsTo (lowJet (G 0)) U K→
      WB U s (m + e.order) B (lowJet (G 0))→
      (∀ i:Fin 3,WB U s (m + e.order) 1 (G i.succ))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (D / s ^ e.loss) (fun p=>e.eval G (p,t)):=by
  induction e with
  | coeff c=>
    obtain ⟨D,hD,hd⟩:=zSS hU hO hK hKO he m B hB
    refine ⟨D,hD,?_⟩
    intro G s hs _ hG hGK hb _ t ht
    simpa only [loss,pow_zero,div_one,eval] using
      hd (lowJet (G 0)) s hs (zep (hG 0)).contDiffOn hGK
        (hb.zaH (by omega)) t ht
  | atom i w a e ih=>
    obtain ⟨D,hD,hd⟩:=ih he
    refine ⟨2 ^ m * B * D,by positivity,?_⟩
    intro G s hs hs1 hG hGK hb hv t ht
    have hQ:Set.MapsTo (lowJet (G 0)) U O:=fun _ hp=>hKO (hGK hp)
    have htail:=hd G s hs hs1 hG hGK
      (hb.zaH (by simp only [order]; omega))
      (fun j=>(hv j).zaH (by simp only [order]; omega)) t ht
    have hj:WB U s m
        (B / s ^ (if i=0 then w.length - 2 else w.length)) (jet (G i) w a):=by
      by_cases hi:i=0
      · subst i
        simp only [↓reduceIte]
        exact zB5 hU (hG 0) hs (zero_le_one.trans hB) m w a
          (hb.zaH (by simp only [order]; omega))
      · let j:Fin 3:=i.pred hi
        have hij:i=j.succ:=(Fin.succ_pred i hi).symm
        rw [hij]
        simp only [Fin.succ_ne_zero,↓reduceIte]
        exact (Zi8 hU (hG j.succ) hs zero_le_one m w a
          ((hv j).zaH (by simp only [order]; omega))).mono_const
            (div_le_div_of_nonneg_right hB (pow_nonneg hs.le _))
    have hp:=hj.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (zim (hG i) w a).contDiffOn (zkN hG hQ (e:=e) he t) htail
    convert hp using 1 <;> first | rfl | simp only [loss,pow_add]; ring
  | add e f ihe ihf=>
    obtain ⟨D,hD,hd⟩:=ihe he.1
    obtain ⟨C,hC,hc⟩:=ihf he.2
    refine ⟨D + C,add_nonneg hD hC,?_⟩
    intro G s hs hs1 hG hGK hb hv t ht
    have hQ:Set.MapsTo (lowJet (G 0)) U O:=fun _ hp=>hKO (hGK hp)
    have hd':=hd G s hs hs1 hG hGK (hb.zaH (by simp only [order]; omega))
      (fun j=>(hv j).zaH (by simp only [order]; omega)) t ht
    have hc':=hc G s hs hs1 hG hGK (hb.zaH (by simp only [order]; omega))
      (fun j=>(hv j).zaH (by simp only [order]; omega)) t ht
    have hd'':WB U s m (D / s ^ max e.loss f.loss) (fun p=>e.eval G (p,t)):=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_left _ _)))
    have hc'':WB U s m (C / s ^ max e.loss f.loss) (fun p=>f.eval G (p,t)):=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_right _ _)))
    simpa only [loss,add_div,eval] using hd''.add hU.uniqueDiffOn hs.le
      (zkN hG hQ (e:=e) he.1 t) (zkN hG hQ (e:=f) he.2 t) hc''
end SR.JP.zbi
end
section
open scoped ContDiff BigOperators
namespace SR.JP
lemma ZWQ (H:Base→ Space) (p:Base):
    zeE H p= ∑ i:Fin 7 × Fin 4,
      jet H (lowWord i.1) i.2 p • zn9 (.inr i):=by
  funext k
  cases k with
  | inl k=>simp [zeE,zn9]
  | inr k=>simp [zeE,zn9,Pi.single_apply]
lemma zI0 (c:LowJet × ℝ→ ℝ) (G H:Base→ Space) (z:Base × ℝ):
    fderiv ℝ c (lowJet G z.1,z.2) (zeE H z.1,0)=
      ∑ i:Fin 7 × Fin 4,jet H (lowWord i.1) i.2 z.1 *
        fderiv ℝ c (lowJet G z.1,z.2) (zn9 (.inr i),0):=by
  let L:LowJet→L[ℝ] ℝ:=
    (fderiv ℝ c (lowJet G z.1,z.2)).comp (ContinuousLinearMap.inl ℝ LowJet ℝ)
  change L (zeE H z.1)=_
  rw [ZWQ,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl
namespace zbi
lemma ZSR {ι:Type*} (l:List ι) (f:ι→ zbi)
    (G:Fin 4→ Base→ Space) (z:Base × ℝ):
    (sumList l f).eval G z=(l.map (fun i=>(f i).eval G z)).sum:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>simp only [sumList,eval,List.map_cons,List.sum_cons,ih]
lemma zVI (c:LowJet × ℝ→ ℝ) (j:Fin 3)
    (G:Fin 4→ Base→ Space) (z:Base × ℝ):
    ((coeff c).differentiate j).eval G z=
      fderiv ℝ c (lowJet (G 0) z.1,z.2) (zeE (G j.succ) z.1,0):=by
  rw [zI0]
  simp only [differentiate,ZSR,eval,zlf]
  exact Finset.sum_map_toList _ _
lemma zxP {ι:Type*} {O:Set LowJet} (l:List ι) (f:ι→ zbi)
    (h: ∀ i∈ l,(f i).zam O):(sumList l f).zam O:=by
  induction l with
  | nil=>exact contDiffOn_const
  | cons i l ih=>exact ⟨h i (List.mem_cons_self ..),
      ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))⟩
lemma zKr {O:Set LowJet} (hO:IsOpen O) (j:Fin 3)
    {e:zbi} (he:e.zam O):(e.differentiate j).zam O:=by
  induction e with
  | coeff c=>
    apply zxP
    intro i _
    exact (he.fderiv_of_isOpen (hO.prod isOpen_univ) (m:= ∞) (by simp)).clm_apply contDiffOn_const
  | atom i w a e ih=>
    by_cases hi:i=0
    · simpa only [differentiate,hi,↓reduceIte,zam] using And.intro he (ih he)
    · simpa only [differentiate,hi,↓reduceIte,zam] using ih he
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
end zbi
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
lemma ZCC {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base) (t:ℝ):
    HasDerivAt (fun s:ℝ=>jet (fun q=>G q + s • H q) w a p)
      (jet H w a p) t:=by
  have hpath:(fun s:ℝ=>jet (fun q=>G q + s • H q) w a p)=
      (fun s:ℝ=>jet G w a p + s * jet H w a p):=by
    funext s
    rw [jet_add (H:=fun q=>s • H q) hG (ContDiff.const_smul s hH),zui hH]
  rw [hpath]
  simpa only [one_mul,id_eq] using
    ((hasDerivAt_id t).mul_const (jet H w a p)).const_add (jet G w a p)
namespace zbi
public def zeS (G:Fin 4→ Base→ Space) (H:Base→ Space) (s:ℝ):Fin 4→ Base→ Space:=
  fun i p=>if i=0 then G 0 p + s • H p else G i p
lemma zQn (G:Fin 4→ Base→ Space) (H:Base→ Space):zeS G H 0=G:=by
  funext i p
  by_cases hi:i=0 <;> simp [zeS,hi]
lemma ztd (G:Fin 4→ Base→ Space) (H:Base→ Space) (s:ℝ):
    zeS G H s 0=fun p=>G 0 p + s • H p:=by
  funext p
  simp only [zeS,↓reduceIte]
lemma zyd (G:Fin 4→ Base→ Space) (H:Base→ Space) (s:ℝ)
    {i:Fin 4} (hi:i≠ 0):zeS G H s i=G i:=by
  funext p
  simp only [zeS,hi,↓reduceIte]
lemma zDS {O:Set LowJet} (hO:IsOpen O)
    {G:Fin 4→ Base→ Space} (hG: ∀ i,ContDiff ℝ ∞ (G i))
    {e:zbi} (he:e.zam O) (j:Fin 3) (z:Base × ℝ)
    (hQ:lowJet (G 0) z.1∈ O):
    HasDerivAt (fun s:ℝ=>e.eval (zeS G (G j.succ) s) z)
      ((e.differentiate j).eval G z) 0:=by
  induction e with
  | coeff c=>
    have hd:=Expression.zBZ hO (hG 0) (hG j.succ)
      (e:= .coeff c) he z hQ
    simpa only [eval,ztd,Expression.eval,Expression.variation,
      zVI] using hd
  | atom i w a e ih=>
    by_cases hi:i=0
    · subst i
      have hj:=ZCC (hG 0) (hG j.succ) w a z.1 0
      have hd:=hj.fun_mul (ih he)
      simpa only [eval,ztd,zQn,differentiate,↓reduceIte,
        Pi.mul_apply,zero_smul,add_zero] using hd
    · have hj:=(hasDerivAt_const (0:ℝ) (jet (G i) w a z.1)).fun_mul (ih he)
      simpa only [eval,zyd G (G j.succ) _ hi,zQn,
        differentiate,hi,↓reduceIte,zero_mul,zero_add,Pi.mul_apply] using hj
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
end zbi
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.zbi
public inductive zc9 (j:Fin 3):zbi→ ℕ→ Prop
  | coeff (c):zc9 j (.coeff c) 0
  | zero (n):zc9 j (.coeff (fun _=>0)) n
  | other {e n} (i w a) (hi:i≠ j.succ) (h:zc9 j e n):
      zc9 j (.atom i w a e) n
  | same {e n} (w a) (h:zc9 j e n):zc9 j (.atom j.succ w a e) (n + 1)
  | add {e f n} (he:zc9 j e n) (hf:zc9 j f n):zc9 j (.add e f) n
lemma zVA {ι:Type*} (j:Fin 3) (n:ℕ) (l:List ι) (f:ι→ zbi)
    (h: ∀ i∈ l,zc9 j (f i) n):zc9 j (sumList l f) n:=by
  induction l with
  | nil=>exact zc9.zero n
  | cons i l ih=>
    exact zc9.add (h i (List.mem_cons_self ..))
      (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)))
lemma Zud (j:Fin 3) (e:Expression):zc9 j (zdS e) 0:=by
  induction e with
  | coeff c=>exact zc9.coeff c
  | atom w a e ih=>exact zc9.other 0 w a (Ne.symm (Fin.succ_ne_zero j)) ih
  | add e f ihe ihf=>exact zc9.add ihe ihf
lemma ZnS (i:Fin 7 × Fin 4):
    zlf (fun _=>0) i=fun _=>0:=by
  funext z
  simp [zlf]
lemma zc9.differentiate {j:Fin 3} {e:zbi} {n:ℕ}
    (h:zc9 j e n) (k:Fin 3):
    zc9 j (e.differentiate k) (n + if k=j then 1 else 0):=by
  induction h with
  | coeff c=>
    apply zVA
    intro i _
    by_cases hk:k=j
    · subst k
      simpa only [↓reduceIte,Nat.zero_add] using
        zc9.same (j:=j) (lowWord i.1) i.2 (zc9.coeff (zlf c i))
    · simpa only [hk,↓reduceIte,Nat.zero_add] using
        zc9.other k.succ (lowWord i.1) i.2 (by simpa using hk)
          (zc9.coeff (zlf c i))
  | zero n=>
    apply zVA
    intro i _
    rw [ZnS]
    by_cases hk:k=j
    · subst k
      simpa only [↓reduceIte] using
        zc9.same (j:=j) (lowWord i.1) i.2 (zc9.zero n)
    · simpa only [hk,↓reduceIte,Nat.add_zero] using
        zc9.other k.succ (lowWord i.1) i.2 (by simpa using hk) (zc9.zero n)
  | @other e n i w a hi h ih=>
    by_cases hi0:i=0
    · subst i
      simp only [zbi.differentiate,↓reduceIte]
      apply zc9.add
      · by_cases hk:k=j
        · subst k
          simpa only [↓reduceIte] using zc9.same w a h
        · simpa only [hk,↓reduceIte,Nat.add_zero] using
            zc9.other k.succ w a (by simpa using hk) h
      · exact zc9.other 0 w a hi ih
    · simpa only [zbi.differentiate,hi0,↓reduceIte] using zc9.other i w a hi ih
  | @same e n w a h ih=>
    simpa only [zbi.differentiate,Fin.succ_ne_zero,↓reduceIte,Nat.add_right_comm n 1]
      using zc9.same w a ih
  | add he hf ihe ihf=>exact zc9.add ihe ihf
public def zj9 (G:Fin 4→ Base→ Space) (j:Fin 3) (c:ℝ):Fin 4→ Base→ Space:=
  fun i p=>if i=j.succ then c • G i p else G i p
lemma ZP9 (G:Fin 4→ Base→ Space) (j:Fin 3) (c:ℝ):
    zj9 G j c 0=G 0:=by
  funext p
  simp only [zj9,Ne.symm (Fin.succ_ne_zero j),↓reduceIte]
lemma zOI {G:Fin 4→ Base→ Space} (hG: ∀ i,ContDiff ℝ ∞ (G i))
    (j:Fin 3) (c:ℝ): ∀ i,ContDiff ℝ ∞ (zj9 G j c i):=by
  intro i
  change ContDiff ℝ ∞ (fun p=>if i=j.succ then c • G i p else G i p)
  by_cases hi:i=j.succ
  · simpa only [zj9,hi,↓reduceIte] using ContDiff.const_smul c (hG j.succ)
  · simpa only [zj9,hi,↓reduceIte] using hG i
lemma zc9.zD6 {j:Fin 3} {e:zbi} {n:ℕ}
    (h:zc9 j e n) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (c:ℝ) (z:Base × ℝ):
    e.eval (zj9 G j c) z=c ^ n * e.eval G z:=by
  induction h with
  | coeff d=>simp only [eval,ZP9,pow_zero,one_mul]
  | zero n=>simp only [eval,mul_zero]
  | other i w a hi h ih=>
    have he:zj9 G j c i=G i:=by
      funext p
      simp only [zj9,hi,↓reduceIte]
    simp only [eval,he,ih]
    ring
  | same w a h ih=>
    have he:zj9 G j c j.succ=fun p=>c • G j.succ p:=by
      funext p
      simp only [zj9,↓reduceIte]
    simp only [eval,he,zui (hG j.succ),ih,pow_succ]
    ring
  | add he hf ihe ihf=>simp only [eval,ihe,ihf,mul_add]
end SR.JP.zbi
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open WE zbi
namespace Expression
public def variations (e:Expression):Fin 3→ zbi:=
  ![(zdS e).differentiate 0,
    ((zdS e).differentiate 0).differentiate 1,
    (((zdS e).differentiate 0).differentiate 1).differentiate 2]
lemma zmr {O:Set LowJet} (hO:IsOpen O)
    {e:Expression} (he:e.zam O) (i:Fin 3):
    (e.variations i).zam O:=by
  have h₀:=zGI he
  have h₁:=zKr hO 0 h₀
  have h₂:=zKr hO 1 h₁
  have h₃:=zKr hO 2 h₂
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃
lemma zQm (e:Expression) (i:Fin 3):(e.variations i).order≤ e.order:=by
  have h₁:=zMR 0 (zdS e)
  have h₂:=zMR 1 ((zdS e).differentiate 0)
  have h₃:=zMR 2 (((zdS e).differentiate 0).differentiate 1)
  rw [ZHb] at h₁
  fin_cases i
  · exact h₁
  · exact h₂.trans h₁
  · exact h₃.trans (h₂.trans h₁)
lemma Ziz (e:Expression) (i:Fin 3):(e.variations i).loss≤ e.loss + 6:=by
  have h₁:=zwV 0 (zdS e)
  have h₂:=zwV 1 ((zdS e).differentiate 0)
  have h₃:=zwV 2 (((zdS e).differentiate 0).differentiate 1)
  rw [Zbc] at h₁
  fin_cases i
  · change ((zdS e).differentiate 0).loss≤ e.loss + 6
    omega
  · change (((zdS e).differentiate 0).differentiate 1).loss≤ e.loss + 6
    omega
  · exact ZEc e
lemma ZyZ {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (z:Base × ℝ) (hQ:lowJet (G 0) z.1∈ O):
    (e.variations 0).eval G z=e.variation (G 0) (G 1) z:=by
  have ha:=zDS hO hG (zGI he) 0 z hQ
  have hb:=zBZ hO (hG 0) (hG 1) he z hQ
  have ha':HasDerivAt (fun s:ℝ=>e.eval (fun p=>G 0 p + s • G 1 p) z)
      ((e.variations 0).eval G z) 0:=by
    change HasDerivAt _ (((zdS e).differentiate 0).eval G z) 0
    simpa only [zMO,ztd,Fin.succ_zero_eq_one] using ha
  exact ha'.unique hb
lemma ZpW {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Fin 4→ Base→ Space) (s:ℝ),0 < s→ s≤ 1→
      (∀ i,ContDiff ℝ ∞ (G i))→ Set.MapsTo (lowJet (G 0)) U K→
      WB U s (m + e.order) B (lowJet (G 0))→
      (∀ i:Fin 3,WB U s (m + e.order) 1 (G i.succ))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m (D / s ^ (e.loss + 6))
          (fun p=>(e.variations i).eval G (p,t)):=by
  classical
  have hex:=fun i:Fin 3=>Zpd hU hO hK hKO (e.variations i)
    (e.zmr hO he i) m B hB
  choose D hD hb using hex
  refine ⟨∑ i,D i,Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro G s hs hs1 hG hGK hGb hHb t ht i
  have hi:=hb i G s hs hs1 hG hGK
    (hGb.zaH (Nat.add_le_add_left (e.zQm i) m))
    (fun j=>(hHb j).zaH (Nat.add_le_add_left (e.zQm i) m)) t ht
  apply hi.mono_const
  calc
    D i / s ^ (e.variations i).loss≤ D i / s ^ (e.loss + 6):=
      div_le_div_of_nonneg_left (hD i) (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (e.Ziz i))
    _≤ (∑ j,D j) / s ^ (e.loss + 6):=
      div_le_div_of_nonneg_right (Finset.single_le_sum (fun j _=>hD j) (Finset.mem_univ i))
        (pow_nonneg hs.le _)
end Expression
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
open zbi
namespace zbi
public def rescale (G:Fin 4→ Base→ Space) (c:Fin 3→ ℝ):Fin 4→ Base→ Space:=
  ![G 0,fun p=>c 0 • G 1 p,fun p=>c 1 • G 2 p,fun p=>c 2 • G 3 p]
lemma XCF (G:Fin 4→ Base→ Space) (c:Fin 3→ ℝ):rescale G c 0=G 0:=rfl
lemma ZO1 {G:Fin 4→ Base→ Space} (hG: ∀ i,ContDiff ℝ ∞ (G i))
    (c:Fin 3→ ℝ): ∀ i,ContDiff ℝ ∞ (rescale G c i):=by
  intro i
  fin_cases i
  · exact hG 0
  · exact ContDiff.const_smul (c 0) (hG 1)
  · exact ContDiff.const_smul (c 1) (hG 2)
  · exact ContDiff.const_smul (c 2) (hG 3)
lemma rescale_eq (G:Fin 4→ Base→ Space) (c:Fin 3→ ℝ):
    rescale G c=zj9 (zj9 (zj9 G 0 (c 0)) 1 (c 1)) 2 (c 2):=by
  funext i p
  fin_cases i <;> simp [rescale,zj9]
lemma ZvA {e:zbi} {n:Fin 3→ ℕ}
    (he: ∀ j,zc9 j e (n j)) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (c:Fin 3→ ℝ) (z:Base × ℝ):
    e.eval (rescale G c) z=
      (c 0 ^ n 0 * c 1 ^ n 1 * c 2 ^ n 2) * e.eval G z:=by
  rw [rescale_eq,(he 2).zD6
    (zOI (zOI hG 0 (c 0)) 1 (c 1)),
    (he 1).zD6 (zOI hG 0 (c 0)),(he 0).zD6 hG]
  ring
end zbi
namespace Expression
lemma ztc (e:Expression) (i j:Fin 3):
    zc9 j (e.variations i) (if j≤ i then 1 else 0):=by
  have h₀:=Zud j e
  have h₁:=h₀.differentiate 0
  have h₂:=h₁.differentiate 1
  have h₃:=h₂.differentiate 2
  fin_cases i <;> fin_cases j <;> simp_all [variations]
lemma ZWU (e:Expression) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (c:Fin 3→ ℝ) (z:Base × ℝ) (i:Fin 3):
    (e.variations i).eval (rescale G c) z=
      (c 0 * (if 1≤ i then c 1 else 1) * (if 2≤ i then c 2 else 1)) *
        (e.variations i).eval G z:=by
  have h:=ZvA (fun j=>e.ztc i j) hG c z
  fin_cases i <;> simpa using h
end Expression
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.zbi
public abbrev JetData:=Fin 4→ List (Fin 2)→ Fin 4→ Base→ ℂ
public def zcq:zbi→ (Base→ Space)→ JetData→ Base × ℝ→ ℂ
  | .coeff c,G,_,z=>(c (lowJet G z.1,z.2):ℂ)
  | .atom i w a e,G,J,z=>J i w a z.1 * e.zcq G J z
  | .add e f,G,J,z=>e.zcq G J z + f.zcq G J z
public def znh (J:JetData) (j:Fin 3) (c:Base→ ℂ):JetData:=
  fun i w a p=>if i=j.succ then c p * J i w a p else J i w a p
lemma zc9.zzx {j:Fin 3} {e:zbi} {n:ℕ}
    (he:zc9 j e n) (G:Base→ Space) (J:JetData) (c:Base→ ℂ) (z:Base × ℝ):
    e.zcq G (znh J j c) z=c z.1 ^ n * e.zcq G J z:=by
  induction he with
  | coeff d=>simp only [zcq,pow_zero,one_mul]
  | zero n=>simp only [zcq,Complex.ofReal_zero,mul_zero]
  | other i w a hi h ih=>
    simp only [zcq,znh,hi,↓reduceIte,ih]
    ring
  | same w a h ih=>
    simp only [zcq,znh,↓reduceIte,ih,pow_succ]
    ring
  | add he hf ihe ihf=>simp only [zcq,ihe,ihf,mul_add]
public def zsS (J:JetData) (c:Fin 3→ Base→ ℂ):JetData:=
  znh (znh (znh J 0 (c 0)) 1 (c 1)) 2 (c 2)
lemma zWe {e:zbi} {n:Fin 3→ ℕ}
    (he: ∀ j,zc9 j e (n j)) (G:Base→ Space) (J:JetData)
    (c:Fin 3→ Base→ ℂ) (z:Base × ℝ):
    e.zcq G (zsS J c) z=
      ((c 0 z.1) ^ n 0 * (c 1 z.1) ^ n 1 * (c 2 z.1) ^ n 2) * e.zcq G J z:=by
  simp only [zsS,(he 2).zzx,(he 1).zzx,
    (he 0).zzx]
  ring
lemma Zvo {O:Set LowJet} {U:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    {J:JetData} (hJ: ∀ i w a,ContDiffOn ℝ ∞ (J i w a) U)
    {e:zbi} (he:e.zam O):
    ContDiffOn ℝ ∞ (e.zcq G J) (U ×ˢ Set.univ):=by
  induction e with
  | coeff c=>
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (he.comp (((zep hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun z hz=>⟨hQ hz.1,hz.2⟩))
  | atom i w a e ih=>
    exact ((hJ i w a).comp contDiffOn_fst (fun _ hz=>hz.1)).mul (ih he)
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
lemma zzw {O:Set LowJet} {U:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    {J:JetData} (hJ: ∀ i w a,ContDiffOn ℝ ∞ (J i w a) U)
    {e:zbi} (he:e.zam O) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>e.zcq G J (p,t)) U:=
  (Zvo hG hQ hJ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp=>⟨hp,Set.mem_univ t⟩)
end SR.JP.zbi
end
section
open scoped ContDiff
namespace SR.JP.zbi
open WE
public def zOW (i:Fin 4) (w:List (Fin 2)):ℕ:=
  if i=0 then w.length - 2 else w.length
lemma ZoB {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:zbi) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (J:JetData) (s τ:ℝ),
      0 < s→ 0 < τ→ τ≤ 1→ ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) U K→
      WB U s m B (lowJet G)→
      (∀ i w a,ContDiffOn ℝ ∞ (J i w a) U)→
      (∀ i w a,w.length≤ e.order→
        WB U s m (B / τ ^ zOW i w) (J i w a))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (D / τ ^ e.loss) (fun p=>e.zcq G J (p,t)):=by
  induction e with
  | coeff c=>
    have hc:=Complex.ofRealCLM.contDiff.comp_contDiffOn he
    obtain ⟨D,hD,hd⟩:=zST hU hO hK hKO hc m B hB
    refine ⟨D,hD,?_⟩
    intro G J s τ hs _ _ hG hGK hb _ _ t ht
    simpa only [loss,pow_zero,div_one,zcq,Function.comp_def,
      Complex.ofRealCLM_apply] using hd (lowJet G) s hs (zep hG).contDiffOn hGK hb t ht
  | atom i w a e ih=>
    obtain ⟨D,hD,hd⟩:=ih he
    refine ⟨2 ^ m * B * D,by positivity,?_⟩
    intro G J s τ hs hτ hτ1 hG hGK hb hJ hJB t ht
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
    have htBound:=hd G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun j v b hv=>hJB j v b (hv.trans (le_max_right _ _))) t ht
    have hjBound:=hJB i w a (le_max_left _ _)
    have hp:=hjBound.mul hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (hJ i w a) (zzw hG hQ hJ (e:=e) he t) htBound
    convert hp using 1 <;> first | rfl | simp only [loss,zOW,pow_add]; ring
  | add e f ihe ihf=>
    obtain ⟨D,hD,hd⟩:=ihe he.1
    obtain ⟨C,hC,hc⟩:=ihf he.2
    refine ⟨D + C,add_nonneg hD hC,?_⟩
    intro G J s τ hs hτ hτ1 hG hGK hb hJ hJB t ht
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
    have hd':=hd G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun i w a hw=>hJB i w a (hw.trans (le_max_left _ _))) t ht
    have hc':=hc G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun i w a hw=>hJB i w a (hw.trans (le_max_right _ _))) t ht
    have hd'':WB U s m (D / τ ^ max e.loss f.loss)
        (fun p=>e.zcq G J (p,t)):=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le hτ1 (le_max_left _ _)))
    have hc'':WB U s m (C / τ ^ max e.loss f.loss)
        (fun p=>f.zcq G J (p,t)):=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le hτ1 (le_max_right _ _)))
    simpa only [loss,add_div,zcq] using hd''.add hU.uniqueDiffOn hs.le
      (zzw hG hQ hJ (e:=e) he.1 t)
      (zzw hG hQ hJ (e:=f) he.2 t) hc''
end SR.JP.zbi
end
section
open scoped ContDiff
namespace SR.JP.zeU
open WE
public def phase (τ:ℝ) (φ:Base→ ℝ) (p:Base):ℂ:=
  Complex.exp (Complex.I / (τ:ℂ) * (φ p:ℂ))
public def zrj (τ:ℝ) (φ:Base→ ℝ) (v:Base) (Z:Base→ ℂ):Base→ ℂ:=
  fun p=>fderiv ℝ Z p v + (Complex.I / (τ:ℂ) * (fderiv ℝ φ p v:ℂ)) * Z p
public def zny (τ:ℝ) (φ:Base→ ℝ):List Base→ (Base→ ℂ)→ Base→ ℂ
  | [],Z=>Z
  | v::w,Z=>zrj τ φ v (zny τ φ w Z)
lemma zgP {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ:ℝ):
    ContDiff ℝ ∞ (phase τ φ):=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).cexp)
lemma Zkc {φ:Base→ ℝ} {Z:Base→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (τ:ℝ) (v:Base):
    ContDiff ℝ ∞ (zrj τ φ v Z):=by
  have hdZ:=(hZ.fderiv_right (m:= ∞) (by simp)).clm_apply (contDiff_const (c:=v))
  have hdφ:=(hφ.fderiv_right (m:= ∞) (by simp)).clm_apply (contDiff_const (c:=v))
  exact hdZ.add ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdφ)).mul hZ)
lemma zCs {φ:Base→ ℝ} {Z:Base→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (τ:ℝ) (w:List Base):
    ContDiff ℝ ∞ (zny τ φ w Z):=by
  induction w with
  | nil=>exact hZ
  | cons v w ih=>exact Zkc hφ ih τ v
lemma Zut {φ:Base→ ℝ} {Z:Base→ ℂ} {p:Base}
    (hφ:DifferentiableAt ℝ φ p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (v:Base):
    fderiv ℝ (fun q=>phase τ φ q * Z q) p v=
      phase τ φ p * zrj τ φ v Z p:=by
  have hp:=((Complex.ofRealCLM.hasFDerivAt.comp p hφ.hasFDerivAt).const_mul
    (Complex.I / (τ:ℂ))).cexp
  have h:=hp.mul hZ.hasFDerivAt
  have hfun:((fun x=>Complex.exp (Complex.I / (τ:ℂ) *
      (Complex.ofRealCLM ∘ φ) x)) * Z)=(fun q=>phase τ φ q * Z q):=rfl
  rw [← hfun,h.fderiv]
  simp only [zrj,phase,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,smul_eq_mul,
    Function.comp_def]
  ring
lemma ZCi {φ:Base→ ℝ} {Z:Base→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (τ:ℝ) (w:List Base):
    zcw w (fun p=>phase τ φ p * Z p)=
      fun p=>phase τ φ p * zny τ φ w Z p:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    rw [zcw,ih]
    funext p
    exact Zut (hφ.differentiable (by simp) p)
      ((zCs hφ hZ τ w).differentiable (by simp) p) τ v
end SR.JP.zeU
end
section
open scoped ContDiff
namespace SR.JP.zeU
open WE
lemma zHJ {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {f:Base→ ℝ} {s C:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f):
    WB U s m C (fun p=>(f p:ℂ)):=by
  have hh:=hb.linear hU hs hf Complex.ofRealCLM
  have hn:‖Complex.ofRealCLM‖ ≤ 1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  simpa only [Function.comp_def,Complex.ofRealCLM_apply] using
    hh.mono_const (mul_le_of_le_one_left hC hn)
lemma ZXo {U:Set Base} (hU:IsOpen U)
    {φ:Base→ ℝ} {Z:Base→ ℂ} {τ s C P:ℝ} {m:ℕ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hC:0≤ C) (hP:0≤ P)
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z)
    (hb:WB U s (m + 1) C Z) (v:Base) (hv:‖v‖ ≤ 1)
    (hp:WB U s m P (fun p=>fderiv ℝ φ p v)):
    WB U s m ((1 + 2 ^ m * P) * C / τ) (zrj τ φ v Z):=by
  have hd:=(hb.directional hU hs hZ.contDiffOn v).mono_const
    (mul_le_of_le_one_left (div_nonneg hC hs.le) hv)
  have hd':=hd.mono_const (div_le_div_of_nonneg_left hC hτ hτs)
  have hds:ContDiff ℝ ∞ (fun p=>fderiv ℝ φ p v):=
    (hφ.fderiv_right (m:= ∞) (by simp)).clm_apply (contDiff_const (c:=v))
  have hc:=zHJ hU.uniqueDiffOn hs.le hP hds.contDiffOn hp
  have hcs:=Complex.ofRealCLM.contDiff.comp hds
  have hc':=hc.const_mul hU.uniqueDiffOn hcs.contDiffOn (Complex.I / (τ:ℂ))
  have hn:‖Complex.I / (τ:ℂ)‖ =1 / τ:=by
    simp [Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hτ.le]
  rw [hn] at hc'
  have hcm:=(contDiff_const (c:=Complex.I / (τ:ℂ))).mul hcs
  have hz:=hc'.mul hU.uniqueDiffOn hs.le (by positivity) hC hcm.contDiffOn hZ.contDiffOn
    (hb.zaH (Nat.le_succ m))
  have ha:=hd'.add hU.uniqueDiffOn hs.le
    ((hZ.fderiv_right (m:= ∞) (by simp)).clm_apply (contDiff_const (c:=v))).contDiffOn
    (hcm.mul hZ).contDiffOn hz
  convert ha using 1 <;> first | rfl | ring
public def zuh (P:ℝ):ℕ→ ℕ→ ℝ
  | _,0=>1
  | m,r + 1=>(1 + 2 ^ m * P) * zuh P (m + 1) r
lemma zEI {P:ℝ} (hP:0≤ P) (m r:ℕ):0≤ zuh P m r:=by
  induction r generalizing m with
  | zero=>exact zero_le_one
  | succ r ih=>exact mul_nonneg (by positivity) (ih (m + 1))
lemma ZXp {U:Set Base} (hU:IsOpen U)
    {φ:Base→ ℝ} {Z:Base→ ℂ} {τ s C P:ℝ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hC:0≤ C) (hP:0≤ P)
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (w:List Base)
    (hw: ∀ v∈ w,‖v‖ ≤ 1) (m:ℕ)
    (hb:WB U s (m + w.length) C Z)
    (hp: ∀ v∈ w,WB U s (m + w.length) P (fun p=>fderiv ℝ φ p v)):
    WB U s m (zuh P m w.length * C / τ ^ w.length)
      (zny τ φ w Z):=by
  induction w generalizing m with
  | nil=>simpa only [zny,List.length_nil,Nat.add_zero,zuh,one_mul,pow_zero,div_one] using hb
  | cons v w ih=>
    have hlen:m + (v::w).length=(m + 1) + w.length:=by simp; omega
    have hb':=ih (fun x hx=>hw x (List.mem_cons_of_mem _ hx)) (m + 1)
      (hlen ▸ hb) (fun x hx=>hlen ▸ hp x (List.mem_cons_of_mem _ hx))
    have hd:=ZXo hU hτ hs hτs
      (div_nonneg (mul_nonneg (zEI hP _ _) hC) (pow_nonneg hτ.le _)) hP
      hφ (zCs hφ hZ τ w) hb' v (hw v (List.mem_cons_self ..))
      ((hp v (List.mem_cons_self ..)).zaH (by simp))
    convert hd using 1
    · simp only [List.length_cons,zuh,pow_succ]
      ring
    · rfl
end SR.JP.zeU
end
section
open scoped ContDiff
namespace SR.JP
open WE zbi
namespace zbi
lemma Zff (J:JetData) (c:Fin 3→ Base→ ℂ) (w:List (Fin 2)) (a:Fin 4) (p:Base):
    zsS J c 0 w a p=J 0 w a p:=by
  simp [zsS,znh]
lemma Zfg (J:JetData) (c:Fin 3→ Base→ ℂ) (j:Fin 3)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    zsS J c j.succ w a p=c j p * J j.succ w a p:=by
  fin_cases j <;> simp [zsS,znh]
end zbi
namespace zeU
public abbrev zhq:=Fin 3→ Base→ Fin 4→ ℂ
public def zks (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
    (H:zhq) (τ:ℝ):JetData:=
  Fin.cases (fun w a p=>(jet G w a p:ℂ))
    (fun j w a=>zny τ (φ j) (w.map cvV) (fun p=>H j p a))
public def zAy (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
    (H:zhq) (τ:ℝ):JetData:=
  Fin.cases (fun w a p=>(jet G w a p:ℂ))
    (fun j w a=>zcw (w.map cvV)
      (fun p=>phase τ (φ j) p * H j p a))
lemma ZZJ (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
    (H:zhq) (τ:ℝ) (w:List (Fin 2)) (a:Fin 4):
    zks G φ H τ 0 w a=fun p=>(jet G w a p:ℂ):=rfl
lemma ZZK (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
    (H:zhq) (τ:ℝ) (j:Fin 3) (w:List (Fin 2)) (a:Fin 4):
    zks G φ H τ j.succ w a=
      zny τ (φ j) (w.map cvV) (fun p=>H j p a):=rfl
lemma ZHz (G:Base→ Space) {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ):
    zAy G φ H τ=zsS (zks G φ H τ) (fun j=>phase τ (φ j)):=by
  funext i w a p
  refine Fin.cases ?_ (fun j=> ?_) i
  · exact (Zff (zks G φ H τ) (fun j=>phase τ (φ j)) w a p).symm
  · rw [Zfg]
    exact congrFun (ZCi (hφ j) (contDiff_pi.mp (hH j) a)
      τ (w.map cvV)) p
lemma zH2 {G:Base→ Space} {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hG:ContDiff ℝ ∞ G) (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ):
    ∀ i w a,ContDiff ℝ ∞ (zks G φ H τ i w a):=by
  intro i w a
  refine Fin.cases ?_ (fun j=> ?_) i
  · exact Complex.ofRealCLM.contDiff.comp (zim hG w a)
  · exact zCs (hφ j) (contDiff_pi.mp (hH j) a) τ (w.map cvV)
lemma ZWT (e:Expression) (G:Base→ Space) {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ) (z:Base × ℝ) (i:Fin 3):
    (e.variations i).zcq G (zAy G φ H τ) z=
      (phase τ (φ 0) z.1 * (if 1≤ i then phase τ (φ 1) z.1 else 1) *
        (if 2≤ i then phase τ (φ 2) z.1 else 1)) *
      (e.variations i).zcq G (zks G φ H τ) z:=by
  rw [ZHz G hφ hH τ]
  have h:=zWe (fun j=>e.ztc i j) G
    (zks G φ H τ) (fun j=>phase τ (φ j)) z
  fin_cases i <;> simpa using h
end zeU
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP.zeU
open WE zbi
public def zri (N m:ℕ) (B P:ℝ):ℝ:=
  1 + B + ∑ r∈ Finset.range (N + 1),zuh P m r
lemma Zj7 {N m:ℕ} {B P:ℝ} (hB:0≤ B) (hP:0≤ P):
    1≤ zri N m B P:=by
  have hsum:=Finset.sum_nonneg (s:=Finset.range (N + 1))
    (fun r _=>zEI hP m r)
  dsimp only [zri]
  linarith
lemma zZn {N m:ℕ} {B P:ℝ} (hP:0≤ P):
    B≤ zri N m B P:=by
  have hsum:=Finset.sum_nonneg (s:=Finset.range (N + 1))
    (fun r _=>zEI hP m r)
  dsimp only [zri]
  linarith
lemma ZCt {N m r:ℕ} {B P:ℝ}
    (hB:0≤ B) (hP:0≤ P) (hr:r≤ N):
    zuh P m r≤ zri N m B P:=by
  have h:=Finset.single_le_sum (fun a _=>zEI hP m a)
    (show r∈ Finset.range (N + 1) from Finset.mem_range.mpr (by omega))
  dsimp only [zri]
  linarith
lemma ZXn {U:Set Base} (hU:IsOpen U)
    {G:Base→ Space} {φ:Fin 3→ Base→ ℝ} {H:zhq}
    (hG:ContDiff ℝ ∞ G) (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) {τ s B P:ℝ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hB:0≤ B) (hP:0≤ P)
    (m N:ℕ) (hGb:WB U s (m + N) B (lowJet G))
    (hHb: ∀ j,WB U s (m + N) 1 (H j))
    (hφb: ∀ j v,WB U s (m + N) P (fun p=>fderiv ℝ (φ j) p (cvV v)))
    (i:Fin 4) (w:List (Fin 2)) (a:Fin 4) (hw:w.length≤ N):
    WB U s m (zri N m B P / τ ^ zOW i w)
      (zks G φ H τ i w a):=by
  refine Fin.cases ?_ (fun j=> ?_) i
  · have hj:=zB5 hU hG hs hB m w a (hGb.zaH (by omega))
    have hc:=zHJ hU.uniqueDiffOn hs.le (by positivity)
      (zim hG w a).contDiffOn hj
    apply hc.mono_const
    calc
      B / s ^ (w.length - 2)≤ B / τ ^ (w.length - 2):=
        div_le_div_of_nonneg_left hB (pow_pos hτ _) (pow_le_pow_left₀ hτ.le hτs _)
      _≤ _:=div_le_div_of_nonneg_right (zZn hP) (pow_nonneg hτ.le _)
  · have hcomp:=(hHb j).component hU.uniqueDiffOn hs.le zero_le_one (hH j).contDiffOn a
    have hc:=ZXp hU hτ hs hτs zero_le_one hP
      (hφ j) (contDiff_pi.mp (hH j) a) (w.map cvV)
      (fun v hv=>by
        obtain ⟨v,_,rfl⟩:=List.mem_map.mp hv
        exact zsq v) m
      (hcomp.zaH (by simp only [List.length_map]; omega))
      (fun v hv=>by
        obtain ⟨v,_,rfl⟩:=List.mem_map.mp hv
        exact (hφb j v).zaH (by simp only [List.length_map]; omega))
    simp only [List.length_map,mul_one] at hc
    apply hc.mono_const
    exact div_le_div_of_nonneg_right (ZCt hB hP hw)
      (pow_nonneg hτ.le _)
end SR.JP.zeU
end
section
open scoped ContDiff BigOperators
namespace SR.JP.zeU
open WE zbi
public def zqC (φ:Fin 3→ Base→ ℝ) (τ:ℝ) (i:Fin 3) (p:Base):ℂ:=
  phase τ (φ 0) p * (if 1≤ i then phase τ (φ 1) p else 1) *
    (if 2≤ i then phase τ (φ 2) p else 1)
lemma Zcc (φ:Fin 3→ Base→ ℝ) (τ:ℝ) (i:Fin 3) (p:Base):
    zqC φ τ i p≠ 0:=by
  have h (j:Fin 3):phase τ (φ j) p≠ 0:=Complex.exp_ne_zero _
  apply mul_ne_zero
  · exact mul_ne_zero (h 0) (by split_ifs; exact h 1; exact one_ne_zero)
  · split_ifs
    · exact h 2
    · exact one_ne_zero
public def zfH (e:Expression) (G:Base→ Space)
    (φ:Fin 3→ Base→ ℝ) (H:zhq) (τ:ℝ) (i:Fin 3) (z:Base × ℝ):ℂ:=
  (zqC φ τ i z.1)⁻¹ * (e.variations i).zcq G (zAy G φ H τ) z
lemma zyR (e:Expression) (G:Base→ Space) {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ) (i:Fin 3) (z:Base × ℝ):
    zfH e G φ H τ i z=
      (e.variations i).zcq G (zks G φ H τ) z:=by
  rw [zfH,ZWT e G hφ hH τ z i]
  change (zqC φ τ i z.1)⁻¹ *
    (zqC φ τ i z.1 * (e.variations i).zcq G (zks G φ H τ) z)=_
  rw [← mul_assoc,inv_mul_cancel₀ (Zcc φ τ i z.1),one_mul]
lemma ZoC {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B P:ℝ) (hB:1≤ B) (hP:0≤ P):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
      (H:zhq) (s τ:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ (∀ j,ContDiff ℝ ∞ (φ j))→ (∀ j,ContDiff ℝ ∞ (H j))→
      Set.MapsTo (lowJet G) U K→
      WB U s (m + e.order) B (lowJet G)→
      (∀ j,WB U s (m + e.order) 1 (H j))→
      (∀ j v,WB U s (m + e.order) P
        (fun p=>fderiv ℝ (φ j) p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m (D / τ ^ (e.loss + 6))
          (fun p=>zfH e G φ H τ i (p,t)):=by
  classical
  let A:=zri e.order m B P
  have hA:1≤ A:=Zj7 (zero_le_one.trans hB) hP
  have hex:=fun i:Fin 3=>ZoB hU hO hK hKO (e.variations i)
    (e.zmr hO he i) m A hA
  choose D hD hb using hex
  refine ⟨∑ i,D i,Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro G φ H s τ hτ hs hτs hs1 hG hφ hH hGK hGb hHb hφb t ht i
  have hdata:=ZXn hU hG hφ hH hτ hs hτs (zero_le_one.trans hB) hP
    m e.order hGb hHb hφb
  have h:=hb i G (zks G φ H τ) s τ hs hτ (hτs.trans hs1) hG hGK
    ((hGb.zaH (by omega)).mono_const (zZn hP))
    (fun j w a=>(zH2 hG hφ hH τ j w a).contDiffOn)
    (fun j w a hw=>hdata j w a (hw.trans (e.zQm i))) t ht
  have hbound:D i / τ ^ (e.variations i).loss≤ (∑ j,D j) / τ ^ (e.loss + 6):=by
    calc
      _≤ D i / τ ^ (e.loss + 6):=div_le_div_of_nonneg_left (hD i) (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (e.Ziz i))
      _≤ _:=div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun j _=>hD j) (Finset.mem_univ i)) (pow_nonneg hτ.le _)
  apply (h.mono_const hbound).congr
  intro p _
  exact zyR e G hφ hH τ i (p,t)
end SR.JP.zeU
end
section
open scoped ContDiff
namespace SR.JP.zeU
open WE zbi
lemma Zkb {Z:Base→ ℂ} (hZ:ContDiff ℝ ∞ Z)
    (φ:Base→ ℝ) (τ c:ℝ) (v:Base):
    zrj τ φ v (fun p=>c • Z p)=
      fun p=>c • zrj τ φ v Z p:=by
  funext p
  have hd:=congrArg (fun L:Base→L[ℝ] ℂ=>L v)
    (((hZ.differentiable (by simp) p).hasFDerivAt.const_smul c).fderiv)
  change fderiv ℝ (fun q=>c • Z q) p v=c • fderiv ℝ Z p v at hd
  change fderiv ℝ (fun q=>c • Z q) p v + _=_
  rw [hd]
  simp only [zrj,Complex.real_smul]
  ring
lemma Zkf {φ:Base→ ℝ} {Z:Base→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (τ c:ℝ) (w:List Base):
    zny τ φ w (fun p=>c • Z p)=fun p=>c • zny τ φ w Z p:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    simp only [zny,ih]
    exact Zkb (zCs hφ hZ τ w) φ τ c v
public def zu3 (H:zhq) (c:Fin 3→ ℝ):zhq:=
  fun j p=>c j • H j p
lemma Zfd {H:zhq} (hH: ∀ j,ContDiff ℝ ∞ (H j))
    (c:Fin 3→ ℝ): ∀ j,ContDiff ℝ ∞ (zu3 H c j):=
  fun j=>ContDiff.const_smul (c j) (hH j)
lemma Zka (G:Base→ Space) {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ) (c:Fin 3→ ℝ):
    zks G φ (zu3 H c) τ=
      zsS (zks G φ H τ) (fun j _=>(c j:ℂ)):=by
  funext i w a p
  refine Fin.cases ?_ (fun j=> ?_) i
  · exact (Zff (zks G φ H τ) (fun j _=>(c j:ℂ)) w a p).symm
  · rw [Zfg]
    change zny τ (φ j) (w.map cvV) (fun q=>c j • H j q a) p=_
    rw [Zkf (hφ j) (contDiff_pi.mp (hH j) a)]
    rfl
lemma Zqx (e:Expression) (G:Base→ Space)
    {φ:Fin 3→ Base→ ℝ} {H:zhq}
    (hφ: ∀ j,ContDiff ℝ ∞ (φ j)) (hH: ∀ j,ContDiff ℝ ∞ (H j))
    (τ:ℝ) (c:Fin 3→ ℝ) (i:Fin 3) (z:Base × ℝ):
    zfH e G φ (zu3 H c) τ i z=
      (c 0 * (if 1≤ i then c 1 else 1) * (if 2≤ i then c 2 else 1)) •
        zfH e G φ H τ i z:=by
  rw [zyR e G hφ (Zfd hH c),
    zyR e G hφ hH,Zka G hφ hH τ c]
  have h:=zWe (fun j=>e.ztc i j) G
    (zks G φ H τ) (fun j _=>(c j:ℂ)) z
  fin_cases i <;> simpa [Complex.real_smul] using h
lemma ZP6 (H:zhq) (C:Fin 3→ ℝ) (hC: ∀ j,C j≠ 0):
    zu3 (zu3 H (fun j=>(C j)⁻¹)) C=H:=by
  funext j p
  simp only [zu3,smul_smul,mul_inv_cancel₀ (hC j),one_smul]
end SR.JP.zeU
end
section
open scoped ContDiff
namespace SR.JP.zeU
open WE zbi
lemma zSL {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B P:ℝ) (hB:1≤ B) (hP:0≤ P):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
      (H:zhq) (s τ:ℝ) (C:Fin 3→ ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ (∀ j,0 < C j)→
      ContDiff ℝ ∞ G→ (∀ j,ContDiff ℝ ∞ (φ j))→ (∀ j,ContDiff ℝ ∞ (H j))→
      Set.MapsTo (lowJet G) U K→
      WB U s (m + e.order) B (lowJet G)→
      (∀ j,WB U s (m + e.order) (C j) (H j))→
      (∀ j v,WB U s (m + e.order) P
        (fun p=>fderiv ℝ (φ j) p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m
          (D * (C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)) /
            τ ^ (e.loss + 6)) (fun p=>zfH e G φ H τ i (p,t)):=by
  obtain ⟨D,hD,hb⟩:=ZoC hU hO hK hKO e he m B P hB hP
  refine ⟨D,hD,?_⟩
  intro G φ H s τ C hτ hs hτs hs1 hC hG hφ hH hGK hGb hHb hφb t ht i
  let V:=zu3 H (fun j=>(C j)⁻¹)
  have hV:=Zfd hH (fun j=>(C j)⁻¹)
  have hunit: ∀ j,WB U s (m + e.order) 1 (V j):=by
    intro j
    have h:=(hHb j).const_smul hU.uniqueDiffOn (hH j).contDiffOn (C j)⁻¹
    change WB U s (m + e.order) 1 (fun p=>(C j)⁻¹ • H j p)
    simpa only [abs_of_pos (inv_pos.mpr (hC j)),
      inv_mul_cancel₀ (ne_of_gt (hC j))] using h
  have hbound:=hb G φ V s τ hτ hs hτs hs1 hG hφ hV hGK hGb hunit hφb t ht i
  let W:ℝ:=C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)
  have hW:0 < W:=by
    have h₀:=hC 0
    have h₁:=hC 1
    have h₂:=hC 2
    dsimp only [W]
    split_ifs <;> positivity
  have heq:(fun p=>zfH e G φ H τ i (p,t))=
      (fun p=>W • zfH e G φ V τ i (p,t)):=by
    funext p
    have h:=Zqx e G hφ hV τ C i (p,t)
    rw [ZP6 H C (fun j=>ne_of_gt (hC j))] at h
    exact h
  rw [heq]
  have hsmooth:ContDiffOn ℝ ∞ (fun p=>zfH e G φ V τ i (p,t)) U:=by
    have h:=zzw hG (fun p hp=>hKO (hGK hp))
      (fun j w a=>(zH2 hG hφ hV τ j w a).contDiffOn)
      (e:=e.variations i) (e.zmr hO he i) t
    convert h using 1
    funext p
    exact zyR e G hφ hV τ i (p,t)
  have h:=hbound.const_smul hU.uniqueDiffOn hsmooth W
  convert h using 1
  rw [abs_of_pos hW]
  ring
end SR.JP.zeU
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE zbi zeU
variable {n:ℕ}
public def order (P:Fin n→ Expression):ℕ:=Finset.univ.sup (fun l=>(P l).order)
public def loss (P:Fin n→ Expression):ℕ:=Finset.univ.sup (fun l=>(P l).loss + 6)
public def conjugated (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:Fin 3→ Base→ ℝ) (H:zhq) (τ:ℝ) (i:Fin 3) (z:Base × ℝ):ℂ:=
  ∑ l,ε ^ (l.val + 1) • zfH (P l) G φ H τ i z
lemma zrB {U:Set Base} {O:Set LowJet} {e:Expression}
    (he:e.zam O) {G:Base→ Space} {φ:Fin 3→ Base→ ℝ} {H:zhq}
    (hG:ContDiff ℝ ∞ G) (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (hO:IsOpen O)
    (hQ:Set.MapsTo (lowJet G) U O) (τ:ℝ) (i:Fin 3) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>zfH e G φ H τ i (p,t)) U:=by
  have h:=zzw hG hQ
    (fun j w a=>(zH2 hG hφ hH τ j w a).contDiffOn)
    (e:=e.variations i) (e.zmr hO he i) t
  convert h using 1
  funext p
  exact zyR e G hφ hH τ i (p,t)
lemma zC2 {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B Q:ℝ) (hB:1≤ B) (hQ:0≤ Q):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
      (H:zhq) (s τ ε:ℝ) (C:Fin 3→ ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ (∀ j,0 < C j)→
      ContDiff ℝ ∞ G→ (∀ j,ContDiff ℝ ∞ (φ j))→ (∀ j,ContDiff ℝ ∞ (H j))→
      Set.MapsTo (lowJet G) U K→ WB U s (m + order P) B (lowJet G)→
      (∀ j,WB U s (m + order P) (C j) (H j))→
      (∀ j v,WB U s (m + order P) Q
        (fun p=>fderiv ℝ (φ j) p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m
          (D * ε * (C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)) /
            τ ^ loss P) (fun p=>conjugated P ε G φ H τ i (p,t)):=by
  classical
  have hex:=fun l=>zSL hU hO hK hKO (P l) (hP l) m B Q hB hQ
  choose D hD hb using hex
  refine ⟨∑ l,D l,Finset.sum_nonneg (fun l _=>hD l),?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGK hGb hHb hφb t ht i
  let W:=C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)
  have hW:0≤ W:=by
    have h₀:=(hC 0).le
    have h₁:=(hC 1).le
    have h₂:=(hC 2).le
    dsimp only [W]
    split_ifs <;> positivity
  have hval (l:Fin n):WB U s m (D l * ε * W / τ ^ loss P)
      (fun p=>ε ^ (l.val + 1) • zfH (P l) G φ H τ i (p,t)):=by
    have hl:(P l).order≤ order P:=Finset.le_sup (f:=fun k=>(P k).order) (Finset.mem_univ l)
    have hh:=hb l G φ H s τ C hτ hs hτs hs1 hC hG hφ hH hGK
      (hGb.zaH (Nat.add_le_add_left hl m))
      (fun j=>(hHb j).zaH (Nat.add_le_add_left hl m))
      (fun j v=>(hφb j v).zaH (Nat.add_le_add_left hl m)) t ht i
    have hsmooth:=zrB (hP l) hG hφ hH hO
      (fun p hp=>hKO (hGK hp)) τ i t
    have hh':WB U s m (D l * W / τ ^ loss P)
        (fun p=>zfH (P l) G φ H τ i (p,t)):=
      hh.mono_const (div_le_div_of_nonneg_left (mul_nonneg (hD l) hW) (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
          (Finset.le_sup (f:=fun k=>(P k).loss + 6) (Finset.mem_univ l))))
    have hscaled:=hh'.const_smul hU.uniqueDiffOn hsmooth (ε ^ (l.val + 1))
    apply hscaled.mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have heps:ε ^ (l.val + 1)≤ ε:=by
      simpa only [pow_one] using pow_le_pow_of_le_one hε hε1 (show 1≤ l.val + 1 by omega)
    calc
      _≤ ε * (D l * W / τ ^ loss P):=
        mul_le_mul_of_nonneg_right heps
          (div_nonneg (mul_nonneg (hD l) hW) (pow_nonneg hτ.le _))
      _=_:=by ring
  have hsum:=WB.finset_sum hU.uniqueDiffOn hs.le Finset.univ
    (fun l=>D l * ε * W / τ ^ loss P)
    (fun l p=>ε ^ (l.val + 1) • zfH (P l) G φ H τ i (p,t))
    (fun l _=>(zrB (hP l) hG hφ hH hO
      (fun p hp=>hKO (hGK hp)) τ i t).const_smul _) (fun l _=>hval l)
  simpa only [conjugated,← Finset.sum_div,← Finset.sum_mul,W] using hsum
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR.JP
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [SMulCommClass ℂ ℝ F]
public def ZaA (K:Compacts Base) (a:Base→ ℂ) (ha:ContDiff ℝ ∞ a):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) K where
  toFun H:=⟨fun p=>a p • H p,ha.smul H.contDiff,fun p hp=>by
    change a p • H p=0
    simp only [H.zero_on_compl hp,Pi.zero_apply,smul_zero]⟩
  map_add' H J:=by
    apply DFunLike.ext
    intro p
    exact smul_add (a p) (H p) (J p)
  map_smul' c H:=by
    apply DFunLike.ext
    intro p
    exact smul_comm (a p) c (H p)
lemma Xtn (K:Compacts Base) (a:Base→ ℂ) (ha:ContDiff ℝ ∞ a)
    (H:zah (F:=F) K) (p:Base):ZaA K a ha H p=a p • H p:=rfl
namespace zeU
lemma zFA (τ:ℝ) (φ:Base→ ℝ) (p:Base):
    phase τ (fun q=> -φ q) p=(phase τ φ p)⁻¹:=by
  simp only [phase,Complex.ofReal_neg,mul_neg,Complex.exp_neg]
public def phaseLM (K:Compacts Base) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ:ℝ):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) K:=
  ZaA K (phase τ φ) (zgP hφ τ)
public def zY2 (K:Compacts Base) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ:ℝ):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) K:=
  phaseLM K hφ.neg τ
lemma XpV (K:Compacts Base) {φ:Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (τ:ℝ) (H:zah (F:=F) K):
    zY2 K hφ τ (phaseLM K hφ τ H)=H:=by
  apply DFunLike.ext
  intro p
  change phase τ (fun q=> -φ q) p • (phase τ φ p • H p)=H p
  have hp:phase τ φ p≠ 0:=Complex.exp_ne_zero _
  rw [zFA,smul_smul,inv_mul_cancel₀ hp,one_smul]
end zeU
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
lemma ZWP {H K:Base→ Space}
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K) (p:Base):
    zeE (fun q=>H q + K q) p=zeE H p + zeE K p:=by
  funext i
  cases i with
  | inl i=>simp [zeE]
  | inr i=>exact jet_add hH hK (lowWord i.1) i.2 p
lemma ZWR {H:Base→ Space} (hH:ContDiff ℝ ∞ H)
    (c:ℝ) (p:Base):
    zeE (fun q=>c • H q) p=c • zeE H p:=by
  funext i
  cases i with
  | inl i=>simp [zeE]
  | inr i=>exact zui hH c (lowWord i.1) i.2 p
namespace Expression
lemma zHC (e:Expression) (G:Base→ Space) {H K:Base→ Space}
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K) (z:Base × ℝ):
    e.variation G (fun q=>H q + K q) z=e.variation G H z + e.variation G K z:=by
  induction e with
  | coeff c=>
    simp only [variation,ZWP hH hK]
    have hp:(zeE H z.1 + zeE K z.1,(0:ℝ))=
        (zeE H z.1,0) + (zeE K z.1,0):=by simp
    rw [hp,map_add]
  | atom w a e ih=>
    simp only [variation,jet_add hH hK,ih]
    ring
  | add e f ihe ihf=>
    simp only [variation,ihe,ihf]
    ring
lemma variation_smul (e:Expression) (G:Base→ Space) {H:Base→ Space}
    (hH:ContDiff ℝ ∞ H) (c:ℝ) (z:Base × ℝ):
    e.variation G (fun q=>c • H q) z=c * e.variation G H z:=by
  induction e with
  | coeff d=>
    simp only [variation,ZWR hH]
    have hp:(c • zeE H z.1,(0:ℝ))=c • (zeE H z.1,(0:ℝ)):=by simp
    rw [hp,map_smul]
    rfl
  | atom w a e ih=>
    simp only [variation,zui hH,ih]
    ring
  | add e f ihe ihf=>
    simp only [variation,ihe,ihf]
    ring
end Expression
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma ZhW {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (w:List A) (f:A→ E):
    tsupport (zcw w f) ⊆ tsupport f:=by
  induction w with
  | nil=>exact Set.Subset.rfl
  | cons v w ih=>exact (tsupport_fderiv_apply_subset ℝ v).trans ih
lemma zP5 (H:Base→ Space) (w:List (Fin 2)) (a:Fin 4):
    tsupport (jet H w a) ⊆ tsupport H:=
  (ZhW (w.map cvV) (fun p=>H p a)).trans
    (tsupport_comp_subset (g:=fun v:Space=>v a) rfl H)
lemma ZWS {H:Base→ Space} {p:Base} (hp:p ∉ tsupport H):
    zeE H p=0:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    change jet H (lowWord i.1) i.2 p=0
    exact image_eq_zero_of_notMem_tsupport (fun h=>hp (zP5 H (lowWord i.1) i.2 h))
namespace Expression
lemma zB0 (e:Expression) (G:Base→ Space) {H:Base→ Space}
    {p:Base} (hp:p ∉ tsupport H) (t:ℝ):e.variation G H (p,t)=0:=by
  induction e with
  | coeff c=>
    simp only [variation,ZWS hp]
    change fderiv ℝ c (lowJet G p,t) (0:LowJet × ℝ)=0
    exact map_zero _
  | atom w a e ih=>
    have hj:jet H w a p=0:=
      image_eq_zero_of_notMem_tsupport (fun h=>hp (zP5 H w a h))
    simp only [variation,hj,ih,zero_mul,mul_zero,add_zero]
  | add e f ihe ihf=>simp only [variation,ihe,ihf,add_zero]
lemma ZhX (e:Expression) (G H:Base→ Space) (t:ℝ):
    tsupport (fun p=>e.variation G H (p,t)) ⊆ tsupport H:=by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra h
  exact hp (e.zB0 G h t)
lemma Ziy {O:Set LowJet} (hO:IsOpen O) {U K:Set Base}
    (hU:IsOpen U) (hK:IsClosed K) (hKU:K ⊆ U) {e:Expression}
    (he:e.zam O) {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hQ:Set.MapsTo (lowJet G) U O) (hHsupp:tsupport H ⊆ K) (t:ℝ):
    ContDiff ℝ ∞ (fun p=>e.variation G H (p,t)):=by
  have hlocal:=(zra hO hG hH hQ he).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp=>⟨hp,Set.mem_univ t⟩)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp:p∈ U
  · exact (hlocal p hp).contDiffAt (hU.mem_nhds hp)
  · have hpk:p ∉ K:=fun hk=>hp (hKU hk)
    have heq:(fun q=>e.variation G H (q,t))=ᶠ[nhds p] (fun _=>0):=by
      filter_upwards [hK.isOpen_compl.mem_nhds hpk] with q hq
      exact e.zB0 G (fun hs=>hq (hHsupp hs)) t
    exact contDiffAt_const.congr_of_eventuallyEq heq
end Expression
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Expression
open WE
variable {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
public def zHB (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (t:ℝ):
    zah (F:=Space) K→ₗ[ℝ] zah (F:=ℝ) K where
  toFun H:=ContDiffMapSupportedIn.of_support_subset
    (e.Ziy hO hU K.isCompact.isClosed hKU he hG H.contDiff hQ H.tsupport_subset t)
    (subset_closure.trans ((e.ZhX G H t).trans H.tsupport_subset))
  map_add' H J:=by
    apply DFunLike.ext
    intro p
    exact e.zHC G H.contDiff J.contDiff (p,t)
  map_smul' c H:=by
    apply DFunLike.ext
    intro p
    exact e.variation_smul G H.contDiff c (p,t)
lemma XIu (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (t:ℝ)
    (H:zah (F:=Space) K) (p:Base):
    zHB hO hU he hG hQ K hKU t H p=e.variation G H (p,t):=rfl
lemma XIv {Q:Set LowJet} (hO:IsOpen O) (hU:IsOpen U)
    (hQcompact:IsCompact Q) (hQO:Q ⊆ O) (he:e.zam O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      WB U s (m + e.order) B (lowJet G)→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ H:zah (F:=Space) K,
        zal K s m
          (zHB hO hU he hG (fun _ hp=>hQO (hGQ hp)) K hKU t H)≤
        D / (s:ℝ) ^ (e.loss + e.order) * zal K s (m + e.order) H:=by
  obtain ⟨D,hD,hd⟩:=e.Zp5 hU hO hQcompact hQO he m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s hs hs1 hGb t ht H
  let C:=zal K s (m + e.order) H
  have hC:0≤ C:=apply_nonneg _ _
  have hHb:=(zdl s (m + e.order) H).zcr hU
  have hv:=hd G H s C hs hs1 hC hG H.contDiff hGQ hGb hHb t ht
  have hglobal:=hv.zeO hU
    ((e.ZhX G H t).trans (H.tsupport_subset.trans hKU)) (by positivity)
  have hresult:=zdL hs
    (show 0≤ D * C / (s:ℝ) ^ (e.loss + e.order) by positivity)
    (zHB hO hU he hG (fun _ hp=>hQO (hGQ hp)) K hKU t H) hglobal
  convert hresult using 1
  dsimp only [C]
  ring
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma zDT {A E F:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L:E→L[ℝ] F) {f:A→ E} (hf:ContDiff ℝ ∞ f) (w:List A):
    zcw w (L ∘ f)=L ∘ zcw w f:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    rw [zcw,ih]
    funext p
    have hs:=contDiffOn_univ.mp (znH isOpen_univ hf.contDiffOn w)
    exact congrArg (fun T:A→L[ℝ] F=>T v)
      ((L.hasFDerivAt.comp p (hs.differentiable (by simp) p).hasFDerivAt).fderiv)
public def zeo (H:Base→ Fin 4→ ℂ) (w:List (Fin 2)) (a:Fin 4):Base→ ℂ:=
  zcw (w.map cvV) (fun p=>H p a)
public def ze9 (H:Base→ Fin 4→ ℂ):Base→ Space:=fun p a=>(H p a).re
public def zzR (H:Base→ Fin 4→ ℂ):Base→ Space:=fun p a=>(H p a).im
lemma XBF {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (ze9 H):=by
  apply contDiff_pi.mpr
  intro a
  exact Complex.reCLM.contDiff.comp (contDiff_pi.mp hH a)
lemma XmC {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (zzR H):=by
  apply contDiff_pi.mpr
  intro a
  exact Complex.imCLM.contDiff.comp (contDiff_pi.mp hH a)
lemma zTr {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    (zeo H w a p).re=jet (ze9 H) w a p:=by
  exact (congrFun (zDT Complex.reCLM (contDiff_pi.mp hH a)
    (w.map cvV)) p).symm
lemma Zqe {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    (zeo H w a p).im=jet (zzR H) w a p:=by
  exact (congrFun (zDT Complex.imCLM (contDiff_pi.mp hH a)
    (w.map cvV)) p).symm
lemma zTq {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    zeo H w a p=(jet (ze9 H) w a p:ℂ) +
      Complex.I * (jet (zzR H) w a p:ℂ):=by
  rw [← zTr hH,← Zqe hH]
  exact Complex.ext (by simp) (by simp)
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open zbi
public def zoI (G:Base→ Space) (H:Base→ Fin 4→ ℂ):JetData:=
  Fin.cases (fun w a p=>(jet G w a p:ℂ))
    (fun j w a p=>if j=0 then zeo H w a p else 0)
lemma Zvq {ι:Type*} (l:List ι) (f:ι→ zbi)
    (G:Base→ Space) (J:JetData) (z:Base × ℝ):
    (sumList l f).zcq G J z=(l.map (fun i=>(f i).zcq G J z)).sum:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>simp only [sumList,zcq,List.map_cons,List.sum_cons,ih]
lemma Zvm (e:Expression) (G:Base→ Space)
    (H:Base→ Fin 4→ ℂ) (z:Base × ℝ):
    (zdS e).zcq G (zoI G H) z=(e.eval G z:ℂ):=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [zdS,zcq,zoI,Fin.cases_zero,
      ih,Expression.eval,Complex.ofReal_mul]
  | add e f ihe ihf=>simp only [zdS,zcq,ihe,ihf,Expression.eval,Complex.ofReal_add]
lemma Zqk (c:LowJet × ℝ→ ℝ) (G:Base→ Space)
    (H:Base→ Fin 4→ ℂ) (z:Base × ℝ):
    ((coeff c).differentiate 0).zcq G (zoI G H) z=
      ∑ i:Fin 7 × Fin 4,zeo H (lowWord i.1) i.2 z.1 *
        (zlf c i (lowJet G z.1,z.2):ℂ):=by
  simp only [differentiate,Zvq,zcq,zoI,
    Fin.cases_succ,↓reduceIte]
  exact Finset.sum_map_toList _ _
private lemma Zql {ι:Type*} [Fintype ι] (a b d:ι→ ℝ):
    (∑ i,((a i:ℂ) + Complex.I * (b i:ℂ)) * (d i:ℂ))=
      (∑ i,a i * d i:ℝ) + Complex.I * (∑ i,b i * d i:ℝ):=by
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Complex.ofReal_mul,← Complex.ofReal_sum]
lemma zTs (e:Expression) (G:Base→ Space)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (z:Base × ℝ):
    ((zdS e).differentiate 0).zcq G (zoI G H) z=
      (e.variation G (ze9 H) z:ℂ) +
        Complex.I * (e.variation G (zzR H) z:ℂ):=by
  induction e with
  | coeff c=>
    rw [zdS,Zqk]
    simp_rw [zTq hH]
    rw [Zql]
    rw [Expression.variation,Expression.variation,
      zI0,zI0]
    rfl
  | atom w a e ih=>
    simp only [zdS,differentiate,↓reduceIte,zcq,
      zoI,Fin.cases_zero,Fin.cases_succ,Zvm,ih,
      Expression.variation]
    rw [zTq hH]
    push_cast
    ring
  | add e f ihe ihf=>
    simp only [zdS,differentiate,zcq,ihe,ihf,Expression.variation,
      Complex.ofReal_add]
    ring
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR.JP
open zbi
public def ZNq:(Fin 4→ ℂ)→L[ℝ] Space:=
  ContinuousLinearMap.pi fun a=>Complex.reCLM.comp (ContinuousLinearMap.proj a)
public def ZAP:(Fin 4→ ℂ)→L[ℝ] Space:=
  ContinuousLinearMap.pi fun a=>Complex.imCLM.comp (ContinuousLinearMap.proj a)
namespace Expression
public def zJm {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=ℂ) K:=
  let R:=zHB hO hU he hG hQ K hKU t
  (ContDiffMapSupportedIn.postcompLM Complex.ofRealCLM).comp
      (R.comp (ContDiffMapSupportedIn.postcompLM ZNq)) +
    (ContDiffMapSupportedIn.postcompLM (Complex.I • Complex.ofRealCLM)).comp
      (R.comp (ContDiffMapSupportedIn.postcompLM ZAP))
lemma Zqj {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (t:ℝ)
    (H:zah (F:=Fin 4→ ℂ) K) (p:Base):
    zJm hO hU he hG hQ K hKU t H p=
      ((zdS e).differentiate 0).zcq G (zoI G H) (p,t):=by
  change (e.variation G (ze9 H) (p,t):ℂ) +
    Complex.I * (e.variation G (zzR H) (p,t):ℂ)=_
  exact (zTs e G H.contDiff (p,t)).symm
end Expression
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR.JP
open WE zbi zeU
lemma zz2 {A F:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w:List A):
    zcw w (fun _:A=>(0:F))=fun _=>0:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>simp [zcw,ih]
public def zjF (φ:Base→ ℝ):Fin 3→ Base→ ℝ:= ![φ,0,0]
public def zlz (H:Base→ Fin 4→ ℂ):zhq:= ![H,0,0]
lemma ZfL {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ):
    ∀ i,ContDiff ℝ ∞ (zjF φ i):=by
  intro i
  fin_cases i
  · exact hφ
  · exact contDiff_const
  · exact contDiff_const
lemma ZfK {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H):
    ∀ i,ContDiff ℝ ∞ (zlz H i):=by
  intro i
  fin_cases i
  · exact hH
  · exact contDiff_const
  · exact contDiff_const
lemma ZfO (G:Base→ Space) (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ:ℝ):
    zAy G (zjF φ) (zlz H) τ=
      zoI G (fun p=>phase τ φ p • H p):=by
  funext i w a p
  fin_cases i
  · rfl
  · rfl
  · change zcw (w.map cvV)
      (fun q=>phase τ (fun _=>0) q * (0:ℂ)) p=0
    simp only [mul_zero,zz2]
  · change zcw (w.map cvV)
      (fun q=>phase τ (fun _=>0) q * (0:ℂ)) p=0
    simp only [mul_zero,zz2]
namespace Expression
public def ztC {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {φ:Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (τ t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=ℂ) K:=
  (zY2 K hφ τ).comp
    ((zJm hO hU he hG hQ K hKU t).comp (phaseLM K hφ τ))
lemma zTA {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {φ:Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (τ t:ℝ) (H:zah (F:=Fin 4→ ℂ) K) (p:Base):
    ztC hO hU he hG hQ K hKU hφ τ t H p=
      zfH e G (zjF φ) (zlz H) τ 0 (p,t):=by
  change phase τ (fun q=> -φ q) p *
    zJm hO hU he hG hQ K hKU t (phaseLM K hφ τ H) p=_
  rw [Zqj,zFA]
  change (phase τ φ p)⁻¹ * ((zdS e).differentiate 0).zcq G
    (zoI G (fun q=>phase τ φ q • H q)) (p,t)=_
  rw [← ZfO]
  simp only [zfH,zqC,zjF,Matrix.cons_val_zero]
  simp only [show ¬ (1:Fin 3)≤ 0 by decide,show ¬ (2:Fin 3)≤ 0 by decide,
    ↓reduceIte,mul_one]
  rfl
end Expression
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE zbi zeU
lemma zGX {F:Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K:Compacts Base} (s:ℝ≥0) (m:ℕ)
    {f:zah (F:=F) K} (hf:zal K s m f=0):f=0:=by
  apply DFunLike.ext
  intro p
  have h:=(zdl s m f).norm_le (Set.mem_univ p)
  rw [hf] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
namespace Expression
lemma Xes {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQcompact:IsCompact Q) (hQO:Q ⊆ O)
    (e:Expression) (he:e.zam O) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (m:ℕ) (B P:ℝ) (hB:1≤ B) (hP:0≤ P):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      WB U s (m + e.order) B (lowJet G)→
      (∀ v,WB U s (m + e.order) P
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ H:zah (F:=Fin 4→ ℂ) K,
        zal K s m
          (ztC hO hU he hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ t H)≤
        D / τ ^ (e.loss + 6) * zal K s (m + e.order) H:=by
  obtain ⟨D,hD,hd⟩:=zSL hU hO hQcompact hQO e he m B P hB hP
  refine ⟨D,hD,?_⟩
  intro G φ hG hφ hGQ s τ hτ hs hτs hs1 hGb hφb t ht H
  let C:=zal K s (m + e.order) H
  have hC:0≤ C:=apply_nonneg _ _
  by_cases hC0:C=0
  · have hH0:H=0:=zGX s (m + e.order) hC0
    simp only [hH0,map_zero,mul_zero,le_refl]
  · have hCpos:0 < C:=lt_of_le_of_ne hC (Ne.symm hC0)
    have hCs: ∀ j:Fin 3,0 < (![C,1,1] j):=by
      intro j
      fin_cases j <;> simp [hCpos]
    have hHb: ∀ j,WB U s (m + e.order) (![C,1,1] j) (zlz H j):=by
      intro j
      fin_cases j
      · exact (zdl s (m + e.order) H).zcr hU
      · exact (zdF U s (m + e.order)).mono_const zero_le_one
      · exact (zdF U s (m + e.order)).mono_const zero_le_one
    have hΦb: ∀ j v,WB U s (m + e.order) P
        (fun p=>fderiv ℝ (zjF φ j) p (cvV v)):=by
      intro j v
      fin_cases j
      · exact hφb v
      · change WB U s (m + e.order) P
          (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
        simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
          (zdF U s (m + e.order) (F:=ℝ)).mono_const hP
      · change WB U s (m + e.order) P
          (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
        simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
          (zdF U s (m + e.order) (F:=ℝ)).mono_const hP
    have hv:=hd G (zjF φ) (zlz H) s τ ![C,1,1]
      hτ hs hτs hs1 hCs hG (ZfL hφ) (ZfK H.contDiff)
      hGQ hGb hHb hΦb t ht 0
    have hl:WB U s m (D * C / τ ^ (e.loss + 6))
        (ztC hO hU he hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ t H):=by
      apply (show WB U s m (D * C / τ ^ (e.loss + 6))
        (fun p=>zfH e G (zjF φ) (zlz H) τ 0 (p,t)) by
          simpa using hv).congr
      intro p _
      exact zTA hO hU he hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ t H p
    have hg:=hl.zeO hU
      ((ztC hO hU he hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ t H).tsupport_subset.trans hKU)
      (by positivity)
    have hn:=zdL hs (show 0≤ D * C / τ ^ (e.loss + 6) by positivity)
      (ztC hO hU he hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ t H) hg
    convert hn using 1
    dsimp only [C]
    ring
end Expression
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open WE zeU
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
public def zmC (hO:IsOpen O) (hU:IsOpen U) (P:Fin n→ Expression)
    (hP: ∀ l,(P l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=ℂ) K:=
  ∑ l,ε ^ (l.val + 1) •
    (P l).ztC hO hU (hP l) hG hQ K hKU hφ τ t
lemma zTy (hO:IsOpen O) (hU:IsOpen U) (P:Fin n→ Expression)
    (hP: ∀ l,(P l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε t:ℝ)
    (H:zah (F:=Fin 4→ ℂ) K) (p:Base):
    zmC hO hU P hP hG hQ K hKU hφ τ ε t H p=
      conjugated P ε G (zjF φ) (zlz H) τ 0 (p,t):=by
  simp only [zmC,LinearMap.sum_apply,LinearMap.smul_apply]
  have hsum:=congrArg (fun f:Base→ ℂ=>f p)
    (map_sum (FunLike.coeAddMonoidHom (zah (F:=ℂ) K) Base ℂ)
      (fun l:Fin n=>ε ^ (l.val + 1) •
        (P l).ztC hO hU (hP l) hG hQ K hKU hφ τ t H) Finset.univ)
  simp only [FunLike.coeAddMonoidHom_apply,Finset.sum_apply] at hsum
  rw [hsum]
  simp only [smul_apply,Expression.zTA,conjugated]
lemma Zqr {Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQcompact:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (m:ℕ) (B R:ℝ) (hB:1≤ B) (hR:0≤ R):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      WB U s (m + order P) B (lowJet G)→
      (∀ v,WB U s (m + order P) R
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ H:zah (F:=Fin 4→ ℂ) K,
        zal K s m
          (zmC hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H)≤
        D * ε / τ ^ loss P * zal K s (m + order P) H:=by
  obtain ⟨D,hD,hd⟩:=zC2 hU hO hQcompact hQO P hP m B R hB hR
  refine ⟨D,hD,?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb t ht H
  let C:=zal K s (m + order P) H
  have hC:0≤ C:=apply_nonneg _ _
  by_cases hC0:C=0
  · have hH0:H=0:=zGX s (m + order P) hC0
    simp only [hH0,map_zero,mul_zero,le_refl]
  · have hCpos:0 < C:=lt_of_le_of_ne hC (Ne.symm hC0)
    have hCs: ∀ j:Fin 3,0 < (![C,1,1] j):=by
      intro j
      fin_cases j <;> simp [hCpos]
    have hHb: ∀ j,WB U s (m + order P) (![C,1,1] j) (zlz H j):=by
      intro j
      fin_cases j
      · exact (zdl s (m + order P) H).zcr hU
      · exact (zdF U s (m + order P)).mono_const zero_le_one
      · exact (zdF U s (m + order P)).mono_const zero_le_one
    have hΦb: ∀ j v,WB U s (m + order P) R
        (fun p=>fderiv ℝ (zjF φ j) p (cvV v)):=by
      intro j v
      fin_cases j
      · exact hφb v
      · change WB U s (m + order P) R
          (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
        simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
          (zdF U s (m + order P) (F:=ℝ)).mono_const hR
      · change WB U s (m + order P) R
          (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
        simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
          (zdF U s (m + order P) (F:=ℝ)).mono_const hR
    have hv:=hd G (zjF φ) (zlz H) s τ ε ![C,1,1]
      hτ hs hτs hs1 hε hε1 hCs hG (ZfL hφ) (ZfK H.contDiff)
      hGQ hGb hHb hΦb t ht 0
    have hl:WB U s m (D * ε * C / τ ^ loss P)
        (zmC hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H):=by
      apply (show WB U s m (D * ε * C / τ ^ loss P)
        (fun p=>conjugated P ε G (zjF φ) (zlz H) τ 0 (p,t)) by
          simpa using hv).congr
      intro p _
      exact zTy hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H p
    have hg:=hl.zeO hU
      ((zmC hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H).tsupport_subset.trans hKU)
      (by positivity)
    have hn:=zdL hs
      (show 0≤ D * ε * C / τ ^ loss P by positivity)
      (zmC hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H) hg
    convert hn using 1
    dsimp only [C]
    ring
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open WE
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
public def zat (P:Fin 3→ Fin n→ Expression):ℕ:=Finset.univ.sup (fun i=>order (P i))
public def zaK (P:Fin 3→ Fin n→ Expression):ℕ:=Finset.univ.sup (fun i=>loss (P i))
public def zvj (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ i l,(P i l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K:=
  zHw K (fun i=>zmC hO hU (P i) (hP i) hG hQ K hKU hφ τ ε t)
lemma Zht {Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQcompact:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ i l,(P i l).zam O) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (m:ℕ) (B R:ℝ) (hB:1≤ B) (hR:0≤ R):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      WB U s (m + zat P) B (lowJet G)→
      (∀ v,WB U s (m + zat P) R
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ H:zah (F:=Fin 4→ ℂ) K,
        zal K s m
          (zvj hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H)≤
        D * ε / τ ^ zaK P * zal K s (m + zat P) H:=by
  classical
  have hex:=fun i=>Zqr hU hO hQcompact hQO (P i) (hP i) K hKU m B R hB hR
  choose D hD hd using hex
  refine ⟨∑ i,D i,Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb t ht H
  have hiOrder (i:Fin 3):order (P i)≤ zat P:=
    Finset.le_sup (f:=fun j=>order (P j)) (Finset.mem_univ i)
  have hiLoss (i:Fin 3):loss (P i)≤ zaK P:=
    Finset.le_sup (f:=fun j=>loss (P j)) (Finset.mem_univ i)
  calc
    _≤ ∑ i,zal K s m
        (zmC hO hU (P i) (hP i) hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H):=
      ZVu K _ hs m H
    _≤ ∑ i,D i * ε / τ ^ zaK P * zal K s (m + zat P) H:=by
      apply Finset.sum_le_sum
      intro i _
      have hv:=hd i G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1
        (hGb.zaH (Nat.add_le_add_left (hiOrder i) m))
        (fun v=>(hφb v).zaH (Nat.add_le_add_left (hiOrder i) m)) t ht H
      apply hv.trans
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (mul_nonneg (hD i) hε) (pow_pos hτ _)
          (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (hiLoss i))
      · exact zfq s (Nat.add_le_add_left (hiOrder i) m) H
      · exact apply_nonneg _ _
      · exact div_nonneg (mul_nonneg (hD i) hε) (pow_nonneg hτ.le _)
    _=_:=by rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE
public abbrev zqb:Base→ ℝ:=fun p=>p 0
lemma zmM:ContDiff ℝ ∞ zqb:=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℝ) 0).contDiff
lemma zXm (U:Set Base) (s:ℝ) (m:ℕ) (v:Fin 2):
    WB U s m 1 (fun p=>fderiv ℝ zqb p (cvV v)):=by
  have he:(fun p=>fderiv ℝ zqb p (cvV v))=
      fun _:Base=>cvV v 0:=by
    funext p
    exact congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV v))
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℝ) 0).fderiv
  rw [he]
  apply (zyi U s m (cvV v 0)).mono_const
  exact (norm_le_pi_norm (cvV v) 0).trans (zsq v)
public def zzf (G:Base→ Space):SM.Field 4:=
  fun p=>RM.complexify (G (pI.symm p))
lemma zDp {G:Base→ Space} (hG:ContDiff ℝ ∞ G):
    ContDiff ℝ ∞ (zzf G):=
  (RM.zlQ 4).contDiff.comp (hG.comp pI.symm.contDiff)
namespace Perturbation
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
public def zpY (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ i l,(P i l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (τ ε:ℝ):
    zah (F:=Fin 4→ ℂ) (K.map pI pI.continuous)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (K.map pI pI.continuous):=
  zx7 pI K
    (zvj hO hU P hP hG hQ K hKU zmM τ ε 0)
lemma ZrT {Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQcompact:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ i l,(P i l).zam O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (B:ℕ→ ℝ) (hB: ∀ m,1≤ B m):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧ ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ m,WB U s (m + zat P) (B m) (lowJet G))→
      ∀ m H,zal
        (K.map pI pI.continuous) s m
        (zpY hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU τ ε H)≤
      ε / τ ^ zaK P * D m * zal
        (K.map pI pI.continuous) s (m + zat P) H:=by
  have hex:=fun m=>Zht hU hO hQcompact hQO P hP K hKU m (B m) 1 (hB m) zero_le_one
  choose D hD hd using hex
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb m H
  have hlocal:=hd m G zqb hG zmM hGQ s τ ε hτ hs hτs hs1 hε hε1
    (hGb m) (zXm U s (m + zat P)) 0 (by simp)
  have htrans:=ZhU pI K
    (zvj hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU zmM τ ε 0)
    hs m (m + zat P) (D m * ε / τ ^ zaK P) hlocal H
  change zal _ s m
    (zx7 pI K _ H)≤ _
  convert htrans using 1
  ring
end Perturbation
end SR.JP
end
section
open scoped BigOperators
namespace SR.zch
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma ZAQ (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E) (j:ℕ):
    improve A S b z j - z= -∑ i∈ Finset.range j,S (residual A S b z i):=by
  induction j with
  | zero=>simp [improve]
  | succ j ih=>
    rw [Finset.sum_range_succ,neg_add]
    have h:=zYq A S b z j
    rw [← ih]
    rw [← h]
    abel
lemma ZAR (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (q:ℕ→ Seminorm ℝ E) (L:ℕ) (K C B:ℕ→ ℝ)
    {η:ℝ} (hη:0≤ η) (hK: ∀ m,0≤ K m) (hB: ∀ m,0≤ B m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hS: ∀ m f,q m (S f)≤ B m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ C m) (j m:ℕ):
    q m (improve A S b z j - z)≤
      ∑ i∈ Finset.range j,B m * η ^ i * zdi L K C i (m + L):=by
  rw [ZAQ,map_neg_eq_map]
  have hsum:q m (∑ i∈ Finset.range j,S (residual A S b z i))≤
      ∑ i∈ Finset.range j,q m (S (residual A S b z i)):=by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      exact (map_add_le_add _ _ _).trans (add_le_add ih le_rfl)
  apply hsum.trans
  apply Finset.sum_le_sum
  intro i _
  calc
    _≤ B m * p (m + L) (residual A S b z i):=hS m _
    _≤ B m * (η ^ i * zdi L K C i (m + L)):=
      mul_le_mul_of_nonneg_left (zBt A S b z p L K C hη hK hdef hinit i (m + L)) (hB m)
    _=_:=by ring
end SR.zch
end
section
open scoped BigOperators
namespace SR.zch
lemma zIl (L:ℕ) (K C:ℕ→ ℝ) (a:ℝ) (j m:ℕ):
    zdi L K (fun r=>a * C r) j m=a * zdi L K C j m:=by
  induction j generalizing m with
  | zero=>rfl
  | succ j ih=>rw [zdi,ih,zdi]; ring
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma ZeC (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (L:ℕ) (K C:ℕ→ ℝ) {η:ℝ}
    (hη:0≤ η) (hK: ∀ m,0≤ K m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ η * C m) (j m:ℕ):
    p m (residual A S b z j)≤ η ^ (j + 1) * zdi L K C j m:=by
  have hh:=zBt A S b z p L K (fun r=>η * C r) hη hK hdef hinit j m
  rw [zIl] at hh
  convert hh using 1
  rw [pow_succ]
  ring
lemma zYr (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (q:ℕ→ Seminorm ℝ E) (L:ℕ) (K C B:ℕ→ ℝ)
    {η:ℝ} (hη:0≤ η) (hη1:η≤ 1) (hK: ∀ m,0≤ K m)
    (hC: ∀ m,0≤ C m) (hB: ∀ m,0≤ B m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hS: ∀ m f,q m (S f)≤ B m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ η * C m) (j m:ℕ):
    q m (improve A S b z j - z)≤
      η * ∑ i∈ Finset.range j,B m * zdi L K C i (m + L):=by
  have hh:=ZAR A S b z p q L K (fun r=>η * C r) B
    hη hK hB hdef hS hinit j m
  apply hh.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [zIl]
  calc
    _=η * (B m * zdi L K C i (m + L)) * η ^ i:=by ring
    _≤ η * (B m * zdi L K C i (m + L)) * 1:=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hη hη1)
        (mul_nonneg hη (mul_nonneg (hB m) (zoy hK hC i (m + L))))
    _=_:=mul_one _
end SR.zch
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet} {G:Base→ Space}
public abbrev zad (K:Compacts Base):Compacts SM.Base:=
  K.map pI pI.continuous
lemma Zau (K:Compacts Base) (hKU:(K:Set Base) ⊆ U):
    (zad K:Set SM.Base) ⊆ pI '' U:=by
  rintro p ⟨x,hx,rfl⟩
  exact ⟨x,hKU hx,rfl⟩
lemma XyI
    (hU:IsOpen U) (hO:IsOpen O) (hQcompact:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ i l,(P i l).zam O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (hG:ContDiff ℝ ∞ G) (hGQ:Set.MapsTo (lowJet G) U Q)
    (hM:SM.zbD (zzf G) (pI '' U))
    {s:ℝ≥0} {τ ε:ℝ} (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s)
    (hs1:s≤ 1) (hε:0≤ ε) (hε1:ε≤ 1)
    (B C:ℕ→ ℝ) (hB: ∀ m,1≤ B m) (hC: ∀ m,0≤ C m)
    (hGb: ∀ m,WB U s (m + zat P) (B m) (lowJet G))
    (hc: ∀ m,SM.zbX (zzf G)
      (pI '' U) s (m + 1) (C m)):
    let R:=zpY hO hU P hP hG
      (fun _ hp=>hQO (hGQ hp)) K hKU τ ε
    let A:=(SM.zgl τ (zDp hG) (zad K)).restrictScalars ℝ + R
    let S:=(SM.zhw τ (zDp hG) hM
      (zad K) (Zau K hKU) 0).restrictScalars ℝ
    let η:=τ / s + ε / τ ^ zaK P
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧
      let κ:=fun m=>max (SM.zcO m (C m))
        (D m * SM.zb7 4 (m + zat P) (C (m + zat P)))
      ∀ (f:zah (F:=Fin 3→ ℂ) (zad K)) (q m:ℕ),
        zal (zad K) s m
          (A (zch.improve A S f (S f) q) - f)≤
        η ^ (q + 1) * zch.zdi (zat P + 1) κ
          (fun r=>κ r * zal (zad K) s (r + (zat P + 1)) f) q m:=by
  obtain ⟨D,hD,hd⟩:=ZrT hU hO hQcompact hQO P hP K hKU B hB
  dsimp only
  refine ⟨D,hD,?_⟩
  intro f q m
  let R:=zpY hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU τ ε
  have hR:=hd G hG hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb
  have hdef:=SM.zAE τ (zDp hG) hM
    (zad K) (Zau K hKU) hτ hs hτs hs1 hε C D hC hD hc R hR
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  apply zch.ZeC _ _ f _
    (fun r=>zal (zad K) s r) _ _ _ hη
  · intro r
    exact (SM.zhv _ (hC r)).trans (le_max_left _ _)
  · exact hdef
  · intro r
    simpa only [zch.defect,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.id_apply,R,mul_assoc] using hdef r f
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZBp (τ:ℝ) (G V:Field n) (f:Tensor):
    tsupport (zeu τ G V f) ⊆ tsupport V ∪ tsupport f:=
  zMt τ G V f 0
public def ze0 (τ:ℝ) (h:zbD G U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (V:zah (F:=Ambient n) K)
    (f:zah (F:=Fin 3→ ℂ) K):zah (F:=Ambient n) K:=
  let hs:=(ZBp τ G V f).trans (Set.union_subset V.tsupport_subset f.tsupport_subset)
  ContDiffMapSupportedIn.of_support_subset
    (zoM h.isOpen (hs.trans hKU)
      (zJz τ h V.contDiff.contDiffOn f.contDiff.contDiffOn))
    (subset_closure.trans hs)
lemma XoD (τ:ℝ) (h:zbD G U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (V:zah (F:=Ambient n) K)
    (f:zah (F:=Fin 3→ ℂ) K) (p:Base):
    ze0 τ h K hKU V f p=zeu τ G V f p:=rfl
lemma ZBr (τ:ℝ) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zbX G U s (m + 1) B)
    (V:zah (F:=Ambient n) K):
    zal K s m (ze0 τ h K hKU V 0)≤
      zb7 n m B * zal K s (m + 1) V:=by
  let C:=zal K s (m + 1) V
  have hC:0≤ C:=apply_nonneg _ _
  have hv:=zCa hτ h hs hτs hs1 hB hC hc
    (f:=fun _=>0) contDiffOn_const V.contDiff.contDiffOn
    ((zdF U s (m + 1)).mono_const hC)
    ((zdl s (m + 1) V).zcr h.isOpen)
  have hglobal:SR.WE.WB Set.univ s m (zb7 n m B * C)
      (ze0 τ h K hKU V 0):=
    hv.zeO h.isOpen ((ze0 τ h K hKU V 0).tsupport_subset.trans hKU)
      (mul_nonneg (zh2 _ _ hB) hC)
  exact zdL hs
    (mul_nonneg (zh2 _ _ hB) hC) _ hglobal
lemma ZBs (τ:ℝ) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zbX G U s (m + 1) B)
    (V:zah (F:=Ambient n) K):
    zal K s m (ze0 τ h K hKU V 0 - V)≤
      zgE n m B * (τ / s) * zal K s (m + 1) V:=by
  let C:=zal K s (m + 1) V
  have hC:0≤ C:=apply_nonneg _ _
  have hv:=ZiY hτ h hs hs1 hB hC hc V.contDiff.contDiffOn
    ((zdl s (m + 1) V).zcr h.isOpen)
  have hn:0≤ zgE n m B * (τ / s) * C:=
    mul_nonneg (mul_nonneg (znx _ _ hB) (div_nonneg hτ.le hs.le)) hC
  have hl:WB U s m (zgE n m B * (τ / s) * C)
      (ze0 τ h K hKU V 0 - V):=hv
  have hg:=hl.zeO h.isOpen ((ze0 τ h K hKU V 0 - V).tsupport_subset.trans hKU) hn
  exact zdL hs hn _ hg
lemma ZBt (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zpB G U s (m + 1) B)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0):
    zal K s m (zgl τ hG K (ze0 τ h K hKU V 0))≤
      zck n m B * (τ / s) * zal K s (m + 1) V:=by
  let C:=zal K s (m + 1) V
  have hC:0≤ C:=apply_nonneg _ _
  have hv:=zCc hτ hG h hs hs1 hB hC
    (f:=fun _=>0) contDiffOn_const V.contDiff.contDiffOn hX hY hV 0 m hc
    ((zdF U s (m + 1)).mono_const hC)
    ((zdl s (m + 1) V).zcr h.isOpen)
  have hn:0≤ zck n m B * (τ / s) * C:=
    mul_nonneg (mul_nonneg (zf7 _ _ hB) (div_nonneg hτ.le hs.le)) hC
  have hl:WB U s m (zck n m B * (τ / s) * C)
      (zgl τ hG K (ze0 τ h K hKU V 0)):=by
    change WB U s m (zck n m B * (τ / s) * C)
      (zfj τ G (zeu τ G V (fun _=>0)))
    simp only [Nat.add_zero,zero_add,pow_one,zbR] at hv
    change WB U s m (zck n m B * (τ / s) * C)
      (fun p=>zfj τ G (zeu τ G V (fun _=>0)) p - (0:Fin 3→ ℂ)) at hv
    simpa only [sub_zero] using hv
  have hg:=hl.zeO h.isOpen
    ((zgl τ hG K (ze0 τ h K hKU V 0)).tsupport_subset.trans hKU) hn
  exact zdL hs hn _ hg
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
public def zkP (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (V:zah (F:=Ambient n) K) (q:ℕ):zah (F:=Ambient n) K:=
  zch.improve ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) 0 (ze0 τ h K hKU V 0) q
lemma ZbS (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ x∈ U,zaa dx G x ⬝ᵥ V x=0)
    (hY: ∀ x∈ U,zaa dy G x ⬝ᵥ V x=0)
    (hV: ∀ x∈ U,zbQ G x ⬝ᵥ V x=0) (m:ℕ):
    zal K s m
      (((zgl τ hG K).restrictScalars ℝ + R) (ze0 τ h K hKU V 0))≤
      (τ / s + ε / τ ^ p) *
        max (zck n m (B m)) (D m * zb7 n (m + L) (B (m + L))) *
        zal K s (m + (L + 1)) V:=by
  have h0:=ZBt τ hG h K hKU hτ hs hs1 (hB m) m
    (hc m).tozpB V hX hY hV
  have h1:=hR m (ze0 τ h K hKU V 0)
  have hS:=ZBr τ h K hKU hτ hs hτs hs1 (hB (m + L))
    (m + L) (hc (m + L)) V
  have hnon:0≤ ε / τ ^ p * D m:=mul_nonneg (div_nonneg hε (pow_nonneg hτ.le _)) (hD m)
  have h1':=h1.trans (mul_le_mul_of_nonneg_left hS hnon)
  have h0':=h0.trans (mul_le_mul_of_nonneg_left
    (zfq s (show m + 1≤ m + (L + 1) by omega) V)
    (mul_nonneg (zf7 _ _ (hB m)) (div_nonneg hτ.le hs.le)))
  change zal K s m
    (zgl τ hG K (ze0 τ h K hKU V 0) + R (ze0 τ h K hKU V 0))≤ _
  calc
    _≤ zal K s m (zgl τ hG K (ze0 τ h K hKU V 0)) +
        zal K s m (R (ze0 τ h K hKU V 0)):=map_add_le_add _ _ _
    _≤ zck n m (B m) * (τ / s) * zal K s (m + (L + 1)) V +
        (ε / τ ^ p * D m) * (zb7 n (m + L) (B (m + L)) *
          zal K s (m + L + 1) V):=add_le_add h0' h1'
    _≤ (τ / s) * max (zck n m (B m)) (D m * zb7 n (m + L) (B (m + L))) *
          zal K s (m + (L + 1)) V +
        (ε / τ ^ p) * max (zck n m (B m)) (D m * zb7 n (m + L) (B (m + L))) *
          zal K s (m + (L + 1)) V:=by
      rw [Nat.add_assoc]
      apply add_le_add
      · rw [mul_comm (zck n m (B m)) (τ / s)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hτ.le hs.le)) (apply_nonneg (zal K s (m + (L + 1))) V)
      · rw [mul_assoc,← mul_assoc (D m),mul_assoc (ε / τ ^ p)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg (zal K s (m + (L + 1))) V))
          (div_nonneg hε (pow_nonneg hτ.le _))
    _=_:=by ring
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZH9 (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ x∈ U,zaa dx G x ⬝ᵥ V x=0)
    (hY: ∀ x∈ U,zaa dy G x ⬝ᵥ V x=0)
    (hV: ∀ x∈ U,zbQ G x ⬝ᵥ V x=0) (q m:ℕ):
    let η:=τ / s + ε / τ ^ p
    let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    let C:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))) *
      zal K s (r + (L + 1)) V
    zal K s m
      (((zgl τ hG K).restrictScalars ℝ + R) (zkP τ hG h K hKU R V q))≤
      η ^ (q + 1) * zch.zdi (L + 1) κ C q m:=by
  dsimp only
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hdef:=zAE τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hinit:=ZbS τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR V hX hY hV
  have hh:=zch.ZeC
    ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) 0
    (ze0 τ h K hKU V 0) (fun r=>zal K s r) (L + 1)
    (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
    (fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))) *
      zal K s (r + (L + 1)) V)
    hη (fun r=>(zhv _ (hB r)).trans (le_max_left _ _)) hdef
    (fun r=>by simpa only [sub_zero,mul_assoc] using hinit r) q m
  simpa only [zch.residual,sub_zero,zkP] using hh
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZH8 (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ x∈ U,zaa dx G x ⬝ᵥ V x=0)
    (hY: ∀ x∈ U,zaa dy G x ⬝ᵥ V x=0)
    (hV: ∀ x∈ U,zbQ G x ⬝ᵥ V x=0) (q m:ℕ):
    let η:=τ / s + ε / τ ^ p
    let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    let C:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))) *
      zal K s (r + (L + 1)) V
    zal K s m (zkP τ hG h K hKU R V q - V)≤
      η * ((∑ i∈ Finset.range q,zb7 n m (B m) *
        zch.zdi (L + 1) κ C i (m + (L + 1))) +
        zgE n m (B m) * zal K s (m + (L + 1)) V):=by
  let η:=τ / s + ε / τ ^ p
  let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
  let C:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))) *
    zal K s (r + (L + 1)) V
  have hη:0≤ η:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ: ∀ r,0≤ κ r:=fun r=>(zhv _ (hB r)).trans (le_max_left _ _)
  have hC: ∀ r,0≤ C r:=fun r=>mul_nonneg
    ((zf7 _ _ (hB r)).trans (le_max_left _ _)) (apply_nonneg _ _)
  have hdef:=zAE τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hinit:=ZbS τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR V hX hY hV
  have hS: ∀ r f,zal K s r (zhw τ hG h K hKU 0 f)≤
      zb7 n r (B r) * zal K s (r + (L + 1)) f:=by
    intro r f
    apply (zLf τ hG h K hKU hτ hs hτs hs1 (hB r) r (hc r) f).trans
    exact mul_le_mul_of_nonneg_left (zfq s (by omega) f)
      (zh2 _ _ (hB r))
  have hfinite:=zch.zYr
    ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) 0 (ze0 τ h K hKU V 0)
    (fun r=>zal K s r) (fun r=>zal K s r)
    (L + 1) κ C (fun r=>zb7 n r (B r)) hη hsmall hκ hC
    (fun r=>zh2 _ _ (hB r)) hdef hS
    (fun r=>by simpa only [sub_zero,C,η,mul_assoc] using hinit r) q m
  have hseed:=ZBs τ h K hKU hτ hs hs1 (hB m) m (hc m) V
  have hseed':zal K s m (ze0 τ h K hKU V 0 - V)≤
      η * (zgE n m (B m) * zal K s (m + (L + 1)) V):=by
    apply hseed.trans
    have hle:τ / s≤ η:=le_add_of_nonneg_right (div_nonneg hε (pow_nonneg hτ.le _))
    calc
      _≤ zgE n m (B m) * η * zal K s (m + 1) V:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
          (znx _ _ (hB m))) (apply_nonneg _ _)
      _≤ zgE n m (B m) * η * zal K s (m + (L + 1)) V:=
        mul_le_mul_of_nonneg_left (zfq s (by omega) V)
          (mul_nonneg (znx _ _ (hB m)) hη)
      _=_:=by ring
  change zal K s m (zkP τ hG h K hKU R V q - V)≤ _
  have heq:zkP τ hG h K hKU R V q - V=
      (zkP τ hG h K hKU R V q - ze0 τ h K hKU V 0) +
        (ze0 τ h K hKU V 0 - V):=by abel
  rw [heq]
  calc
    _≤ zal K s m (zkP τ hG h K hKU R V q - ze0 τ h K hKU V 0) +
        zal K s m (ze0 τ h K hKU V 0 - V):=map_add_le_add _ _ _
    _≤ _:=(add_le_add hfinite hseed').trans_eq (by ring)
end SR.SM
end
section
namespace SR.zch
lemma zIm (L:ℕ) (K C f:ℕ→ ℝ) (j m:ℕ):
    zdi L K (fun r=>C r * f (r + L)) j m=
      zdi L K C j m * f (m + (j + 1) * L):=by
  induction j generalizing m with
  | zero=>simp only [zdi,zero_add,one_mul]
  | succ j ih=>
    rw [zdi,ih,zdi]
    have he:m + L + (j + 1) * L=m + (j + 1 + 1) * L:=by ring
    rw [he,mul_assoc]
end SR.zch
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.SM
open JP WE
lemma zW9 {n:ℕ} (K:Compacts Base) (s:ℝ≥0) (L q m:ℕ)
    (B κ γ:ℕ→ ℝ) (hB: ∀ r,0≤ B r) (hκ: ∀ r,0≤ κ r) (hγ: ∀ r,0≤ γ r)
    (V:zah (F:=Ambient n) K):
    (∑ i∈ Finset.range q,B m * zch.zdi L κ
      (fun r=>γ r * zal K s (r + L) V) i (m + L))≤
    (∑ i∈ Finset.range q,B m * zch.zdi L κ γ i (m + L)) *
      zal K s (m + (q + 1) * L) V:=by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [zch.zIm L κ γ
    (fun r=>zal K s r V),← mul_assoc]
  apply mul_le_mul_of_nonneg_left
  · apply zfq s _ V
    have hi':=Finset.mem_range.mp hi
    have hmul:=Nat.mul_le_mul_right L (show i + 2≤ q + 1 by omega)
    convert Nat.add_le_add_left hmul m using 1
    ring
  · exact mul_nonneg (hB m) (zch.zoy hκ hγ i (m + L))
lemma ZbN (τ:ℝ) {n:ℕ} {G:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ x∈ U,zaa dx G x ⬝ᵥ V x=0)
    (hY: ∀ x∈ U,zaa dy G x ⬝ᵥ V x=0)
    (hV: ∀ x∈ U,zbQ G x ⬝ᵥ V x=0) (q m:ℕ):
    let η:=τ / s + ε / τ ^ p
    let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    let γ:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    zal K s m (zkP τ hG h K hKU R V q - V)≤
      η * ((∑ i∈ Finset.range q,zb7 n m (B m) *
        zch.zdi (L + 1) κ γ i (m + (L + 1))) + zgE n m (B m)) *
        zal K s (m + (q + 1) * (L + 1)) V:=by
  dsimp only
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  apply (ZH8 τ hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR V hX hY hV q m).trans
  have hsum:=zW9 K s (L + 1) q m
    (fun r=>zb7 n r (B r))
    (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
    (fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))))
    (fun r=>zh2 _ _ (hB r))
    (fun r=>(zhv _ (hB r)).trans (le_max_left _ _))
    (fun r=>(zf7 _ _ (hB r)).trans (le_max_left _ _)) V
  have hseed:=mul_le_mul_of_nonneg_left
    (zfq s (show m + (L + 1)≤ m + (q + 1) * (L + 1) by
      have hh:=Nat.mul_le_mul_right (L + 1) (show 1≤ q + 1 by omega)
      omega) V) (znx n m (hB m))
  calc
    _≤ (τ / s + ε / τ ^ p) * (_ * zal K s (m + (q + 1) * (L + 1)) V +
        zgE n m (B m) * zal K s (m + (q + 1) * (L + 1)) V):=
      mul_le_mul_of_nonneg_left (add_le_add hsum hseed) hη
    _=_:=by ring
end SR.SM
end
section
namespace SR.zch
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
public def zEx (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E):ℕ→ E→ₗ[ℝ] E
  | 0=>LinearMap.id
  | j + 1=>(LinearMap.id - S.comp A).comp (zEx A S j)
lemma ZAO (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (j:ℕ) (z:E):
    zEx A S j z=improve A S 0 z j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    simp only [zEx,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,ih,improve,sub_zero]
end SR.zch
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR.SM
open JP
variable {n:ℕ} {G:Field n} {U:Set Base}
public def ZBq (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U):
    zah (F:=Ambient n) K→ₗ[ℂ] zah (F:=Ambient n) K where
  toFun V:=ze0 τ h K hKU V 0
  map_add' V W:=by
    apply DFunLike.ext
    intro p
    by_cases hp:p∈ U
    · have hh:=zMs τ hG h (V.contDiff.add W.contDiff).contDiffOn W.contDiff.contDiffOn
        (f:=fun _=>0) (g:=fun _=>0) contDiffOn_const contDiffOn_const 0 hp
      change zeu τ G (fun x=>V x + W x) (fun _=>0) p=
        zeu τ G V (fun _=>0) p + zeu τ G W (fun _=>0) p
      simp only [zbR,add_sub_cancel_right,sub_self] at hh
      exact sub_eq_iff_eq_add.mp hh.symm
    · have hk:p ∉ (K:Set Base):=fun hk=>hp (hKU hk)
      change ze0 τ h K hKU (V + W) 0 p=
        ze0 τ h K hKU V 0 p + ze0 τ h K hKU W 0 p
      rw [(ze0 τ h K hKU (V + W) 0).zero_on_compl hk,
        (ze0 τ h K hKU V 0).zero_on_compl hk,
        (ze0 τ h K hKU W 0).zero_on_compl hk]
      simp only [Pi.zero_apply,zero_add]
  map_smul' c V:=by
    apply DFunLike.ext
    intro p
    by_cases hp:p∈ U
    · have hh:=zMr τ c hG h V.contDiff.contDiffOn
        (f:=fun _=>0) contDiffOn_const 0 hp
      change zeu τ G (fun x=>c • V x) (fun _=>0) p=
        c • zeu τ G V (fun _=>0) p
      simpa only [zbR,smul_zero] using hh
    · have hk:p ∉ (K:Set Base):=fun hk=>hp (hKU hk)
      change ze0 τ h K hKU (c • V) 0 p=c • ze0 τ h K hKU V 0 p
      rw [(ze0 τ h K hKU (c • V) 0).zero_on_compl hk,
        (ze0 τ h K hKU V 0).zero_on_compl hk]
      simp only [Pi.zero_apply,smul_zero]
public def zfL (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ):zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K:=
  (zch.zEx ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) q).comp
    ((ZBq τ hG h K hKU).restrictScalars ℝ)
lemma zFq (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (V:zah (F:=Ambient n) K):
    zfL τ hG h K hKU R q V=zkP τ hG h K hKU R V q:=by
  exact zch.ZAO _ _ q _
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.SM
open JP WE
public def zmN (n L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ):ℝ:=
  (∑ i∈ Finset.range q,zb7 n m (B m) *
    zch.zdi (L + 1)
      (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
      (fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))))
      i (m + (L + 1))) + zgE n m (B m)
lemma zzK (n L:ℕ) (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (q m:ℕ):
    0≤ zmN n L B D q m:=by
  apply add_nonneg _ (znx _ _ (hB m))
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (zh2 _ _ (hB m))
  exact zch.zoy
    (fun r=>(zhv _ (hB r)).trans (le_max_left _ _))
    (fun r=>(zf7 _ _ (hB r)).trans (le_max_left _ _)) _ _
lemma zXD {n:ℕ} {G:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε τ:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (V:zah (F:=Ambient n) K) (hV:zgA G U V):
    zal K s m (zfL τ hG h K hKU R q V - V)≤
      (τ / s + ε / τ ^ p) * zmN n L B D q m *
        zal K s (m + (q + 1) * (L + 1)) V:=by
  rw [zFq]
  exact ZbN τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR V hV.perpX hV.perpY hV.perpSecond q m
lemma zXF {n:ℕ} {G:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε τ:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (V:zah (F:=Ambient n) K) (hV:zgA G U V):
    zal K s m (zfL τ hG h K hKU R q V)≤
      (1 + zmN n L B D q m) *
        zal K s (m + (q + 1) * (L + 1)) V:=by
  have hh:=zXD hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m V hV
  have hn:0≤ zmN n L B D q m *
      zal K s (m + (q + 1) * (L + 1)) V:=
    mul_nonneg (zzK n L B D hB q m) (apply_nonneg _ _)
  have he:zal K s m (zfL τ hG h K hKU R q V - V)≤
      zmN n L B D q m * zal K s (m + (q + 1) * (L + 1)) V:=by
    apply hh.trans
    simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right hsmall hn
  have hmono:=zfq s
    (show m≤ m + (q + 1) * (L + 1) by omega) V
  calc
    _=zal K s m ((zfL τ hG h K hKU R q V - V) + V):=by
      rw [sub_add_cancel]
    _≤ zal K s m (zfL τ hG h K hKU R q V - V) +
        zal K s m V:=map_add_le_add _ _ _
    _≤ zmN n L B D q m * zal K s (m + (q + 1) * (L + 1)) V +
        zal K s (m + (q + 1) * (L + 1)) V:=add_le_add he hmono
    _=_:=by ring
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZH6 (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z) (q m:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ (V:zah (F:=Ambient n) K),
      zgA G U V→
      zal K s m (zfL τ hG h K hKU R q V - V)≤
        (τ / s + ε / τ ^ p) * C * zal K s (m + (q + 1) * (L + 1)) V∧
      zal K s m (zfL τ hG h K hKU R q V)≤
        (1 + C) * zal K s (m + (q + 1) * (L + 1)) V:=by
  let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
  let γ:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L)))
  let C:=(∑ i∈ Finset.range q,zb7 n m (B m) *
    zch.zdi (L + 1) κ γ i (m + (L + 1))) + zgE n m (B m)
  have hκ: ∀ r,0≤ κ r:=fun r=>(zhv _ (hB r)).trans (le_max_left _ _)
  have hγ: ∀ r,0≤ γ r:=fun r=>(zf7 _ _ (hB r)).trans (le_max_left _ _)
  have hC:0≤ C:=add_nonneg (Finset.sum_nonneg fun i _=>
    mul_nonneg (zh2 n m (hB m))
      (zch.zoy hκ hγ i (m + (L + 1))))
    (znx n m (hB m))
  refine ⟨C,hC,?_⟩
  intro V hV
  have he:=ZbN τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR V hV.perpX hV.perpY hV.perpSecond q m
  change zal K s m (zkP τ hG h K hKU R V q - V)≤
    (τ / s + ε / τ ^ p) * C * zal K s (m + (q + 1) * (L + 1)) V at he
  rw [← zFq] at he
  refine ⟨he,?_⟩
  have hn:0≤ C * zal K s (m + (q + 1) * (L + 1)) V:=
    mul_nonneg hC (apply_nonneg _ _)
  have hmono:=zfq s
    (show m≤ m + (q + 1) * (L + 1) by omega) V
  have he':zal K s m (zfL τ hG h K hKU R q V - V)≤
      C * zal K s (m + (q + 1) * (L + 1)) V:=by
    apply he.trans
    simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right hsmall hn
  calc
    _=zal K s m ((zfL τ hG h K hKU R q V - V) + V):=by
      rw [sub_add_cancel]
    _≤ zal K s m (zfL τ hG h K hKU R q V - V) +
        zal K s m V:=map_add_le_add _ _ _
    _≤ C * zal K s (m + (q + 1) * (L + 1)) V +
        zal K s (m + (q + 1) * (L + 1)) V:=add_le_add he' hmono
    _=_:=by ring
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR.SM
open JP
variable {n:ℕ} {K:Compacts Base}
public def zfx (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w p:Base):ℝ:=
  zav.zca (zcv τ (T V) v p) (zcv τ (T W) w p) -
    zav.zca (zfm τ V v p) (zfm τ W w p)
lemma ZQC (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W Z:zah (F:=Ambient n) K) (v w p:Base):
    zfx τ T (V - W) Z v w p=
      zfx τ T V Z v w p - zfx τ T W Z v w p:=by
  have he:((T (V - W)):Field n)=fun x=>T V x - T W x:=by
    rw [map_sub]
    rfl
  simp only [zfx,he]
  change zav.zca (zcv τ (fun x=>T V x - T W x) v p)
      (zcv τ (T Z) w p) -
      zav.zca (zfm τ (fun x=>V x - W x) v p) (zfm τ Z w p)=_
  rw [zLx τ ((T V).contDiff.differentiable (by simp) p)
    ((T W).contDiff.differentiable (by simp) p),zEK,
    zav.zCf,zav.zCf]
  ring
lemma ZQD (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W Z:zah (F:=Ambient n) K) (v w p:Base):
    zfx τ T Z (V - W) v w p=
      zfx τ T Z V v w p - zfx τ T Z W v w p:=by
  have he:((T (V - W)):Field n)=fun x=>T V x - T W x:=by
    rw [map_sub]
    rfl
  simp only [zfx,he]
  change zav.zca (zcv τ (T Z) v p)
      (zcv τ (fun x=>T V x - T W x) w p) -
      zav.zca (zfm τ Z v p) (zfm τ (fun x=>V x - W x) w p)=_
  rw [zLx τ ((T V).contDiff.differentiable (by simp) p)
    ((T W).contDiff.differentiable (by simp) p),zEK,
    zav.zCg,zav.zCg]
  ring
lemma Zfw (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w p:Base):
    zfx τ T V V v w p - zfx τ T W W v w p=
      zfx τ T (V - W) V v w p + zfx τ T W (V - W) v w p:=by
  rw [ZQC,ZQD]
  ring
lemma zni (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w:Base):
    ContDiff ℝ ∞ (zfx τ T V W v w):=by
  apply contDiffOn_univ.mp
  exact (zav.zrE
    (ziG isOpen_univ (T V).contDiff.contDiffOn τ v)
    (ziG isOpen_univ (T W).contDiff.contDiffOn τ w)).sub
    (zav.zrE (zjO τ V.contDiff.contDiffOn v)
      (zjO τ W.contDiff.contDiffOn w))
end SR.SM
end
section
open Set
open scoped ContDiff
namespace SR.SM
open WE
lemma zHL {n:ℕ} {τ s C E:ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hC:0≤ C) (hE:0≤ E) {Z V:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hbZ:WB U s (m + 1) C Z)
    (he:WB U s m E (fun p=>Z p - V p))
    (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m (C / s + E / τ)
      (fun p=>zcv τ Z v p - zfm τ V v p):=by
  have hd:=hbZ.directional hU hs hZ v
  have hd':WB U s m (C / s) (zaa v Z):=by
    apply hd.mono_const
    exact mul_le_of_le_one_left (div_nonneg hC hs.le) hv
  have hl:=zvv hτ hU.uniqueDiffOn hs hE (hZ.sub hV) he v hv
  have hh:=hd'.add hU.uniqueDiffOn hs.le (zeN hU hZ v)
    (zjO τ (hZ.sub hV) v) hl
  apply hh.congr
  intro p _
  exact zX3 τ Z V v p
lemma ZXB {n:ℕ} {τ s C E D:ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hC:0≤ C) (hE:0≤ E) (hD:0≤ D) {Z V:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hbZ:WB U s (m + 1) C Z)
    (he:WB U s m E (fun p=>Z p - V p))
    (hbV:WB U s m D V)
    (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m (C / s + E / τ + D / τ) (zcv τ Z v):=by
  have he':=zHL hU hτ hs hC hE hZ hV hbZ he v hv
  have hl:=zvv hτ hU.uniqueDiffOn hs hD hV hbV v hv
  have hh:=he'.add hU.uniqueDiffOn hs.le
    ((ziG hU hZ τ v).sub (zjO τ hV v))
    (zjO τ hV v) hl
  exact hh.congr (fun _ _=>(sub_add_cancel _ _).symm)
lemma XIL {n:ℕ} {τ s C E D C' E' D':ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hC:0≤ C) (hE:0≤ E) (hD:0≤ D)
    (hC':0≤ C') (hE':0≤ E') (hD':0≤ D') {Z V W Y:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hW:ContDiffOn ℝ ∞ W U) (hY:ContDiffOn ℝ ∞ Y U)
    (hbZ:WB U s (m + 1) C Z)
    (heZ:WB U s m E (fun p=>Z p - V p))
    (hbV:WB U s m D V)
    (hbW:WB U s (m + 1) C' W)
    (heW:WB U s m E' (fun p=>W p - Y p))
    (hbY:WB U s m D' Y)
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m ((n:ℝ) * 2 ^ m *
      ((C / s + E / τ) * (C' / s + E' / τ + D' / τ) + D / τ * (C' / s + E' / τ)))
      (fun p=>zav.zca (zcv τ Z v p) (zcv τ W w p) -
        zav.zca (zfm τ V v p) (zfm τ Y w p)):=by
  have hgZ:=zHL hU hτ hs hC hE hZ hV hbZ heZ v hv
  have hgW:=zHL hU hτ hs hC' hE' hW hY hbW heW w hw
  have hbGW:=ZXB hU hτ hs hC' hE' hD' hW hY hbW heW hbY w hw
  have hbLV:=zvv hτ hU.uniqueDiffOn hs hD hV hbV v hv
  exact zav.zQz hU.uniqueDiffOn hs
    (div_nonneg hD hτ.le)
    (add_nonneg (add_nonneg (div_nonneg hC' hs.le) (div_nonneg hE' hτ.le)) (div_nonneg hD' hτ.le))
    (add_nonneg (div_nonneg hC hs.le) (div_nonneg hE hτ.le))
    (add_nonneg (div_nonneg hC' hs.le) (div_nonneg hE' hτ.le))
    (zjO τ hV v) (zjO τ hY w)
    (ziG hU hZ τ v) (ziG hU hW τ w)
    hbLV hbGW hgZ hgW
end SR.SM
end
section
open Set
open scoped ContDiff
namespace SR.SM
open WE
lemma zQt {n:ℕ} {τ s η C D:ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hη:0≤ η) (hratio:τ / s≤ η) (hC:0≤ C) (hD:0≤ D)
    {Z V:Field n} (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hbZ:WB U s (m + 1) C Z)
    (he:WB U s m (η * D) (fun p=>Z p - V p))
    (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m (η * (C + D) / τ)
      (fun p=>zcv τ Z v p - zfm τ V v p):=by
  apply (zHL hU hτ hs hC (mul_nonneg hη hD) hZ hV hbZ he v hv).mono_const
  have hc:C / s≤ η * C / τ:=by
    apply (le_div_iff₀ hτ).2
    calc
      C / s * τ=(τ / s) * C:=by ring
      _≤ η * C:=mul_le_mul_of_nonneg_right hratio hC
  calc
    C / s + η * D / τ≤ η * C / τ + η * D / τ:=add_le_add hc le_rfl
    _=_:=by ring
lemma ZXC {n:ℕ} {τ s η C D B:ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hη:0≤ η) (hη1:η≤ 1) (hratio:τ / s≤ η)
    (hC:0≤ C) (hD:0≤ D) (hB:0≤ B)
    {Z V:Field n} (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hbZ:WB U s (m + 1) C Z)
    (he:WB U s m (η * D) (fun p=>Z p - V p))
    (hbV:WB U s m B V) (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m ((C + D + B) / τ) (zcv τ Z v):=by
  have hg:=zQt hU hτ hs hη hratio hC hD hZ hV hbZ he v hv
  have hl:=zvv hτ hU.uniqueDiffOn hs hB hV hbV v hv
  have hh:=hg.add hU.uniqueDiffOn hs.le
    ((ziG hU hZ τ v).sub (zjO τ hV v))
    (zjO τ hV v) hl
  apply (hh.congr (fun _ _=>(sub_add_cancel _ _).symm)).mono_const
  calc
    η * (C + D) / τ + B / τ≤ (1 * (C + D)) / τ + B / τ:=
      add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hη1 (add_nonneg hC hD)) hτ.le) le_rfl
    _=_:=by ring
lemma Zi4 {n:ℕ} {τ s η C D B C' D' B':ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hη:0≤ η) (hη1:η≤ 1) (hratio:τ / s≤ η)
    (hC:0≤ C) (hD:0≤ D) (hB:0≤ B)
    (hC':0≤ C') (hD':0≤ D') (hB':0≤ B')
    {Z V W Y:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hW:ContDiffOn ℝ ∞ W U) (hY:ContDiffOn ℝ ∞ Y U)
    (hbZ:WB U s (m + 1) C Z)
    (heZ:WB U s m (η * D) (fun p=>Z p - V p))
    (hbV:WB U s m B V)
    (hbW:WB U s (m + 1) C' W)
    (heW:WB U s m (η * D') (fun p=>W p - Y p))
    (hbY:WB U s m B' Y)
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m
      ((n:ℝ) * 2 ^ m * ((C + D) * (C' + D' + B') + B * (C' + D')) * η / τ ^ 2)
      (fun p=>zav.zca (zcv τ Z v p) (zcv τ W w p) -
        zav.zca (zfm τ V v p) (zfm τ Y w p)):=by
  have he1:=zQt hU hτ hs hη hratio hC hD hZ hV hbZ heZ v hv
  have he2:=zQt hU hτ hs hη hratio hC' hD' hW hY hbW heW w hw
  have hw':=ZXC hU hτ hs hη hη1 hratio hC' hD' hB' hW hY hbW heW hbY w hw
  have hv':=zvv hτ hU.uniqueDiffOn hs hB hV hbV v hv
  have hbound:=zav.zQz hU.uniqueDiffOn hs
    (div_nonneg hB hτ.le) (div_nonneg (add_nonneg (add_nonneg hC' hD') hB') hτ.le)
    (div_nonneg (mul_nonneg hη (add_nonneg hC hD)) hτ.le)
    (div_nonneg (mul_nonneg hη (add_nonneg hC' hD')) hτ.le)
    (zjO τ hV v) (zjO τ hY w)
    (ziG hU hZ τ v) (ziG hU hW τ w)
    hv' hw' he1 he2
  convert hbound using 1
  ring
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZbM (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z) (q m:ℕ):
    let N:=m + 1 + (q + 1) * (L + 1)
    let η:=τ / s + ε / τ ^ p
    let T:=zfL τ hG h K hKU R q
    ∃ C:ℝ,0≤ C∧ ∀ (V W:zah (F:=Ambient n) K),
      zgA G U V→ zgA G U W→
      ∀ v w:Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m
        (C * zal K s N V * zal K s N W * η / τ ^ 2)
        (zfx τ T V W v w):=by
  dsimp only
  obtain ⟨A,hA,ha⟩:=ZH6 τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q (m + 1)
  let η:=τ / s + ε / τ ^ p
  let N:=m + 1 + (q + 1) * (L + 1)
  let T:=zfL τ hG h K hKU R q
  have hη:0≤ η:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hratio:τ / s≤ η:=le_add_of_nonneg_right (div_nonneg hε (pow_nonneg hτ.le _))
  have hw (V:zah (F:=Ambient n) K) (hV:zgA G U V):
      SR.WE.WB Set.univ s (m + 1) ((1 + A) * zal K s N V) (T V)∧
      SR.WE.WB Set.univ s m (η * (A * zal K s N V)) (fun x=>T V x - V x)∧
      SR.WE.WB Set.univ s m (zal K s N V) V:=by
    obtain ⟨he,hz⟩:=ha V hV
    refine ⟨(zdl s (m + 1) (T V)).mono_const hz,?_,?_⟩
    · have he':=((zdl s (m + 1) (T V - V)).mono_const he).zaH
        (show m≤ m + 1 by omega)
      exact (he'.congr (fun _ _=>rfl):SR.WE.WB Set.univ s m _ (fun x=>T V x - V x)).mono_const (by dsimp [η]; linarith)
    · exact (zdl s N V).zaH (by dsimp [N]; omega)
  let C:=(n:ℝ) * 2 ^ m * ((1 + 2 * A) * (2 + 2 * A) + (1 + 2 * A))
  have hC:0≤ C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro V W hV hW v w hv hw'
  obtain ⟨hZ,hE,hVb⟩:=hw V hV
  obtain ⟨hZ',hE',hWb⟩:=hw W hW
  have hVN:0≤ zal K s N V:=apply_nonneg _ _
  have hWN:0≤ zal K s N W:=apply_nonneg _ _
  have hm:=Zi4 isOpen_univ hτ hs hη hsmall hratio
    (mul_nonneg (by linarith:0≤ 1 + A) hVN) (mul_nonneg hA hVN) hVN
    (mul_nonneg (by linarith:0≤ 1 + A) hWN) (mul_nonneg hA hWN) hWN
    (T V).contDiff.contDiffOn V.contDiff.contDiffOn (T W).contDiff.contDiffOn W.contDiff.contDiffOn
    hZ hE hVb hZ' hE' hWb v w hv hw'
  change SR.WE.WB Set.univ s m _ (zfx τ T V W v w) at hm
  convert hm using 1
  dsimp [C]
  ring
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZH5 (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z) (q m:ℕ):
    let N:=m + 1 + (q + 1) * (L + 1)
    let η:=τ / s + ε / τ ^ p
    let T:=zfL τ hG h K hKU R q
    ∃ C:ℝ,0≤ C∧ ∀ (V W:zah (F:=Ambient n) K),
      zgA G U V→ zgA G U W→
      ∀ a d:ℝ,0≤ a→ 0≤ d→
      zal K s N V≤ a→ zal K s N W≤ a→
      zal K s N (V - W)≤ d→
      ∀ v w:Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m (C * a * d * η / τ ^ 2)
        (fun x=>zfx τ T V V v w x - zfx τ T W W v w x):=by
  dsimp only
  obtain ⟨C,hC,hcmean⟩:=ZbM τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q m
  refine ⟨2 * C,mul_nonneg (by norm_num) hC,?_⟩
  intro V W hV hW a d ha hd hVa hWa hDiff v w hv hw
  have hsub:zgA G U (V - W:zah (F:=Ambient n) K):=hV.sub hW
  have h1:=hcmean (V - W) V hsub hV v w hv hw
  have h2:=hcmean W (V - W) hW hsub v w hv hw
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have h1':=h1.mono_const (show C * zal K s _ (V - W) *
      zal K s _ V * (τ / s + ε / τ ^ p) / τ ^ 2≤
      C * d * a * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have h2':=h2.mono_const (show C * zal K s _ W *
      zal K s _ (V - W) * (τ / s + ε / τ ^ p) / τ ^ 2≤
      C * a * d * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have hadd:=h1'.add isOpen_univ.uniqueDiffOn hs.le
    (zni τ _ (V - W) V v w).contDiffOn
    (zni τ _ W (V - W) v w).contDiffOn h2'
  have he:=hadd.congr (fun x _=>Zfw τ _ V W v w x)
  convert he using 1
  ring
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
open SM WE
open JP (zah zal zdl
  zdL)
lemma Zzw (δ τ:ℝ) (b:Base→ ℝ) (F:RField 4):
    tsupport (zc1 δ τ b F) ⊆ tsupport b:=by
  apply closure_mono
  intro p hp
  by_contra hn
  have hb:b p=0:=by simpa only [Function.mem_support,not_not] using hn
  exact hp (by simp only [zc1,hb,mul_zero,Complex.ofReal_zero,zero_smul])
public def zfP (δ τ:ℝ) {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K):
    zah (F:=Ambient 4) K:=
  let hs:=(Zzw δ τ b F).trans b.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (zoM h.isOpen (hs.trans hKU)
      (zmO hF h δ τ b.contDiff.contDiffOn).smooth)
    (subset_closure.trans hs)
lemma zs0 (δ τ:ℝ) {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K):
    zgA (fun p=>complexify (F p)) U (zfP δ τ hF h K hKU b):=
  zmO hF h δ τ b.contDiff.contDiffOn
lemma zps {δ τ:ℝ} {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K)
    {s:ℝ≥0} {B D:ℝ} (hδ:0≤ δ) (hτ:0≤ τ) (hs:0 < (s:ℝ))
    (hB:0≤ B) (hD:0≤ D) (m:ℕ)
    (hb:zal K s m b≤ B)
    (hN:WB U s m D (zdb F)):
    zal K s m (zfP δ τ hF h K hKU b)≤
      (Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ):=by
  have hh:=zvu hF h hδ hτ hs hB hD b.contDiff.contDiffOn
    (((zdl s m b).mono_const hb).zcr h.isOpen) hN
  have hn:0≤ (Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ):=by positivity
  have hl:WB U s m ((Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ))
      (zfP δ τ hF h K hKU b):=hh
  exact zdL hs hn _
    (hl.zeO h.isOpen ((zfP δ τ hF h K hKU b).tsupport_subset.trans hKU) hn)
lemma Zst (δ:ℝ) {τ:ℝ} (hτ:τ≠ 0) {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K)
    (T:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Ambient 4) K)
    (v w p:Base) (hp:p∈ U):
    let V:=zfP δ τ hF h K hKU b
    zav.zca (zcv τ (T V) v p) (zcv τ (T V) w p)=
      δ ^ 2 * b p ^ 2 * v.1 * w.1 + zfx τ T V V v w p:=by
  dsimp only
  have hh:=zXJ h hτ δ b v w hp
  change zav.zca (zfm τ (zfP δ τ hF h K hKU b) v p)
      (zfm τ (zfP δ τ hF h K hKU b) w p)=_ at hh
  rw [zfx,hh]
  ring
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
public def zh4 (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b:zah (F:=ℝ) K) (v w p:Base):ℝ:=
  let V:=zfP δ τ hF h K hKU b
  let T:=zfL τ (zfV hF) (h.zet hF) K hKU R q
  δ⁻¹ ^ 2 * zfx τ T V V v w p
lemma ZbU (δ τ:ℝ) (hδ:δ≠ 0) (hτ:τ≠ 0)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b:zah (F:=ℝ) K) (v w p:Base) (hp:p∈ U):
    let V:=zfP δ τ hF h K hKU b
    let T:=zfL τ (zfV hF) (h.zet hF) K hKU R q
    zav.zca (zcv τ (T V) v p) (zcv τ (T V) w p)=
      δ ^ 2 * (b p ^ 2 * v.1 * w.1 + zh4 δ τ hF h K hKU R q b v w p):=by
  dsimp only
  rw [Zst δ hτ hF h K hKU b _ v w p hp,zh4]
  field_simp [hδ]
lemma Xt3 (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX (fun p=>complexify (F p)) U s (m + 1) (B m))
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N)
    (hbN:WB U s (m + 1 + (q + 1) * (L + 1)) N (zdb F)):
    ∃ C:ℝ,0≤ C∧ ∀ b:zah (F:=ℝ) K,
      zal K s (m + 1 + (q + 1) * (L + 1)) b≤ A→
      ∀ v w:Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ p) * C)
        (zh4 δ τ hF h K hKU R q b v w):=by
  obtain ⟨C,hC,hm⟩:=ZbM τ (zfV hF) (h.zet hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  let r:=m + 1 + (q + 1) * (L + 1)
  let S:=Real.sqrt 2 * 2 ^ r * A * N
  have hS:0≤ S:=by dsimp [S]; positivity
  refine ⟨C * S ^ 2,mul_nonneg hC (sq_nonneg S),?_⟩
  intro b hb v w hv hw
  let V:=zfP δ τ hF h K hKU b
  have hV:=zs0 δ τ hF h K hKU b
  have hn:=zps hF h K hKU b hδ.le hτ.le hs hA hN r hb hbN
  have hh:=hm V V hV hV v w hv hw
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hh':=hh.mono_const (show C * zal K s r V *
      zal K s r V * (τ / s + ε / τ ^ p) / τ ^ 2≤
      C * (S * (δ * τ)) * (S * (δ * τ)) * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have hsm:=zni τ
    (zfL τ (zfV hF) (h.zet hF) K hKU R q) V V v w
  have hscaled:=hh'.const_smul isOpen_univ.uniqueDiffOn hsm.contDiffOn (δ⁻¹ ^ 2)
  change SR.WE.WB Set.univ s m _ (zh4 δ τ hF h K hKU R q b v w) at hscaled
  convert hscaled using 1
  rw [abs_of_nonneg (sq_nonneg δ⁻¹)]
  field_simp [hδ.ne',hτ.ne']
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
lemma zPf (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (b c:zah (F:=ℝ) K):
    zfP δ τ hF h K hKU (b - c)=
      zfP δ τ hF h K hKU b - zfP δ τ hF h K hKU c:=by
  apply DFunLike.ext
  intro p
  exact congrFun (zXI δ τ b c F) p
lemma Xt4 (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX (fun p=>complexify (F p)) U s (m + 1) (B m))
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N)
    (hbN:WB U s (m + 1 + (q + 1) * (L + 1)) N (zdb F)):
    ∃ C:ℝ,0≤ C∧ ∀ (b c:zah (F:=ℝ) K) (d:ℝ),0≤ d→
      zal K s (m + 1 + (q + 1) * (L + 1)) b≤ A→
      zal K s (m + 1 + (q + 1) * (L + 1)) c≤ A→
      zal K s (m + 1 + (q + 1) * (L + 1)) (b - c)≤ d→
      ∀ v w:Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m (C * (τ / s + ε / τ ^ p) * d)
        (fun x=>zh4 δ τ hF h K hKU R q b v w x -
          zh4 δ τ hF h K hKU R q c v w x):=by
  obtain ⟨C,hC,hm⟩:=ZH5 τ (zfV hF) (h.zet hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  let r:=m + 1 + (q + 1) * (L + 1)
  let S:=Real.sqrt 2 * 2 ^ r * N
  have hS:0≤ S:=by dsimp [S]; positivity
  refine ⟨C * S ^ 2 * A,mul_nonneg (mul_nonneg hC (sq_nonneg S)) hA,?_⟩
  intro b c d hd hb hc' hbc v w hv hw
  let V:=zfP δ τ hF h K hKU b
  let W:=zfP δ τ hF h K hKU c
  have hV:=zs0 δ τ hF h K hKU b
  have hW:=zs0 δ τ hF h K hKU c
  have hvn:=zps hF h K hKU b hδ.le hτ.le hs hA hN r hb hbN
  have hwn:=zps hF h K hKU c hδ.le hτ.le hs hA hN r hc' hbN
  have hdn:=zps hF h K hKU (b - c) hδ.le hτ.le hs hd hN r hbc hbN
  rw [zPf] at hdn
  have hva:zal K s r V≤ S * A * (δ * τ):=by
    convert hvn using 1
    dsimp [S]
    ring
  have hwa:zal K s r W≤ S * A * (δ * τ):=by
    convert hwn using 1
    dsimp [S]
    ring
  have hda:zal K s r (V - W)≤ S * d * (δ * τ):=by
    convert hdn using 1
    dsimp [S]
    ring
  have hh:=hm V W hV hW (S * A * (δ * τ)) (S * d * (δ * τ))
    (by positivity) (by positivity) hva hwa hda v w hv hw
  let T:=zfL τ (zfV hF) (h.zet hF) K hKU R q
  have hsm:=(zni τ T V V v w).sub (zni τ T W W v w)
  have hh':=hh.const_smul isOpen_univ.uniqueDiffOn hsm.contDiffOn (δ⁻¹ ^ 2)
  have hcongr:=hh'.congr (fun x _=>show
      zh4 δ τ hF h K hKU R q b v w x -
        zh4 δ τ hF h K hKU R q c v w x=
      δ⁻¹ ^ 2 • (zfx τ T V V v w x - zfx τ T W W v w x) by
    change δ⁻¹ ^ 2 * _ - δ⁻¹ ^ 2 * _=δ⁻¹ ^ 2 * (_ - _)
    ring)
  convert hcongr using 1
  rw [abs_of_nonneg (sq_nonneg δ⁻¹)]
  field_simp [hδ.ne',hτ.ne']
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
public def zpZ (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b:zah (F:=ℝ) K):zah (F:=Ambient 4) K:=
  zfL τ (zfV hF) (h.zet hF) K hKU R q
    (zfP δ τ hF h K hKU b)
public def zi1 (L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ) (N:ℝ):ℝ:=
  (1 + zmN 4 L B D q m) *
    (Real.sqrt 2 * 2 ^ (m + (q + 1) * (L + 1)) * N)
lemma zwi (L:ℕ) (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m)
    (q m:ℕ) {N:ℝ} (hN:0≤ N):0≤ zi1 L B D q m N:=by
  have h:=zzK 4 L B D hB q m
  dsimp only [zi1]
  positivity
lemma zUI (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b c:zah (F:=ℝ) K):
    zpZ δ τ hF h K hKU R q (b - c)=
      zpZ δ τ hF h K hKU R q b - zpZ δ τ hF h K hKU R q c:=by
  simp only [zpZ,zPf,map_sub]
lemma zJ2 (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hδ:0≤ δ) (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX (fun p=>complexify (F p)) U s (m + 1) (B m))
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N)
    (hbN:WB U s (m + (q + 1) * (L + 1)) N (zdb F))
    (b:zah (F:=ℝ) K)
    (hb:zal K s (m + (q + 1) * (L + 1)) b≤ A):
    zal K s m (zpZ δ τ hF h K hKU R q b)≤
      zi1 L B D q m N * A * (δ * τ):=by
  have hv:=zps hF h K hKU b hδ hτ.le hs hA hN
    (m + (q + 1) * (L + 1)) hb hbN
  have ht:=zXF (zfV hF) (h.zet hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
    (zfP δ τ hF h K hKU b) (zs0 δ τ hF h K hKU b)
  have hbudget:=zzK 4 L B D hB q m
  calc
    _≤ (1 + zmN 4 L B D q m) *
        zal K s (m + (q + 1) * (L + 1))
          (zfP δ τ hF h K hKU b):=ht
    _≤ (1 + zmN 4 L B D q m) *
        ((Real.sqrt 2 * 2 ^ (m + (q + 1) * (L + 1)) * A * N) * (δ * τ)):=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _=_:=by dsimp only [zi1]; ring
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE
lemma zY5 {A B F:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A) {s:ℝ≥0} (hs:0 < (s:ℝ)) (m:ℕ)
    (f:zah (F:=F) (K.map e e.continuous)):
    zal K s m ((zke e K).symm f)=
      zal (K.map e e.continuous) s m f:=by
  have hh:=zPe e K hs m ((zke e K).symm f)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh.symm
namespace Perturbation
open RM SM
variable {F:RField 4} {V:Set SM.Base}
public def zjP (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)):zah (F:=Fin 4→ ℂ) K:=
  (zke pI K).symm
    (zpZ δ τ hF h (zad K) hKV R q b)
lemma Zru (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b c:zah (F:=ℝ) (zad K)):
    zjP δ τ hF h K hKV R q (b - c)=
      zjP δ τ hF h K hKV R q b -
        zjP δ τ hF h K hKV R q c:=by
  simp only [zjP,zUI,map_sub]
lemma zJK (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hδ:0≤ δ) (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX (fun p=>complexify (F p)) V s (m + 1) (B m))
    (R:zah (F:=Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (hR: ∀ m Z,zal (zad K) s m (R Z)≤
      ε / τ ^ p * D m * zal (zad K) s (m + L) Z)
    (q m:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N)
    (hbN:WB V s (m + (q + 1) * (L + 1)) N (zdb F))
    (b:zah (F:=ℝ) (zad K))
    (hb:zal (zad K) s (m + (q + 1) * (L + 1)) b≤ A):
    zal K s m (zjP δ τ hF h K hKV R q b)≤
      zi1 L B D q m N * A * (δ * τ):=by
  rw [zjP,zY5 _ _ hs]
  exact zJ2 δ τ hF h (zad K) hKV hδ hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q m A N hA hN hbN b hb
end Perturbation
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR.zae
open WE
lemma ZNU {χ e:SM.Base→ SM.Base} {x:SM.Base}
    (hχ:DifferentiableAt ℝ χ x) (he:DifferentiableAt ℝ e (χ x))
    (hi:e ∘ χ=ᶠ[nhds x] id) (A:Tensor):
    zcS χ x (zcS e (χ x) A)=A:=by
  have hc:=congrArg zav.realPart
    (zC5 hχ he hi (RM.complexify A))
  simpa only [zjn,zGh,zOc,zcS] using hc
lemma Zjf
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {R:SM.Base→ Tensor} (hRs:tsupport R ⊆ e.source)
    {τ C J D:ℝ} {m:ℕ} (hτ:0 < τ) (hτ1:τ≤ 1)
    (hC:0≤ C) (hJ:1≤ J) (hD:0≤ D)
    (hcoords: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.source τ m D (SM.zaa v e))
    (hsm:ContDiffOn ℝ ∞ (fun y=>zcS e.symm y (R (e.symm y))) e.target)
    (hb:WB e.target τ m C (fun y=>zcS e.symm y (R (e.symm y)))):
    SR.WE.WB Set.univ τ m (JP.zd6 m J D * C) R:=by
  have hc:=hb.zgY e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hτ hτ1 hJ hC
    he hsm (fun _ hx=>e.map_source hx) hcoords
  have hp:=zHO e.open_source hτ (by positivity) hD
    (hsm.comp he (fun _ hx=>e.map_source hx)) he hc hfield
  have hid (x:SM.Base) (hx:x∈ e.source):
      zcS e x (zcS e.symm (e x) (R (e.symm (e x))))=R x:=by
    rw [e.left_inv hx]
    apply ZNU
    · exact (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
    · exact (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
    · filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
  have hl:WB e.source τ m (JP.zd6 m J D * C) R:=by
    have hh:=hp.congr (fun x hx=>(hid x hx).symm)
    convert hh using 1
    unfold JP.zd6
    ring
  exact hl.zeO e.open_source hRs
    (mul_nonneg (JP.zjc m (zero_le_one.trans hJ) hD) hC)
end SR.zae
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP
open zbi zeU
lemma Zy0 (e:Expression) (G:Base→ Space)
    (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ:ℝ) (z:Base × ℝ):
    phase τ φ z.1 * zfH e G (zjF φ) (zlz H) τ 0 z=
      ((zdS e).differentiate 0).zcq G
        (zoI G (fun p=>phase τ φ p • H p)) z:=by
  have hp:zqC (zjF φ) τ 0 z.1=phase τ φ z.1:=by
    simp [zqC,zjF]
  rw [zfH,hp,← mul_assoc,
    mul_inv_cancel₀ (show phase τ φ z.1≠ 0 from Complex.exp_ne_zero _),one_mul,
    ZfO]
  rfl
namespace Perturbation
public def linearized {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G H:Base→ Space)
    (t:ℝ) (p:Base):ℝ:= ∑ l,ε ^ (l.val + 1) * (P l).variation G H (p,t)
lemma ZDr {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H) (τ t:ℝ) (p:Base):
    linearized P ε G (ze9 (fun x=>phase τ φ x • H x)) t p=
      (phase τ φ p * conjugated P ε G (zjF φ) (zlz H) τ 0 (p,t)).re:=by
  have hs:ContDiff ℝ ∞ (fun x=>phase τ φ x • H x):=(zgP hφ τ).smul hH
  unfold linearized conjugated
  simp only [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show phase τ φ p * (ε ^ (l.val + 1) •
      zfH (P l) G (zjF φ) (zlz H) τ 0 (p,t))=
      ε ^ (l.val + 1) • (phase τ φ p *
        zfH (P l) G (zjF φ) (zlz H) τ 0 (p,t)) by
    simp only [Complex.real_smul]; ring]
  rw [Zy0 (P l) G φ H τ (p,t),zTs (P l) G hs]
  simp [-Complex.ofReal_pow]
lemma zTz {n:ℕ} {O:Set LowJet} {U:Set Base}
    {G:Base→ Space} (hO:IsOpen O) (hU:IsOpen U) (P:Fin n→ Expression)
    (hP: ∀ l,(P l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε t:ℝ)
    (H:zah (F:=Fin 4→ ℂ) K) (p:Base):
    linearized P ε G (ze9 (fun x=>phase τ φ x • H x)) t p=
      (phase τ φ p * zmC hO hU P hP hG hQ K hKU hφ τ ε t H p).re:=by
  rw [zTy]
  exact ZDr P ε G hφ H.contDiff τ t p
lemma zZJ {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {H K:Base→ Space} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (t:ℝ) (p:Base):
    linearized P ε G (fun x=>H x + K x) t p=
      linearized P ε G H t p + linearized P ε G K t p:=by
  simp only [linearized,Expression.zHC _ G hH hK,mul_add,Finset.sum_add_distrib]
end Perturbation
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open zeU
public def zeY {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4) (t:ℝ):SM.Base→ Fin 3→ ℝ:=
  fun p i=>linearized (P i) ε G (X ∘ pI) t (pI.symm p)
lemma ZrU {n:ℕ} {O:Set LowJet} {U:Set Base}
    {G:Base→ Space} (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ i l,(P i l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (τ ε:ℝ) (Z:zah (F:=Fin 4→ ℂ) (zad K)):
    zeY P ε G (RM.realOsc τ Z) 0=
      RM.realOsc τ (zpY hO hU P hP hG hQ K hKU τ ε Z):=by
  let H:=(zke pI K).symm Z
  have hf:RM.realOsc τ Z ∘ pI=
      ze9 (fun x=>phase τ zqb x • H x):=by
    funext x a
    rfl
  funext p i
  change linearized (P i) ε G (RM.realOsc τ Z ∘ pI) 0
      (pI.symm p)=
    (SM.zic τ p * zmC hO hU (P i) (hP i) hG hQ K hKU
      zmM τ ε 0 H (pI.symm p)).re
  rw [hf,zTz hO hU (P i) (hP i) hG hQ K hKU zmM τ ε 0 H]
  rfl
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open SM
public def zcU {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4):SM.Base→ Fin 3→ ℝ:=
  RM.zbA (G ∘ pI.symm) X +
    zeY P ε G X 0
lemma Xfr {n:ℕ} {O:Set LowJet} {U:Set Base}
    {G:Base→ Space} (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ i l,(P i l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (τ ε:ℝ) (Z:zah (F:=Fin 4→ ℂ) (zad K))
    (f:zah (F:=Fin 3→ ℂ) (zad K)):
    let R:=zpY hO hU P hP hG hQ K hKU τ ε
    let A:=(zgl τ (zDp hG) (zad K)).restrictScalars ℝ + R
    zcU P ε G (RM.realOsc τ Z) - RM.realOsc τ f=
      RM.realOsc τ (A Z - f):=by
  dsimp only
  have hF:ContDiff ℝ ∞ (G ∘ pI.symm):=
    hG.comp pI.symm.contDiff
  have hp:=ZrU hO hU P hP hG hQ K hKU τ ε Z
  funext p
  have hm:=RM.zxu (hF.differentiable (by simp) p)
    (Z.contDiff.differentiable (by simp) p) τ f
  change RM.zbA (G ∘ pI.symm)
      (RM.realOsc τ Z) p + zeY P ε G (RM.realOsc τ Z) 0 p -
      RM.realOsc τ f p=_
  rw [hp]
  have ha:RM.zbA (G ∘ pI.symm)
        (RM.realOsc τ Z) p +
      RM.realOsc τ (zpY hO hU P hP hG hQ K hKU τ ε Z) p -
      RM.realOsc τ f p=
      (RM.zbA (G ∘ pI.symm)
        (RM.realOsc τ Z) p - RM.realOsc τ f p) +
      RM.realOsc τ (zpY hO hU P hP hG hQ K hKU τ ε Z) p:=by abel
  rw [ha,hm]
  funext i
  change (zic τ p * (zfj τ (zzf G) Z p i - f p i)).re +
      (zic τ p * (zpY hO hU P hP hG hQ K hKU τ ε Z p i)).re=
    (zic τ p * (zfj τ (zzf G) Z p i +
      zpY hO hU P hP hG hQ K hKU τ ε Z p i - f p i)).re
  simp only [mul_add,mul_sub,Complex.add_re,Complex.sub_re]
  ring
end SR.JP.Perturbation
end
section
namespace SR.JP.zbi
private theorem zVz {j:Fin 3} {e:zbi} {n:ℕ}
    (he:zc9 j e n) (G:Base→ Space) (J₁ J₂ J₃:JetData) (z:Base × ℝ)
    (h₂: ∀ i,i≠ j.succ→ ∀ w a,J₂ i w a z.1=J₁ i w a z.1)
    (h₃: ∀ i,i≠ j.succ→ ∀ w a,J₃ i w a z.1=J₁ i w a z.1)
    (hadd: ∀ w a,J₃ j.succ w a z.1=J₁ j.succ w a z.1 + J₂ j.succ w a z.1):
    (n=0→ e.zcq G J₁ z=e.zcq G J₂ z∧
      e.zcq G J₃ z=e.zcq G J₁ z)∧
    (n=1→ e.zcq G J₃ z=e.zcq G J₁ z + e.zcq G J₂ z):=by
  induction he with
  | coeff c=>
    constructor
    · intro _; exact ⟨rfl,rfl⟩
    · intro hn; omega
  | zero k=>simp [zcq]
  | other i w a hi h ih=>
    constructor
    · intro hn
      obtain ⟨h12,h31⟩:=ih.1 hn
      simp only [zcq,h₂ i hi,h₃ i hi,h12,h31,and_self]
    · intro hn
      simp only [zcq,h₂ i hi,h₃ i hi,ih.2 hn,mul_add]
  | @same e k w a h ih=>
    constructor
    · intro hn; omega
    · intro hn
      have hk:k=0:=by omega
      obtain ⟨h12,h31⟩:=ih.1 hk
      simp only [zcq,hadd,h31,← h12,add_mul]
  | add he hf ihe ihf=>
    constructor
    · intro hn
      obtain ⟨he12,he31⟩:=ihe.1 hn
      obtain ⟨hf12,hf31⟩:=ihf.1 hn
      simp only [zcq,he12,he31,hf12,hf31,and_self]
    · intro hn
      simp only [zcq,ihe.2 hn,ihf.2 hn]
      ring
lemma zc9.zWc {j:Fin 3} {e:zbi}
    (he:zc9 j e 1) (G:Base→ Space) (J₁ J₂ J₃:JetData) (z:Base × ℝ)
    (h₂: ∀ i,i≠ j.succ→ ∀ w a,J₂ i w a z.1=J₁ i w a z.1)
    (h₃: ∀ i,i≠ j.succ→ ∀ w a,J₃ i w a z.1=J₁ i w a z.1)
    (hadd: ∀ w a,J₃ j.succ w a z.1=J₁ j.succ w a z.1 + J₂ j.succ w a z.1):
    e.zcq G J₃ z=e.zcq G J₁ z + e.zcq G J₂ z:=
  (zVz he G J₁ J₂ J₃ z h₂ h₃ hadd).2 rfl
lemma zc9.Xhw {j:Fin 3} {e:zbi}
    (he:zc9 j e 0) (G:Base→ Space) (J₁ J₂:JetData) (z:Base × ℝ)
    (h₂: ∀ i,i≠ j.succ→ ∀ w a,J₂ i w a z.1=J₁ i w a z.1):
    e.zcq G J₁ z=e.zcq G J₂ z:=by
  let J₃:JetData:=fun i w a p=>if i=j.succ then J₁ i w a p + J₂ i w a p else J₁ i w a p
  exact ((zVz he G J₁ J₂ J₃ z h₂
    (fun i hi w a=>by simp only [J₃,hi,↓reduceIte])
    (fun w a=>by simp only [J₃,↓reduceIte])).1 rfl).1
end SR.JP.zbi
end
section
open scoped ContDiff
namespace SR.JP
open zbi
public abbrev zg9:=List (Fin 2)→ Fin 4→ Base→ ℂ
public def zip (G:Base→ Space) (J K:zg9):JetData:=
  ![fun w a p=>(jet G w a p:ℂ),J,K,0]
public def zeJ (e:Expression) (G:Base→ Space)
    (J K:zg9) (z:Base × ℝ):ℂ:=
  (e.variations 1).zcq G (zip G J K) z
lemma zF4 (e:Expression) (G:Base→ Space)
    (J K L:zg9) (z:Base × ℝ):
    zeJ e G (J + K) L z=zeJ e G J L z + zeJ e G K L z:=by
  apply zc9.zWc (j:=0)
    (show zc9 0 (e.variations 1) 1 by simpa using e.ztc 1 0)
  · intro i hi w a
    fin_cases i <;> simp_all [zip]
  · intro i hi w a
    fin_cases i <;> simp_all [zip]
  · intro w a
    rfl
lemma zA4 (e:Expression) (G:Base→ Space)
    (J K L:zg9) (z:Base × ℝ):
    zeJ e G J (K + L) z=zeJ e G J K z + zeJ e G J L z:=by
  apply zc9.zWc (j:=1)
    (show zc9 1 (e.variations 1) 1 by simpa using e.ztc 1 1)
  · intro i hi w a
    fin_cases i <;> simp_all [zip]
  · intro i hi w a
    fin_cases i <;> simp_all [zip]
  · intro w a
    rfl
lemma zF5 (e:Expression) (G:Base→ Space)
    (J K:zg9) (c:ℂ) (z:Base × ℝ):
    zeJ e G (c • J) K z=c * zeJ e G J K z:=by
  have hh:=(show zc9 0 (e.variations 1) 1 by simpa using e.ztc 1 0).zzx
    G (zip G J K) (fun _=>c) z
  have he:znh (zip G J K) 0 (fun _=>c)=zip G (c • J) K:=by
    funext i w a p
    fin_cases i <;> simp [znh,zip]
  rw [he,pow_one] at hh
  exact hh
lemma zF6 (e:Expression) (G:Base→ Space)
    (J K:zg9) (c:ℂ) (z:Base × ℝ):
    zeJ e G J (c • K) z=c * zeJ e G J K z:=by
  have hh:=(show zc9 1 (e.variations 1) 1 by simpa using e.ztc 1 1).zzx
    G (zip G J K) (fun _=>c) z
  have he:znh (zip G J K) 1 (fun _=>c)=zip G J (c • K):=by
    funext i w a p
    fin_cases i <;> simp [znh,zip]
  rw [he,pow_one] at hh
  exact hh
public def zgy (J:zg9):zg9:=fun w a p=>star (J w a p)
lemma Zvp (e:zbi) (G:Base→ Space) (J:JetData) (z:Base × ℝ):
    e.zcq G (fun i w a p=>star (J i w a p)) z=star (e.zcq G J z):=by
  induction e with
  | coeff c=>simp only [zcq,Complex.star_def,Complex.conj_ofReal]
  | atom i w a e ih=>simp only [zcq,ih,star_mul']
  | add e f ihe ihf=>simp only [zcq,ihe,ihf,star_add]
lemma ZdA (e:Expression) (G:Base→ Space)
    (J K:zg9) (z:Base × ℝ):
    zeJ e G (zgy J) (zgy K) z=
      star (zeJ e G J K z):=by
  have he:zip G (zgy J) (zgy K)=
      fun i w a p=>star (zip G J K i w a p):=by
    funext i w a p
    fin_cases i <;> simp [zip,zgy]
  change (e.variations 1).zcq G _ z=_
  rw [he]
  exact Zvp (e.variations 1) G (zip G J K) z
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
open zbi
public def zBc (J:zg9):zg9:=fun w a p=>(J w a p).re
lemma ZSL (J:zg9):
    zgy (zgy J)=J:=by
  funext w a p
  exact star_star _
lemma ZNp (J:zg9):
    zBc J=(1 / 2:ℂ) • (J + zgy J):=by
  funext w a p
  apply Complex.ext <;> simp [zBc,zgy]
  ring
lemma ZMo (e:Expression) (G:Base→ Space)
    (J:zg9) (z:Base × ℝ):
    zeJ e G (zBc J) (zBc J) z=
      (((zeJ e G J J z).re +
        (zeJ e G J (zgy J) z).re) / 2:ℝ):=by
  rw [ZNp,zF5,zF6,
    zF4,zA4,zA4,
    ZdA]
  have hcross:=ZdA e G J (zgy J) z
  rw [ZSL] at hcross
  rw [hcross]
  apply Complex.ext <;> simp
  ring
lemma Zvn (e:zbi) (F:Fin 4→ Base→ Space) (z:Base × ℝ):
    e.zcq (F 0) (fun i w a p=>(jet (F i) w a p:ℂ)) z=(e.eval F z:ℂ):=by
  induction e with
  | coeff c=>rfl
  | atom i w a e ih=>simp only [zcq,eval,ih,Complex.ofReal_mul]
  | add e f ihe ihf=>simp only [zcq,eval,ihe,ihf,Complex.ofReal_add]
lemma ZCI (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet (0:Base→ Space) w a p=0:=by
  exact congrFun (zz2 (w.map cvV)) p
lemma zsL (e:Expression) (G H K:Base→ Space) (z:Base × ℝ):
    zeJ e G (fun w a p=>(jet H w a p:ℂ)) (fun w a p=>(jet K w a p:ℂ)) z=
      ((e.variations 1).eval ![G,H,K,0] z:ℂ):=by
  have he:zip G (fun w a p=>(jet H w a p:ℂ)) (fun w a p=>(jet K w a p:ℂ))=
      fun i w a p=>(jet (![G,H,K,0] i) w a p:ℂ):=by
    funext i w a p
    fin_cases i <;> simp [zip,ZCI]
  change (e.variations 1).zcq G _ z=_
  rw [he]
  exact Zvn (e.variations 1) ![G,H,K,0] z
lemma zEw (e:Expression) (G:Base→ Space)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval ![G,ze9 H,ze9 H,0] z=
      ((zeJ e G (zeo H) (zeo H) z).re +
        (zeJ e G (zeo H) (zgy (zeo H)) z).re) / 4:=by
  have he:(fun w a p=>(jet (ze9 H) w a p:ℂ))=zBc (zeo H):=by
    funext w a p
    exact congrArg Complex.ofReal (zTr hH w a p).symm
  have hh:=ZMo e G (zeo H) z
  rw [← he,zsL] at hh
  have hr:=congrArg Complex.re hh
  simp only [Complex.ofReal_re] at hr
  linarith
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
open WE zbi zeU
public def zgs (φ ψ:Base→ ℝ):Fin 3→ Base→ ℝ:= ![φ,ψ,0]
public def zg5 (H K:Base→ Fin 4→ ℂ):zhq:= ![H,K,0]
public def zfa (H:Base→ Fin 4→ ℂ):Base→ Fin 4→ ℂ:=fun p a=>star (H p a)
lemma zsZ {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (zfa H):=by
  apply contDiff_pi.mpr
  intro a
  exact Complex.conjCLE.contDiff.comp (contDiff_pi.mp hH a)
lemma zJk {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H):
    zeo (zfa H)=zgy (zeo H):=by
  funext w a p
  exact congrFun (zDT Complex.conjCLE.toContinuousLinearMap
    (contDiff_pi.mp hH a) (w.map cvV)) p
lemma ZJn (τ:ℝ) (φ:Base→ ℝ) (p:Base):
    star (phase τ φ p)=phase τ (fun q=> -φ q) p:=by
  simp only [phase,Complex.star_def,← Complex.exp_conj,map_mul,map_div₀,
    Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  congr 1
  ring
lemma zPa (τ:ℝ) (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ):
    zfa (fun p=>phase τ φ p • H p)=
      fun p=>phase τ (fun q=> -φ q) p • zfa H p:=by
  funext p a
  simp only [zfa,Pi.smul_apply,smul_eq_mul,star_mul',ZJn]
lemma ZHG (G:Base→ Space) (φ ψ:Base→ ℝ)
    (H K:Base→ Fin 4→ ℂ) (τ:ℝ):
    zAy G (zgs φ ψ) (zg5 H K) τ=
      zip G (zeo (fun p=>phase τ φ p • H p))
        (zeo (fun p=>phase τ ψ p • K p)):=by
  funext i w a p
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change zcw (w.map cvV)
      (fun p=>phase τ (fun _=>0) p * (0:ℂ)) p=0
    simp only [mul_zero,zz2]
lemma zxq (e:Expression) (G:Base→ Space) (φ ψ:Base→ ℝ)
    (H K:Base→ Fin 4→ ℂ) (τ:ℝ) (z:Base × ℝ):
    zeJ e G (zeo (fun p=>phase τ φ p • H p))
        (zeo (fun p=>phase τ ψ p • K p)) z=
      (phase τ φ z.1 * phase τ ψ z.1) *
        zfH e G (zgs φ ψ) (zg5 H K) τ 1 z:=by
  have he:zqC (zgs φ ψ) τ 1 z.1=phase τ φ z.1 * phase τ ψ z.1:=by
    simp [zqC,zgs]
  rw [zeJ,← ZHG,zfH,← he,← mul_assoc,
    mul_inv_cancel₀ (Zcc _ _ _ _),one_mul]
lemma Xmv (e:Expression) (G:Base→ Space)
    {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H) (τ:ℝ) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval
      ![G,ze9 (fun p=>phase τ φ p • H p),ze9 (fun p=>phase τ φ p • H p),0] z=
      ((phase τ φ z.1 ^ 2) *
        zfH e G (zgs φ φ) (zg5 H H) τ 1 z).re / 4 +
      (zfH e G (zgs φ (fun p=> -φ p))
        (zg5 H (zfa H)) τ 1 z).re / 4:=by
  have hosc:ContDiff ℝ ∞ (fun p=>phase τ φ p • H p):=(zgP hφ τ).smul hH
  rw [zEw e G hosc]
  have he:zgy (zeo (fun p=>phase τ φ p • H p))=
      zeo (fun p=>phase τ (fun q=> -φ q) p • zfa H p):=by
    rw [← zJk hosc,zPa]
  rw [he,zxq,zxq,zFA,
    mul_inv_cancel₀ (show phase τ φ z.1≠ 0 from Complex.exp_ne_zero _),one_mul,← pow_two,add_div]
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open WE zbi zeU
lemma zqx {φ ψ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (hψ:ContDiff ℝ ∞ ψ):
    ∀ j,ContDiff ℝ ∞ (zgs φ ψ j):=by
  intro j
  fin_cases j
  · exact hφ
  · exact hψ
  · exact contDiff_const
lemma zqw {H K:Base→ Fin 4→ ℂ}
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K):
    ∀ j,ContDiff ℝ ∞ (zg5 H K j):=by
  intro j
  fin_cases j
  · exact hH
  · exact hK
  · exact contDiff_const
lemma zQy {U:Set Base} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ}
    {H:Base→ Fin 4→ ℂ} (hs:0 < s) (hC:0≤ C) (hH:ContDiff ℝ ∞ H)
    (hb:WB U s m C H):WB U s m C (zfa H):=by
  apply WB.pi hU hs hC
  · intro a
    exact (Complex.conjCLE.contDiff.comp (contDiff_pi.mp hH a)).contDiffOn
  · intro a
    have hh:=(hb.component hU hs.le hC hH.contDiffOn a).linear hU hs.le
      (contDiff_pi.mp hH a).contDiffOn Complex.conjCLE.toContinuousLinearMap
    apply hh.mono_const
    apply mul_le_of_le_one_left hC
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
namespace Perturbation
public def zeK {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):ℝ:=
  (conjugated P ε G (zgs φ (fun p=> -φ p)) (zg5 H (zfa H)) τ 1 (p,t)).re / 4
lemma zF8 {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hO:IsOpen O) (hP: ∀ l,(P l).zam O)
    {G:Base→ Space} {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H)
    (hQ:Set.MapsTo (lowJet G) U O) (ε τ t:ℝ):
    ContDiffOn ℝ ∞ (zeK P ε G φ H τ t) U:=by
  have hs:=fun l=>zrB (hP l) hG (zqx hφ hφ.neg)
    (zqw hH (zsZ hH)) hO hQ τ 1 t
  exact (Complex.reCLM.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun l _=>(hs l).const_smul (ε ^ (l.val + 1)))).div_const 4
lemma XBi {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (H:Base→ Fin 4→ ℂ) (s τ ε C:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ φ→ ContDiff ℝ ∞ H→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      WB U s (m + order P) C H→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (D * ε * C ^ 2 / τ ^ loss P) (zeK P ε G φ H τ t):=by
  obtain ⟨D,hD,hd⟩:=zC2 hU hO hQ hQO P hP m B F hB hF
  refine ⟨D / 4,div_nonneg hD (by norm_num),?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ hGb hHb hφb t ht
  have hpb: ∀ j v,WB U s (m + order P) F
      (fun p=>fderiv ℝ (zgs φ (fun p=> -φ p) j) p (cvV v)):=by
    intro j v
    fin_cases j
    · exact hφb v
    · have hh:=(hφb v).neg hU.uniqueDiffOn
        ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).contDiffOn
      change WB U s (m + order P) F
        (fun p=>fderiv ℝ (fun q=> -φ q) p (cvV v))
      simpa only [fderiv_fun_neg,neg_apply] using hh
    · change WB U s (m + order P) F (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
      simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
        (zdF U s (m + order P)).mono_const hF
  have hhb: ∀ j,WB U s (m + order P) (![C,C,1] j) (zg5 H (zfa H) j):=by
    intro j
    fin_cases j
    · exact hHb
    · exact zQy hU.uniqueDiffOn hs hC.le hH hHb
    · exact (zdF U s (m + order P)).mono_const zero_le_one
  have hh:=hd G (zgs φ (fun p=> -φ p)) (zg5 H (zfa H)) s τ ε ![C,C,1]
    hτ hs hτs hs1 hε hε1 (fun j=>by fin_cases j; exact hC; exact hC; norm_num)
    hG (zqx hφ hφ.neg) (zqw hH (zsZ hH))
    hGQ hGb hhb hpb t ht 1
  have hsm:ContDiffOn ℝ ∞ (fun p=>conjugated P ε G
      (zgs φ (fun p=> -φ p)) (zg5 H (zfa H)) τ 1 (p,t)) U:=
    ContDiffOn.sum fun l _=>
      (zrB (hP l) hG (zqx hφ hφ.neg)
        (zqw hH (zsZ hH)) hO (fun _ hp=>hQO (hGQ hp)) τ 1 t).const_smul _
  have hr:=hh.linear hU.uniqueDiffOn hs.le hsm Complex.reCLM
  have hn:0≤ D * ε * (C * C * 1) / τ ^ loss P:=by positivity
  have hr':=hr.mono_const (mul_le_of_le_one_left hn (by simp:‖Complex.reCLM‖ ≤ 1))
  have hf:=hr'.const_smul hU.uniqueDiffOn (Complex.reCLM.contDiff.comp_contDiffOn hsm) (1 / 4:ℝ)
  convert hf using 1
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one,show (1:Fin 3)≤ 1 by decide,
      show ¬ (2:Fin 3)≤ 1 by decide,↓reduceIte,abs_of_pos (by norm_num:(0:ℝ) < 1 / 4)]
    ring
  · funext p
    simp only [zeK,Function.comp_def,Complex.reCLM_apply,smul_eq_mul]
    ring
end Perturbation
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open WE zbi zeU
public def zNS (e:Expression) (G:Base→ Space) (z:Base × ℝ):
    zg9→ₗ[ℂ] zg9→ₗ[ℂ] ℂ where
  toFun J:={
    toFun:=fun K=>zeJ e G J K z
    map_add':=fun K L=>zA4 e G J K L z
    map_smul':=fun c K=>zF6 e G J K c z }
  map_add' J K:=by
    ext L
    exact zF4 e G J K L z
  map_smul' c J:=by
    ext K
    exact zF5 e G J K c z
lemma ZdB {ι κ:Type*} (a:Finset ι) (b:Finset κ)
    (e:Expression) (G:Base→ Space) (J:ι→ zg9) (K:κ→ zg9)
    (z:Base × ℝ):
    zeJ e G (∑ i∈ a,J i) (∑ j∈ b,K j) z=
      ∑ i∈ a,∑ j∈ b,zeJ e G (J i) (K j) z:=by
  change zNS e G z (∑ i∈ a,J i) (∑ j∈ b,K j)=_
  rw [map_sum]
  simp only [LinearMap.sum_apply,map_sum]
  rw [Finset.sum_comm]
  rfl
lemma zJj {H K:Base→ Fin 4→ ℂ}
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K):
    zeo (fun p=>H p + K p)=zeo H + zeo K:=by
  funext w a p
  exact congrFun (zVO (contDiff_pi.mp hH a) (contDiff_pi.mp hK a)
    (w.map cvV)) p
lemma Zqg:zeo (0:Base→ Fin 4→ ℂ)=0:=by
  funext w a p
  exact congrFun (zz2 (w.map cvV)) p
lemma Zqf {ι:Type*} (a:Finset ι) (H:ι→ Base→ Fin 4→ ℂ)
    (hH: ∀ i∈ a,ContDiff ℝ ∞ (H i)):
    zeo (fun p=> ∑ i∈ a,H i p)= ∑ i∈ a,zeo (H i):=by
  classical
  induction a using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    exact Zqg
  | @insert i a hi ih=>
    have hsm:ContDiff ℝ ∞ (fun p=> ∑ j∈ a,H j p):=
      ContDiff.sum (fun j hj=>hH j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    rw [zJj (hH i (Finset.mem_insert_self _ _)) hsm,
      ih (fun j hj=>hH j (Finset.mem_insert_of_mem hj))]
lemma ZSM {ι:Type*} (a:Finset ι) (J:ι→ zg9):
    zgy (∑ i∈ a,J i)= ∑ i∈ a,zgy (J i):=by
  funext w b p
  simp [zgy,Finset.sum_apply,star_sum]
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open zbi zeU
lemma ZSJ (J K:zg9):
    zgy (J + K)=zgy J + zgy K:=by
  funext w a p
  exact star_add _ _
lemma Zdz (e:Expression) (G:Base→ Space)
    {φ:Base→ ℝ} {H K:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hK:ContDiff ℝ ∞ K) (τ:ℝ) (z:Base × ℝ):
    zeJ e G (zeo (fun p=>phase τ φ p • H p))
      (zgy (zeo (fun p=>phase τ φ p • K p))) z=
      zfH e G (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) τ 1 z:=by
  have hsm:ContDiff ℝ ∞ (fun p=>phase τ φ p • K p):=(zgP hφ τ).smul hK
  rw [← zJk hsm,zPa,zxq,
    zFA,mul_inv_cancel₀ (show phase τ φ z.1≠ 0 from Complex.exp_ne_zero _),one_mul]
namespace Perturbation
public def ze8 {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):ℝ:=
  ∑ l,ε ^ (l.val + 1) *
    (zeJ (P l) G (zeo (fun p=>phase τ φ p • H p))
      (zgy (zeo (fun p=>phase τ φ p • K p))) (p,t)).re / 4
lemma ZdG {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (L:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ (fun x=>H x + K x) L τ t p=
      ze8 P ε G φ H L τ t p + ze8 P ε G φ K L τ t p:=by
  have he:(fun x=>phase τ φ x • (H x + K x))=
      fun x=>phase τ φ x • H x + phase τ φ x • K x:=by funext x; exact smul_add _ _ _
  simp only [ze8,he,zJj (H:=fun p=>phase τ φ p • H p) (K:=fun p=>phase τ φ p • K p)
    ((zgP hφ τ).smul hH)
    ((zgP hφ τ).smul hK),zF4,Complex.add_re,mul_add,add_div,
    Finset.sum_add_distrib]
lemma ZdH {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (L:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ L (fun x=>H x + K x) τ t p=
      ze8 P ε G φ L H τ t p + ze8 P ε G φ L K τ t p:=by
  have he:(fun x=>phase τ φ x • (H x + K x))=
      fun x=>phase τ φ x • H x + phase τ φ x • K x:=by funext x; exact smul_add _ _ _
  simp only [ze8,he,zJj (H:=fun p=>phase τ φ p • H p) (K:=fun p=>phase τ φ p • K p)
    ((zgP hφ τ).smul hH)
    ((zgP hφ τ).smul hK),ZSJ,zA4,
    Complex.add_re,mul_add,add_div,Finset.sum_add_distrib]
lemma zA9 {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) {H:Base→ Fin 4→ ℂ}
    (hH:ContDiff ℝ ∞ H) (τ t:ℝ) (p:Base):
    ze8 P ε G φ H H τ t p=zeK P ε G φ H τ t p:=by
  simp only [ze8,Zdz _ G hφ hH,
    zeK,conjugated,Complex.re_sum,Complex.real_smul,
    Finset.sum_div,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
end Perturbation
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.Perturbation
lemma ZMC {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (L:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ (fun x=>H x - K x) L τ t p=
      ze8 P ε G φ H L τ t p - ze8 P ε G φ K L τ t p:=by
  have hh:=ZdG P ε G hφ (hH.sub hK) hK L τ t p
  have he:(fun x=>(H x - K x) + K x)=H:=by funext x; exact sub_add_cancel _ _
  rw [he] at hh
  exact eq_sub_of_add_eq hh.symm
lemma ZMD {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (L:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ L (fun x=>H x - K x) τ t p=
      ze8 P ε G φ L H τ t p - ze8 P ε G φ L K τ t p:=by
  have hh:=ZdH P ε G hφ (hH.sub hK) hK L τ t p
  have he:(fun x=>(H x - K x) + K x)=H:=by funext x; exact sub_add_cancel _ _
  rw [he] at hh
  exact eq_sub_of_add_eq hh.symm
lemma ZMz {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (τ t:ℝ) (p:Base):
    zeK P ε G φ H τ t p - zeK P ε G φ K τ t p=
      ze8 P ε G φ (fun x=>H x - K x) H τ t p +
        ze8 P ε G φ K (fun x=>H x - K x) τ t p:=by
  rw [ZMC P ε G hφ hH hK,
    ZMD P ε G hφ hH hK,
    zA9 P ε G hφ hH,zA9 P ε G hφ hK]
  ring
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE zbi zeU
lemma ZdI {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (H:Base→ Fin 4→ ℂ)
    {K:Base→ Fin 4→ ℂ} (hK:ContDiff ℝ ∞ K) (τ t:ℝ) (p:Base):
    ze8 P ε G φ H K τ t p=
      (conjugated P ε G (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) τ 1 (p,t)).re / 4:=by
  simp only [ze8,Zdz _ G hφ hK,
    conjugated,Complex.re_sum,Complex.real_smul,Finset.sum_div,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
lemma ZMB {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (H K:Base→ Fin 4→ ℂ) (s τ ε C D:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→ 0 < D→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ φ→ ContDiff ℝ ∞ H→ ContDiff ℝ ∞ K→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      WB U s (m + order P) C H→ WB U s (m + order P) D K→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C * D / τ ^ loss P) (ze8 P ε G φ H K τ t):=by
  obtain ⟨E,hE,he⟩:=zC2 hU hO hQ hQO P hP m B F hB hF
  refine ⟨E / 4,div_nonneg hE (by norm_num),?_⟩
  intro G φ H K s τ ε C D hτ hs hτs hs1 hε hε1 hC hD hG hφ hH hK hGQ hGb hHb hKb hφb t ht
  have hpb: ∀ j v,WB U s (m + order P) F
      (fun p=>fderiv ℝ (zgs φ (fun p=> -φ p) j) p (cvV v)):=by
    intro j v
    fin_cases j
    · exact hφb v
    · have hh:=(hφb v).neg hU.uniqueDiffOn
        ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).contDiffOn
      change WB U s (m + order P) F
        (fun p=>fderiv ℝ (fun q=> -φ q) p (cvV v))
      simpa only [fderiv_fun_neg,neg_apply] using hh
    · change WB U s (m + order P) F (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
      simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
        (zdF U s (m + order P)).mono_const hF
  have hhb: ∀ j,WB U s (m + order P) (![C,D,1] j) (zg5 H (zfa K) j):=by
    intro j
    fin_cases j
    · exact hHb
    · exact zQy hU.uniqueDiffOn hs hD.le hK hKb
    · exact (zdF U s (m + order P)).mono_const zero_le_one
  have hh:=he G (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) s τ ε ![C,D,1]
    hτ hs hτs hs1 hε hε1 (fun j=>by fin_cases j; exact hC; exact hD; norm_num)
    hG (zqx hφ hφ.neg) (zqw hH (zsZ hK))
    hGQ hGb hhb hpb t ht 1
  have hsm:ContDiffOn ℝ ∞ (fun p=>conjugated P ε G
      (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) τ 1 (p,t)) U:=
    ContDiffOn.sum fun l _=>
      (zrB (hP l) hG (zqx hφ hφ.neg)
        (zqw hH (zsZ hK)) hO (fun _ hp=>hQO (hGQ hp)) τ 1 t).const_smul _
  have hr:=hh.linear hU.uniqueDiffOn hs.le hsm Complex.reCLM
  have hn:0≤ E * ε * (C * D * 1) / τ ^ loss P:=by positivity
  have hr':=hr.mono_const (mul_le_of_le_one_left hn (by simp:‖Complex.reCLM‖ ≤ 1))
  have hf:=hr'.const_smul hU.uniqueDiffOn (Complex.reCLM.contDiff.comp_contDiffOn hsm) (1 / 4:ℝ)
  have hfun:(fun p=>(1 / 4:ℝ) • Complex.reCLM
      (conjugated P ε G (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) τ 1 (p,t)))=
      ze8 P ε G φ H K τ t:=by
    funext p
    rw [ZdI P ε G hφ H hK]
    simp only [Complex.reCLM_apply,smul_eq_mul]
    ring
  change WB U s m _ _ at hf
  rw [Function.comp_def,hfun] at hf
  convert hf using 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,show (1:Fin 3)≤ 1 by decide,
    show ¬ (2:Fin 3)≤ 1 by decide,↓reduceIte,abs_of_pos (by norm_num:(0:ℝ) < 1 / 4)]
  ring
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE
lemma ZMF {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ 0 K τ t p=0:=by
  have hh:=ZdG P ε G hφ
    (H:=0) (K:=0) contDiff_const contDiff_const K τ t p
  have he:(fun x=>(0:Base→ Fin 4→ ℂ) x + (0:Base→ Fin 4→ ℂ) x)=0:=by
    funext x
    exact zero_add _
  rw [he] at hh
  linarith
lemma ZMH {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (H:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ H 0 τ t p=0:=by
  have hh:=ZdH P ε G hφ
    (H:=0) (K:=0) contDiff_const contDiff_const H τ t p
  have he:(fun x=>(0:Base→ Fin 4→ ℂ) x + (0:Base→ Fin 4→ ℂ) x)=0:=by
    funext x
    exact zero_add _
  rw [he] at hh
  linarith
lemma ZgX {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (_hG:ContDiff ℝ ∞ G) (_hφ:ContDiff ℝ ∞ φ) (K:Compacts Base)
      (H J:zah (F:=Fin 4→ ℂ) K) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * zal K s (m + order P) H *
          zal K s (m + order P) J / τ ^ loss P)
          (ze8 P ε G φ H J τ t):=by
  obtain ⟨E,hE,he⟩:=ZMB hU hO hQ hQO P hP m B F hB hF
  refine ⟨E,hE,?_⟩
  intro G φ hG hφ K H J s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  let C:=zal K s (m + order P) H
  let D:=zal K s (m + order P) J
  have hC:0≤ C:=apply_nonneg _ _
  have hD:0≤ D:=apply_nonneg _ _
  change WB U s m (E * ε * C * D / τ ^ loss P) _
  by_cases hC0:C=0
  · have hH0:H=0:=zGX s (m + order P) hC0
    have hfun:(H:Base→ Fin 4→ ℂ)=0:=congrArg
      (fun Z:zah (F:=Fin 4→ ℂ) K=>(Z:Base→ Fin 4→ ℂ)) hH0
    have hz:ze8 P ε G φ H J τ t=0:=by
      funext x
      rw [hfun]
      exact ZMF P ε G hφ J τ t x
    rw [hC0,mul_zero,zero_mul,zero_div,hz]
    exact zdF U s m
  by_cases hD0:D=0
  · have hJ0:J=0:=zGX s (m + order P) hD0
    have hfun:(J:Base→ Fin 4→ ℂ)=0:=congrArg
      (fun Z:zah (F:=Fin 4→ ℂ) K=>(Z:Base→ Fin 4→ ℂ)) hJ0
    have hz:ze8 P ε G φ H J τ t=0:=by
      funext x
      rw [hfun]
      exact ZMH P ε G hφ H τ t x
    rw [hD0,mul_zero,zero_div,hz]
    exact zdF U s m
  exact he G φ H J s τ ε C D hτ hs hτs hs1 hε hε1
    (lt_of_le_of_ne hC (Ne.symm hC0)) (lt_of_le_of_ne hD (Ne.symm hD0))
    hG hφ H.contDiff J.contDiff hGQ hGb
    ((zdl s (m + order P) H).zcr hU)
    ((zdl s (m + order P) J).zcr hU) hφb t ht
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE
lemma ZdJ {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hO:IsOpen O) (hP: ∀ l,(P l).zam O)
    {G:Base→ Space} {φ:Base→ ℝ} {H J:Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
    (hH:ContDiff ℝ ∞ H) (hJ:ContDiff ℝ ∞ J)
    (hQ:Set.MapsTo (lowJet G) U O) (ε τ t:ℝ):
    ContDiffOn ℝ ∞ (ze8 P ε G φ H J τ t) U:=by
  have hs:=fun l=>zrB (hP l) hG (zqx hφ hφ.neg)
    (zqw hH (zsZ hJ)) hO hQ τ 1 t
  have hh:ContDiffOn ℝ ∞ (fun p=>
      (conjugated P ε G (zgs φ (fun p=> -φ p))
        (zg5 H (zfa J)) τ 1 (p,t)).re / 4) U:=
    (Complex.reCLM.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun l _=>(hs l).const_smul (ε ^ (l.val + 1)))).div_const 4
  have he:ze8 P ε G φ H J τ t=
      fun p=>(conjugated P ε G (zgs φ (fun p=> -φ p))
        (zg5 H (zfa J)) τ 1 (p,t)).re / 4:=by
    funext p
    exact ZdI P ε G hφ H hJ τ t p
  rw [he]
  exact hh
lemma ZTa {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (_hG:ContDiff ℝ ∞ G) (_hφ:ContDiff ℝ ∞ φ) (K:Compacts Base)
      (H J:zah (F:=Fin 4→ ℂ) K) (s:ℝ≥0) (τ ε A D:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0≤ A→ 0≤ D→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      zal K s (m + order P) H≤ A→
      zal K s (m + order P) J≤ A→
      zal K s (m + order P) (H - J)≤ D→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (2 * E * ε * A * D / τ ^ loss P)
          (fun p=>zeK P ε G φ H τ t p -
            zeK P ε G φ J τ t p):=by
  obtain ⟨E,hE,he⟩:=ZgX hU hO hQ hQO P hP m B F hB hF
  refine ⟨E,hE,?_⟩
  intro G φ hG hφ K H J s τ ε A D hτ hs hτs hs1 hε hε1 hA hD hGQ hGb hφb hH hJ hHJ t ht
  have h1:=he G φ hG hφ K (H - J) H s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  have h2:=he G φ hG hφ K J (H - J) s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  have h1':=h1.mono_const (show E * ε * zal K s _ (H - J) *
      zal K s _ H / τ ^ loss P≤ E * ε * D * A / τ ^ loss P by gcongr)
  have h2':=h2.mono_const (show E * ε * zal K s _ J *
      zal K s _ (H - J) / τ ^ loss P≤ E * ε * A * D / τ ^ loss P by gcongr)
  have hHQ:Set.MapsTo (lowJet G) U O:=fun _ hx=>hQO (hGQ hx)
  have hadd:=h1'.add hU.uniqueDiffOn hs.le
    (ZdJ hO hP hG hφ (H - J).contDiff H.contDiff hHQ ε τ t)
    (ZdJ hO hP hG hφ J.contDiff (H - J).contDiff hHQ ε τ t) h2'
  have hfinal:=hadd.congr (fun x _=>
    ZMz P ε G hφ (H:=H) (K:=J) H.contDiff J.contDiff τ t x)
  convert hfinal using 1
  ring
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP
open WE zbi zeU
lemma zbi.zWd (e:zbi) (G:Base→ Space)
    (J K:JetData) (z:Base × ℝ)
    (h: ∀ i w a,J i w a z.1=K i w a z.1):
    e.zcq G J z=e.zcq G K z:=by
  induction e with
  | coeff c=>rfl
  | atom i w a e ih=>simp only [zcq,h,ih]
  | add e f ihe ihf=>simp only [zcq,ihe,ihf]
lemma zNT (e:Expression) (G:Base→ Space)
    (J K:zg9) (z:Base × ℝ) (hJ: ∀ w a,J w a z.1=0):
    zeJ e G J K z=0:=by
  have he:zeJ e G J K z=zeJ e G 0 K z:=by
    apply zbi.zWd
    intro i w a
    fin_cases i
    · rfl
    · exact hJ w a
    · rfl
    · rfl
  rw [he]
  change zNS e G z 0 K=0
  rw [map_zero,LinearMap.zero_apply]
lemma zJl {H:Base→ Fin 4→ ℂ} {p:Base}
    (hp:p ∉ tsupport H) (w:List (Fin 2)) (a:Fin 4):zeo H w a p=0:=by
  apply image_eq_zero_of_notMem_tsupport
  exact fun hx=>hp (((ZhW (w.map cvV) (fun p=>H p a)).trans
    (tsupport_comp_subset (g:=fun v:Fin 4→ ℂ=>v a) rfl H)) hx)
namespace Perturbation
lemma ZMG {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ:Base→ ℝ) (H J:Base→ Fin 4→ ℂ)
    (τ t:ℝ) {p:Base} (hp:p ∉ tsupport H):
    ze8 P ε G φ H J τ t p=0:=by
  have hp':p ∉ tsupport (fun x=>phase τ φ x • H x):=
    fun hx=>hp (tsupport_smul_subset_right (phase τ φ) H hx)
  apply Finset.sum_eq_zero
  intro l _
  rw [zNT (P l) G _ _ (p,t)
    (fun w a=>zJl hp' w a)]
  simp only [Complex.zero_re,mul_zero,zero_div]
lemma ZME {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ:Base→ ℝ) (H J:Base→ Fin 4→ ℂ) (τ t:ℝ):
    tsupport (ze8 P ε G φ H J τ t) ⊆ tsupport H:=by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra hn
  exact hp (ZMG P ε G φ H J τ t hn)
lemma ZdF {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (τ t:ℝ):
    tsupport (zeK P ε G φ H τ t) ⊆ tsupport H:=by
  have he:zeK P ε G φ H τ t=ze8 P ε G φ H H τ t:=by
    funext p
    exact (zA9 P ε G hφ hH τ t p).symm
  rw [he]
  exact ZME P ε G φ H H τ t
public def zeI {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (hP: ∀ l,(P l).zam O) {G:Base→ Space} {φ:Base→ ℝ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (H:zah (F:=Fin 4→ ℂ) K) (ε τ t:ℝ):zah (F:=ℝ) K:=
  let hs:=(ZdF P ε G hφ H.contDiff τ t).trans H.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (zoM hU (hs.trans hKU)
      (zF8 hO hP hG hφ H.contDiff hQ ε τ t))
    (subset_closure.trans hs)
end Perturbation
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open zbi zeU
lemma ZAK {ι:Type*} [Fintype ι]
    (e:Expression) (G:Base→ Space) (H:ι→ Base→ Fin 4→ ℂ)
    (hH: ∀ i,ContDiff ℝ ∞ (H i)) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval
      ![G,ze9 (fun p=> ∑ i,H i p),ze9 (fun p=> ∑ i,H i p),0] z=
      (∑ i,∑ j,(zeJ e G (zeo (H i)) (zeo (H j)) z).re / 4) +
      ∑ i,∑ j,(zeJ e G (zeo (H i))
        (zgy (zeo (H j))) z).re / 4:=by
  have hsum:ContDiff ℝ ∞ (fun p=> ∑ i,H i p):=ContDiff.sum (fun i _=>hH i)
  rw [zEw e G hsum,Zqf Finset.univ H (fun i _=>hH i),
    ZSM,ZdB,ZdB]
  simp only [Complex.re_sum,Finset.sum_div,add_div]
public def zqv {ι:Type*} [Fintype ι] (τ:ℝ) (φ:ι→ Base→ ℝ)
    (H:ι→ Base→ Fin 4→ ℂ):Base→ Fin 4→ ℂ:=
  fun p=> ∑ i,phase τ (φ i) p • H i p
lemma ZAI {ι:Type*} [Fintype ι]
    (e:Expression) (G:Base→ Space) (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i)) (τ:ℝ) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval
      ![G,ze9 (zqv τ φ H),ze9 (zqv τ φ H),0] z=
      (∑ i,∑ j,((phase τ (φ i) z.1 * phase τ (φ j) z.1) *
        zfH e G (zgs (φ i) (φ j)) (zg5 (H i) (H j)) τ 1 z).re / 4) +
      ∑ i,∑ j,((phase τ (φ i) z.1 * phase τ (fun p=> -φ j p) z.1) *
        zfH e G (zgs (φ i) (fun p=> -φ j p))
          (zg5 (H i) (zfa (H j))) τ 1 z).re / 4:=by
  have hsm (i:ι):ContDiff ℝ ∞ (fun p=>phase τ (φ i) p • H i p):=
    (zgP (hφ i) τ).smul (hH i)
  rw [show zqv τ φ H=fun p=> ∑ i,phase τ (φ i) p • H i p from rfl,
    ZAK e G _ hsm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [zxq]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← zJk (hsm j),zPa,zxq]
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open zbi zeU
namespace Perturbation
public def zgQ {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ ψ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ)
    (τ t:ℝ) (p:Base):ℂ:=
  conjugated P ε G (zgs φ ψ) (zg5 H K) τ 1 (p,t) / 4
lemma ZJd (τ:ℝ) (φ ψ:Base→ ℝ) (p:Base):
    phase τ φ p * phase τ ψ p=phase τ (fun x=>φ x + ψ x) p:=by
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]
public def zsM {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):ℝ:=
  (∑ i,∑ j,(phase τ (fun x=>φ i x + φ j x) p *
    zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re) +
  ∑ i,∑ j∈ Finset.univ.erase i,
    (phase τ (fun x=>φ i x - φ j x) p *
      zgQ P ε G (φ i) (fun x=> -φ j x)
        (H i) (zfa (H j)) τ t p).re
lemma ZMA {n:ℕ}
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    zeK P ε G φ H τ t p=
      (zgQ P ε G φ (fun x=> -φ x) H (zfa H) τ t p).re:=by
  simp only [zeK,zgQ,Complex.div_ofNat_re]
lemma ZdN {n:ℕ}
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ ψ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ) (τ:ℝ) (z:Base × ℝ):
    (phase τ (fun x=>φ x + ψ x) z.1 *
      zgQ P ε G φ ψ H K τ z.2 z.1).re=
    ∑ l,ε ^ (l.val + 1) *
      ((phase τ φ z.1 * phase τ ψ z.1) *
        zfH (P l) G (zgs φ ψ) (zg5 H K) τ 1 z).re / 4:=by
  rw [← ZJd]
  simp only [zgQ,conjugated,div_eq_mul_inv,Finset.mul_sum,
    Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.inv_re,Complex.inv_im,
    Complex.normSq_ofNat]
  norm_num
  ring
lemma ZXD {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i))
    (τ:ℝ) (z:Base × ℝ):
    (∑ l:Fin n,ε ^ (l.val + 1) * ((1 / 2:ℝ) * ((P l).variations 1).eval
      ![G,ze9 (zqv τ φ H),ze9 (zqv τ φ H),0] z))=
    (∑ i,∑ j,(phase τ (fun x=>φ i x + φ j x) z.1 *
      zgQ P ε G (φ i) (φ j) (H i) (H j) τ z.2 z.1).re) +
    ∑ i,∑ j,(phase τ (fun x=>φ i x - φ j x) z.1 *
      zgQ P ε G (φ i) (fun x=> -φ j x)
        (H i) (zfa (H j)) τ z.2 z.1).re:=by
  classical
  simp only [ZAI _ G φ H hφ hH τ z,
    mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro j hj
  · simpa only [mul_div_assoc] using (ZdN P ε G (φ i) (φ j) (H i) (H j) τ z).symm
  · simpa only [mul_div_assoc,sub_eq_add_neg] using (ZdN P ε G (φ i) (fun x=> -φ j x)
      (H i) (zfa (H j)) τ z).symm
lemma ZMY {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i))
    (τ t:ℝ) (p:Base):
    (∑ l:Fin n,ε ^ (l.val + 1) * ((1 / 2:ℝ) * ((P l).variations 1).eval
      ![G,ze9 (zqv τ φ H),ze9 (zqv τ φ H),0] (p,t)))=
    (∑ i,zeK P ε G (φ i) (H i) τ t p) +
      zsM P ε G φ H τ t p:=by
  rw [ZXD P ε G φ H hφ hH τ (p,t)]
  have hrow (i:ι):
      (∑ j,(phase τ (fun x=>φ i x - φ j x) p *
        zgQ P ε G (φ i) (fun x=> -φ j x)
          (H i) (zfa (H j)) τ t p).re)=
      zeK P ε G (φ i) (H i) τ t p +
      ∑ j∈ Finset.univ.erase i,(phase τ (fun x=>φ i x - φ j x) p *
        zgQ P ε G (φ i) (fun x=> -φ j x)
          (H i) (zfa (H j)) τ t p).re:=by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    have hz:phase τ (fun _:Base=>(0:ℝ)) p=1:=by simp [phase]
    simp only [sub_self,hz,one_mul,ZMA]
    ring
  simp only [hrow,Finset.sum_add_distrib,zsM]
  ring
end Perturbation
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP
open zbi zeU WE
lemma ZMp (e:Expression) (G:Base→ Space)
    (J K:zg9) (z:Base × ℝ) (hK: ∀ w a,K w a z.1=0):
    zeJ e G J K z=0:=by
  have he:zeJ e G J K z=zeJ e G J 0 z:=by
    apply zbi.zWd
    intro i w a
    fin_cases i
    · rfl
    · rfl
    · exact hK w a
    · rfl
  rw [he]
  change zNS e G z J 0=0
  exact map_zero _
namespace Perturbation
lemma zGa {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hO:IsOpen O) (hP: ∀ l,(P l).zam O)
    {G:Base→ Space} {φ ψ:Base→ ℝ} {H K:Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ) (hψ:ContDiff ℝ ∞ ψ)
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (hQ:Set.MapsTo (lowJet G) U O) (ε τ t:ℝ):
    ContDiffOn ℝ ∞ (zgQ P ε G φ ψ H K τ t) U:=by
  exact (ContDiffOn.sum fun l _=>
    (zrB (hP l) hG (zqx hφ hψ)
      (zqw hH hK) hO hQ τ 1 t).const_smul _).div_const 4
lemma ZMM {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ ψ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ)
    (τ t:ℝ) {p:Base} (hp:p ∉ tsupport H ∩ tsupport K):
    zgQ P ε G φ ψ H K τ t p=0:=by
  have hz (l:Fin n):zfH (P l) G (zgs φ ψ)
      (zg5 H K) τ 1 (p,t)=0:=by
    have hn:phase τ φ p * phase τ ψ p≠ 0:=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have he:zeJ (P l) G (zeo (fun x=>phase τ φ x • H x))
        (zeo (fun x=>phase τ ψ x • K x)) (p,t)=0:=by
      by_cases hH:p∈ tsupport H
      · have hK:p ∉ tsupport K:=fun hk=>hp ⟨hH,hk⟩
        have hk:p ∉ tsupport (fun x=>phase τ ψ x • K x):=
          fun hx=>hK (tsupport_smul_subset_right (phase τ ψ) K hx)
        exact ZMp (P l) G _ _ _
          (fun w a=>zJl hk w a)
      · have hh:p ∉ tsupport (fun x=>phase τ φ x • H x):=
          fun hx=>hH (tsupport_smul_subset_right (phase τ φ) H hx)
        exact zNT (P l) G _ _ _
          (fun w a=>zJl hh w a)
    rw [zxq] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  simp only [zgQ,conjugated,hz,smul_zero,Finset.sum_const_zero,
    zero_div]
lemma zGb {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ ψ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ) (τ t:ℝ):
    tsupport (zgQ P ε G φ ψ H K τ t) ⊆ tsupport H ∩ tsupport K:=by
  apply closure_minimal _ ((isClosed_tsupport H).inter (isClosed_tsupport K))
  intro p hp
  by_contra hn
  exact hp (ZMM P ε G φ ψ H K τ t hn)
public def XxT {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (hP: ∀ l,(P l).zam O) {G:Base→ Space} {φ ψ:Base→ ℝ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ) (hψ:ContDiff ℝ ∞ ψ)
    (hQ:Set.MapsTo (lowJet G) U O) (C:Compacts Base) (hCU:(C:Set Base) ⊆ U)
    (H K:Base→ Fin 4→ ℂ) (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (hC:tsupport H ∩ tsupport K ⊆ C) (ε τ t:ℝ):zah (F:=ℂ) C:=
  let hs:=(zGb P ε G φ ψ H K τ t).trans hC
  ContDiffMapSupportedIn.of_support_subset
    (zoM hU (hs.trans hCU)
      (zGa hO hP hG hφ hψ hH hK hQ ε τ t))
    (subset_closure.trans hs)
end Perturbation
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open zeU
public def zxr {ι:Type*} (φ:ι→ Base→ ℝ):
    RM.zb4 ι→ Base→ ℝ
  | .inl i=>fun p=>2 * φ i p
  | .inr ⟨i,j,b⟩=>if b then (fun p=>φ i p - φ j p) else (fun p=>φ i p + φ j p)
public def zmc {n:ℕ} {ι:Type*}
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ):
    RM.zb4 ι→ Base→ ℂ
  | .inl i=>zgQ P ε G (φ i) (φ i) (H i) (H i) τ t
  | .inr ⟨i,j,b⟩=>if b then
      zgQ P ε G (φ i) (fun p=> -φ j p) (H i) (zfa (H j)) τ t
    else zgQ P ε G (φ i) (φ j) (H i) (H j) τ t
public def zA7 {ι:Type*} (S:ι→ Set Base):
    RM.zb4 ι→ Set Base
  | .inl i=>S i
  | .inr ⟨i,j,_⟩=>S i ∩ S j
lemma ZSN (H:Base→ Fin 4→ ℂ):tsupport (zfa H) ⊆ tsupport H:=by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra hn
  apply hp
  funext a
  simp only [zfa,image_eq_zero_of_notMem_tsupport hn,Pi.zero_apply,star_zero]
lemma ZMx {n:ℕ} {ι:Type*}
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    {S:ι→ Set Base} (hH: ∀ i,tsupport (H i) ⊆ S i):
    ∀ l,tsupport (zmc P ε G φ H τ t l) ⊆ zA7 S l:=by
  intro l
  rcases l with i | ⟨i,j,b⟩
  · exact (zGb P ε G (φ i) (φ i) (H i) (H i) τ t).trans
      (fun _ hp=>hH i hp.1)
  · cases b
    · exact (zGb P ε G (φ i) (φ j) (H i) (H j) τ t).trans
        (Set.inter_subset_inter (hH i) (hH j))
    · exact (zGb P ε G (φ i) (fun p=> -φ j p)
        (H i) (zfa (H j)) τ t).trans
        (Set.inter_subset_inter (hH i) ((ZSN (H j)).trans (hH j)))
lemma ZMI {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    zsM P ε G φ H τ t p=
      ∑ l:RM.zb4 ι,
        (phase τ (zxr φ l) p * zmc P ε G φ H τ t l p).re:=by
  have hsplit (i:ι):
      (∑ j,(phase τ (fun x=>φ i x + φ j x) p *
        zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re)=
      (phase τ (fun x=>2 * φ i x) p *
        zgQ P ε G (φ i) (φ i) (H i) (H i) τ t p).re +
      ∑ j∈ Finset.univ.erase i,(phase τ (fun x=>φ i x + φ j x) p *
        zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re:=by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    have hh:(fun x=>φ i x + φ i x)=(fun x=>2 * φ i x):=by funext x; ring
    rw [hh,add_comm]
  rw [zsM,Fintype.sum_sum_type]
  simp only [hsplit,Finset.sum_add_distrib]
  change _=_ + ∑ l:Σ i:ι,{j:ι // j≠ i} × Bool,_
  rw [Fintype.sum_sigma]
  have hcross:
      (∑ i,∑ j∈ Finset.univ.erase i,(phase τ (fun x=>φ i x + φ j x) p *
        zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re) +
      (∑ i,∑ j∈ Finset.univ.erase i,(phase τ (fun x=>φ i x - φ j x) p *
        zgQ P ε G (φ i) (fun x=> -φ j x) (H i) (zfa (H j)) τ t p).re)=
      ∑ i,∑ l:{j:ι // j≠ i} × Bool,
        (phase τ (zxr φ (.inr ⟨i,l⟩)) p *
          zmc P ε G φ H τ t (.inr ⟨i,l⟩) p).re:=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
    trans ∑ j:{j:ι // j≠ i},
      ((phase τ (fun x=>φ i x + φ j x) p *
        zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re +
       (phase τ (fun x=>φ i x - φ j x) p *
        zgQ P ε G (φ i) (fun x=> -φ j x)
          (H i) (zfa (H j)) τ t p).re)
    · exact Finset.sum_subtype (Finset.univ.erase i) (fun j=>by simp) _
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_bool]
    simp only [zxr,zmc,Bool.false_eq_true,↓reduceIte]
    ring
  change (_ + _) + _=_ + _
  rw [add_assoc,hcross]
  rfl
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open zbi zeU
public abbrev zaB (φ:Base→ ℝ):SM.Base→ ℝ:=φ ∘ pI.symm
public abbrev zcM (H:Base→ Fin 4→ ℂ):SM.Field 4:=H ∘ pI.symm
lemma zzl (τ:ℝ) (φ:Base→ ℝ) (x:Base):
    zav.phase (φ x / τ)=phase τ φ x:=by
  simp only [zav.phase,phase,Complex.ofReal_div]
  congr 1
  ring
lemma ZNS {ι:Type*} [Fintype ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ):
    ze9 (zqv τ φ H)=
      zav.zew τ (fun i=>zaB (φ i))
        (fun i=>zcM (H i)) ∘ pI:=by
  funext x a
  simp only [ze9,zqv,Finset.sum_apply,Complex.re_sum,
    zav.zew,Function.comp_apply,zav.displacement,
    zav.zcV,zav.realPart,zaB,zcM,
    pI.symm_apply_apply,Pi.smul_apply,smul_eq_mul,zzl]
lemma Zse {ι:Type*} (φ:ι→ Base→ ℝ)
    (l:RM.zb4 ι) (x:SM.Base):
    zxr φ l (pI.symm x)=
      RM.zgv (fun i=>zaB (φ i)) l x:=by
  rcases l with i | ⟨i,j,b⟩
  · rfl
  · cases b <;> rfl
public def zc5 {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4) (t:ℝ):SM.Base→ Fin 3→ ℝ:=
  fun p k=> ∑ l,ε ^ (l.val + 1) * ((1 / 2:ℝ) * ((P k l).variations 1).eval
    ![G,X ∘ pI,X ∘ pI,0] (pI.symm p,t))
public def znK {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ):
    SM.Base→ Fin 3→ ℝ:=
  fun p k=> ∑ i,zeK (P k) ε G (φ i) (H i) τ t (pI.symm p)
public def zoQ {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    (l:RM.zb4 ι):SM.Tensor:=
  fun p k=>zmc (P k) ε G φ H τ t l (pI.symm p)
lemma zUG {n:ℕ} {ι:Type*}
    [Fintype ι] [DecidableEq ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i)) (τ t:ℝ):
    let X:=zav.zew τ (fun i=>zaB (φ i))
      (fun i=>zcM (H i))
    zc5 P ε G X t=
      znK P ε G φ H τ t +
        fun p=> ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun i=>zaB (φ i)) l)
            (zoQ P ε G φ H τ t l) p:=by
  dsimp only
  funext p k
  unfold zc5
  rw [← ZNS τ φ H]
  rw [ZMY (P k) ε G φ H hφ hH τ t (pI.symm p),
    ZMI]
  simp only [Pi.add_apply,Finset.sum_apply,znK]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  simp only [zav.displacement,zav.zcV,zav.realPart,
    Pi.smul_apply,smul_eq_mul,zoQ]
  rw [← Zse φ l p]
  exact congrArg Complex.re (congrArg (fun z:ℂ=>z *
    zmc (P k) ε G φ H τ t l (pI.symm p))
      (zzl τ (zxr φ l) (pI.symm p))).symm
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zeU
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
public def zuI (hO:IsOpen O) (hU:IsOpen U)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ):
    zah (F:=Fin 4→ ℂ) (zad K)→ₗ[ℝ]
      zah (F:=zae.zbg) (zad K):=
  zx7 pI K
    (zvj hO hU P hP hG hQ K hKU hφ τ ε 0)
lemma ZIt {Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (B F:ℕ→ ℝ) (hB: ∀ m,1≤ B m) (hF: ∀ m,0≤ F m):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ m,WB U s (m + zat P) (B m) (lowJet G))→
      (∀ m v,WB U s (m + zat P) (F m)
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ m Z,zal (zad K) s m
        (zuI hO hU P hP hG (fun _ hp=>hQO (hGQ hp))
          K hKU hφ τ ε Z)≤
        ε / τ ^ zaK P * D m * zal (zad K) s (m + zat P) Z:=by
  have hex (m:ℕ):=Zht hU hO hQ hQO P hP K hKU m (B m) (F m) (hB m) (hF m)
  choose D hD hd using hex
  refine ⟨D,hD,?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m Z
  have hl:=hd m G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1
    (hGb m) (hφb m) 0 (by simp)
  have ht:=ZhU pI K
    (zvj hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε 0)
    hs m (m + zat P) (D m * ε / τ ^ zaK P) hl Z
  change zal _ s m (zx7 pI K _ Z)≤ _
  convert ht using 1
  ring
lemma ZIu
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zad K)):
    zeY P ε G (zav.displacement τ (zaB φ) Z) 0=
      zav.displacement τ (zaB φ)
        (zuI hO hU P hP hG hQ K hKU hφ τ ε Z):=by
  let H:=(zke pI K).symm Z
  have hf:zav.displacement τ (zaB φ) Z ∘ pI=
      ze9 (fun x=>phase τ φ x • H x):=by
    funext x a
    change (zav.phase (φ (pI.symm (pI x)) / τ) *
      Z (pI x) a).re=(phase τ φ x * H x a).re
    rw [pI.symm_apply_apply,zzl]
    rfl
  funext p k
  change linearized (P k) ε G
      (zav.displacement τ (zaB φ) Z ∘ pI) 0
      (pI.symm p)=
    (zav.phase (φ (pI.symm p) / τ) *
      zmC hO hU (P k) (hP k) hG hQ K hKU hφ τ ε 0 H (pI.symm p)).re
  rw [zzl,hf,zTz hO hU (P k) (hP k) hG hQ K hKU hφ τ ε 0 H]
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
lemma zR4 (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts SM.Base)
    (hK:(K:Set SM.Base) ⊆ e.source) (φ:SM.Base→ ℝ)
    (hphase: ∀ x∈ e.source,(e x).1=φ x) (τ:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK))
    {y:SM.Base} (hy:y∈ e.target):
    zav.displacement τ φ (zfi e he K hK Z) (e.symm y)=
      RM.realOsc τ Z y:=by
  rw [RM.zuX]
  have hp:=hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  have hz:zfi e he K hK Z (e.symm y)=Z y:=by
    rw [zyK,Set.indicator_of_mem (e.map_target hy)]
    simp only [Function.comp_apply,e.right_inv hy]
  simp only [zav.displacement,← hp,hz]
public def zkR (hO:IsOpen O) (hU:IsOpen U)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source):
    zah (F:=Fin 4→ ℂ) (zbv e (zad K) hKe)→ₗ[ℝ]
      zah (F:=zbg) (zbv e (zad K) hKe):=
  zCS e (zad K) hKe he hi
    (zuI hO hU P hP hG hQ K hKU hφ τ ε)
lemma ZIq
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e (zad K) hKe))
    {y:SM.Base} (hy:y∈ e.target):
    let X:=zav.displacement τ (zaB φ) (zfi e he (zad K) hKe Z)
    zcS e.symm y (zeY P ε G X 0 (e.symm y))=
      RM.realOsc τ (zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z) y:=by
  dsimp only
  rw [ZIu hO hU P hP hG hQ K hKU hφ τ ε]
  have hp:=hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  rw [RM.zuX]
  change zcS e.symm y (zav.zcV (zaB φ (e.symm y) / τ)
      ((zuI hO hU P hP hG hQ K hKU hφ τ ε)
        (zfi e he (zad K) hKe Z) (e.symm y)))=
    zav.zcV (y.1 / τ)
      (zkf e hi (zad K) hKe
        ((zuI hO hU P hP hG hQ K hKU hφ τ ε)
          (zfi e he (zad K) hKe Z)) y)
  rw [zvi,Set.indicator_of_mem hy,← hp]
  exact (zN8 (fderiv ℝ e.symm y) _ _).symm
lemma ZmT (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
    {F:RM.RField 4} (hF:ContDiff ℝ ∞ F) {φ:SM.Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (hphase: ∀ x∈ e.source,(e x).1=φ x) (τ:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK))
    {y:SM.Base} (hy:y∈ e.target):
    let X:=zav.displacement τ φ (zfi e he K hK Z)
    zcS e.symm y (RM.zbA F X (e.symm y))=
      RM.zbA (F ∘ e.symm) (RM.realOsc τ Z) y:=by
  let X:=zav.displacement τ φ (zfi e he K hK Z)
  have hX:ContDiff ℝ ∞ X:=contDiffOn_univ.mp
    (RM.zjq hφ.contDiffOn (zfi e he K hK Z).contDiff.contDiffOn τ)
  have hid:X ∘ e.symm=ᶠ[nhds y] RM.realOsc τ Z:=by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact zR4 e he K hK φ hphase τ Z hz
  have hc:=RM.zGd (hF.differentiable (by simp) _)
    (hX.differentiable (by simp) _) ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
  exact hc.symm.trans (RM.zsN hid)
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
lemma Zd5 {n:ℕ} (τ:ℝ) (Z W:SM.Field n) (p:SM.Base):
    realOsc τ (Z + W) p=realOsc τ Z p + realOsc τ W p:=by
  ext k
  simp [realOsc,SM.oscillate,zav.realPart,mul_add]
lemma ZNs {n:ℕ} {F:RField n} {Z:SM.Field n}
    {p:SM.Base} (hF:DifferentiableAt ℝ F p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ):
    zbA F (realOsc τ Z) p=
      realOsc τ (SM.zfj τ (fun q=>complexify (F q)) Z) p:=by
  have hr:=zxu hF hZ τ (0:SM.Tensor)
  have hz:realOsc τ (0:SM.Tensor) p=0:=by
    ext k
    simp [realOsc,SM.oscillate,zav.realPart]
  rw [hz,sub_zero] at hr
  have he:SM.residual τ (fun q=>complexify (F q)) 0 Z=
      SM.zfj τ (fun q=>complexify (F q)) Z:=by
    funext q
    simp only [SM.residual,Pi.zero_apply,sub_zero]
  rwa [he] at hr
end SR.RM
namespace SR.JP.Perturbation
open zae
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
lemma Zb1
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e (zad K) hKe))
    {y:SM.Base} (hy:y∈ e.target):
    let X:=zav.displacement τ (zaB φ) (zfi e he (zad K) hKe Z)
    let F:=(G ∘ pI.symm) ∘ e.symm
    let R:=zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
    zcS e.symm y (zcU P ε G X (e.symm y))=
      RM.realOsc τ (SM.zfj τ (fun p=>RM.complexify (F p)) Z + (R Z:SM.Tensor)) y:=by
  dsimp only
  change zcS e.symm y
    (RM.zbA (G ∘ pI.symm) _ (e.symm y) +
      zeY P ε G _ 0 (e.symm y))=_
  rw [map_add,ZmT e he hi (zad K) hKe
    (hG.comp pI.symm.contDiff)
    (hφ.comp pI.symm.contDiff) hphase τ Z hy,
    ZIq hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe hphase Z hy]
  have hF:DifferentiableAt ℝ ((G ∘ pI.symm) ∘ e.symm) y:=
    ((hG.comp pI.symm.contDiff).differentiable (by simp) _).comp y
      ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
  rw [RM.ZNs hF (Z.contDiff.differentiable (by simp) y) τ,
    RM.Zd5]
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
    (φ:SM.Base→ ℝ) (hphase: ∀ x∈ e.source,(e x).1=φ x)
include hphase in
lemma ZmO (τ:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK)):
    zav.displacement τ φ (zfi e he K hK Z)=
      e.source.indicator (RM.realOsc τ Z ∘ e):=by
  funext x
  by_cases hx:x∈ e.source
  · rw [Set.indicator_of_mem hx]
    change zav.displacement τ φ (zfi e he K hK Z) x=RM.realOsc τ Z (e x)
    have hh:=zR4 e he K hK φ hphase τ Z (e.map_source hx)
    simpa only [e.left_inv hx] using hh
  · rw [Set.indicator_of_notMem hx]
    apply RM.znR
    rw [zyK,Set.indicator_of_notMem hx]
lemma zR5 (hφ:ContDiff ℝ ∞ φ) (τ:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK)):
    ContDiff ℝ ∞ (zav.displacement τ φ (zfi e he K hK Z))∧
      tsupport (zav.displacement τ φ (zfi e he K hK Z)) ⊆ K:=by
  refine ⟨contDiffOn_univ.mp (RM.zjq hφ.contDiffOn
    (zfi e he K hK Z).contDiff.contDiffOn τ),?_⟩
  apply closure_minimal _ K.isCompact.isClosed
  intro x hx
  by_contra hn
  exact hx (RM.znR τ φ ((zfi e he K hK Z).zero_on_compl hn))
include hphase in
lemma zR3 {s:ℝ≥0} {τ C J:ℝ} {m:ℕ}
    (_hs:0 < (s:ℝ)) (hτ:0 < τ) (hτs:τ≤ s) (hτ1:τ≤ 1)
    (hC:0≤ C) (hJ:1≤ J)
    (hcoords: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK))
    (hZ:zal (zbv e K hK) s m Z≤ C):
    SR.WE.WB Set.univ τ m ((m.factorial:ℝ) * (2 ^ m * C) * J ^ m)
      (zav.displacement τ φ (zfi e he K hK Z)):=by
  have hr:=RM.zvw isOpen_univ hτ hτs hC Z.contDiff.contDiffOn
    ((zdl s m Z).mono_const hZ)
  have hrs:ContDiffOn ℝ ∞ (RM.realOsc τ Z) e.target:=
    RM.zrD Z.contDiff.contDiffOn τ
  have hc:=(hr.zcr e.open_target).zgY e.open_source.uniqueDiffOn
    e.open_target.uniqueDiffOn hτ hτ1 hJ (by positivity) he hrs (fun _ hx=>e.map_source hx) hcoords
  have hz: ∀ x∈ e.source,x ∉ (K:Set SM.Base)→ RM.realOsc τ Z (e x)=0:=by
    intro x hx hn
    rw [RM.zuX]
    exact RM.znR τ Prod.fst (zvP e K hK Z x hx hn)
  rw [ZmO e he K hK φ hphase]
  exact hc.zl1 e.open_source K.isCompact.isClosed hK (by positivity) hz
include hphase in
lemma ZmP (τ:ℝ) (f:zah (F:=zbg) K)
    {y:SM.Base} (hy:y∈ e.target):
    zcS e.symm y (zav.displacement τ φ f (e.symm y))=
      RM.realOsc τ (zkf e hi K hK f) y:=by
  have hp:=hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  rw [RM.zuX]
  change zcS e.symm y (zav.zcV (φ (e.symm y) / τ) (f (e.symm y)))=
    zav.zcV (y.1 / τ) (zkf e hi K hK f y)
  rw [zvi,Set.indicator_of_mem hy,← hp]
  exact (zN8 (fderiv ℝ e.symm y) _ _).symm
end SR.JP.Perturbation
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.zdV
open SR.WE SR.zbx Set
lemma Zym {ι:Type*} (a:Finset ι)
    {U V S:ι→ Set Base} {s r₀ r₁ ρ R:ℝ} {reference H:Base→ zae.Tensor}
    {F:ι→ RField 4} {ψ:ι→ Base→ ℝ} {Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ}
    {χ e:ι→ Base→ Base}
    (h: ∀ i∈ a,zdu (U i) (V i) s r₁ ρ R reference (F i) (ψ i) (Q i) (χ i) (e i))
    (d: ∀ i∈ a,Budgets (U i) (V i) s (F i) (ψ i) (Q i) (χ i) (e i))
    (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ) (hgap:r₀ < r₁)
    (hS: ∀ i∈ a,IsClosed (S i)) (hSU: ∀ i∈ a,S i ⊆ U i)
    (hsp: ∀ i∈ a,∀ p∈ U i,χ i p∈ tsupport (ψ i)→ p∈ S i)
    (hdecomp: ∀ A:Base→ zae.Tensor,zaW univ reference r₁ A→
      ∀ p,(∑ i∈ a,(U i).indicator
        (zpM (zb0 (ψ i) (coefficient (Q i) (e i) A)) (χ i)) p)=A p)
    (q n:ℕ) {C:ℕ→ ℝ}
    (hC: ∀ m,1≤ C m) (hH:ContDiff ℝ ∞ H)
    (hH0: ∀ p,‖H p - reference p‖ ≤ r₀)
    (hbH: ∀ m,SR.WE.WB univ s m (C m) H):
    ∃ B K:ℕ→ ℝ→ ℝ,∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧
      ∀ η,0 < η→ η≤ η₀→ ∀ j≤ n,∃ A:Base→ zae.Tensor,
        ContDiff ℝ ∞ A∧zaW univ reference r₁ A∧
        (∀ δ:ℝ,∀ i∈ a,ContDiff ℝ ∞ (zi8 U δ (η * s) F ψ Q χ e q A i)∧
          tsupport (zi8 U δ (η * s) F ψ Q χ e q A i) ⊆ S i)∧
        (∀ m,SR.WE.WB univ s m (zdy (q + 2) C B j m) A)∧
        (∀ δ:ℝ,∀ m,SR.WE.WB univ s m
          (δ ^ 2 * (zdR (q + 2) C B K j m * η ^ (j + 1)))
          (fun p=>(∑ i∈ a,zcz (η * s) (fun p=>(χ i p).1)
            (zi8 U δ (η * s) F ψ Q χ e q A i) p) - δ ^ 2 • H p)):=by
  obtain ⟨B,K,η₀,hη₀,hη₁,ht⟩:=Zyl a h d hs hs1 hρ hgap
    hS hSU hsp hdecomp (δ:=1) (by norm_num) q n hC hH hH0 hbH
  refine ⟨B,K,η₀,hη₀,hη₁,?_⟩
  intro η hη hηsmall j hj
  obtain ⟨A,hA,hball,hsm,hsize,hres⟩:=ht η hη hηsmall j hj
  refine ⟨A,hA,hball,?_,hsize,?_⟩
  · intro δ
    exact zNf a h hρ hA hball hS hSU hsp δ (η * s) q
  · intro δ m
    have hb:=hres m
    simp only [one_pow,inv_one,one_smul] at hb
    have hmean:ContDiff ℝ ∞ (fun p=> ∑ i∈ a,
        zcz (η * s) (fun p=>(χ i p).1)
          (zi8 U 1 (η * s) F ψ Q χ e q A i) p):=by
      rw [zXc a h hρ hA hball hS hSU hsp (hdecomp A hball)
        (δ:=1) (by norm_num) (mul_ne_zero hη.ne' hs.ne') q]
      simp only [one_pow,one_smul]
      obtain ⟨B0,K0,hm⟩:=zRk a h d hs hs1 hρ hS hSU hsp (δ:=1) (by norm_num) q
      exact hA.add (contDiffOn_univ.mp
        (hm.smooth η hη (hηsmall.trans hη₁) A hA.contDiffOn hball))
    have hh:=hb.const_smul isOpen_univ.uniqueDiffOn (hmean.sub hH).contDiffOn (δ ^ 2)
    rw [abs_of_nonneg (sq_nonneg δ)] at hh
    apply hh.congr
    intro p _
    dsimp only
    rw [congrFun (ZIB a h hρ hA hball hS hSU hsp δ (η * s) q) p]
    exact (smul_sub _ _ _).symm
end SR.RM
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zbx Set
open SR.zdV
lemma zvt {U:Set Base} (hU:IsOpen U)
    {f:Base→ Base} (hf:ContDiffOn ℝ ∞ f U) {τ D:ℝ} {m:ℕ}
    (hτ:0≤ τ) (hτ1:τ≤ 1) (hD:0≤ D)
    (hb: ∀ j,1≤ j→ j≤ m + 1→ ∀ p∈ U,
      ‖iteratedFDerivWithin ℝ j f U p‖ ≤ D) (v:Base) (hv:‖v‖ ≤ 1):
    WB U τ m D (zaa v f):=by
  have hd:WB U τ m D (fderivWithin ℝ f U):=by
    intro j hj p hp
    rw [norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp]
    exact (mul_le_mul_of_nonneg_left (hb (j+1) (by omega) (by omega) p hp)
      (pow_nonneg hτ j)).trans (mul_le_of_le_one_left hD (pow_le_one₀ hτ hτ1))
  have hh:=hd.zIS hU.uniqueDiffOn hτ
    (hf.fderivWithin hU.uniqueDiffOn le_rfl) v
  apply (hh.mono_const (mul_le_of_le_one_left hD hv)).congr
  intro p hp
  simp only [zaa,fderivWithin_of_isOpen hU hp]
public def ZEx {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    (c:zeM F φ ψ S) {s r ρ R:ℝ} {reference A:Base→ zae.Tensor}
    {Q:Base→ zae.Tensor→L[ℝ] ℝ}
    (h:zdu c.U c.V s r ρ R reference (F ∘ c.e) ψ Q c.χ c.e)
    (d:Budgets c.U c.V s (F ∘ c.e) ψ Q c.χ c.e)
    {τ C:ℝ} (hτ:0 < τ) (hτ1:τ≤ 1) (hρ:0 < ρ) (hC:0≤ C)
    (hA:ContDiffOn ℝ ∞ A c.U) (hball:zaW c.U reference r A)
    (q m:ℕ) (hbA:WB c.V s (m + q + 1) C
      (zb0 ψ (coefficient Q c.e A))):
    zcJ c (coefficient Q c.e A) τ s q m where
  K:=d.mode (m + q + 1)
  C:=C
  N:=d.normal (m + q + 1)
  J:=d.chi m
  D:=d.chi (m + 1)
  nonnegK:=zero_le_one.trans (d.mode_pos _)
  nonnegC:=hC
  nonnegN:=zero_le_one.trans (d.normal_pos _)
  oneLEJ:=d.chi_pos _
  nonnegD:=zero_le_one.trans (d.chi_pos _)
  smoothAmplitude:=h.zgh hρ hA hball
  coefficients:=d.mode_bound _
  amplitude:=hbA
  normal:=d.normal_bound _
  coordinate:=d.chi_bound _
  coordinateDerivative:=zvt c.openU c.smoothχ hτ.le hτ1
    (zero_le_one.trans (d.chi_pos _)) (d.chi_bound _)
lemma zdu.ZVR {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    (c:zeM F φ ψ S) {s r ρ R:ℝ} {reference:Base→ zae.Tensor}
    {Q:Base→ zae.Tensor→L[ℝ] ℝ}
    (h:zdu c.U c.V s r ρ R reference (F ∘ c.e) ψ Q c.χ c.e)
    (d:Budgets c.U c.V s (F ∘ c.e) ψ Q c.χ c.e)
    (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ) (q m:ℕ) {C:ℝ} (hC:0≤ C):
    ∃ A0:ℝ,1≤ A0∧ ∀ τ:ℝ,0 < τ→ τ≤ s→ ∀ A:Base→ zae.Tensor,
      ContDiffOn ℝ ∞ A c.U→ zaW c.U reference r A→
      WB c.U s (m + q + 1) C A→
      ∃ b:zcJ c (coefficient Q c.e A) τ s q m,
        b.K=d.mode (m + q + 1)∧b.C=A0∧b.N=d.normal (m + q + 1)∧
        b.J=d.chi m∧b.D=d.chi (m + 1):=by
  obtain ⟨A0,hA0,hh⟩:=h.zCu d hs hs1 hρ (m + q + 1) C
  refine ⟨A0,hA0,?_⟩
  intro τ hτ hτs A hA hball hbA
  have hz:WB c.U s (m + q + 1) 0 (A - A):=by
    apply (zdF c.U s (m + q + 1)).congr
    intro p hp
    simp
  have hb:=(hh A A 0 hC le_rfl hA hA hball hball hbA hbA hz).1
  exact ⟨ZEx c h d hτ (hτs.trans hs1) hρ (zero_le_one.trans hA0)
    hA hball q m hb,rfl,rfl,rfl,rfl,rfl⟩
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet}
lemma zAF
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (B F J I:ℕ→ ℝ) (hB: ∀ m,1≤ B m) (hF: ∀ m,0≤ F m)
    (hJ: ∀ m,1≤ J m) (hI: ∀ m,1≤ I m)
    (hebound: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hibound: ∀ m j,1≤ j→ j≤ m + 1→ ∀ x∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ m,WB U s (m + zat P) (B m) (lowJet G))→
      (∀ m v,WB U s (m + zat P) (F m)
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ m Z,zal (zbv e (zad K) hKe) s m
        (zkR hO hU P hP hG (fun _ hp=>hQO (hGQ hp))
          K hKU hφ τ ε e he hi hKe Z)≤
        ε / τ ^ zaK P * D m *
          zal (zbv e (zad K) hKe) s (m + zat P) Z:=by
  obtain ⟨D,hD,hd⟩:=ZIt hU hO hQ hQO P hP K hKU B F hB hF
  let E:=fun m=>zd6 m (I m) (I m) * D m *
    (((m + zat P).factorial:ℝ) * J (m + zat P) ^ (m + zat P))
  have hI0 (m:ℕ):0≤ I m:=zero_le_one.trans (hI m)
  have hJ0 (m:ℕ):0≤ J m:=zero_le_one.trans (hJ m)
  refine ⟨E,fun m=>mul_nonneg (mul_nonneg (zjc m (hI0 m) (hI0 m)) (hD m))
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hJ0 _) _)),?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m Z
  have hDm:=hD m
  have hR:=hd G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m
  have hfield:=RM.zvt e.open_target hi s.coe_nonneg hs1
    (hI0 m) (hibound m)
  have hb:=ZmN e (zad K) hKe he hi
    (zuI hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε)
    hs hs1 (hJ (m + zat P)) (hI m) (hI0 m) (by positivity)
    (hebound (m + zat P))
    (fun j hj hjm=>hibound m j hj (hjm.trans (Nat.le_succ m))) hfield hR Z
  change zal _ s m (zCS e (zad K) hKe he hi _ Z)≤ _
  convert hb using 1
  dsimp only [E]
  ring
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.SM
open JP WE
public def zoW (n L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ):ℝ:=
  zb7 n m (B m) +
    ∑ i∈ Finset.range q,zb7 n m (B m) *
      zch.zdi (L + 1)
        (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
        (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
        i (m + (L + 1))
lemma zLe (n L:ℕ) (B D:ℕ→ ℝ)
    (hB: ∀ m,0≤ B m) (q m:ℕ):0≤ zoW n L B D q m:=by
  apply add_nonneg (zh2 _ _ (hB m))
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (zh2 _ _ (hB m))
  exact zch.zoy
    (fun r=>(zhv _ (hB r)).trans (le_max_left _ _))
    (fun r=>(zhv _ (hB r)).trans (le_max_left _ _)) _ _
lemma ZIc (τ:ℝ) {n:ℕ} {G:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (f:zah (F:=Fin 3→ ℂ) K) (q m:ℕ):
    zal K s m (zxd τ hG h K hKU R f q)≤
      zoW n L B D q m *
        zal K s (m + (q + 1) * (L + 1)) f:=by
  let A:=(zgl τ hG K).restrictScalars ℝ + R
  let S:=(zhw τ hG h K hKU 0).restrictScalars ℝ
  let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
  let N:=fun r=>κ r * zal K s (r + (L + 1)) f
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ: ∀ r,0≤ κ r:=fun r=>(zhv _ (hB r)).trans (le_max_left _ _)
  have hd:=zAE τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hS: ∀ r g,zal K s r (S g)≤
      zb7 n r (B r) * zal K s (r + (L + 1)) g:=by
    intro r g
    exact (zLf τ hG h K hKU hτ hs hτs hs1 (hB r) r (hc r) g).trans
      (mul_le_mul_of_nonneg_left (zfq s (by omega) g)
        (zh2 _ _ (hB r)))
  have hdev:=zch.zYr A S f (S f)
    (fun r=>zal K s r) (fun r=>zal K s r)
    (L + 1) κ N (fun r=>zb7 n r (B r)) hη hsmall hκ
    (fun r=>mul_nonneg (hκ r) (apply_nonneg _ _))
    (fun r=>zh2 _ _ (hB r)) hd hS (by
      intro r
      simpa only [A,S,N,κ,zch.defect,LinearMap.sub_apply,
        LinearMap.comp_apply,LinearMap.id_apply,mul_assoc] using hd r f) q m
  have hsum:=zW9 K s (L + 1) q m
    (fun r=>zb7 n r (B r)) κ κ
    (fun r=>zh2 _ _ (hB r)) hκ hκ f
  have hsum0:0≤ ∑ i∈ Finset.range q,zb7 n m (B m) *
      zch.zdi (L + 1) κ N i (m + (L + 1)):=by
    exact Finset.sum_nonneg fun i _=>mul_nonneg (zh2 _ _ (hB m))
      (zch.zoy hκ (fun r=>mul_nonneg (hκ r) (apply_nonneg _ _)) _ _)
  have hdev':zal K s m
      (zxd τ hG h K hKU R f q - S f)≤
      (∑ i∈ Finset.range q,zb7 n m (B m) *
        zch.zdi (L + 1) κ κ i (m + (L + 1))) *
        zal K s (m + (q + 1) * (L + 1)) f:=by
    exact hdev.trans ((mul_le_of_le_one_left hsum0 hsmall).trans hsum)
  have hinit:zal K s m (S f)≤
      zb7 n m (B m) * zal K s
        (m + (q + 1) * (L + 1)) f:=(hS m f).trans (mul_le_mul_of_nonneg_left
    (zfq s (by
      have hm:=Nat.mul_le_mul_right (L + 1) (show 1≤ q + 1 by omega)
      omega) f) (zh2 _ _ (hB m)))
  calc
    _=zal K s m
        ((zxd τ hG h K hKU R f q - S f) + S f):=by rw [sub_add_cancel]
    _≤ zal K s m (zxd τ hG h K hKU R f q - S f) +
        zal K s m (S f):=map_add_le_add _ _ _
    _≤ _:=add_le_add hdev' hinit
    _=_:=by dsimp only [zoW,κ]; ring
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
lemma ZmY
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (hFc:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm))
    (hM:SM.zbD (fun p=>RM.complexify
      (G (pI.symm (e.symm p)))) e.target)
    {s:ℝ≥0} (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (C D J:ℕ→ ℝ) (hC: ∀ m,0≤ C m) (hD: ∀ m,0≤ D m) (hJ: ∀ m,1≤ J m)
    (hcoords: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hc: ∀ m,SM.zbX
      (fun p=>RM.complexify (G (pI.symm (e.symm p))))
      e.target s (m + 1) (C m))
    (hR: ∀ m Z,zal (zbv e (zad K) hKe) s m
      (zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z)≤
      ε / τ ^ zaK P * D m *
        zal (zbv e (zad K) hKe) s (m + zat P) Z)
    (f:zah (F:=zbg) (zad K)) (q:ℕ):
    let Kc:=zbv e (zad K) hKe
    let fc:=zkf e hi (zad K) hKe f
    let κ:=fun m=>max (SM.zcO m (C m))
      (D m * SM.zb7 4 (m + zat P) (C (m + zat P)))
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ (zad K:Set SM.Base)∧
      ContDiffOn ℝ ∞ (fun y=>zcS e.symm y
        (zcU P ε G X (e.symm y) +
          zav.displacement τ (zaB φ) f (e.symm y))) e.target∧
      (∀ m,SR.WE.WB Set.univ τ m
        ((m.factorial:ℝ) * (2 ^ m * (SM.zoW 4 (zat P) C D q m *
          zal Kc s (m + (q + 1) * (zat P + 1)) fc)) * J m ^ m) X)∧
      (∀ m,WB e.target τ m
        (2 ^ m * ((τ / s + ε / τ ^ zaK P) ^ (q + 1) *
          zch.zdi (zat P + 1) κ
            (fun r=>κ r * zal Kc s (r + (zat P + 1)) fc) q m))
        (fun y=>zcS e.symm y
          (zcU P ε G X (e.symm y) +
            zav.displacement τ (zaB φ) f (e.symm y)))):=by
  let Kc:=zbv e (zad K) hKe
  let fc:=zkf e hi (zad K) hKe f
  let Fc:=(G ∘ pI.symm) ∘ e.symm
  let Gc:=fun p=>RM.complexify (Fc p)
  have hGc:ContDiff ℝ ∞ Gc:=(RM.zlQ 4).contDiff.comp hFc
  let R:=zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
  let Z:=SM.zxd τ hGc hM Kc (zgG e (zad K) hKe) R (-fc) q
  let A:=(SM.zgl τ hGc Kc).restrictScalars ℝ + R
  let W:=A Z + fc
  let X:=zav.displacement τ (zaB φ) (zfi e he (zad K) hKe Z)
  have hx:=zR5 e he (zad K) hKe (zaB φ)
    (hφ.comp pI.symm.contDiff) τ Z
  have hid (y:SM.Base) (hy:y∈ e.target):
      zcS e.symm y (zcU P ε G X (e.symm y) +
        zav.displacement τ (zaB φ) f (e.symm y))=RM.realOsc τ W y:=by
    rw [map_add,Zb1 hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe hphase Z hy,
      ZmP e hi (zad K) hKe (zaB φ) hphase τ f hy]
    change RM.realOsc τ _ y + RM.realOsc τ fc y=RM.realOsc τ W y
    rw [← RM.Zd5]
    rfl
  dsimp only
  refine ⟨X,hx.1,hx.2,?_,?_,?_⟩
  · exact (RM.zrD W.contDiff.contDiffOn τ).congr hid
  · intro m
    have hb:=SM.ZIc τ hGc hM Kc (zgG e (zad K) hKe)
      hτ hs hτs hs1 hε hsmall C D hC hD hc R hR (-fc) q m
    simp only [map_neg_eq_map] at hb
    exact zR3 e he (zad K) hKe (zaB φ) hphase
      hs hτ hτs (hτs.trans (show (s:ℝ)≤ 1 from hs1))
      (mul_nonneg (SM.zLe 4 (zat P) C D hC q m) (apply_nonneg _ _))
      (hJ m) (hcoords m) Z hb
  · intro m
    let κ:=fun r=>max (SM.zcO r (C r))
      (D r * SM.zb7 4 (r + zat P) (C (r + zat P)))
    let E:=(τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      zch.zdi (zat P + 1) κ
        (fun r=>κ r * zal Kc s (r + (zat P + 1)) fc) q m
    have hr:=SM.ZIb τ hGc hM Kc (zgG e (zad K) hKe)
      hτ hs hτs hs1 hε C D hC hD hc R hR (-fc) q m
    have hb:zal Kc s m W≤ E:=by
      dsimp only at hr
      simp only [map_neg_eq_map,sub_neg_eq_add,mul_assoc] at hr
      rw [zch.zIl] at hr
      simpa only [W,Z,A,E,κ,pow_succ,mul_assoc] using hr
    have hE:0≤ E:=(apply_nonneg _ _).trans hb
    have hw:=RM.zvw isOpen_univ hτ hτs hE W.contDiff.contDiffOn
      ((zdl s m W).mono_const hb)
    apply (hw.zcr e.open_target).congr
    intro y hy
    exact hid y hy
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
lemma zJM {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {X:RM.RField 4} {p:SM.Base} (hp:p ∉ tsupport X):
    zcU P ε G X p=0:=by
  have hx:X=ᶠ[nhds p] (fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp hp
  have hc:(X ∘ pI)=ᶠ[nhds (pI.symm p)] (fun _=>0):=by
    apply hx.comp_tendsto
    simpa only [pI.apply_symm_apply] using
      (pI.continuous.continuousAt (x:=pI.symm p)).tendsto
  have hn:pI.symm p ∉ tsupport (X ∘ pI):=
    notMem_tsupport_iff_eventuallyEq.mpr hc
  have hm:RM.zbA (G ∘ pI.symm) X p=0:=by
    rw [RM.zsN hx,RM.zBd]
  funext k
  simp only [zcU,Pi.add_apply,hm,Pi.zero_apply,zero_add,
    zeY,linearized]
  apply Finset.sum_eq_zero
  intro l _
  rw [(P k l).zB0 G hn 0,mul_zero]
lemma Zrw {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space) (X:RM.RField 4):
    tsupport (zcU P ε G X) ⊆ tsupport X:=by
  apply closure_minimal _ (isClosed_tsupport X)
  intro p hp
  by_contra hn
  exact hp (zJM P ε G hn)
lemma ZzH {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {X:RM.RField 4} {f:SM.Tensor} {S:Set SM.Base}
    (hS:IsClosed S) (hX:tsupport X ⊆ S) (hf:tsupport f ⊆ S)
    (τ:ℝ) (φ:SM.Base→ ℝ):
    tsupport (fun p=>zcU P ε G X p + zav.displacement τ φ f p) ⊆ S:=by
  apply closure_minimal _ hS
  intro p hp
  by_contra hn
  apply hp
  change zcU P ε G X p + zav.displacement τ φ f p=0
  rw [zJM P ε G (fun hx=>hn (hX hx)),
    RM.znR τ φ (image_eq_zero_of_notMem_tsupport (fun hx=>hn (hf hx))),
    add_zero]
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
lemma ZzY
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (hFc:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm))
    (hM:SM.zbD (fun p=>RM.complexify
      (G (pI.symm (e.symm p)))) e.target)
    {s:ℝ≥0} (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (C D J:ℕ→ ℝ) (hC: ∀ m,0≤ C m) (hD: ∀ m,0≤ D m) (hJ: ∀ m,1≤ J m)
    (hcoords: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hc: ∀ m,SM.zbX
      (fun p=>RM.complexify (G (pI.symm (e.symm p))))
      e.target s (m + 1) (C m))
    (hR: ∀ m Z,zal (zbv e (zad K) hKe) s m
      (zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z)≤
      ε / τ ^ zaK P * D m *
        zal (zbv e (zad K) hKe) s (m + zat P) Z)
    (f:zah (F:=zbg) (zad K)) (q:ℕ):
    let Kc:=zbv e (zad K) hKe
    let fc:=zkf e hi (zad K) hKe f
    let κ:=fun m=>max (SM.zcO m (C m))
      (D m * SM.zb7 4 (m + zat P) (C (m + zat P)))
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ (zad K:Set SM.Base)∧
      (∀ m,SR.WE.WB Set.univ τ m
        ((m.factorial:ℝ) * (2 ^ m * (SM.zoW 4 (zat P) C D q m *
          zal Kc s (m + (q + 1) * (zat P + 1)) fc)) * J m ^ m) X)∧
      (∀ m,SR.WE.WB Set.univ τ m
        (zd6 m (J m) (J (m + 1)) *
          (2 ^ m * ((τ / s + ε / τ ^ zaK P) ^ (q + 1) *
            zch.zdi (zat P + 1) κ
              (fun r=>κ r * zal Kc s (r + (zat P + 1)) fc) q m)))
        (fun x=>zcU P ε G X x + zav.displacement τ (zaB φ) f x)):=by
  obtain ⟨X,hX,hsp,hsm,hsize,hres⟩:=ZmY hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
    hphase hFc hM hτ hs hτs hs1 hε hsmall C D J hC hD hJ hcoords hc hR f q
  dsimp only
  refine ⟨X,hX,hsp,hsize,?_⟩
  intro m
  let Kc:=zbv e (zad K) hKe
  let fc:=zkf e hi (zad K) hKe f
  let κ:=fun r=>max (SM.zcO r (C r))
    (D r * SM.zb7 4 (r + zat P) (C (r + zat P)))
  have hκ (r:ℕ):0≤ κ r:=(SM.zhv r (hC r)).trans (le_max_left _ _)
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have herror:0≤ 2 ^ m * ((τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      zch.zdi (zat P + 1) κ
        (fun r=>κ r * zal Kc s (r + (zat P + 1)) fc) q m):=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hη _)
      (zch.zoy hκ (fun r=>mul_nonneg (hκ r) (apply_nonneg _ _)) q m))
  have hsupp:=(ZzH P ε G (zad K).isCompact.isClosed hsp
    f.tsupport_subset τ (zaB φ)).trans hKe
  have hτ1:τ≤ 1:=hτs.trans (show (s:ℝ)≤ 1 from hs1)
  have hfield:=RM.zvt e.open_source he hτ.le hτ1
    (zero_le_one.trans (hJ (m + 1))) (hcoords (m + 1))
  exact Zjf e he hi hsupp hτ hτ1 herror (hJ m)
    (zero_le_one.trans (hJ (m + 1))) (hcoords m) hfield hsm (hres m)
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae
public structure zau {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (ε:ℝ) (G:Base→ Space) (hG:ContDiff ℝ ∞ G)
    (φ:Base→ ℝ) (K:Compacts Base) (τ:ℝ) (s:ℝ≥0) where
  U:Set Base
  O:Set LowJet
  openU:IsOpen U
  openO:IsOpen O
  smoothP: ∀ k l,(P k l).zam O
  mapsG:Set.MapsTo (lowJet G) U O
  supportU:(K:Set Base) ⊆ U
  smoothPhase:ContDiff ℝ ∞ φ
  e:OpenPartialHomeomorph SM.Base SM.Base
  smoothForward:ContDiffOn ℝ ∞ e e.source
  smoothInverse:ContDiffOn ℝ ∞ e.symm e.target
  supportChart:(zad K:Set SM.Base) ⊆ e.source
  phase: ∀ x∈ e.source,(e x).1=zaB φ x
  smoothMap:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm)
  domain:SM.zbD (fun p=>RM.complexify
    (G (pI.symm (e.symm p)))) e.target
  C:ℕ→ ℝ
  D:ℕ→ ℝ
  J:ℕ→ ℝ
  nonnegC: ∀ m,0≤ C m
  nonnegD: ∀ m,0≤ D m
  oneLEJ: ∀ m,1≤ J m
  coordinates: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
    ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m
  coefficients: ∀ m,SM.zbX
    (fun p=>RM.complexify (G (pI.symm (e.symm p))))
    e.target s (m + 1) (C m)
  polynomial: ∀ m Z,zal (zbv e (zad K) supportChart) s m
    (zkR openO openU P smoothP hG mapsG K supportU smoothPhase
      τ ε e smoothForward smoothInverse supportChart Z)≤
    ε / τ ^ zaK P * D m * zal
      (zbv e (zad K) supportChart) s (m + zat P) Z
namespace zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def norm (f:zah (F:=zbg) (zad K)) (m:ℕ):ℝ:=
  zal (zbv c.e (zad K) c.supportChart) s m
    (zkf c.e c.smoothInverse (zad K) c.supportChart f)
public def κ (m:ℕ):ℝ:=max (SM.zcO m (c.C m))
  (c.D m * SM.zb7 4 (m + zat P) (c.C (m + zat P)))
public def size (f:zah (F:=zbg) (zad K)) (q m:ℕ):ℝ:=
  (m.factorial:ℝ) * (2 ^ m * (SM.zoW 4 (zat P) c.C c.D q m *
    c.norm f (m + (q + 1) * (zat P + 1)))) * c.J m ^ m
public def residual (f:zah (F:=zbg) (zad K)) (q m:ℕ):ℝ:=
  zd6 m (c.J m) (c.J (m + 1)) *
    (2 ^ m * ((τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      zch.zdi (zat P + 1) c.κ
        (fun r=>c.κ r * c.norm f (r + (zat P + 1))) q m))
lemma Zw6 (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (f:zah (F:=zbg) (zad K)) (q:ℕ):
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ (zad K:Set SM.Base)∧
      (∀ m,SR.WE.WB Set.univ τ m (c.size f q m) X)∧
      (∀ m,SR.WE.WB Set.univ τ m (c.residual f q m)
        (fun x=>zcU P ε G X x + zav.displacement τ (zaB φ) f x)):=by
  exact ZzY c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
    c.smoothPhase τ ε c.e c.smoothForward c.smoothInverse c.supportChart c.phase c.smoothMap c.domain
    hτ hs hτs hs1 hε hsmall c.C c.D c.J c.nonnegC c.nonnegD c.oneLEJ c.coordinates c.coefficients c.polynomial f q
end zau
end SR.JP.Perturbation
end
end OAI
end


section
open OAI.SR OAI.SR.FS
open scoped Topology
open Filter
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (I₂ I₄)
namespace OMA.R_mo_78026_R2_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M],
    Nonempty (SmoothingAtlas M)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2.H2 :=
  by
  intro ha h M _ _ _ _ _ _ g
  obtain ⟨A⟩ := ha M
  exact h M g A

end OMA.R_mo_78026_R2_H2_R1
end
