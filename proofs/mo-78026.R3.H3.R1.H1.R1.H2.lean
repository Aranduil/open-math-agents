import OMAReductions.R_mo_78026_R3_H3_R1_H1_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable [IsManifold pM ∞ M]
variable [T2Space M] [CompactSpace M]
lemma exists_smoothingAtlas:Nonempty (SmoothingAtlas M):=by
  classical
  obtain ⟨t,ψ,hψ,hsupp,_,_,hsum⟩:=
    zai.zwr (E:=Plane)
      (fun p:M=>(chart p).source) (fun p=>(chart p).open_source)
      (fun p=>by rw [chart_source]; exact mem_chart_source Plane p)
  have hout: ∀ i:t,∃ χ:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ χ∧
      tsupport χ ⊆ (chart (i:M)).source∧
      ∀ x∈ tsupport (ψ i),χ x=1:=by
    intro i
    have hc:IsCompact (tsupport (ψ i)):=(isClosed_tsupport _).isCompact
    obtain ⟨O,hO,hKO,hOc⟩:=hc.exists_isOpen_closure_subset
      ((chart (i:M)).open_source.mem_nhdsSet.mpr (hsupp i))
    obtain ⟨χ,hχ,_,hχs,hχone⟩:=
      exists_contMDiff_support_eq_eq_one_iff (I:=pM) (n:=(⊤ :ℕ∞))
        hO (isClosed_tsupport (ψ i)) hKO
    refine ⟨χ,hχ,?_,fun x hx=>(hχone x).mp hx⟩
    change closure (Function.support χ) ⊆ _
    rw [hχs]
    exact hOc
  choose χ hχ hχs hχone using hout
  exact ⟨⟨t,ψ,χ,hψ,hsupp,hχ,hχs,hχone,hsum⟩⟩
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
lemma zuJ (φ:Base→ ℝ) (p:Base):
    za5 (zaz φ p)=fderiv ℝ φ p:=by
  apply ContinuousLinearMap.ext
  intro v
  have he:v=v.1 • dx + v.2 • dy:=by ext <;> simp [dx,dy]
  conv_rhs=>rw [he]
  simp only [map_add,map_smul,smul_eq_mul,zg6,zaz]
  ring
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
lemma zUb (ell:Base) (L:ℝ):
    ContDiff ℝ ∞ (zec ell L):=by
  exact (za5 ell).contDiff.add
    (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
end zai
end SR
end
section
open Set Function Filter
open scoped Topology
open scoped ContDiff
namespace SR
namespace zai
open SM
lemma zvV:
    ContDiff ℝ ∞ (fun z:(Base × ℝ) × Base=>zhc z.1.1 z.1.2 z.2):=by
  apply expNegInvGlue.contDiff.comp
  unfold zcn
  fun_prop
end zai
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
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
end FS
end SR
end
section
namespace SR
namespace FS
open zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance:AddCommGroup (Plane→L[ℝ] Plane→L[ℝ] ℝ):=
  Zrv.toAddCommGroup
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
local instance XFU:NormedAddCommGroup TF:=inferInstance
local instance XFV:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XFR: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
lemma zzn (ξ v w:SM.Base):
    zae.evaluate (zdC ξ) v w=za5 ξ v * za5 ξ w:=by
  simp [zae.evaluate,zdC,zg6]
  ring
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae zai
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zqO (i:A.centers) (Q:Tensor→L[ℝ] ℝ) (w:ℝ)
    (u: ∀ x:M,CT x):M→ ℝ:=
  fun p=>A.weight i p * (Real.sqrt (Q (A.zbw i u (chart (i:M) p))) / w)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
include A
lemma zn7 {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zbN F G p)):=by
  rw [← A.zz9 hF hG]
  apply A.zmn
  intro i
  apply ((A.zjy i).pow 2).smul
  exact contDiffOn_univ.mp (RM.zgJ isOpen_univ
    (sC.contDiff.comp (A.zbl i hF)).contDiffOn
    (sC.contDiff.comp (A.zbl i hG)).contDiffOn)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V W:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zhE {F G:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) (hG:ContMDiff pM 𝓘(ℝ,V) ∞ G)
    {s C D:ℝ} {m:ℕ} (hs:0≤ s)
    (hbF:A.WB s m C F) (hbG:A.WB s m D G):
    A.WB s m (C+D) (F+G):=by
  intro i
  have he:localize (i:M) (A.weight i) (F+G)=
      localize (i:M) (A.weight i) F + localize (i:M) (A.weight i) G:=by
    funext x
    by_cases hx:x∈ (chart (i:M)).target <;> simp [localize,hx,smul_add]
  change WE.WB univ s m (C+D) (localize (i:M) (A.weight i) (F+G))
  rw [he]
  exact (hbF i).add uniqueDiffOn_univ hs
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hG).contDiffOn (hbG i)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP JP.Perturbation WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zK0 (p:M): ∃ i:A.centers,A.weight i p≠ 0:=by
  classical
  by_contra h
  push Not at h
  have hp:=A.partition p
  simp only [h,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hp
  norm_num at hp
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
local instance XpZ:NormedAddCommGroup TF:=inferInstance
local instance Xp0:NormedSpace ℝ TF:=inferInstance
local instance XpY:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XpW: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XpX: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xp1 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
private def zvl
    (A: ∀ p:M,CT p→L[ℝ] CT p) (p x:M):
    TF→L[ℝ] TF:=
  ContinuousLinearMap.inCoordinates TF (CT (M:=M))
    TF (CT (M:=M)) p x p x (A x)
private lemma ZUl
    (A: ∀ p:M,CT p→L[ℝ] CT p) (p:M)
    (hA:ContMDiffAt pM (pM.prod 𝓘(ℝ,TF→L[ℝ] TF)) ∞
      (fun x=>TotalSpace.mk' (TF→L[ℝ] TF) x (A x)) p):
    ContMDiffAt pM 𝓘(ℝ,TF→L[ℝ] TF) ∞
      (zvl A p) p:=
  (contMDiffAt_hom_bundle
    (fun x=>TotalSpace.mk' (TF→L[ℝ] TF) x (A x))).mp hA |>.2
private lemma ZUk
    (A: ∀ p:M,CT p→L[ℝ] CT p) (p:M)
    (hinv:(A p).IsInvertible):(zvl A p p).IsInvertible:=by
  unfold zvl
  rw [ContinuousLinearMap.inCoordinates_eq (FiberBundle.mem_baseSet_trivializationAt' p)
    (FiberBundle.mem_baseSet_trivializationAt' p)]
  exact ContinuousLinearMap.isInvertible_equiv.comp
    (hinv.comp ContinuousLinearMap.isInvertible_equiv)
private lemma ZUi
    (A: ∀ p:M,CT p→L[ℝ] CT p) (p:M):
    (fun x=>(zvl A p x).inverse)=ᶠ[𝓝 p]
      zvl (fun x=>(A x).inverse) p:=by
  filter_upwards [(trivializationAt TF (CT (M:=M)) p).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p)] with x hx
  unfold zvl
  rw [ContinuousLinearMap.inCoordinates_eq hx hx,ContinuousLinearMap.inCoordinates_eq hx hx]
  simp only [ContinuousLinearMap.inverse_equiv_comp,ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm]
  rfl
private lemma ZUj
    (A: ∀ p:M,CT p→L[ℝ] CT p) (p:M)
    (hA:ContMDiffAt pM (pM.prod 𝓘(ℝ,TF→L[ℝ] TF)) ∞
      (fun x=>TotalSpace.mk' (TF→L[ℝ] TF) x (A x)) p)
    (hinv:(A p).IsInvertible):
    ContMDiffAt pM 𝓘(ℝ,TF→L[ℝ] TF) ∞
      (zvl (fun x=>(A x).inverse) p) p:=by
  have hc:=ZUl A p hA
  have hi:=ZUk A p hinv
  exact (hi.contDiffAt_map_inverse.contMDiffAt.comp p hc).congr_of_eventuallyEq
    (ZUi A p).symm
lemma ZT0
    (A: ∀ p:M,CT p→L[ℝ] CT p)
    (hA:ContMDiff pM (pM.prod 𝓘(ℝ,TF→L[ℝ] TF)) ∞
      (fun p=>TotalSpace.mk' (TF→L[ℝ] TF) p (A p)))
    (hinv: ∀ p,(A p).IsInvertible)
    (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p ((A p).inverse (u p))):=by
  intro p
  have hc:=ZUj A p (hA p) (hinv p)
  exact ContMDiffAt.clm_apply_of_inCoordinates (b₁:=id) (b₂:=id)
    (ϕ:=fun x=>(A x).inverse) (v:=u) hc (hu p) contMDiffAt_id
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
lemma Zj0 {P:zaT} {xi:Fin 3→ Base}
    (hxi:zk8 P xi):
    ∀ᶠ z in 𝓝 xi,zk8 P z:=by
  have hA: ∀ᶠ z in 𝓝 xi,(ziq P z).IsInvertible:=
    (zFr P).continuous.continuousAt.eventually (zsw hxi.1)
  have hn: ∀ᶠ z in 𝓝 xi,∀ i,z i≠ 0:=by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually_ne (hxi.2 i)
  exact hA.and hn
lemma ZPc (P:zaT) {xi:Fin 3→ Base}
    (hxi:zk8 P xi):(zpm P xi).ξ=xi:=by
  simp only [zpm,dif_pos hxi]
lemma ZeH (P:zaT)
    {xi:Base→ Fin 3→ Base} {p:Base} (hxi:ContDiffAt ℝ ∞ xi p)
    (hp:zk8 P (xi p)) (i:Fin 3):
    ContDiffAt ℝ ∞ (fun x=>(zpm P (xi x)).Q i) p:=by
  have he:(fun x=>(zpm P (xi x)).Q i)=ᶠ[𝓝 p]
      (fun x=>zkQ P (xi x) i):=by
    have hnear: ∀ᶠ x in 𝓝 p,zk8 P (xi x):=
      hxi.continuousAt.eventually (Zj0 hp)
    filter_upwards [hnear] with x hx
    exact zOu P hx i
  exact ((zM6 P hp.1 i).comp p hxi).congr_of_eventuallyEq he
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpc (p:M):ℝ:=
  ∑ i:A.centers,((A.weight i p)^2)^2
lemma zAY (p:M):0 < A.zpc p:=by
  have hn:0≤ A.zpc p:=
    Finset.sum_nonneg (fun i _=>sq_nonneg ((A.weight i p)^2))
  by_contra hp
  have hz:A.zpc p=0:=le_antisymm (not_lt.mp hp) hn
  have hi: ∀ i:A.centers,A.weight i p=0:=by
    intro i
    have hsum:=(Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_:j∈ Finset.univ)=>sq_nonneg ((A.weight j p)^2))).mp hz
    exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i)))
  have hpart:=A.partition p
  simp only [hi,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hpart
  norm_num at hpart
lemma ZKK:
    ContMDiff pM 𝓘(ℝ) ∞ A.zpc:=
  contMDiff_finsetSum (fun i _=>((A.weight_smooth i).pow 2).pow 2)
public def zof (i:A.centers) (p:M):ℝ:=
  (A.weight i p)^2 / Real.sqrt (A.zpc p)
lemma ZKN (i:A.centers):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zof i):=by
  have hsqrt:ContMDiff pM 𝓘(ℝ) ∞
      (fun p=>Real.sqrt (A.zpc p)):=by
    intro p
    exact (Real.contDiffAt_sqrt (A.zAY p).ne').contMDiffAt.comp p
      (A.ZKK p)
  exact ((A.weight_smooth i).pow 2).div₀ hsqrt
    (fun p=>(Real.sqrt_pos.mpr (A.zAY p)).ne')
lemma Zc2 (i:A.centers) (p:M):
    0 < A.zof i p↔A.weight i p≠ 0:=by
  change 0 < (A.weight i p)^2 / Real.sqrt (A.zpc p)↔_
  rw [div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (A.zAY p))]
  exact sq_pos_iff
lemma ZKL (i:A.centers) (p:M):
    A.zof i p≠ 0↔A.weight i p≠ 0:=by
  constructor
  · intro hp hw
    exact hp (by simp only [zof,hw,zero_pow (by decide:2≠ 0),zero_div])
  · intro hw
    exact (A.Zc2 i p).mpr hw |>.ne'
lemma zNA (i:A.centers):
    tsupport (A.zof i)=tsupport (A.weight i):=by
  change closure (Function.support (A.zof i))=closure (Function.support (A.weight i))
  congr 1
  ext p
  exact A.ZKL i p
lemma ZKM (p:M):
    (∑ i:A.centers,(A.zof i p)^2)=1:=by
  calc
    _=(∑ i:A.centers,((A.weight i p)^2)^2) /
        (Real.sqrt (A.zpc p))^2:=by
      simp only [zof,div_pow,Finset.sum_div]
    _=A.zpc p / A.zpc p:=by
      rw [Real.sq_sqrt (A.zAY p).le]
      rfl
    _=1:=div_self (A.zAY p).ne'
public def zqE:SmoothingAtlas M where
  centers:=A.centers
  weight:=A.zof
  outer:=A.outer
  weight_smooth:=A.ZKN
  weight_support:=fun i=>by
    rw [A.zNA i]
    exact A.weight_support i
  outer_smooth:=A.outer_smooth
  outer_support:=A.outer_support
  outer_one:=fun i p hp=>A.outer_one i p ((A.zNA i) ▸ hp)
  partition:=A.ZKM
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zae zai
local instance XyP:NormedAddCommGroup TF:=inferInstance
local instance XyQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XyN: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) (P:A.centers→ zaT)
  (u: ∀ p:M,CT p)
public def zkT (a:A.centers × Fin 3):M→ ℝ:=
  A.zqE.zqO a.1 ((P a.1).Q a.2) 1 u
public def zuO (a:A.centers × Fin 3) (p:M):CT p:=
  (A.zkT P u a p)^2 •
    A.zaL A.zap a.1
      (fun _=>zaU (zdC ((P a.1).ξ a.2))) p
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zae zai
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) (P:A.centers→ JP.Base→ zaT)
  (u: ∀ p:M,CT p)
public def zKh (i:A.centers) (j:Fin 3) (y:JP.Base):ℝ:=
  (P i y).Q j (zdx (A.zaC u y i))
public def zDN (i:A.centers) (j:Fin 3):JP.Base→ TF:=
  fun y=>A.zKh P u i j y • zaU (zdC ((P i y).ξ j))
public def zhf (phi:A.centers→ Fin 3→ SM.Base→ ℝ)
    (a:A.centers × Fin 3):M→ ℝ:=
  restore (a.1:M) (A.outer a.1) (phi a.1 a.2 ∘ JP.pI)
lemma ztS (phi:A.centers→ Fin 3→ SM.Base→ ℝ)
    (hphi: ∀ i j,ContDiff ℝ ∞ (phi i j)) (a:A.centers × Fin 3):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zhf phi a):=
  ze2 (a.1:M) (A.outer_smooth a.1) (A.outer_support a.1)
    ((hphi a.1 a.2).comp JP.pI.contDiff)
lemma zVm (phi:A.centers→ Fin 3→ SM.Base→ ℝ)
    (a:A.centers × Fin 3)
    (houter: ∀ p∈ tsupport (A.weight a.1),A.outer a.1=ᶠ[𝓝 p] (fun _=>1))
    {p:M} (hp:p∈ tsupport (A.weight a.1)):
    A.zhf phi a=ᶠ[𝓝 p] (phi a.1 a.2 ∘ ccV (a.1:M)):=by
  filter_upwards [houter p hp,
    (chart (a.1:M)).open_source.mem_nhds (A.weight_support a.1 hp)] with x hx hxs
  rw [zhf,restore,indicator_of_mem hxs,hx,one_smul]
  rfl
lemma zVn (phi:A.centers→ Fin 3→ SM.Base→ ℝ)
    (hphi: ∀ i j,ContDiff ℝ ∞ (phi i j)) (a:A.centers × Fin 3)
    (houter: ∀ p∈ tsupport (A.weight a.1),A.outer a.1=ᶠ[𝓝 p] (fun _=>1))
    {p:M} (hp:p∈ tsupport (A.weight a.1)):
    mfderiv pM 𝓘(ℝ) (A.zhf phi a) p=
      (fderiv ℝ (phi a.1 a.2) (ccV (a.1:M) p)).comp
        (mfderiv pM 𝓘(ℝ,SM.Base) (ccV (a.1:M)) p):=by
  have he:=A.zVm phi a houter hp
  have hd:=he.mfderiv_eq (I:=pM) (I':=𝓘(ℝ))
  have hpS:p∈ (ccV (a.1:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support a.1 hp
  have hc:=((zoO (a.1:M)) p hpS).contMDiffAt
    ((ccV (a.1:M)).open_source.mem_nhds hpS)
  rw [mfderiv_comp p
    ((hphi a.1 a.2).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
  change (mfderiv pM 𝓘(ℝ) (A.zhf phi a) p:Plane→L[ℝ] ℝ)=
    (ContinuousLinearMap.id ℝ ℝ).comp
      ((fderiv ℝ (phi a.1 a.2) (ccV (a.1:M) p)).comp
        (mfderiv pM 𝓘(ℝ,SM.Base) (ccV (a.1:M)) p)) at hd
  simpa only [ContinuousLinearMap.id_comp] using hd
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance ZLw:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
local instance XzG:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance XzH:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance XzJ:AddCommGroup TF:=
  ZLw.toAddCommGroup
public def zfA:TF→L[ℝ] TF:=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ TF +
    (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearMap)
lemma zBP (B:TF) (v w:Plane):
    zfA B v w=(B v w+B w v)/2:=by
  change (1/2:ℝ)*(B v w+B w v)=(B v w+B w v)/2
  ring
lemma zPT (B:TF) (v w:Plane):
    zfA B v w=zfA B w v:=by
  rw [zBP,zBP,add_comm]
lemma zHm {B:TF} (hB: ∀ v w,B v w=B w v):
    zfA B=B:=by
  ext v w
  rw [zBP,hB v w]
  ring
lemma ZUF (B:TF):
    zfA (zfA B)=zfA B:=
  zHm (zPT B)
variable {ι:Type*} [Fintype ι]
public def zlZ (q:ι→ TF→L[ℝ] ℝ)
    (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ):TF→L[ℝ] TF:=
  ∑ i,(psi i)^2 • ((q i).comp zfA).smulRight ((xi i).smulRight (xi i))
lemma zt1 (q:ι→ TF→L[ℝ] ℝ)
    (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ) (B:TF):
    zlZ q psi xi B=
      ∑ i,((psi i)^2*q i (zfA B)) • ((xi i).smulRight (xi i)):=by
  simp only [zlZ,sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,smul_smul]
lemma ZxL (q:ι→ TF→L[ℝ] ℝ)
    (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ) (B:TF) (v w:Plane):
    zlZ q psi xi B v w=zlZ q psi xi B w v:=by
  simp only [zt1,sum_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma ZxM (q:ι→ TF→L[ℝ] ℝ)
    (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ) (B:TF):
    zlZ q psi xi (zfA B)=zlZ q psi xi B:=by
  simp only [zt1,ZUF]
public def zhI (q:ι→ TF→L[ℝ] ℝ)
    (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ):TF→L[ℝ] TF:=
  zlZ q psi xi + ContinuousLinearMap.id ℝ TF - zfA
lemma zv0 (q:ι→ TF→L[ℝ] ℝ)
    (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ) (B:TF):
    zhI q psi xi B=
      zlZ q psi xi B+B-zfA B:=rfl
lemma zTp
    (q:ι→ TF→L[ℝ] ℝ) (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ)
    (hbase: ∀ B:TF,(∀ v w,B v w=B w v)→
      zlZ q psi xi B=B):
    zhI q psi xi=ContinuousLinearMap.id ℝ TF:=by
  ext B v w
  have hb:=hbase (zfA B) (zPT B)
  rw [ZxM] at hb
  rw [zv0,hb]
  simp only [add_apply,sub_apply,ContinuousLinearMap.id_apply]
  ring
lemma Zp9
    (q:ι→ TF→L[ℝ] ℝ) (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ)
    (hinv:(zhI q psi xi).IsInvertible)
    {H:TF} (hH: ∀ v w,H v w=H w v):
    let B:=(zhI q psi xi).inverse H
    (∀ v w,B v w=B w v)∧zlZ q psi xi B=H:=by
  dsimp only
  let B:=(zhI q psi xi).inverse H
  have hsolve:zhI q psi xi B=H:=hinv.self_apply_inverse H
  have hsym: ∀ v w,B v w=B w v:=by
    intro v w
    have hvw:=congrArg (fun C:TF=>C v w) hsolve
    have hwv:=congrArg (fun C:TF=>C w v) hsolve
    have hfin:=ZxL q psi xi B v w
    rw [zv0] at hvw hwv
    simp only [add_apply,sub_apply] at hvw hwv
    have hs:=zPT B v w
    have ht:=hH v w
    linarith
  refine ⟨hsym,?_⟩
  rw [zv0,zHm hsym,add_sub_cancel_right] at hsolve
  exact hsolve
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zae zai
local instance Xbf:NormedAddCommGroup TF:=inferInstance
local instance Xbg:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xbc: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xbd: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZkO (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
local instance Xbh (p:M):AddCommGroup (CT p):=
  (ZkO p).toAddCommGroup
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zfw (P:A.centers→ JP.Base→ zaT)
    (a:A.centers × Fin 3) (p:M):TF→L[ℝ] ℝ:=
  ((P a.1 (chart (a.1:M) p)).Q a.2).comp
    (zdx.comp (show TF→L[ℝ] TF from
      (A.zap a.1).continuousLinearMapAt ℝ p))
public def zfd (phi:(A.centers × Fin 3)→ M→ ℝ)
    (a:A.centers × Fin 3) (p:M):Plane→L[ℝ] ℝ:=
  mfderiv pM 𝓘(ℝ) (phi a) p
public def zhT (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (p:M):CT p→L[ℝ] CT p:=
  zhI (fun a=>A.zfw P a p)
    (fun a=>psi a p) (fun a=>A.zfd phi a p)
lemma ZDD
    (P:A.centers→ JP.Base→ zaT)
    (phi:A.centers→ Fin 3→ SM.Base→ ℝ)
    (hphi: ∀ i j,ContDiff ℝ ∞ (phi i j))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hfit: ∀ i j p,p∈ tsupport (A.weight i)→
      (P i (chart (i:M) p)).ξ j=zaz (phi i j) (ccV (i:M) p))
    (i:A.centers) {p:M} (hp:p∈ tsupport (A.weight i))
    (B:CT p) (hB: ∀ v w,B v w=B w v):
    ∑ j:Fin 3,A.zfw P (i,j) p B •
      (A.zfd (A.zhf phi) (i,j) p).smulRight
        (A.zfd (A.zhf phi) (i,j) p)=B:=by
  let C:TF:=(A.zap i).continuousLinearMapAt ℝ p B
  let T:=(trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p
  let u: ∀ x:M,CT x:=fun _=>(show TF from B)
  have hpS:=A.weight_support i hp
  have hC: ∀ v w,C v w=C w v:=by
    intro v w
    change A.zdm A.zap i u p v w=A.zdm A.zap i u p w v
    rw [A.zoo i u hpS,A.zoo i u hpS]
    exact hB _ _
  have hd:=congrArg zaU ((P i (chart (i:M) p)).decomposition (zdx C))
  simp only [map_sum,map_smul] at hd
  rw [ztZ C hC] at hd
  have hval (j:Fin 3) (v:Plane):
      A.zfd (A.zhf phi) (i,j) p v=
        za5 ((P i (chart (i:M) p)).ξ j) (za9 (T v)):=by
    rw [zfd,A.zVn phi hphi (i,j) (houter i) hp,
      A.zze i hpS]
    change fderiv ℝ (phi i j) (ccV (i:M) p) (za9 (T v))=_
    rw [hfit i j p hp,zuJ]
  ext v w
  have he:=congrArg (fun D:TF=>D (T v) (T w)) hd
  simp only [sum_apply,smul_apply,smul_eq_mul,zlY,zzn] at he
  have heB:C (T v) (T w)=B v w:=A.zPE i u hpS v w
  simp only [sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,hval]
  change (∑ j:Fin 3,(P i (chart (i:M) p)).Q j (zdx C) *
    (za5 ((P i (chart (i:M) p)).ξ j) (za9 (T v)) *
      za5 ((P i (chart (i:M) p)).ξ j) (za9 (T w))))=_
  exact he.trans heB
lemma ZLu
    (P:A.centers→ JP.Base→ zaT)
    (phi:A.centers→ Fin 3→ SM.Base→ ℝ)
    (hphi: ∀ i j,ContDiff ℝ ∞ (phi i j))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hfit: ∀ i j p,p∈ tsupport (A.weight i)→
      (P i (chart (i:M) p)).ξ j=zaz (phi i j) (ccV (i:M) p))
    (p:M):
    A.zhT P (fun a=>A.weight a.1) (A.zhf phi) p=
      ContinuousLinearMap.id ℝ (CT p):=by
  apply zTp
  intro B hB
  rw [zt1,zHm hB,
    ← Finset.univ_product_univ,Finset.sum_product]
  have hi (i:A.centers):
      (∑ j:Fin 3,((A.weight i p)^2*A.zfw P (i,j) p B) •
        (A.zfd (A.zhf phi) (i,j) p).smulRight
          (A.zfd (A.zhf phi) (i,j) p))=(A.weight i p)^2 • B:=by
    by_cases hw:A.weight i p=0
    · simp only [hw,zero_pow (by decide:2≠ 0),zero_mul,zero_smul,Finset.sum_const_zero]
    · rw [show (∑ j:Fin 3,((A.weight i p)^2*A.zfw P (i,j) p B) •
          (A.zfd (A.zhf phi) (i,j) p).smulRight
            (A.zfd (A.zhf phi) (i,j) p))=
          (A.weight i p)^2 • (∑ j:Fin 3,A.zfw P (i,j) p B •
            (A.zfd (A.zhf phi) (i,j) p).smulRight
              (A.zfd (A.zhf phi) (i,j) p)) by
            simp only [Finset.smul_sum,smul_smul]]
      rw [A.ZDD P phi hphi houter hfit i
        (subset_tsupport _ hw) B hB]
  simp_rw [hi]
  rw [← Finset.sum_smul,A.partition p,one_smul]
public def zli (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (u: ∀ p:M,CT p) (p:M):CT p:=
  (A.zhT P psi phi p).inverse (u p)
lemma Zsp
    (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (hinv: ∀ p,(A.zhT P psi phi p).IsInvertible)
    (u: ∀ p:M,CT p) (hsymm: ∀ p v w,u p v w=u p w v) (p:M):
    (∀ v w,A.zli P psi phi u p v w=
      A.zli P psi phi u p w v)∧
    (∑ a:A.centers × Fin 3,((psi a p)^2 * A.zfw P a p
      (A.zli P psi phi u p)) •
      (A.zfd phi a p).smulRight (A.zfd phi a p))=u p:=by
  obtain ⟨hs,he⟩:=Zp9
    (fun a=>A.zfw P a p) (fun a=>psi a p)
    (fun a=>A.zfd phi a p) (hinv p) (hsymm p)
  refine ⟨hs,?_⟩
  rw [zt1] at he
  simpa only [zli,zhT,zHm hs] using! he
lemma Zsq
    (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (hoperator:ContMDiff pM (pM.prod 𝓘(ℝ,TF→L[ℝ] TF)) ∞
      (fun p=>TotalSpace.mk' (TF→L[ℝ] TF) p (A.zhT P psi phi p)))
    (hinv: ∀ p,(A.zhT P psi phi p).IsInvertible)
    (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zli P psi phi u p)):=
  ZT0 _ hoperator hinv u hu
public def zhs (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (u: ∀ p:M,CT p) (a:A.centers × Fin 3) (p:M):ℝ:=
  psi a p * Real.sqrt (A.zfw P a p
    (A.zli P psi phi u p))
lemma Zso
    (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (u: ∀ p:M,CT p)
    (hpos: ∀ a p,p∈ tsupport (psi a)→
      0≤ A.zfw P a p (A.zli P psi phi u p))
    (a:A.centers × Fin 3) (p:M):
    (A.zhs P psi phi u a p)^2=
      (psi a p)^2*A.zfw P a p (A.zli P psi phi u p):=by
  by_cases hp:psi a p=0
  · simp only [zhs,hp,zero_mul,zero_pow (by decide:2≠ 0)]
  · rw [zhs,mul_pow,Real.sq_sqrt (hpos a p (subset_tsupport _ hp))]
lemma zUJ
    (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (hinv: ∀ p,(A.zhT P psi phi p).IsInvertible)
    (u: ∀ p:M,CT p) (hsymm: ∀ p v w,u p v w=u p w v)
    (hpos: ∀ a p,p∈ tsupport (psi a)→
      0≤ A.zfw P a p (A.zli P psi phi u p))
    (p:M):
    (∑ a:A.centers × Fin 3,(A.zhs P psi phi u a p)^2 •
      (A.zfd phi a p).smulRight (A.zfd phi a p))=u p:=by
  simp_rw [A.Zso P psi phi u hpos]
  exact (A.Zsp P psi phi hinv u hsymm p).2
lemma Zsm
    (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (u: ∀ p:M,CT p)
    (hpos: ∀ a p,p∈ tsupport (psi a)→
      0 < A.zfw P a p (A.zli P psi phi u p))
    (a:A.centers × Fin 3) (p:M):
    0 < A.zhs P psi phi u a p↔0 < psi a p:=by
  constructor
  · intro h
    exact (mul_pos_iff.mp h).resolve_right
      (fun hh=>(Real.sqrt_nonneg _).not_gt hh.2) |>.1
  · intro h
    exact mul_pos h (Real.sqrt_pos.mpr (hpos a p (subset_tsupport _ h.ne')))
lemma Zsn
    (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ) (phi:(A.centers × Fin 3)→ M→ ℝ)
    (hpsi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))
    (hsupport: ∀ a,tsupport (psi a) ⊆ (chart (a.1:M)).source)
    (hQ: ∀ a p,p∈ tsupport (psi a)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (hoperator:ContMDiff pM (pM.prod 𝓘(ℝ,TF→L[ℝ] TF)) ∞
      (fun p=>TotalSpace.mk' (TF→L[ℝ] TF) p (A.zhT P psi phi p)))
    (hinv: ∀ p,(A.zhT P psi phi p).IsInvertible)
    (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (hpos: ∀ a p,p∈ tsupport (psi a)→
      0 < A.zfw P a p (A.zli P psi phi u p))
    (a:A.centers × Fin 3):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zhs P psi phi u a):=by
  have hu':=A.Zsq P psi phi hoperator hinv u hu
  apply contMDiff_of_tsupport
  intro p hp
  have hps:p∈ tsupport (psi a):=tsupport_mul_subset_left hp
  have hpchart:=hsupport a hps
  have hc:=((chart_smooth (a.1:M)) p hpchart).contMDiffAt
    ((chart (a.1:M)).open_source.mem_nhds hpchart)
  have hq:=(hQ a p hps).contMDiffAt.comp p hc
  have hb:=((A.ztt A.zap A.zb1 a.1 hu') p hpchart).contMDiffAt
    ((chart (a.1:M)).open_source.mem_nhds hpchart)
  have hf:=(zdx.contDiff (n:= ∞)).contDiffAt.contMDiffAt.comp p hb
  have he:=hq.clm_apply hf
  have hr:=(Real.contDiffAt_sqrt (hpos a p hps).ne').contMDiffAt.comp p he
  exact (hpsi a p).mul hr
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zae zai
local instance Xui:NormedAddCommGroup TF:=inferInstance
local instance Xuj:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
private lemma Zqa {ι:Type*} [Fintype ι]
    (q:ι→ TF→L[ℝ] ℝ) (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ)
    (B:TF):
    zhI q psi xi B=
      (∑ a,((psi a)^2 * q a (zfA B)) • (xi a).smulRight (xi a)) +
        (B - zfA B):=by
  rw [zv0,zt1]
  abel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xuf: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
local instance Xuk (p:M):AddCommGroup (CT p):=
  (ZG4 p).toAddCommGroup
omit [CompactSpace M] [IsManifold pM ∞ M] in
private lemma ZRD {F:M→ TF→L[ℝ] TF} {p:M}
    (h: ∀ v,ContMDiffAt pM 𝓘(ℝ,TF) ∞ (fun x=>F x v) p):
    ContMDiffAt pM 𝓘(ℝ,TF→L[ℝ] TF) ∞ F p:=by
  let d:=Module.finrank ℝ TF
  have hd:d=Module.finrank ℝ (Fin d→ ℝ):=(Module.finrank_fin_fun ℝ).symm
  let e₁:=ContinuousLinearEquiv.ofFinrankEq hd
  let e₂:=(e₁.arrowCongr (1:TF ≃L[ℝ] TF)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp F,← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.contMDiffAt.comp p
    (contMDiffAt_pi_space.mpr fun i=>h _)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZUv
    (L: ∀ p:M,CT p→L[ℝ] CT p)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hL: ∀ u: ∀ p:M,CT p,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (u p))→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (L p (u p)))):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF→L[ℝ] TF)) ∞
      (fun p=>TotalSpace.mk' (TF→L[ℝ] TF) p (L p)):=by
  intro p
  obtain ⟨i,hi⟩:=A.zK0 p
  have hp:=subset_tsupport _ hi
  have hpS:=A.weight_support i hp
  let e:=A.zap i
  let eL:=e.continuousLinearMap (RingHom.id ℝ) e
  have he:p∈ e.baseSet:=A.zb1 i hpS
  apply (eL.contMDiffAt_section_iff (show p∈ eL.baseSet from ⟨he,he⟩)).mpr
  apply ZRD
  intro v
  let u:=A.zaL A.zap i (fun _=>v)
  have hu:=A.zmy A.zap A.zb1 i
    (contDiff_const:ContDiff ℝ ∞ (fun _:JP.Base=>v))
  have hLu:=(A.ztt A.zap A.zb1 i (hL u hu)
    p hpS).contMDiffAt ((chart (i:M)).open_source.mem_nhds hpS)
  apply hLu.congr_of_eventuallyEq
  filter_upwards [houter i p hp,(chart (i:M)).open_source.mem_nhds hpS] with x hx hxS
  simp only [eL,Trivialization.continuousLinearMap_apply]
  change e.continuousLinearMapAt ℝ x (L x (e.symmL ℝ x v))=
    e.continuousLinearMapAt ℝ x (L x (u x))
  congr 2
  change e.symmL ℝ x v=A.outer i x • e.symmL ℝ x v
  rw [hx,one_smul]
include A in
lemma ZUG (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (show CT p from zfA (u p))):=by
  have ht:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zmp (u p))):=by
    have henc:=A.zop hu
    have hflip:ContDiff ℝ ∞ (fun y=>A.zaC (fun p=>zmp (u p)) y):=by
      apply contDiff_pi.mpr
      intro i
      have h:=(ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearMap.contDiff.comp
        (contDiff_pi.mp henc i)
      simpa only [zaC,A.zPJ,Function.comp_def] using! h
    simpa only [A.zlC] using A.zxX hflip
  change ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
    (fun p=>TotalSpace.mk' TF p ((1 / 2:ℝ) • (u p + zmp (u p))))
  exact (hu.add_section ht).const_smul_section (a:=(1 / 2:ℝ))
include A in
lemma zAJ (phi:M→ ℝ)
    (hphi:ContMDiff pM 𝓘(ℝ) ∞ phi):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zgt phi p)):=by
  let v:Space:=EuclideanSpace.single 0 1
  let e:ℝ→L[ℝ] Space:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  have he:ContMDiff 𝓘(ℝ) sM ∞ e:=e.contDiff.contMDiff
  have hF:=he.comp hphi
  have hEq:zaA (e ∘ phi)=
      fun p=>zgt phi p:=by
    funext p
    ext a b
    change inner ℝ (mfderiv pM sM (e ∘ phi) p a)
      (mfderiv pM sM (e ∘ phi) p b)=_
    rw [mfderiv_comp p (he.mdifferentiable (by simp)).mdifferentiableAt
      (hphi.mdifferentiable (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv,e.fderiv]
    change inner ℝ ((show ℝ from mfderiv pM 𝓘(ℝ) phi p a) • v)
      ((show ℝ from mfderiv pM 𝓘(ℝ) phi p b) • v)=
        (show ℝ from mfderiv pM 𝓘(ℝ) phi p a) *
          (show ℝ from mfderiv pM 𝓘(ℝ) phi p b)
    have hv:inner ℝ v v=1:=by
      simp [v]
    have hinner (s t:ℝ):inner ℝ (s • v) (t • v)=s*t:=by
      rw [real_inner_smul_left,real_inner_smul_right,hv,mul_one]
    exact hinner _ _
  simpa only [hEq] using A.zgL hF
omit [CompactSpace M] in
lemma ZSZ
    (P:A.centers→ JP.Base→ zaT)
    (psi:(A.centers × Fin 3)→ M→ ℝ)
    (hpsi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))
    (hsupport: ∀ a,tsupport (psi a) ⊆ (chart (a.1:M)).source)
    (hQ: ∀ a p,p∈ tsupport (psi a)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))) (a:A.centers × Fin 3):
    ContMDiff pM 𝓘(ℝ) ∞
      (fun p=>(psi a p)^2 * A.zfw P a p (u p)):=by
  apply contMDiff_of_tsupport
  intro p hp
  have hp2:p∈ tsupport (fun x=>(psi a x)^2):=tsupport_mul_subset_left hp
  have hps:p∈ tsupport (psi a):=by
    apply (closure_mono (show Function.support (fun x=>(psi a x)^2) ⊆
      Function.support (psi a) from ?_)) hp2
    intro x hx
    exact fun hz=>hx (by simp [hz])
  have hpchart:=hsupport a hps
  have hc:=((chart_smooth (a.1:M)) p hpchart).contMDiffAt
    ((chart (a.1:M)).open_source.mem_nhds hpchart)
  have hq:=(hQ a p hps).contMDiffAt.comp p hc
  have hb:=((A.ztt A.zap A.zb1 a.1 hu) p hpchart).contMDiffAt
    ((chart (a.1:M)).open_source.mem_nhds hpchart)
  have hf:=(zdx.contDiff (n:= ∞)).contDiffAt.contMDiffAt.comp p hb
  exact ((hpsi a p).pow 2).mul (hq.clm_apply hf)
lemma ZLv
    (P:A.centers→ JP.Base→ zaT)
    (psi phi:(A.centers × Fin 3)→ M→ ℝ)
    (hpsi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (hsupport: ∀ a,tsupport (psi a) ⊆ (chart (a.1:M)).source)
    (hQ: ∀ a p,p∈ tsupport (psi a)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF→L[ℝ] TF)) ∞
      (fun p=>TotalSpace.mk' (TF→L[ℝ] TF) p (A.zhT P psi phi p)):=by
  apply A.ZUv _ houter
  intro u hu
  have hs:=A.ZUG u hu
  have hfinite:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p
        (show CT p from
          ∑ a:A.centers × Fin 3,((psi a p)^2 * A.zfw P a p
            (zfA (u p))) • (A.zfd phi a p).smulRight
              (A.zfd phi a p))):=by
    apply ContMDiff.sum_section
    intro a _
    exact (A.ZSZ P psi hpsi hsupport hQ _ hs a).smul_section
      (A.zAJ (phi a) (hphi a))
  have h:=hfinite.add_section (hu.sub_section hs)
  have he (p:M):A.zhT P psi phi p (u p)=
      (show CT p from ∑ a:A.centers × Fin 3,
        ((psi a p)^2 * A.zfw P a p (zfA (u p))) •
          (A.zfd phi a p).smulRight (A.zfd phi a p)) +
            (u p - (show CT p from zfA (u p))):=by
    exact Zqa (fun a=>A.zfw P a p)
      (fun a=>psi a p) (fun a=>A.zfd phi a p) (u p)
  simpa only [he,Pi.add_apply,Pi.sub_apply] using! h
lemma zUK
    (P:A.centers→ JP.Base→ zaT)
    (psi phi:(A.centers × Fin 3)→ M→ ℝ)
    (hpsi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (hsupport: ∀ a,tsupport (psi a) ⊆ (chart (a.1:M)).source)
    (hQ: ∀ a p,p∈ tsupport (psi a)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hinv: ∀ p,(A.zhT P psi phi p).IsInvertible)
    (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (hpos: ∀ a p,p∈ tsupport (psi a)→
      0 < A.zfw P a p (A.zli P psi phi u p))
    (a:A.centers × Fin 3):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zhs P psi phi u a):=
  A.Zsn P psi phi hpsi hsupport hQ
    (A.ZLv P psi phi hpsi hphi hsupport hQ houter) hinv u hu hpos a
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance Zt9:NormedAddCommGroup TF:=inferInstance
local instance Xhg:NormedSpace ℝ TF:=inferInstance
local instance Xhe:CompleteSpace TF:=inferInstance
local instance Xhc:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance Xhf:AddCommGroup TF:=Zt9.toAddCommGroup
variable {ι:Type*} [Fintype ι]
public abbrev ziC (ι:Type*):=
  ((ι→ TF→L[ℝ] ℝ) × (ι→ ℝ)) × (ι→ Plane→L[ℝ] ℝ)
public def zeB (z:ziC ι):TF→L[ℝ] TF:=
  zhI z.1.1 z.1.2 z.2
lemma zA0:
    ContDiff ℝ ∞ (zeB (ι:=ι)):=by
  have hs:ContDiff ℝ ∞ (fun z:ziC ι=>
      zlZ z.1.1 z.1.2 z.2):=by
    apply ContDiff.sum
    intro i _
    have hp:ContDiff ℝ ∞ (fun z:ziC ι=>z.1.2 i):=
      (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_fst)
    have hv:ContDiff ℝ ∞ (fun z:ziC ι=>z.2 i):=
      (contDiff_apply ℝ (Plane→L[ℝ] ℝ) i).comp contDiff_snd
    have hq:ContDiff ℝ ∞ (fun z:ziC ι=>
        (z.1.1 i).comp zfA):=
      ((contDiff_apply ℝ (TF→L[ℝ] ℝ) i).comp
        (contDiff_fst.comp contDiff_fst)).clm_comp contDiff_const
    exact (hp.pow 2).smul (hq.smulRight (hv.smulRight hv))
  exact (hs.add contDiff_const).sub contDiff_const
lemma zY8 (i:ι):
    IsOpen {w:ziC ι × TF |
      (zeB w.1).IsInvertible∧
      0 < w.1.1.1 i ((zeB w.1).inverse w.2)}:=by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hop:ContinuousAt (fun z:ziC ι × TF=>
      zeB z.1) w:=
    (zA0.continuous.comp continuous_fst).continuousAt
  have hi:=hop.eventually (zsw hw.1)
  have hinv:=(hw.1.contDiffAt_map_inverse (n:= ∞)).continuousAt.comp (x:=w) hop
  have hval:=hinv.clm_apply continuous_snd.continuousAt
  have hcoeff:Continuous (fun z:ziC ι × TF=>z.1.1.1 i):=by
    fun_prop
  exact hi.and ((hcoeff.continuousAt.clm_apply hval).eventually (lt_mem_nhds hw.2))
lemma Zo3
    {K:Set (((TF→L[ℝ] TF) × (TF→L[ℝ] ℝ)) × TF)}
    (hK:IsCompact K)
    (hid: ∀ w∈ K,w.1.1=ContinuousLinearMap.id ℝ TF)
    (hpos: ∀ w∈ K,0 < w.1.2 w.2):
    ∃ eps:ℝ,0 < eps∧ ∀ w∈ K,
      ∀ w':((TF→L[ℝ] TF) × (TF→L[ℝ] ℝ)) × TF,
      ‖w'-w‖ < eps→ w'.1.1.IsInvertible∧0 < w'.1.2 (w'.1.1.inverse w'.2):=by
  let O:Set (((TF→L[ℝ] TF) × (TF→L[ℝ] ℝ)) × TF):=
    {w | w.1.1.IsInvertible∧0 < w.1.2 (w.1.1.inverse w.2)}
  have hO:IsOpen O:=by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hop:ContinuousAt (fun z:((TF→L[ℝ] TF) ×
        (TF→L[ℝ] ℝ)) × TF=>z.1.1) w:=
      continuous_fst.fst.continuousAt
    have hi:=hop.eventually (zsw hw.1)
    have hinv:=(hw.1.contDiffAt_map_inverse (n:= ∞)).continuousAt.comp (x:=w) hop
    have hval:=hinv.clm_apply continuous_snd.continuousAt
    have hcoeff:Continuous (fun z:((TF→L[ℝ] TF) ×
        (TF→L[ℝ] ℝ)) × TF=>z.1.2):=continuous_fst.snd
    exact hi.and ((hcoeff.continuousAt.clm_apply hval).eventually (lt_mem_nhds hw.2))
  have hKO:K ⊆ O:=by
    intro w hw
    change w.1.1.IsInvertible∧0 < w.1.2 (w.1.1.inverse w.2)
    rw [hid w hw,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply]
    exact ⟨⟨ContinuousLinearEquiv.refl ℝ TF,rfl⟩,hpos w hw⟩
  obtain ⟨eps,heps,hnear⟩:=hK.exists_thickening_subset_open hO hKO
  refine ⟨eps,heps,fun w hw w' hdist=>hnear ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨w,hw,by simpa only [dist_eq_norm] using hdist⟩
end FS
end SR
end
section
open Set
open scoped Topology
namespace SR
namespace FS
local instance Xun:NormedAddCommGroup TF:=inferInstance
local instance Xuo:NormedSpace ℝ TF:=inferInstance
variable {ι:Type*} [Fintype ι]
lemma Zyv (D:ℝ) {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧eps≤ 1∧
      ∀ z z':ziC ι,‖z‖ ≤ D→ ‖z'-z‖ < eps→
        ‖zeB z'-zeB z‖ < eta:=by
  have hc:=(isCompact_closedBall (0:ziC ι) (D+1)).uniformContinuousOn_of_continuous
    zA0.continuous.continuousOn
  obtain ⟨eps,heps,hnear⟩:=Metric.uniformContinuousOn_iff.mp hc eta heta
  refine ⟨min eps 1,lt_min heps zero_lt_one,min_le_right _ _,?_⟩
  intro z z' hz hdist
  have hzK:z∈ Metric.closedBall 0 (D+1):=by
    simp only [Metric.mem_closedBall,dist_zero_right]
    linarith
  have hzK':z'∈ Metric.closedBall 0 (D+1):=by
    simp only [Metric.mem_closedBall,dist_zero_right]
    have hh:‖z'-z‖ < 1:=hdist.trans_le (min_le_right _ _)
    calc
      ‖z'‖ ≤ ‖z'-z‖+‖z‖ :=norm_le_norm_sub_add _ _
      _≤ D+1:=by linarith
  simpa only [dist_eq_norm] using hnear z' hzK' z hzK
    (by simpa only [dist_eq_norm] using hdist.trans_le (min_le_left _ _))
end FS
end SR
end
section
namespace SR
lemma zww {ι:Type*} [Finite ι] {f:ι→ ℝ}
    (hf: ∀ i,0 < f i): ∃ δ:ℝ,0 < δ∧ ∀ i,δ≤ f i:=by
  classical
  let:=Fintype.ofFinite ι
  suffices ∀ s:Finset ι,∃ δ:ℝ,0 < δ∧ ∀ i∈ s,δ≤ f i by
    obtain ⟨δ,hδ,h⟩:=this Finset.univ
    exact ⟨δ,hδ,fun i=>h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih=>
    obtain ⟨δ,hδ,h⟩:=ih
    refine ⟨min (f i) δ,lt_min (hf i) hδ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h j hj)
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZUu (i:B.centers) {p:M}
    (hp:p∈ (chart (i:M)).source)
    (T:CT p→L[ℝ] CT p):
    (B.zlE i p T).IsInvertible↔T.IsInvertible:=by
  let e:=(B.zap i).continuousLinearEquivAt ℝ p (B.zb1 i hp)
  have he:B.zlE i p T=
      (e:CT p→L[ℝ] TF).comp
        (T.comp (e.symm:TF→L[ℝ] CT p)):=by
    simp only [e,Trivialization.coe_continuousLinearEquivAt_eq',Trivialization.symm_continuousLinearEquivAt_eq']
    rfl
  rw [he,ContinuousLinearMap.isInvertible_equiv_comp,ContinuousLinearMap.isInvertible_comp_equiv]
lemma Zhy (i:B.centers) {p:M}
    (hp:p∈ (chart (i:M)).source)
    (T:CT p→L[ℝ] CT p) (H:CT p):
    (B.zlE i p T).inverse ((B.zap i).continuousLinearMapAt ℝ p H)=
      (B.zap i).continuousLinearMapAt ℝ p (T.inverse H):=by
  let e:=(B.zap i).continuousLinearEquivAt ℝ p (B.zb1 i hp)
  have he:B.zlE i p T=
      (e:CT p→L[ℝ] TF).comp
        (T.comp (e.symm:TF→L[ℝ] CT p)):=by
    simp only [e,Trivialization.coe_continuousLinearEquivAt_eq',Trivialization.symm_continuousLinearEquivAt_eq']
    rfl
  have hec:(e:CT p→L[ℝ] TF)=
      (B.zap i).continuousLinearMapAt ℝ p:=
    Trivialization.coe_continuousLinearEquivAt_eq' _ _
  rw [he,← hec]
  change ((e:CT p→L[ℝ] TF).comp
    (T.comp (e.symm:TF→L[ℝ] CT p))).inverse (e H)=e (T.inverse H)
  simp only [ContinuousLinearMap.inverse_equiv_comp,ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
lemma ZLn
    (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (T:CT p→L[ℝ] CT p) (H:CT p) (j:Fin 3):
    B.zfw P (i,j) p (T.inverse H)=
      (P i (chart (i:M) p)).Q j (zdx
        ((B.zlE i p T).inverse ((B.zap i).continuousLinearMapAt ℝ p H))):=by
  rw [B.Zhy i hp T H]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open scoped BigOperators
namespace SR
namespace FS
local instance Xep:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {ι:Type*} [Fintype ι]
lemma Zp8 (e f:TF→L[ℝ] TF)
    (q:ι→ TF→L[ℝ] ℝ) (w:ι→ ℝ)
    (v v':ι→ Plane→L[ℝ] ℝ)
    (hef: ∀ H,e (f H)=H)
    (hf: ∀ H,zfA (f H)=f (zfA H))
    (hv: ∀ a,e ((v a).smulRight (v a))=(v' a).smulRight (v' a)):
    e.comp ((zhI q w v).comp f)=
      zhI (fun a=>(q a).comp f) w v':=by
  apply ContinuousLinearMap.ext
  intro H
  simp only [ContinuousLinearMap.comp_apply,zv0,
    zt1,map_sub,map_add,map_sum,map_smul,hf,hef,hv]
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance Xko:NormedAddCommGroup TF:=inferInstance
local instance Xkp:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xkm: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xkn: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Zzl (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
local instance Xkq (p:M):AddCommGroup (CT p):=
  (Zzl p).toAddCommGroup
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZUK (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (H:TF):
    (B.zap i).continuousLinearMapAt ℝ p (zfA H)=
      zfA ((B.zap i).continuousLinearMapAt ℝ p H):=by
  change B.zdm B.zap i (fun _=>(show TF from zfA H)) p=
    zfA (B.zdm B.zap i (fun _=>(show TF from H)) p)
  ext v w
  erw [B.zoo i _ hp,zBP,zBP,
    B.zoo i _ hp,B.zoo i _ hp]
  rfl
lemma ZUL (i:B.centers) {p:M}
    (hp:p∈ (chart (i:M)).source) (H:TF):
    zfA ((B.zap i).symmL ℝ p H)=
      (B.zap i).symmL ℝ p (zfA H):=by
  have hd:=B.zb1 i hp
  have h:=B.ZUK i hp ((B.zap i).symmL ℝ p H)
  erw [(B.zap i).continuousLinearMapAt_symmL hd] at h
  have hh:=congrArg ((B.zap i).symmL ℝ p) h
  erw [(B.zap i).symmL_continuousLinearMapAt hd] at hh
  exact hh
public def ze5 (i:B.centers) (p:M) (v:Plane→L[ℝ] ℝ):Plane→L[ℝ] ℝ:=
  v.comp ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p)
public def zmz (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) (a:B.centers × Fin 3) (p:M):TF→L[ℝ] ℝ:=
  (B.zfw P a p).comp ((B.zap i).symmL ℝ p)
lemma zPW (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (v:Plane→L[ℝ] ℝ):
    (B.zap i).continuousLinearMapAt ℝ p (v.smulRight v)=
      (B.ze5 i p v).smulRight (B.ze5 i p v):=by
  ext x y
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  have h:=B.zoo i (fun _=>v.smulRight v) hp x y
  change (B.zap i).continuousLinearMapAt ℝ p (v.smulRight v) x y=_ at h
  change (B.zap i).continuousLinearMapAt ℝ p (v.smulRight v) x y=
    v ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p x) *
      v ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p y)
  erw [(trivializationAt Plane (TangentSpace pM) (i:M)).symmL_apply (R:=ℝ) ht,
    (trivializationAt Plane (TangentSpace pM) (i:M)).symmL_apply (R:=ℝ) ht]
  exact h
lemma zNH
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source):
    B.zlE i p (B.zhT P psi phi p)=
      zhI (fun a=>B.zmz P i a p)
        (fun a=>psi a p) (fun a=>B.ze5 i p (B.zfd phi a p)):=by
  let e:TF→L[ℝ] TF:=(B.zap i).continuousLinearMapAt ℝ p
  let f:TF→L[ℝ] TF:=(B.zap i).symmL ℝ p
  have hef (H:TF):e (f H)=H:=
    (B.zap i).continuousLinearMapAt_symmL (B.zb1 i hp) H
  have hf (H:TF):zfA (f H)=f (zfA H):=
    B.ZUL i hp H
  have hv (a:B.centers × Fin 3):
      e ((B.zfd phi a p).smulRight (B.zfd phi a p))=
        (B.ze5 i p (B.zfd phi a p)).smulRight
          (B.ze5 i p (B.zfd phi a p)):=
    B.zPW i hp _
  exact Zp8 e f
    (fun a=>B.zfw P a p) (fun a=>psi a p)
    (fun a=>B.zfd phi a p) _ hef hf hv
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Xku:NormedAddCommGroup TF:=inferInstance
local instance Xkv:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance Xks: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xkt: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
omit [CompactSpace M] [T2Space M] in
lemma zIZ
    (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) (a:B.centers × Fin 3) {p:M}
    (hi:p∈ (chart (i:M)).source) (ha:p∈ (chart (a.1:M)).source):
    B.zmz P i a p=
      ((P a.1 (chart (a.1:M) p)).Q a.2).comp (zdx.comp
        ((B.zap i).coordChangeL ℝ (B.zap a.1) p:TF→L[ℝ] TF)):=by
  apply ContinuousLinearMap.ext
  intro H
  change (P a.1 (chart (a.1:M) p)).Q a.2
      (zdx ((B.zap a.1).continuousLinearMapAt ℝ p
        ((B.zap i).symmL ℝ p H)))=_
  rw [(B.zap a.1).continuousLinearMapAt_apply_of_mem ℝ (B.zb1 a.1 ha),
    (B.zap i).symmL_apply (R:=ℝ) (B.zb1 i hi),
    ← (B.zap i).coordChangeL_apply (R:=ℝ) (B.zap a.1)
      ⟨B.zb1 i hi,B.zb1 a.1 ha⟩]
  rfl
omit [T2Space M] in
 theorem coefficientFrame_bound
    (P:B.centers→ JP.Base→ zai.zaT)
    (hQ: ∀ (a:B.centers × Fin 3) p,p∈ tsupport (B.weight a.1)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p)):
    ∃ D:ℝ,1≤ D∧ ∀ i a p,
      p∈ tsupport (B.weight i)→ p∈ tsupport (B.weight a.1)→
      ‖B.zmz P i a p‖ ≤ D:=by
  have hbound (i:B.centers) (a:B.centers × Fin 3):
      ∃ D:ℝ,1≤ D∧ ∀ p∈ tsupport (B.weight i) ∩ tsupport (B.weight a.1),
        ‖B.zmz P i a p‖ ≤ D:=by
    let K:=tsupport (B.weight i) ∩ tsupport (B.weight a.1)
    have hc:ContinuousOn (B.zmz P i a) K:=by
      intro p hp
      have hi:=B.weight_support i hp.1
      have ha:=B.weight_support a.1 hp.2
      have hq:=(hQ a p hp.2).contMDiffAt.comp p
        ((chart_smooth (a.1:M) p ha).contMDiffAt ((chart (a.1:M)).open_source.mem_nhds ha))
      have hT:=(contMDiffOn_coordChangeL (IB:=pM) (n:= ∞) (B.zap i) (B.zap a.1)).contMDiffAt
        ((B.zap i).open_baseSet.inter (B.zap a.1).open_baseSet |>.mem_nhds
          ⟨B.zb1 i hi,B.zb1 a.1 ha⟩)
      have hconst:ContMDiffAt pM 𝓘(ℝ,TF→L[ℝ] zae.Tensor) ∞
          (fun _:M=>zdx) p:=contMDiffAt_const
      have hs:ContinuousWithinAt (fun q=>
          ((P a.1 (chart (a.1:M) q)).Q a.2).comp (zdx.comp
            ((B.zap i).coordChangeL ℝ (B.zap a.1) q:TF→L[ℝ] TF))) K p:=
        (hq.clm_comp (hconst.clm_comp hT)).continuousAt.continuousWithinAt
      apply hs.congr
      · intro q hq
        exact (B.zIZ P i a (B.weight_support i hq.1)
          (B.weight_support a.1 hq.2))
      · exact (B.zIZ P i a hi ha)
    obtain ⟨D,hD⟩:=((isClosed_tsupport (B.weight i)).inter
      (isClosed_tsupport (B.weight a.1))).isCompact.exists_bound_of_continuousOn hc
    exact ⟨max 1 D,le_max_left _ _,fun p hp=>(hD p hp).trans (le_max_right _ _)⟩
  choose D hD hb using fun k:B.centers × (B.centers × Fin 3)=>hbound k.1 k.2
  refine ⟨1+∑ k,D k,?_,?_⟩
  · have:=Finset.sum_nonneg (s:=Finset.univ) (fun k _=>(zero_le_one.trans (hD k)))
    linarith
  · intro i a p hi ha
    exact (hb (i,a) p ⟨hi,ha⟩).trans (by
      have:=Finset.single_le_sum (fun k _=>zero_le_one.trans (hD k)) (Finset.mem_univ (i,a))
      linarith)
omit [CompactSpace M] [T2Space M] in
lemma ZsH (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (v:Plane→L[ℝ] ℝ):
    ‖B.ze5 i p v‖^2=‖(B.zap i).continuousLinearMapAt ℝ p (v.smulRight v)‖ :=by
  rw [B.zPW i hp,ContinuousLinearMap.norm_smulRight_apply,pow_two]
omit [T2Space M] in
 theorem covectorFrame_bound_at (phi:M→ ℝ) (hphi:ContMDiff pM 𝓘(ℝ) ∞ phi)
    (i:B.centers):
    ∃ D:ℝ,1≤ D∧ ∀ p∈ tsupport (B.weight i),
      ‖B.ze5 i p (mfderiv pM 𝓘(ℝ) phi p)‖ ≤ D:=by
  have hsec:=B.zAJ phi hphi
  have hc:=(B.ztt B.zap B.zb1 i hsec).continuousOn.mono
    (B.weight_support i)
  obtain ⟨C,hC⟩:=(isClosed_tsupport (B.weight i)).isCompact.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by linarith [abs_nonneg C],?_⟩
  intro p hp
  have hh:=hC p hp
  let v:Plane→L[ℝ] ℝ:=mfderiv pM 𝓘(ℝ) phi p
  have he:=B.ZsH i (B.weight_support i hp) v
  change ‖(B.zap i).continuousLinearMapAt ℝ p (v.smulRight v)‖ ≤ C at hh
  rw [← he] at hh
  change ‖B.ze5 i p v‖ ≤ |C|+1
  nlinarith [norm_nonneg (B.ze5 i p v),le_abs_self C,abs_nonneg C]
omit [T2Space M] in
 theorem covectorFrame_bound (phi:M→ ℝ) (hphi:ContMDiff pM 𝓘(ℝ) ∞ phi):
    ∃ D:ℝ,1≤ D∧ ∀ i p,p∈ tsupport (B.weight i)→
      ‖B.ze5 i p (mfderiv pM 𝓘(ℝ) phi p)‖ ≤ D:=by
  choose D hD hb using B.covectorFrame_bound_at phi hphi
  refine ⟨1+∑ i,D i,?_,?_⟩
  · have:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>zero_le_one.trans (hD i)); linarith
  · intro i p hp
    exact (hb i p hp).trans (by
      have:=Finset.single_le_sum (fun i _=>zero_le_one.trans (hD i)) (Finset.mem_univ i)
      linarith)
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped BigOperators
namespace SR
namespace FS
local instance Xrf:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {ι:Type*} [Fintype ι]
lemma zJi
    (q:ι→ TF→L[ℝ] ℝ) (w:ι→ ℝ)
    (v v₀:ι→ Plane→L[ℝ] ℝ) (S:Set ι) [DecidablePred (· ∈ S)]
    (hz: ∀ a,a ∉ S→ w a=0):
    zhI q w v=
      zhI (fun a=>if a∈ S then q a else 0) w
        (fun a=>if a∈ S then v a else v₀ a):=by
  apply ContinuousLinearMap.ext
  intro H
  simp only [zv0,zt1]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:a∈ S
  · simp only [ha,ite_true]
  · simp only [ha,ite_false,hz a ha,zero_pow (by decide:2≠ 0),zero_mul,zero_smul]
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance ZYY:NormedAddCommGroup TF:=inferInstance
local instance ZYZ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZLO
    (P:B.centers→ JP.Base→ zai.zaT)
    (hQ: ∀ (a:B.centers × Fin 3) p,p∈ tsupport (B.weight a.1)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (phi₀:(B.centers × Fin 3)→ M→ ℝ)
    (hphi₀: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi₀ a))
    {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧ ∀ psi phi:(B.centers × Fin 3)→ M→ ℝ,
      (∀ a,tsupport (psi a) ⊆ tsupport (B.weight a.1))→
      (∀ a p,|psi a p-B.weight a.1 p| < eps)→
      (∀ (i:B.centers) (a:B.centers × Fin 3) p,p∈ tsupport (B.weight i)→ p∈ tsupport (B.weight a.1)→
        ‖B.ze5 i p (B.zfd phi a p)-
          B.ze5 i p (B.zfd phi₀ a p)‖ < eps)→
      ∀ i p,p∈ tsupport (B.weight i)→
        ‖B.zlE i p (B.zhT P psi phi p)-
          B.zlE i p
            (B.zhT P (fun a=>B.weight a.1) phi₀ p)‖ < eta:=by
  classical
  obtain ⟨Dq,hDq,hq⟩:=B.coefficientFrame_bound P hQ
  choose Dv hDv hv using fun a=>B.covectorFrame_bound (phi₀ a) (hphi₀ a)
  let D:ℝ:=Dq+1+∑ a,Dv a
  have hDqD:Dq≤ D:=by
    have:=Finset.sum_nonneg (s:=Finset.univ) (fun a _=>zero_le_one.trans (hDv a)); dsimp only [D]; linarith
  have hD1:1≤ D:=by linarith
  have hDvD (a:B.centers × Fin 3):Dv a≤ D:=by
    have:=Finset.single_le_sum (fun a _=>zero_le_one.trans (hDv a)) (Finset.mem_univ a)
    dsimp only [D]; linarith
  obtain ⟨eps,heps,_,hnear⟩:=Zyv (ι:=B.centers × Fin 3) D heta
  refine ⟨eps,heps,?_⟩
  intro psi phi hs hw hd i p hp
  let S:Set (B.centers × Fin 3):={a | p∈ tsupport (B.weight a.1)}
  let q:=fun a=>if a∈ S then B.zmz P i a p else 0
  let v₀:=fun a=>B.ze5 i p (B.zfd phi₀ a p)
  let v:=fun a=>if a∈ S then B.ze5 i p (B.zfd phi a p) else v₀ a
  let z₀:ziC (B.centers × Fin 3):=((q,fun a=>B.weight a.1 p),v₀)
  let z:ziC (B.centers × Fin 3):=((q,fun a=>psi a p),v)
  have hqD:‖q‖ ≤ D:=by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    dsimp [q]
    split_ifs with ha
    · exact (hq i a p hp ha).trans hDqD
    · simpa only [norm_zero] using zero_le_one.trans hD1
  have hwD:‖fun a:B.centers × Fin 3=>B.weight a.1 p‖ ≤ D:=by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    have hh:=Finset.single_le_sum (fun b _=>sq_nonneg (B.weight b p)) (Finset.mem_univ a.1)
    rw [B.partition p] at hh
    have hh': |B.weight a.1 p| ≤ 1:=by nlinarith [sq_abs (B.weight a.1 p),abs_nonneg (B.weight a.1 p)]
    exact (show ‖B.weight a.1 p‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hh').trans hD1
  have hvD:‖v₀‖ ≤ D:=by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    exact (hv a i p hp).trans (hDvD a)
  have hz₀:‖z₀‖ ≤ D:=by
    exact max_le (max_le hqD hwD) hvD
  have hdist:‖z-z₀‖ < eps:=by
    change max (max ‖q-q‖ ‖(fun a=>psi a p)-(fun a=>B.weight a.1 p)‖) ‖v-v₀‖ < eps
    rw [sub_self,norm_zero]
    apply max_lt
    · apply max_lt heps
      apply (pi_norm_lt_iff heps).mpr
      intro a
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using hw a p
    · apply (pi_norm_lt_iff heps).mpr
      intro a
      dsimp [v]
      split_ifs with ha
      · exact hd i a p hp ha
      · simpa only [sub_self,norm_zero] using heps
  have hz:=hnear z₀ z hz₀ hdist
  have hzero (a:B.centers × Fin 3) (ha:a ∉ S):psi a p=0:=
    image_eq_zero_of_notMem_tsupport (fun hh=>ha (hs a hh))
  have hzero₀ (a:B.centers × Fin 3) (ha:a ∉ S):B.weight a.1 p=0:=
    image_eq_zero_of_notMem_tsupport ha
  rw [B.zNH P psi phi i (B.weight_support i hp),
    B.zNH P (fun a=>B.weight a.1) phi₀ i (B.weight_support i hp)]
  rw [zJi _ _ _ v₀ S hzero,
    zJi _ _ _ v₀ S hzero₀]
  simpa only [zeB,z,z₀,v₀,v,q,ite_self] using hz
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBA:NormedAddCommGroup TF:=inferInstance
local instance XBB:NormedSpace ℝ TF:=inferInstance
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XBz: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZUO {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧ ∀ u: ∀ p:M,CT p,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (u p))→
      A.TW 1 0 eps u→
      ∀ (i:B.centers) (y:JP.Base),‖B.zbw i u y‖ < eta:=by
  obtain ⟨D,hD,hchange⟩:=A.zx2 B 0
  choose E hE hread using fun i:B.centers=>B.zPB i 0
  obtain ⟨eps,heps,hle⟩:=zww (fun i:B.centers=>
    (show 0 < eta/(2*(E i*D+1)) by have:=hE i; positivity))
  refine ⟨eps,heps,?_⟩
  intro u hu hb i y
  have hB:=hchange u 1 eps zero_lt_one le_rfl heps.le hu hb
  have hh:=(hread i u 1 (D*eps) zero_lt_one le_rfl (mul_nonneg hD heps.le) hu hB).norm_le
    (mem_univ y)
  have hEi:=hE i
  have hd:=(le_div_iff₀ (show 0 < 2*(E i*D+1) by positivity)).mp (hle i)
  have he:0≤ E i*D:=mul_nonneg (hE i) hD
  have hstrict:E i*(D*eps) < eta:=by nlinarith
  exact hh.trans_lt hstrict
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zz1 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (τ a b:ℝ),0 < τ→ τ≤ 1→ 0≤ a→ 0≤ b→
      ∀ (U V:M→ Space),ContMDiff pM sM ∞ U→
      ContMDiff pM sM ∞ V→
      A.WB τ (m+1) a U→ A.WB τ (m+1) b V→
      A.TW τ m (D*(a*b/τ^2)) (zbN U V):=by
  classical
  choose E hE he using fun i:A.centers=>A.ziW (V:=Space) i (m+1)
  choose Q hQ hq using fun i:A.centers=>A.zAU i m
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  let C:=fun i:A.centers=>L*E i
  let B:=fun i:A.centers=>8*2^m*(C i)^2
  let K:=fun i:A.centers=>2^m*Q i*B i
  have hC (i):0≤ C i:=mul_nonneg (norm_nonneg _) (hE i)
  have hB (i):0≤ B i:=by dsimp [B]; positivity
  have hK (i):0≤ K i:=by
    have hbi:=hB i
    have hqi:=hQ i
    dsimp [K]
    positivity
  have hsum:0≤ ∑ i,K i:=Finset.sum_nonneg (fun i _=>hK i)
  refine ⟨D*∑ i,K i,mul_nonneg hD hsum,?_⟩
  intro τ a b hτ hτ1 ha hb U V hU hV hbU hbV
  have hread (X:M→ Space) (hX:ContMDiff pM sM ∞ X)
      (c:ℝ) (hc:0≤ c) (hx:A.WB τ (m+1) c X) (i:A.centers):
      WE.WB univ τ (m+1) (C i*c) (sC ∘ A.zab i X):=by
    have hh:=(he i X τ c hτ hτ1 hc hX hx).linear uniqueDiffOn_univ hτ.le
      (A.zbl i hX).contDiffOn sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T:=fun i=>RM.zbA
    (sC ∘ A.zab i U) (sC ∘ A.zab i V)
  have hT (i):ContDiff ℝ ∞ (T i):=contDiffOn_univ.mp
    (RM.zgJ isOpen_univ
      (sC.contDiff.comp (A.zbl i hU)).contDiffOn
      (sC.contDiff.comp (A.zbl i hV)).contDiffOn)
  have hbT (i):WE.WB univ τ m (B i*(a*b/τ^2)) (T i):=by
    have hh:=RM.Zi9 isOpen_univ hτ
      (mul_nonneg (hC i) ha) (mul_nonneg (hC i) hb)
      (sC.contDiff.comp (A.zbl i hU)).contDiffOn
      (sC.contDiff.comp (A.zbl i hV)).contDiffOn
      (hread U hU a ha hbU i) (hread V hV b hb hbV i)
    have heq:2*((4:ℕ):ℝ)*(2^m*(C i*a/τ)*(C i*b/τ))=B i*(a*b/τ^2):=by
      dsimp [B]
      field_simp
      ring
    rw [heq] at hh
    exact hh
  have hprod (i):WE.WB univ τ m
      ((∑ j,K j)*(a*b/τ^2)) (fun x=>(A.zaY i x)^2 • T i x):=by
    have hh:=(hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (hB i) (by positivity))
      ((A.zjy i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*(a*b/τ^2))=K i*(a*b/τ^2):=by dsimp [K]; ring
      _≤ (∑ j,K j)*(a*b/τ^2):=mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i)) (by positivity)
  have hout:=hd (fun i x=>(A.zaY i x)^2 • T i x) τ
    ((∑ i,K i)*(a*b/τ^2)) hτ hτ1 (by positivity)
    (fun i=>((A.zjy i).pow 2).smul (hT i)) hprod
  have heq:A.zba (fun i x=>(A.zaY i x)^2 • T i x)=zbN U V:=
    A.zz9 hU hV
  rw [heq] at hout
  convert hout using 1
  ring
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZBl {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G):
    zaA G-zaA F=(1/2:ℝ) • zbN (G+F) (G-F):=by
  funext p
  ext v w
  have ha:=mfderiv_add ((hG p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp))
  have hs:=mfderiv_sub ((hG p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp))
  change zcy G p v w-zcy F p v w=(1/2:ℝ)*zg3 (G+F) (G-F) p v w
  simp only [zcy,zg3,zbB,ha,hs]
  let DG:TangentSpace pM p→L[ℝ] Space:=mfderiv pM sM G p
  let DF:TangentSpace pM p→L[ℝ] Space:=mfderiv pM sM F p
  change inner ℝ (DG v) (DG w) -
      inner ℝ (DF v) (DF w)=
    (1/2:ℝ)*(inner ℝ
      (DG v+DF v)
      (DG w-DF w) +
      inner ℝ (DG v-DF v)
      (DG w+DF w))
  rw [inner_add_left,inner_sub_right,inner_sub_right,inner_sub_left,inner_add_right,inner_add_right]
  ring
variable [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZBn (m:ℕ):
    ∃ E:ℝ,0≤ E∧ ∀ (D eps:ℝ),0≤ D→ 0≤ eps→
      ∀ F G:M→ Space,ContMDiff pM sM ∞ F→
        ContMDiff pM sM ∞ G→
        A.WB 1 (m+1) D F→ A.WB 1 (m+1) D G→
        A.WB 1 (m+1) eps (G-F)→
        A.TW 1 m (E*D*eps) (zaA G-zaA F):=by
  obtain ⟨E,hE,hbound⟩:=A.Zz1 m
  refine ⟨E,hE,?_⟩
  intro D eps hD heps F G hF hG hbF hbG hbDiff
  have hbSum:=A.zhE hG hF zero_le_one hbG hbF
  have hb:=hbound 1 (D+D) eps zero_lt_one le_rfl (add_nonneg hD hD) heps
    (G+F) (G-F) (hG.add hF) (hG.sub hF) hbSum hbDiff
  rw [ZBl hF hG]
  have hs:A.TW 1 m (|(1/2:ℝ)| * (E * ((D + D) * eps / 1 ^ 2)))
      ((1/2:ℝ) • zbN (G + F) (G - F)):=
    A.ziV (A.zn7 (hG.add hF) (hG.sub hF))
      hb (1/2:ℝ)
  convert hs using 1
  norm_num
  ring
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZBo {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ) {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ A.WB 1 1 eps (G-F)→
      ∀ (i:B.centers) (y:JP.Base),
        ‖B.zbw i (zaA (r • G)-zaA (r • F)) y‖ < eta:=by
  obtain ⟨C,hC,hFb⟩:=A.zK1 1 hF
  obtain ⟨E,hE,hmetric⟩:=A.ZBn 0
  obtain ⟨delta,hdelta,hread⟩:=A.ZUO B heta
  let K:=r^2*E*(C+1)
  have hK:0≤ K:=by dsimp [K]; positivity
  let eps:=min 1 (delta/(K+1))
  have heps:0 < eps:=lt_min zero_lt_one (div_pos hdelta (by linarith))
  have hKe:K*eps≤ delta:=by
    have hh:=(le_div_iff₀ (by linarith:0 < K+1)).mp (min_le_right 1 (delta/(K+1)))
    nlinarith
  refine ⟨eps,heps,?_⟩
  intro G hG hclose i y
  have hGb:A.WB 1 1 (C+1) G:=by
    have hh:=A.zhE hF (hG.sub hF) zero_le_one hFb hclose
    have heq:F+(G-F)=G:=by abel
    change A.WB 1 1 (C+eps) (F+(G-F)) at hh
    rw [heq] at hh
    exact fun i=>(hh i).mono_const (by have hh:eps≤ 1:=min_le_left _ _; linarith)
  have hFb':A.WB 1 1 (C+1) F:=fun i=>(hFb i).mono_const (by linarith)
  have hb:=hmetric (C+1) eps (by linarith) heps.le F G hF hG hFb' hGb hclose
  have hs:=A.ziV
    ((A.zgL hG).sub_section (A.zgL hF)) hb (r^2)
  have heq:zaA (r • G)-zaA (r • F)=
      r^2 • (zaA G-zaA F):=by
    rw [zr9 hG r,zr9 hF r]
    funext p
    ext v w
    change r^2*zaA G p v w-r^2*zaA F p v w=
      r^2*(zaA G p v w-zaA F p v w)
    ring
  have hb':A.TW 1 0 delta (zaA (r • G)-zaA (r • F)):=by
    rw [heq]
    intro a
    apply (hs a).mono_const
    rw [abs_of_nonneg (sq_nonneg r)]
    calc
      r^2*(E*(C+1)*eps)=K*eps:=by dsimp [K]; ring
      _≤ delta:=hKe
  have hGs:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hFs:ContMDiff pM sM ∞ (r • F):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hF
  exact hread _ ((A.zgL hGs).sub_section (A.zgL hFs)) hb' i y
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zqU {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (a:ℝ):
    ContMDiff pM sM ∞ (a • F):=
  (a • ContinuousLinearMap.id ℝ Space).contDiff.contMDiff.comp hF
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zB4 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {s C:ℝ} {m:ℕ}
    (hb:A.WB s m C F) (a:ℝ):
    A.WB s m (|a| * C) (a • F):=by
  intro i
  rw [zuk]
  exact (hb i).const_smul uniqueDiffOn_univ
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn a
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Bundle Manifold Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma IsSmoothIsometricImmersion.mfderiv_injective {g:SmoothMetric M}
    {F:M→ Space} (h:IsSmoothIsometricImmersion M g F) (p:M):
    Function.Injective (mfderiv pM sM F p):=by
  intro v w hvw
  apply sub_eq_zero.mp
  by_contra hne
  have hv:mfderiv pM sM F p (v - w)=0:=by
    rw [map_sub,hvw,sub_self]
  have hinner:=h.2 p (v - w) (v - w)
  rw [hv,inner_zero_left] at hinner
  exact (ne_of_gt (g.pos p (v - w) hne)) hinner.symm
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xyo (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xyp (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
omit [CompactSpace M] [Fintype ι] in
lemma zyB (curves:ι→ zcb B) {s:Set ι}
    {i j:ι} (hi:i∈ s) (hj:j∈ s) (hij:i≠ j) {p:M}
    (hpi:p∈ (curves i).carrier) (hpj:p∈ (curves j).carrier):
    p∈ zdB curves s:=⟨i,hi,j,hj,hij,hpi,hpj⟩
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
lemma zku (ell:Base) (L:ℝ) (c:Base):
    ContDiff ℝ ∞ (zce ell L c):=
  (zUb ell L).comp (contDiff_id.sub contDiff_const)
lemma zRQ (P:zaT) (ell:Fin 3→ Base) (L:ℝ)
    (c p:Base)
    (hp:zk8 P
      (fun i=>zaz (zce (ell i) L c) p)):
    (zrn P ell L c p).ξ=
      fun i=>zaz (zce (ell i) L c) p:=
  ZPc P hp
lemma zRP (P:zaT) (ell:Fin 3→ Base)
    (L:ℝ) (c:Base) {p:Base}
    (hp:zk8 P
      (fun i=>zaz (zce (ell i) L c) p)) (i:Fin 3):
    ContDiffAt ℝ ∞ (fun x=>(zrn P ell L c x).Q i) p:=by
  have hs:ContDiffAt ℝ ∞
      (fun x:Base=>fun j:Fin 3=>zaz (zce (ell j) L c) x) p:=by
    apply contDiffAt_pi.mpr
    intro j
    simp only [zvK]
    exact contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).const_smul L)
  exact ZeH P hs hp i
end zai
end SR
end
section
namespace SR
namespace zex
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
public def zzo (f:Plane→ Plane):Set Plane:=
  f '' {x | ¬ Function.Surjective (fderiv ℝ f x)}
public def zHU:Prop:=
  ∀ f:Plane→ Plane,ContDiff ℝ ∞ f→ volume (zzo f)=0
lemma Ze7:zHU:=by
  intro f hf
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f':=fun x=>fderiv ℝ f x)
  · intro x _
    exact (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    change ¬ Function.Surjective (fderiv ℝ f x) at hx
    change LinearMap.det (fderiv ℝ f x).toLinearMap=0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
    exact fun hinj=>hx (LinearMap.injective_iff_surjective.mp hinj)
end zex
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zex
lemma ZOt {f:Plane→ Plane} (hf:ContDiff ℝ ∞ f)
    {x:Plane} (hreg:Function.Surjective (fderiv ℝ f x)):
    ∃ U:Set Plane,IsOpen U∧x∈ U∧U.InjOn f:=by
  have hinj:Function.Injective (fderiv ℝ f x):=
    LinearMap.injective_iff_surjective.mpr hreg
  let L:Plane ≃L[ℝ] Plane:=ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hreg)
  have hd:HasFDerivAt f L.toContinuousLinearMap x:=
    (hf.differentiable (by simp) x).hasFDerivAt
  let e:=hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  exact ⟨e.source,e.open_source,hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),e.injOn⟩
lemma zW7 {f:Plane→ Plane} (hf:ContDiff ℝ ∞ f)
    {K:Set Plane} (hK:IsCompact K) (y:Plane)
    (hreg: ∀ x∈ K,f x=y→ Function.Surjective (fderiv ℝ f x)):
    (K ∩ {x | f x=y}).Finite:=by
  have hcompact:IsCompact (K ∩ {x | f x=y}):=
    hK.inter_right (isClosed_eq hf.continuous continuous_const)
  apply hcompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨U,hU,hxU,hUinj⟩:=ZOt hf (hreg x hx.1 hx.2)
  refine ⟨U,hU,?_⟩
  ext z
  constructor
  · rintro ⟨hzU,hzK,hzy⟩
    exact mem_singleton_iff.mpr (hUinj hzU hxU (hzy.trans hx.2.symm))
  · rintro rfl
    exact ⟨hxU,hx⟩
end zex
end SR
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR
namespace zex
local instance XGW:(volume:Measure (Plane × ℝ)).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
lemma Zgl (f:Plane→ Plane × ℝ)
    (hf:ContDiff ℝ ∞ f):volume (Set.range f)=0:=by
  let g:Plane × ℝ→ Plane × ℝ:=fun x=>f x.1
  have hg:ContDiff ℝ ∞ g:=hf.comp contDiff_fst
  have hdet (x:Plane × ℝ):LinearMap.det (fderiv ℝ g x).toLinearMap=0:=by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
    intro hinj
    have hd:fderiv ℝ g x=(fderiv ℝ f x.1).comp (ContinuousLinearMap.fst ℝ Plane ℝ):=by
      change fderiv ℝ (f ∘ (Prod.fst:Plane × ℝ→ Plane)) x=_
      rw [fderiv_comp x (hf.differentiable (by simp) x.1) differentiableAt_fst,fderiv_fst]
    have hzero:fderiv ℝ g x (0,1)=fderiv ℝ g x 0:=by
      rw [hd]
      simp
    have he:=congrArg Prod.snd (hinj hzero)
    exact one_ne_zero he
  have hnull:volume (g '' (univ:Set (Plane × ℝ)))=0:=by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f':=fun x=>fderiv ℝ g x)
    · intro x _
      exact (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    · intro x _
      exact hdet x
  have he:g '' (univ:Set (Plane × ℝ))=Set.range f:=by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x.1,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(x,0),mem_univ _,rfl⟩
  rwa [he] at hnull
lemma zTg (f:Plane→ Plane × ℝ)
    (hf:ContDiff ℝ ∞ f) {K:Set Plane} (hK:IsCompact K):
    IsOpen (f '' K)ᶜ∧Dense (f '' K)ᶜ:=by
  refine ⟨(hK.image hf.continuous).isClosed.isOpen_compl,?_⟩
  have hnull:volume (f '' K)=0:=measure_mono_null (image_subset_range _ _)
    (Zgl f hf)
  apply Measure.dense_of_ae (μ:=(volume:Measure (Plane × ℝ)))
  simpa only [ae_iff,mem_compl_iff,not_not,Set.ofPred_mem_eq] using hnull
end zex
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
public def zgK (u v:ℝ→ zaS) (L t:ℝ) (ell:zaS):ℝ:=
  (ell.1+L*(u t).1)*(v t).1+(ell.2+L*(u t).2)*(v t).2
public def zg0 (u v w:ℝ→ zaS) (L t:ℝ) (ell:zaS):ℝ:=
  L*((v t).1^2+(v t).2^2)+(ell.1+L*(u t).1)*(w t).1+
    (ell.2+L*(u t).2)*(w t).2
public def zp1 (u v:ℝ→ zaS) (L:ℝ)
    (x:zaS):zaS:=
  ((-x.2*(v x.1).2-L*((u x.1).1*(v x.1).1+(u x.1).2*(v x.1).2))/(v x.1).1,x.2)
lemma Ztz {u v:ℝ→ zaS} {L t:ℝ} {ell:zaS}
    (hspeed:(v t).1≠ 0) (hcrit:zgK u v L t ell=0):
    zp1 u v L (t,ell.2)=ell:=by
  apply Prod.ext
  · change (-ell.2*(v t).2-L*((u t).1*(v t).1+(u t).2*(v t).2))/(v t).1=ell.1
    apply (div_eq_iff hspeed).mpr
    dsimp [zgK] at hcrit
    nlinarith
  · rfl
lemma Zty {u v w:ℝ→ zaS}
    {L t:ℝ} {ell:zaS}
    (hu:HasDerivAt u (v t) t) (hv:HasDerivAt v (w t) t)
    (hspeed:(v t).1≠ 0)
    (hcrit:zgK u v L t ell=0)
    (hdeg:zg0 u v w L t ell=0):
    HasDerivAt (fun s=>zp1 u v L (s,ell.2)) 0 t:=by
  have hu1:HasDerivAt (fun s=>(u s).1) (v t).1 t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hu2:HasDerivAt (fun s=>(u s).2) (v t).2 t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hv1:HasDerivAt (fun s=>(v s).1) (w t).1 t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hv2:HasDerivAt (fun s=>(v s).2) (w t).2 t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hn:=(hv2.const_mul (-ell.2)).sub
    (((hu1.mul hv1).add (hu2.mul hv2)).const_mul L)
  have hquot:=hn.div hv1 hspeed
  have hnval: -ell.2*(v t).2-L*((u t).1*(v t).1+(u t).2*(v t).2)=
      ell.1*(v t).1:=by
    dsimp [zgK] at hcrit
    nlinarith
  have hnprime: -ell.2*(w t).2-
      L*(((v t).1*(v t).1+(u t).1*(w t).1)+
        ((v t).2*(v t).2+(u t).2*(w t).2))=ell.1*(w t).1:=by
    dsimp [zg0] at hdeg
    nlinarith
  have hd:=hquot.prodMk (hasDerivAt_const t ell.2)
  convert hd using 1
  · rfl
  · change (0:zaS)=
      (((-ell.2*(w t).2-L*(((v t).1*(v t).1+(u t).1*(w t).1)+
      ((v t).2*(v t).2+(u t).2*(w t).2)))*(v t).1-
      (-ell.2*(v t).2-L*((u t).1*(v t).1+(u t).2*(v t).2))*(w t).1)/
        ((v t).1)^2,0)
    rw [hnval,hnprime]
    ext <;> dsimp
    ring
end zai
end SR
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR
namespace zai
local instance XgK:(volume:Measure zaS).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
lemma zVf {u v:ℝ→ zaS} {L:ℝ}
    {x:zaS} (hu:DifferentiableAt ℝ u x.1) (hv:DifferentiableAt ℝ v x.1)
    (hspeed:(v x.1).1≠ 0):
    DifferentiableAt ℝ (zp1 u v L) x:=by
  have huc:DifferentiableAt ℝ (fun z:zaS=>u z.1) x:=
    hu.comp x differentiableAt_fst
  have hvc:DifferentiableAt ℝ (fun z:zaS=>v z.1) x:=
    hv.comp x differentiableAt_fst
  have hsnd:DifferentiableAt ℝ (Prod.snd:zaS→ ℝ) x:=differentiableAt_snd
  have hnum:DifferentiableAt ℝ (fun z:zaS=>
      -z.2*(v z.1).2-L*((u z.1).1*(v z.1).1+(u z.1).2*(v z.1).2)) x:=
    (hsnd.neg.mul hvc.snd).sub
    (((huc.fst.mul hvc.fst).add (huc.snd.mul hvc.snd)).const_mul L)
  have hquot:=hnum.mul (hvc.fst.inv hspeed)
  have heq':zp1 u v L=
      fun z:zaS=>(((fun z:zaS=> -z.2 * (v z.1).2 - L * ((u z.1).1 * (v z.1).1 + (u z.1).2 * (v z.1).2)) *
        (fun x:zaS=>(v x.1).1)⁻¹) z,z.2):=by
    funext z; simp only [zp1,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv]
  rw [heq']
  exact hquot.prodMk hsnd
lemma ZtA {u v w:ℝ→ zaS} {L t:ℝ}
    {ell:zaS} (hu:HasDerivAt u (v t) t) (hv:HasDerivAt v (w t) t)
    (hspeed:(v t).1≠ 0)
    (hcrit:zgK u v L t ell=0)
    (hdeg:zg0 u v w L t ell=0):
    ¬ Function.Surjective (fderiv ℝ (zp1 u v L) (t,ell.2)):=by
  have hdiff:=zVf (L:=L) (x:=(t,ell.2))
    hu.differentiableAt hv.differentiableAt hspeed
  have hline:HasDerivAt (fun s:ℝ=>(s,ell.2)) (1,0) t:=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t ell.2)
  have hchain:=hdiff.hasFDerivAt.comp_hasDerivAt t hline
  have hz:=Zty hu hv hspeed hcrit hdeg
  have hval:fderiv ℝ (zp1 u v L) (t,ell.2) (1,0)=0:=
    hchain.unique hz
  intro hsurj
  have hinj:Function.Injective (fderiv ℝ (zp1 u v L) (t,ell.2)):=
    LinearMap.injective_iff_surjective.mpr hsurj
  have he:(1,0)=(0:zaS):=hinj (hval.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst he)
lemma zVk
    (u v w:ℝ→ zaS) (hu:ContDiff ℝ ∞ u) (hv:ContDiff ℝ ∞ v)
    (hdu: ∀ t,HasDerivAt u (v t) t) (hdv: ∀ t,HasDerivAt v (w t) t) (L:ℝ):
    volume {ell:zaS | ∃ t,(v t).1≠ 0∧
      zgK u v L t ell=0∧zg0 u v w L t ell=0}=0:=by
  let f:=zp1 u v L
  let S:Set zaS:={z | (v z.1).1≠ 0∧ ¬ Function.Surjective (fderiv ℝ f z)}
  have hnull:volume (f '' S)=0:=by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f':=fun x=>fderiv ℝ f x)
    · intro x hx
      exact (zVf
        (hu.differentiable (by simp) x.1) (hv.differentiable (by simp) x.1) hx.1).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      change LinearMap.det (fderiv ℝ f x).toLinearMap=0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
      exact fun hi=>hx.2 (LinearMap.injective_iff_surjective.mp hi)
  apply measure_mono_null _ hnull
  rintro ell ⟨t,hspeed,hcrit,hdeg⟩
  exact ⟨(t,ell.2),⟨hspeed,ZtA (hdu t) (hdv t)
    hspeed hcrit hdeg⟩,Ztz hspeed hcrit⟩
end zai
end SR
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR
namespace zai
local instance XkP:(volume:Measure zaS).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
lemma ZtB (u v:ℝ→ zaS) (L t:ℝ) (ell:zaS):
    zgK (fun s=>(u s).swap) (fun s=>(v s).swap) L t ell.swap=
      zgK u v L t ell:=by
  dsimp [zgK]
  ring
lemma Ztx (u v w:ℝ→ zaS) (L t:ℝ) (ell:zaS):
    zg0 (fun s=>(u s).swap) (fun s=>(v s).swap)
      (fun s=>(w s).swap) L t ell.swap=zg0 u v w L t ell:=by
  dsimp [zg0]
  ring
lemma zVj
    (u v w:ℝ→ zaS) (hu:ContDiff ℝ ∞ u) (hv:ContDiff ℝ ∞ v)
    (hdu: ∀ t,HasDerivAt u (v t) t) (hdv: ∀ t,HasDerivAt v (w t) t) (L:ℝ):
    volume {ell:zaS | ∃ t,v t≠ 0∧
      zgK u v L t ell=0∧zg0 u v w L t ell=0}=0:=by
  let B1:Set zaS:={ell | ∃ t,(v t).1≠ 0∧
    zgK u v L t ell=0∧zg0 u v w L t ell=0}
  let B2:Set zaS:={ell | ∃ t,(v t).2≠ 0∧
    zgK (fun s=>(u s).swap) (fun s=>(v s).swap) L t ell=0∧
    zg0 (fun s=>(u s).swap) (fun s=>(v s).swap)
      (fun s=>(w s).swap) L t ell=0}
  have h1:volume B1=0:=zVk u v w hu hv hdu hdv L
  have h2:volume B2=0:=zVk
    (fun s=>(u s).swap) (fun s=>(v s).swap) (fun s=>(w s).swap)
    (hu.snd.prodMk hu.fst) (hv.snd.prodMk hv.fst)
    (fun t=>(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hdu t))
    (fun t=>(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hdv t)) L
  have hswap:Differentiable ℝ (Prod.swap:zaS→ zaS):=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).differentiable
  have himage:volume (Prod.swap '' B2)=0:=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hswap.differentiableOn h2
  apply measure_mono_null _ (measure_union_null h1 himage)
  rintro ell ⟨t,hv0,hcrit,hdeg⟩
  by_cases hfirst:(v t).1=0
  · right
    have hsecond:(v t).2≠ 0:=by
      intro he
      apply hv0
      exact Prod.ext hfirst he
    refine ⟨ell.swap,⟨t,hsecond,?_,?_⟩,Prod.swap_swap ell⟩
    · simpa only [ZtB] using hcrit
    · simpa only [Ztx] using hdeg
  · left
    exact ⟨t,hfirst,hcrit,hdeg⟩
end zai
end SR
end
section
open Set MeasureTheory
open scoped Topology
namespace SR
namespace zai
local instance XtT:(volume:Measure zaS).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
public def zJ7 (v:zaS):zaS→L[ℝ] ℝ:=
  v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ-v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
lemma ZsG {v:zaS} (hv:v≠ 0):
    Function.Surjective (zJ7 v):=by
  intro r
  by_cases hfirst:v.1=0
  · have hsecond:v.2≠ 0:=by
      intro hs
      exact hv (Prod.ext hfirst hs)
    refine ⟨(-r/v.2,0),?_⟩
    change v.1*0-v.2*(-r/v.2)=r
    field_simp
    ring
  · refine ⟨(0,r/v.1),?_⟩
    change v.1*(r/v.1)-v.2*0=r
    field_simp
    ring
lemma Zuf:Dense ({0}:Set zaS)ᶜ:=by
  apply Measure.dense_of_ae (μ:=(volume:Measure zaS))
  simp only [ae_iff,mem_singleton_iff,not_not]
  exact measure_singleton 0
lemma zDB:
    IsOpen {z:zaS × zaS | zde z.1 z.2≠ 0}∧
      Dense {z:zaS × zaS | zde z.1 z.2≠ 0}:=by
  have hc:Continuous (fun z:zaS × zaS=>zde z.1 z.2):=by
    dsimp [zde]
    fun_prop
  refine ⟨isOpen_ne.preimage hc,?_⟩
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨⟨v,w⟩,hvw⟩:=hne
  obtain ⟨A,B,hA,hB,hvA,hwB,hAB⟩:=isOpen_prod_iff.mp hU v w hvw
  obtain ⟨v',hv'A,hv'⟩:=Zuf.inter_open_nonempty A hA ⟨v,hvA⟩
  have hv0:v'≠ 0:=hv'
  have hR:Dense ({0}:Set ℝ)ᶜ:=by
    apply Measure.dense_of_ae (μ:=(volume:Measure ℝ))
    simp only [ae_iff,mem_singleton_iff,not_not]
    exact measure_singleton 0
  have hd:=hR.preimage ((zJ7 v').isOpenMap (ZsG hv0))
  obtain ⟨w',hw'B,hw'⟩:=hd.inter_open_nonempty B hB ⟨w,hwB⟩
  refine ⟨(v',w'),hAB ⟨hv'A,hw'B⟩,?_⟩
  exact hw'
end zai
end SR
end
section
open Set
namespace SR
namespace zai
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
public def zuK (i j:ι):(ι→ zaS)→L[ℝ] (zaS × zaS):=
  (ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj j)
omit [Fintype ι] in
lemma Zca {i j:ι} (hij:i≠ j):
    Function.Surjective (zuK i j):=by
  intro y
  refine ⟨Function.update (Function.update (fun _=>0) i y.1) j y.2,?_⟩
  apply Prod.ext
  · simp [zuK,hij]
  · simp [zuK]
omit [Fintype ι] [DecidableEq ι] in
lemma ZIL (i:ι):
    Function.Surjective (ContinuousLinearMap.proj i:(ι→ zaS)→L[ℝ] zaS):=by
  intro y
  exact ⟨fun _=>y,rfl⟩
end zai
end SR
end
section
open Set
namespace SR
namespace zai
open SM RM
public def zuU (A:zaS→L[ℝ] zaS):zaS→L[ℝ] zaS:=
  (((A dx).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((A dx).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
  (((A dy).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((A dy).2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
lemma zNR (A:zaS→L[ℝ] zaS) (v:zaS):
    zuU A v=zc6 A v:=by
  ext <;> simp [zuU,zc6] <;> ring
lemma Zdt (A:zaS→L[ℝ] zaS)
    (hA:zbJ A≠ 0):Function.Surjective (zuU A):=by
  intro y
  refine ⟨(((A dy).2*y.1-(A dx).2*y.2)/zbJ A,
    ((A dx).1*y.2-(A dy).1*y.1)/zbJ A),?_⟩
  rw [zNR]
  ext <;> dsimp [zc6] <;> field_simp [hA] <;> dsimp [zbJ] <;> ring
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma zYy {i j:ι} (hij:i≠ j)
    (A B:zaS→L[ℝ] zaS) (hA:zbJ A≠ 0) (hB:zbJ B≠ 0)
    (a b:zaS):
    IsOpen {ell:ι→ zaS |
      zde (zc6 A (ell i+a)) (zc6 B (ell j+b))≠ 0}∧
    Dense {ell:ι→ zaS |
      zde (zc6 A (ell i+a)) (zc6 B (ell j+b))≠ 0}:=by
  let T:(zaS × zaS)→L[ℝ] (zaS × zaS):=
    ((zuU A).comp (ContinuousLinearMap.fst ℝ zaS zaS)).prod
      ((zuU B).comp (ContinuousLinearMap.snd ℝ zaS zaS))
  have hT:Function.Surjective T:=by
    intro y
    obtain ⟨v,hv⟩:=Zdt A hA y.1
    obtain ⟨w,hw⟩:=Zdt B hB y.2
    exact ⟨(v,w),Prod.ext hv hw⟩
  let F:(ι→ zaS)→ zaS × zaS:=
    fun ell=>T (zuK i j ell+(a,b))
  have hF:Continuous F:=by fun_prop
  have hopen:IsOpenMap F:=(T.isOpenMap hT).comp
    ((isOpenMap_add_right (a,b)).comp
      ((zuK i j).isOpenMap (Zca hij)))
  have he:{ell:ι→ zaS |
      zde (zc6 A (ell i+a)) (zc6 B (ell j+b))≠ 0}=
      F ⁻¹' {z | zde z.1 z.2≠ 0}:=by
    ext ell
    change zde (zc6 A (ell i+a)) (zc6 B (ell j+b))≠ 0↔
      zde (zuU A (ell i+a)) (zuU B (ell j+b))≠ 0
    rw [zNR,zNR]
  rw [he]
  exact ⟨zDB.1.preimage hF,zDB.2.preimage hopen⟩
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace zai
open SM RM
lemma ZmD {f:zaS→ zaS}
    {x:zaS} (hf:DifferentiableAt ℝ f x) (ell c:zaS) (L:ℝ):
    zaz (zce ell L c ∘ f) x=
      zc6 (fderiv ℝ f x) (ell+L • (f x-c)):=by
  unfold zaz
  rw [fderiv_comp x ((zku ell L c).differentiable (by simp) _) hf,
    (zIz ell L c (f x)).fderiv]
  rfl
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZjF (q p:M) (ell c:zaS) (L:ℝ)
    {x:zaS} (hx:x∈ (zbL q p).source):
    zaz ((zce ell L c ∘ ccV q) ∘
      (ccV p).symm) x=
      zc6 (fderiv ℝ (zbL q p) x)
        (ell+L • (zbL q p x-c)):=by
  change zaz (zce ell L c ∘ zbL q p) x=_
  exact ZmD
    ((((zi0 q p) x hx).contDiffAt
      ((zbL q p).open_source.mem_nhds hx)).differentiableAt (by simp)) ell c L
lemma zQV (q p:M) (ell c:zaS) (L:ℝ) {z:M}
    (hzp:z∈ (ccV p).source) (hzq:z∈ (ccV q).source):
    zaz ((zce ell L c ∘ ccV q) ∘
      (ccV p).symm) (ccV p z)=
      zc6 (fderiv ℝ (zbL q p) (ccV p z))
        (ell+L • (ccV q z-c)):=by
  rw [ZjF q p ell c L (znM q p hzp hzq),
    zwh q p hzp]
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace zai
open SM RM
public def zvX (r t:ℝ):zaS:=(-r*Real.sin t,r*Real.cos t)
lemma zSm (c:zaS) (r t:ℝ):
    HasDerivAt (zle c r) (zvX r t) t:=by
  have h:=((Real.hasDerivAt_cos t).const_mul r |>.const_add c.1).prodMk
    ((Real.hasDerivAt_sin t).const_mul r |>.const_add c.2)
  have he:zvX r t=(r*(-Real.sin t),r*Real.cos t):=by
    simp only [zvX,mul_neg,neg_mul]
  rw [he]
  exact h
lemma Znx {r:ℝ} (hr:r≠ 0) (t:ℝ):zvX r t≠ 0:=by
  intro he
  have hs:Real.sin t=0:=(mul_eq_zero.mp (congrArg Prod.fst he)).resolve_left (neg_ne_zero.mpr hr)
  have hc:Real.cos t=0:=(mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left hr
  have h:=Real.sin_sq_add_cos_sq t
  simp [hs,hc] at h
end zai
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zpP (q:M) {r:ℝ}
    (hreg:zbU q r ⊆ (ccV q).target) (p:M):
    p∈ zdW q r↔p∈ (ccV q).source∧
      zcn (ccV q q) (ccV q p)≤ r^2:=by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(ccV q).map_target (hreg hx),?_⟩
    rwa [(ccV q).right_inv (hreg hx)]
  · rintro ⟨hp,hx⟩
    exact ⟨ccV q p,hx,(ccV q).left_inv hp⟩
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
open zbh
namespace FS
namespace SmoothingAtlas
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable (A:SmoothingAtlas M)
lemma zZd (i:A.centers) {p:M}
    (hp:p∈ (chart (i:M)).source):
    mfderiv pM 𝓘(ℝ,JP.Base) (chart (i:M)) p=
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p):=by
  have hp':p∈ (chartAt Plane (i:M)).source:=by simpa only [chart_source] using hp
  have hc:=(contMDiffOn_chart (I:=pM) (n:= ∞) (x:=(i:M)) p hp').contMDiffAt
    ((chartAt Plane (i:M)).open_source.mem_nhds hp')
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp']
  change mfderiv pM 𝓘(ℝ,JP.Base)
    ((EuclideanSpace.equiv (Fin 2) ℝ) ∘ chartAt Plane (i:M)) p=_
  rw [mfderiv_comp p
    (((EuclideanSpace.equiv (Fin 2) ℝ).contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    (EuclideanSpace.equiv (Fin 2) ℝ).fderiv]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xgg (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xgh (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
lemma zW8 {f df:ℝ→ ℝ} (hf:Continuous f)
    {K:Set ℝ} (hK:IsCompact K)
    (hd: ∀ t∈ K,HasDerivAt f (df t) t)
    (hn: ∀ t∈ K,f t=0→ df t≠ 0):
    (K ∩ {t | f t=0}).Finite:=by
  apply (hK.inter_right (isClosed_eq hf continuous_const)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro t ht
  have he: ∀ᶠ s in 𝓝 t,s≠ t→ f s≠ 0:=by
    simpa only [mem_compl_iff,mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp ((hd t ht.1).eventually_ne (c:=0) (hn t ht.1 ht.2)))
  obtain ⟨U,hsub,hU,htU⟩:=mem_nhds_iff.mp he
  refine ⟨U,hU,?_⟩
  ext s
  constructor
  · rintro ⟨hsU,hsK,hs0⟩
    apply mem_singleton_iff.mpr
    by_contra hst
    exact hsub hsU hst hs0
  · rintro rfl
    exact ⟨htU,ht⟩
lemma zDL {u v w:ℝ→ zaS} {L t:ℝ} {ell:zaS}
    (hu:HasDerivAt u (v t) t) (hv:HasDerivAt v (w t) t):
    HasDerivAt (fun s=>zgK u v L s ell)
      (zg0 u v w L t ell) t:=by
  have hu1:HasDerivAt (fun s=>(u s).1) (v t).1 t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hu2:HasDerivAt (fun s=>(u s).2) (v t).2 t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hv1:HasDerivAt (fun s=>(v s).1) (w t).1 t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hv2:HasDerivAt (fun s=>(v s).2) (w t).2 t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hh:=(((hu1.const_mul L).const_add ell.1).mul hv1).add
    (((hu2.const_mul L).const_add ell.2).mul hv2)
  refine hh.congr_deriv ?_
  dsimp [zg0]
  ring
end zai
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace zai
local instance:(volume:Measure zaS).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
public def zEs (u v w:ℝ→ zaS) (L:ℝ) (K:Set ℝ):Set zaS:=
  {ell | ∀ t∈ K,zgK u v L t ell=0→
    zg0 u v w L t ell≠ 0}
lemma ZAb (u v w:ℝ→ zaS) (L:ℝ)
    (hu:Continuous u) (hv:Continuous v) (hw:Continuous w)
    {K:Set ℝ} (hK:IsCompact K):IsOpen (zEs u v w L K):=by
  rw [isOpen_iff_mem_nhds]
  intro ell hell
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  let F:zaS × ℝ→ zaS:=fun z=>
    (zgK u v L z.2 z.1,zg0 u v w L z.2 z.1)
  have hF:Continuous F:=by
    dsimp [F,zgK,zg0]
    fun_prop
  have hne:F (ell,t)≠ 0:=by
    intro he
    have hv0:zgK u v L t ell=0:=congrArg Prod.fst he
    have ha0:zg0 u v w L t ell=0:=congrArg Prod.snd he
    exact hell t ht hv0 ha0
  filter_upwards [hF.continuousAt.eventually_ne hne] with z hz
  intro hv0 ha0
  apply hz
  exact Prod.ext hv0 ha0
lemma ZAa
    (u v w:ℝ→ zaS) (L:ℝ) (hu:ContDiff ℝ ∞ u) (hv:ContDiff ℝ ∞ v)
    (hdu: ∀ t,HasDerivAt u (v t) t) (hdv: ∀ t,HasDerivAt v (w t) t)
    (K:Set ℝ) (hregular: ∀ t∈ K,v t≠ 0):
    Dense (zEs u v w L K):=by
  have hnull:volume (zEs u v w L K)ᶜ=0:=by
    apply measure_mono_null _ (zVj u v w hu hv hdu hdv L)
    intro ell hell
    change ¬ (∀ t∈ K,zgK u v L t ell=0→
      zg0 u v w L t ell≠ 0) at hell
    push Not at hell
    obtain ⟨t,ht,hcrit,hdeg⟩:=hell
    exact ⟨t,hregular t ht,hcrit,hdeg⟩
  apply Measure.dense_of_ae (μ:=(volume:Measure zaS))
  rw [ae_iff]
  exact hnull
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
lemma ZMJ {u:ℝ→ zaS} {v ell:zaS}
    {L t:ℝ} (hu:HasDerivAt u v t):
    HasDerivAt (fun s=>zec ell L (u s))
      ((ell.1+L*(u t).1)*v.1+(ell.2+L*(u t).2)*v.2) t:=by
  have hd:=(zDm ell L (u t)).comp_hasDerivAt t hu
  refine hd.congr_deriv ?_
  simp only [zg6,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
lemma ZdM (u:ℝ→ zaS) (hu:ContDiff ℝ ∞ u)
    (ell:zaS) (L:ℝ):
    deriv (fun s=>zec ell L (u s))=
      fun t=>zgK u (deriv u) L t ell:=by
  funext t
  exact (ZMJ (ell:=ell) (L:=L)
    ((hu.differentiable (by simp) t).hasDerivAt)).deriv
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
variable {ι α κ:Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
lemma Zwo
    (index:α→ ι) (u:α→ ℝ→ zaS) (hu: ∀ a,ContDiff ℝ ∞ (u a))
    (K:α→ Set ℝ) (hK: ∀ a,IsCompact (K a))
    (hregular: ∀ a t,t∈ K a→ deriv (u a) t≠ 0) (L:α→ ℝ)
    (first second:κ→ ι) (hdistinct: ∀ k,first k≠ second k)
    (A B:κ→ zaS→L[ℝ] zaS)
    (hA: ∀ k,RM.zbJ (A k)≠ 0) (hB: ∀ k,RM.zbJ (B k)≠ 0)
    (offset₁ offset₂:κ→ zaS)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,
      (∀ a,(K a ∩ {t | deriv (fun s=>
        zec (ell (index a)) (L a) (u a s)) t=0}).Finite)∧
      (∀ a t,t∈ K a→ deriv (fun s=>
        zec (ell (index a)) (L a) (u a s)) t=0→
          deriv (deriv (fun s=>
            zec (ell (index a)) (L a) (u a s))) t≠ 0)∧
      (∀ k,zde (RM.zc6 (A k) (ell (first k)+offset₁ k))
        (RM.zc6 (B k) (ell (second k)+offset₂ k))≠ 0):=by
  let v:=fun a=>deriv (u a)
  let w:=fun a=>deriv (v a)
  have hv: ∀ a,ContDiff ℝ ∞ (v a):=fun a=>(contDiff_infty_iff_deriv.mp (hu a)).2
  have hw: ∀ a,ContDiff ℝ ∞ (w a):=fun a=>(contDiff_infty_iff_deriv.mp (hv a)).2
  have hdu: ∀ a t,HasDerivAt (u a) (v a t) t:=fun a t=>
    ((hu a).differentiable (by simp) t).hasDerivAt
  have hdv: ∀ a t,HasDerivAt (v a) (w a t) t:=fun a t=>
    ((hv a).differentiable (by simp) t).hasDerivAt
  let O:Sum α κ→ Set (ι→ zaS)
    | .inl a=>(fun ell=>ell (index a)) ⁻¹'
        zEs (u a) (v a) (w a) (L a) (K a)
    | .inr k=>{ell | zde (RM.zc6 (A k) (ell (first k)+offset₁ k))
        (RM.zc6 (B k) (ell (second k)+offset₂ k))≠ 0}
  have ho: ∀ s,IsOpen (O s):=by
    intro s
    cases s with
    | inl a=>
        exact (ZAb (u a) (v a) (w a) (L a)
        (hu a).continuous (hv a).continuous (hw a).continuous (hK a)).preimage
          (show Continuous (fun ell:ι→ zaS=>ell (index a)) from continuous_apply (index a))
    | inr k=>
        exact (zYy (hdistinct k) (A k) (B k)
          (hA k) (hB k) (offset₁ k) (offset₂ k)).1
  have hd: ∀ s,Dense (O s):=by
    intro s
    cases s with
    | inl a=>
        exact (ZAa (u a) (v a) (w a) (L a)
        (hu a) (hv a) (hdu a) (hdv a) (K a) (hregular a)).preimage
          ((ContinuousLinearMap.proj (index a):(ι→ zaS)→L[ℝ] zaS).isOpenMap
            (ZIL (index a)))
    | inr k=>
        exact (zYy (hdistinct k) (A k) (B k)
          (hA k) (hB k) (offset₁ k) (offset₂ k)).2
  obtain ⟨ell,hell,he⟩:=(dense_iInter_of_isOpen ho hd).inter_open_nonempty U hU hne
  have hn (a:α): ∀ t∈ K a,zgK (u a) (v a) (L a) t (ell (index a))=0→
      zg0 (u a) (v a) (w a) (L a) t (ell (index a))≠ 0:=
    mem_iInter.mp he (Sum.inl a)
  have hfirst (a:α):=ZdM (u a) (hu a) (ell (index a)) (L a)
  have hsecond (a:α):deriv (deriv (fun s=>
      zec (ell (index a)) (L a) (u a s)))=
      fun t=>zg0 (u a) (v a) (w a) (L a) t (ell (index a)):=by
    rw [hfirst]
    funext t
    exact (zDL (L:=L a) (ell:=ell (index a))
      (hdu a t) (hdv a t)).deriv
  refine ⟨ell,hell,?_,?_,?_⟩
  · intro a
    rw [hfirst]
    exact zW8
      (df:=fun t=>zg0 (u a) (v a) (w a) (L a) t (ell (index a)))
      (by
        have huc:=(hu a).continuous
        have hvc:Continuous (deriv (u a)):=(hv a).continuous
        dsimp [zgK]
        fun_prop) (hK a)
      (fun t _=>zDL (hdu a t) (hdv a t)) (hn a)
  · intro a t ht hc
    rw [hsecond]
    apply hn a t ht
    simpa only [hfirst] using hc
  · intro k
    exact mem_iInter.mp he (Sum.inr k)
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace zai
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {ι α κ:Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
lemma Zwj
    (center:ι→ M) (L:ι→ ℝ) (index:α→ ι)
    (u:α→ ℝ→ zaS) (hu: ∀ a,ContDiff ℝ ∞ (u a))
    (K:α→ Set ℝ) (hK: ∀ a,IsCompact (K a))
    (hregular: ∀ a t,t∈ K a→ deriv (u a) t≠ 0)
    (first second:κ→ ι) (hdistinct: ∀ k,first k≠ second k)
    (base point:κ→ M)
    (hbase: ∀ k,point k∈ (ccV (base k)).source)
    (hfirst: ∀ k,point k∈ (ccV (center (first k))).source)
    (hsecond: ∀ k,point k∈ (ccV (center (second k))).source)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,
      (∀ a,(K a ∩ {t | deriv (fun s=>
        zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s)) t=0}).Finite)∧
      (∀ a t,t∈ K a→ deriv (fun s=>
        zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s)) t=0→
        deriv (deriv (fun s=>zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s))) t≠ 0)∧
      (∀ k,zde
        (zaz (zfG (center (first k)) (ell (first k)) (L (first k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))
        (zaz (zfG (center (second k)) (ell (second k)) (L (second k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))≠ 0):=by
  let c:ι→ zaS:=fun i=>ccV (center i) (center i)
  let A:κ→ zaS→L[ℝ] zaS:=fun k=>
    fderiv ℝ (zbL (center (first k)) (base k)) (ccV (base k) (point k))
  let B:κ→ zaS→L[ℝ] zaS:=fun k=>
    fderiv ℝ (zbL (center (second k)) (base k)) (ccV (base k) (point k))
  have hA (k:κ):zbJ (A k)≠ 0:=zzk _ _
    (znM _ _ (hbase k) (hfirst k))
  have hB (k:κ):zbJ (B k)≠ 0:=zzk _ _
    (znM _ _ (hbase k) (hsecond k))
  have hur (a:α):ContDiff ℝ ∞ (fun t=>u a t-c (index a)):=(hu a).sub contDiff_const
  have hr: ∀ a t,t∈ K a→ deriv (fun t=>u a t-c (index a)) t≠ 0:=by
    intro a t ht
    simpa only [deriv_sub_const] using hregular a t ht
  obtain ⟨ell,hell,he,hn,hcross⟩:=Zwo index
    (fun a t=>u a t-c (index a)) hur K hK hr (fun a=>L (index a))
    first second hdistinct A B hA hB
    (fun k=>L (first k) • (ccV (center (first k)) (point k)-c (first k)))
    (fun k=>L (second k) • (ccV (center (second k)) (point k)-c (second k))) U hU hne
  refine ⟨ell,hell,he,hn,?_⟩
  intro k
  simp only [zfG]
  rw [zQV _ _ _ _ _ (hbase k) (hfirst k),
    zQV _ _ _ _ _ (hbase k) (hsecond k)]
  exact hcross k
end zai
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace zai
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {ι α κ:Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
lemma Zwk
    (center:ι→ M) (L:ι→ ℝ) (index:α→ ι)
    (u:α→ ℝ→ zaS) (V:α→ Set ℝ) (hV: ∀ a,IsOpen (V a))
    (hu: ∀ a,ContDiffOn ℝ ∞ (u a) (V a))
    (K:α→ Set ℝ) (hK: ∀ a,IsCompact (K a)) (hKV: ∀ a,K a ⊆ V a)
    (hregular: ∀ a t,t∈ K a→ deriv (u a) t≠ 0)
    (first second:κ→ ι) (hdistinct: ∀ k,first k≠ second k)
    (base point:κ→ M)
    (hbase: ∀ k,point k∈ (ccV (base k)).source)
    (hfirst: ∀ k,point k∈ (ccV (center (first k))).source)
    (hsecond: ∀ k,point k∈ (ccV (center (second k))).source)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,
      (∀ a,(K a ∩ {t | deriv (fun s=>
        zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s)) t=0}).Finite)∧
      (∀ a t,t∈ K a→ deriv (fun s=>
        zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s)) t=0→
        deriv (deriv (fun s=>zce (ell (index a)) (L (index a))
          (ccV (center (index a)) (center (index a))) (u a s))) t≠ 0)∧
      (∀ k,zde
        (zaz (zfG (center (first k)) (ell (first k)) (L (first k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))
        (zaz (zfG (center (second k)) (ell (second k)) (L (second k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))≠ 0):=by
  choose W hW hKW hWV v hv he using fun a=>
    zax.zfT (hK a) (hV a) (hKV a) (hu a)
  have hsame (a:α) (t:ℝ) (ht:t∈ K a):v a=ᶠ[𝓝 t] u a:=by
    filter_upwards [(hW a).mem_nhds (hKW a ht)] with s hs
    exact he a hs
  have hreg: ∀ a t,t∈ K a→ deriv (v a) t≠ 0:=by
    intro a t ht
    rw [(hsame a t ht).deriv_eq]
    exact hregular a t ht
  obtain ⟨ell,hell,hfinite,hn,hcross⟩:=Zwj center L index
    v hv K hK hreg first second hdistinct base point hbase hfirst hsecond U hU hne
  let phi (a:α):zaS→ ℝ:=zce (ell (index a)) (L (index a))
    (ccV (center (index a)) (center (index a)))
  have hc (a:α) (t:ℝ) (ht:t∈ K a):
      (fun s=>phi a (v a s))=ᶠ[𝓝 t] (fun s=>phi a (u a s)):=
    (hsame a t ht).fun_comp (phi a)
  refine ⟨ell,hell,?_,?_,hcross⟩
  · intro a
    apply (hfinite a).subset
    rintro t ⟨ht,hzero⟩
    exact ⟨ht,(hc a t ht).deriv_eq.trans hzero⟩
  · intro a t ht hzero
    change deriv (deriv (fun s=>phi a (u a s))) t≠ 0
    rw [← (hc a t ht).deriv.deriv_eq]
    apply hn a t ht
    exact (hc a t ht).deriv_eq.trans hzero
end zai
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace zai
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
lemma Zr4 (q p:M) {x:zaS}
    (hx:x∈ (zbL q p).source):
    Function.Injective (fderiv ℝ (zbL q p) x):=by
  let e:=zbL q p
  have hd:=(((zi0 q p) x hx).contDiffAt
    (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hi:=(((zJZ q p) (e x) (e.map_source hx)).contDiffAt
    (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have he:e.symm ∘ e=ᶠ[𝓝 x] id:=by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hc:(fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)=ContinuousLinearMap.id ℝ zaS:=by
    rw [← fderiv_comp x hi hd,he.fderiv_eq,fderiv_id]
  intro v w hvw
  have hh:=congrArg (fderiv ℝ e.symm (e x)) hvw
  change ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) v=
    ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) w at hh
  simpa only [hc,ContinuousLinearMap.id_apply] using hh
end zai
end SR
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zvS (q p:M) (r:ℝ):Set ℝ:=
  zlc p r ⁻¹' (ccV q).source
public def zCU (q p:M) (r:ℝ):ℝ→ zaS:=
  ccV q ∘ zlc p r
lemma Zm6 (q p:M) {r:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target):
    IsOpen (zvS q p r):=
  (ccV q).open_source.preimage (zCV p hreg).continuous
lemma Zm8 (q p:M) {r:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target):
    ContDiffOn ℝ ∞ (zCU q p r) (zvS q p r):=by
  exact ((zoO q).comp
    (zCV p hreg).contMDiffOn (fun _ ht=>ht)).contDiffOn
lemma Zm7 (q p:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target)
    {t:ℝ} (ht:t∈ zvS q p r):deriv (zCU q p r) t≠ 0:=by
  let x:=zle (ccV p p) r t
  have hx:x∈ (zbL q p).source:=⟨zvT p hreg t,ht⟩
  have hd:=((((zi0 q p) x hx).contDiffAt
    ((zbL q p).open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hcurve:=hd.comp_hasDerivAt t (zSm (ccV p p) r t)
  have he:zCU q p r=zbL q p ∘ zle (ccV p p) r:=rfl
  rw [he,hcurve.deriv]
  intro hz
  have hinj:=Zr4 q p hx
  apply Znx hr.ne' t
  apply hinj
  simpa only [map_zero] using hz
variable [T2Space M]
public def zyM (q p:M) (r R:ℝ):Set ℝ:=
  Icc (-Real.pi) Real.pi ∩ zlc p r ⁻¹' zdW q R
lemma Zm4 (q p:M) {r R:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target)
    (hQ:zbU q R ⊆ (ccV q).target):
    IsCompact (zyM q p r R):=
  isCompact_Icc.inter_right ((zru q R hQ).isClosed.preimage
    (zCV p hreg).continuous)
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zSb (q p:M) {r R:ℝ}
    (hQ:zbU q R ⊆ (ccV q).target):
    zyM q p r R ⊆ zvS q p r:=by
  intro t ht
  exact zyO q R hQ ht.2
omit [IsManifold pM ∞ M] [T2Space M] in
lemma Zm5 (q p:M) {r R:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target)
    {x:M} (hx:x∈ zcL p r ∩ zdW q R):
    ∃ t∈ zyM q p r R,zlc p r t=x:=by
  rw [zSe p hr hreg] at hx
  obtain ⟨t,ht,he⟩:=hx.1
  exact ⟨t,⟨ht,by simpa only [mem_preimage,he] using hx.2⟩,he⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
lemma Zm3 (c:zaS) (r t:ℝ):
    zrs c (zle c r t)=zvX r t:=by
  ext <;> dsimp [zrs,zle,zvX] <;> ring
lemma Znt (q p:M) (ell:zaS) (L:ℝ) {r t:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target)
    (ht:t∈ zvS q p r):
    zty q p ell L (zlc p r t)=
      deriv (fun s=>zfG q ell L (zlc p r s)) t:=by
  let x:=zle (ccV p p) r t
  let f:zaS→ ℝ:=zfG q ell L ∘ (ccV p).symm
  have hx:x∈ (zbL q p).source:=⟨zvT p hreg t,ht⟩
  have hf:DifferentiableAt ℝ f x:=
    ((zku ell L (ccV q q)).differentiable (by simp) _).comp x
      ((((zi0 q p) x hx).contDiffAt
        ((zbL q p).open_source.mem_nhds hx)).differentiableAt (by simp))
  have hd:=hf.hasFDerivAt.comp_hasDerivAt t (zSm (ccV p p) r t)
  have he:(fun s=>zfG q ell L (zlc p r s))=
      f ∘ zle (ccV p p) r:=rfl
  rw [he,hd.deriv]
  unfold zty
  simp only [zlc]
  rw [(ccV p).right_inv (zvT p hreg t),
    Zm3,zuJ]
lemma Znu (q p:M) (ell:zaS) (L:ℝ) {r R:ℝ}
    (hr:0 < r) (hreg:zbU p r ⊆ (ccV p).target)
    (hQ:zbU q R ⊆ (ccV q).target)
    (hfinite:(zyM q p r R ∩ {t |
      deriv (fun s=>zfG q ell L (zlc p r s)) t=0}).Finite):
    (zlO q p ell L r R).Finite:=by
  apply (hfinite.image (zlc p r)).subset
  rintro x ⟨⟨hx,hQx⟩,hzero⟩
  obtain ⟨t,ht,rfl⟩:=Zm5 q p hr hreg ⟨hx,hQx⟩
  refine ⟨t,⟨ht,?_⟩,rfl⟩
  change deriv (fun s=>zfG q ell L (zlc p r s)) t=0
  rw [← Znt q p ell L hreg
    (zSb q p hQ ht)]
  exact hzero
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai
open JP (pI)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zoE (i:A.centers):M→ ℝ:=
  restore (i:M) (A.outer i)
    (zcn (ccV (i:M) (i:M)) ∘ pI)
lemma zSs (i:A.centers):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zoE i):=
  ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    ((zlP _).comp pI.contDiff)
lemma zSr (i:A.centers) {p:M} (hp:A.weight i p≠ 0):
    A.zoE i=ᶠ[𝓝 p]
      (fun x=>zcn (ccV (i:M) (i:M)) (ccV (i:M) x)):=by
  have hs:p∈ (chart (i:M)).source:=A.weight_support i (subset_tsupport _ hp)
  filter_upwards [(chart (i:M)).open_source.mem_nhds hs,
    A.zxa i hp] with x hx ho
  simp only [zoE,restore,indicator_of_mem hx,ho,one_smul,Function.comp_apply]
  rfl
lemma zSf (i:A.centers) {r r0:ℝ}
    (hsmall:r^2 < r0^2)
    (hpos: ∀ x,0 < A.weight i x↔x∈ zcf (i:M) r0)
    {p:M} (hp:p∈ zcL (i:M) r):0 < A.weight i p:=by
  apply (hpos p).mpr
  exact ⟨hp.1,by change zcn _ _ < r0^2; rw [hp.2]; exact hsmall⟩
lemma Zna (i:A.centers) {r r0:ℝ}
    (hsmall:r^2 < r0^2)
    (hpos: ∀ x,0 < A.weight i x↔x∈ zcf (i:M) r0)
    {p:M} (hp:p∈ zcL (i:M) r):
    A.zoE i p=r^2:=by
  rw [(A.zSr i (A.zSf i hsmall hpos hp).ne').eq_of_nhds]
  exact hp.2
end SmoothingAtlas
end FS
end SR
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR
namespace zex
public def zyQ (f:Plane→ Plane) (K:Set Plane):Set Plane:=
  {y | ∀ x∈ K,f x=y→ Function.Surjective (fderiv ℝ f x)}
lemma zTa (f:Plane→ Plane)
    (hf:ContDiff ℝ ∞ f) {K:Set Plane} (hK:IsCompact K):
    IsOpen (zyQ f K)∧Dense (zyQ f K):=by
  let C:Set Plane:={x | ¬ Function.Surjective (fderiv ℝ f x)}
  have heq:C={x | (fderiv ℝ f x).det=0}:=by
    ext x
    change (¬ Function.Surjective (fderiv ℝ f x))↔
      LinearMap.det (fderiv ℝ f x).toLinearMap=0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
    exact not_congr LinearMap.injective_iff_surjective.symm
  have hC:IsClosed C:=by
    rw [heq]
    exact isClosed_eq (ContinuousLinearMap.continuous_det.comp
      (hf.continuous_fderiv (by simp))) continuous_const
  have hbad:IsCompact (f '' (K ∩ C)):=(hK.inter_right hC).image hf.continuous
  have hvalues:zyQ f K=(f '' (K ∩ C))ᶜ:=by
    ext y
    simp only [zyQ,mem_ofPred_eq,mem_compl_iff,mem_image,mem_inter_iff,C]
    constructor
    · intro hy ⟨x,⟨hx,hc⟩,hxy⟩
      exact hc (hy x hx hxy)
    · intro hy x hx hxy
      by_contra hc
      exact hy ⟨x,⟨hx,hc⟩,hxy⟩
  rw [hvalues]
  refine ⟨hbad.isClosed.isOpen_compl,?_⟩
  have hnull:volume (f '' (K ∩ C))=0:=
    measure_mono_null (image_mono inter_subset_right) (Ze7 f hf)
  apply Measure.dense_of_ae (μ:=(volume:Measure Plane))
  simpa only [ae_iff,mem_compl_iff,not_not,Set.ofPred_mem_eq] using hnull
end zex
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zex
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι κ:Type*} [Countable ι] [Countable κ]
lemma Zwp
    (pair:ι→ E→L[ℝ] Plane) (hpair: ∀ i,Function.Surjective (pair i))
    (triple:κ→ E→L[ℝ] (Plane × ℝ)) (htriple: ∀ j,Function.Surjective (triple j))
    (f:ι→ Plane→ Plane) (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (K:ι→ Set Plane) (hK: ∀ i,IsCompact (K i))
    (g:κ→ Plane→ Plane × ℝ) (hg: ∀ j,ContDiff ℝ ∞ (g j))
    (L:κ→ Set Plane) (hL: ∀ j,IsCompact (L j))
    (U:Set E) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ t∈ U,
      (∀ i x,x∈ K i→ f i x=pair i t→ Function.Surjective (fderiv ℝ (f i) x))∧
      (∀ i,(K i ∩ {x | f i x=pair i t}).Finite)∧
      ∀ j x,x∈ L j→ g j x≠ triple j t:=by
  let O:Sum ι κ→ Set E
    | .inl i=>(pair i) ⁻¹' zyQ (f i) (K i)
    | .inr j=>(triple j) ⁻¹' (g j '' L j)ᶜ
  have ho: ∀ a,IsOpen (O a):=by
    intro a
    cases a with
    | inl i=>
        exact (zTa (f i) (hf i) (hK i)).1.preimage
          (pair i).continuous
    | inr j=>
        exact (zTg (g j) (hg j) (hL j)).1.preimage
          (triple j).continuous
  have hd: ∀ a,Dense (O a):=by
    intro a
    cases a with
    | inl i=>
        exact (zTa (f i) (hf i) (hK i)).2.preimage
          ((pair i).isOpenMap (hpair i))
    | inr j=>
        exact (zTg (g j) (hg j) (hL j)).2.preimage
          ((triple j).isOpenMap (htriple j))
  obtain ⟨t,htU,ht⟩:=(dense_iInter_of_isOpen ho hd).inter_open_nonempty U hU hne
  have hreg (i:ι): ∀ x∈ K i,f i x=pair i t→
      Function.Surjective (fderiv ℝ (f i) x):=mem_iInter.mp ht (Sum.inl i)
  refine ⟨t,htU,hreg,fun i=>zW7 (hf i) (hK i) _ (hreg i),?_⟩
  intro j x hx he
  have hn:triple j t ∉ g j '' L j:=mem_iInter.mp ht (Sum.inr j)
  exact hn ⟨x,hx,he⟩
end zex
end SR
end
section
open Set
namespace SR
namespace zex
variable {ι:Type*} [DecidableEq ι]
lemma ZNc {i j:ι} (hij:i≠ j):
    Function.Surjective (zjB i j):=by
  intro y
  refine ⟨Function.update (Function.update (fun _=>0) i (y 0)) j (y 1),?_⟩
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).injective
  funext a
  fin_cases a
  · simp [hij]
  · simp
public def zN1 (i j k:ι):(ι→ ℝ)→L[ℝ] (Plane × ℝ):=
  (zjB i j).prod (ContinuousLinearMap.proj k)
lemma ZNd {i j k:ι}
    (hij:i≠ j) (hik:i≠ k) (hjk:j≠ k):
    Function.Surjective (zN1 i j k):=by
  intro y
  refine ⟨Function.update
    (Function.update (Function.update (fun _=>0) i (y.1 0)) j (y.1 1)) k y.2,?_⟩
  apply Prod.ext
  · change zjB i j _=y.1
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).injective
    funext a
    fin_cases a
    · simp [hij,hik]
    · simp [hjk]
  · simp [zN1]
end zex
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zex
variable {ι α:Type*} [Fintype ι] [DecidableEq ι] [Countable α]
public abbrev zCi (ι:Type*):={p:ι × ι // p.1≠ p.2}
public abbrev zQO (ι:Type*):=
  {p:(ι × ι) × ι // p.1.1≠ p.1.2∧p.1.1≠ p.2∧p.1.2≠ p.2}
lemma Zwn
    (ρ:α→ ι→ Plane→ ℝ) (hρ: ∀ a i,ContDiff ℝ ∞ (ρ a i))
    (K:α→ Set Plane) (hK: ∀ a,IsCompact (K a))
    (U:Set (ι→ ℝ)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ r∈ U,
      (∀ a i j,i≠ j→ ∀ x∈ K a,
        ρ a i x=r i→ ρ a j x=r j→
        Function.Surjective (fderiv ℝ (fun y=>
          zjB i j (fun k=>ρ a k y)) x))∧
      (∀ a i j,i≠ j→ (K a ∩ {x | ρ a i x=r i∧ρ a j x=r j}).Finite)∧
      ∀ a i j k,i≠ j→ i≠ k→ j≠ k→ ∀ x∈ K a,
        ¬ (ρ a i x=r i∧ρ a j x=r j∧ρ a k x=r k):=by
  let p:α × zCi ι→ (ι→ ℝ)→L[ℝ] Plane:=
    fun a=>zjB a.2.1.1 a.2.1.2
  let q:α × zQO ι→ (ι→ ℝ)→L[ℝ] (Plane × ℝ):=
    fun a=>zN1 a.2.1.1.1 a.2.1.1.2 a.2.1.2
  let f:α × zCi ι→ Plane→ Plane:=
    fun a x=>p a (fun k=>ρ a.1 k x)
  let g:α × zQO ι→ Plane→ Plane × ℝ:=
    fun a x=>q a (fun k=>ρ a.1 k x)
  have hf: ∀ a,ContDiff ℝ ∞ (f a):=fun a=>
    (p a).contDiff.comp (contDiff_pi.mpr (hρ a.1))
  have hg: ∀ a,ContDiff ℝ ∞ (g a):=fun a=>
    (q a).contDiff.comp (contDiff_pi.mpr (hρ a.1))
  obtain ⟨r,hr,hreg,hfinite,htriple⟩:=Zwp p
    (fun a=>ZNc a.2.2) q
    (fun a=>ZNd a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    f hf (fun a=>K a.1) (fun a=>hK a.1)
    g hg (fun a=>K a.1) (fun a=>hK a.1) U hU hne
  have hpairEq (a:α) (i j:ι) (hij:i≠ j) (x:Plane):
      f (a,⟨(i,j),hij⟩) x=p (a,⟨(i,j),hij⟩) r↔
        ρ a i x=r i∧ρ a j x=r j:=by
    constructor
    · intro he
      exact ⟨congrArg (fun z:Plane=>z 0) he,congrArg (fun z:Plane=>z 1) he⟩
    · rintro ⟨hi,hj⟩
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).injective
      funext b
      fin_cases b
      · exact hi
      · exact hj
  refine ⟨r,hr,?_,?_,?_⟩
  · intro a i j hij x hx hi hj
    exact hreg (a,⟨(i,j),hij⟩) x hx ((hpairEq a i j hij x).mpr ⟨hi,hj⟩)
  · intro a i j hij
    exact (hfinite (a,⟨(i,j),hij⟩)).subset (fun x hx=>
      ⟨hx.1,(hpairEq a i j hij x).mpr hx.2⟩)
  · intro a i j k hij hik hjk x hx he
    apply htriple (a,⟨((i,j),k),hij,hik,hjk⟩) x hx
    apply Prod.ext
    · exact (hpairEq a i j hij x).mpr ⟨he.1,he.2.1⟩
    · exact he.2.2
end zex
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zex
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma Zwq (A:SmoothingAtlas M)
    (ρ:ι→ M→ ℝ) (hρ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ρ i))
    (U:Set (ι→ ℝ)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ r∈ U,
      (∀ i j,i≠ j→ {p:M | ρ i p=r i∧ρ j p=r j}.Finite)∧
      (∀ i j k,i≠ j→ i≠ k→ j≠ k→
        ∀ p:M,¬ (ρ i p=r i∧ρ j p=r j∧ρ k p=r k))∧
      (∀ i j,i≠ j→ ∀ p:M,ρ i p=r i→ ρ j p=r j→
        ∃ q:M,p∈ (chartAt Plane q).source∧
          Function.Surjective (fderiv ℝ (fun y=>zjB i j
            (fun k=>ρ k ((chartAt Plane q).symm y))) (chartAt Plane q p))):=by
  classical
  let K:A.centers→ Set Plane:=fun a=>(chartAt Plane (a:M)) '' tsupport (A.weight a)
  have hsource (a:A.centers):tsupport (A.weight a) ⊆ (chartAt Plane (a:M)).source:=by
    simpa only [chart_source] using A.weight_support a
  have hK (a:A.centers):IsCompact (K a):=
    (isClosed_tsupport (A.weight a)).isCompact.image_of_continuousOn
      ((chartAt Plane (a:M)).continuousOn.mono (hsource a))
  have hKt (a:A.centers):K a ⊆ (chartAt Plane (a:M)).target:=by
    rintro x ⟨p,hp,rfl⟩
    exact (chartAt Plane (a:M)).map_source (hsource a hp)
  have hs (a:A.centers) (i:ι):ContDiffOn ℝ ∞
      (fun y=>ρ i ((chartAt Plane (a:M)).symm y)) (chartAt Plane (a:M)).target:=
    ((hρ i).comp_contMDiffOn (contMDiffOn_chart_symm (I:=pM) (x:=(a:M)))).contDiffOn
  choose W hW hKW hWt f hf he using fun a i=>
    zax.zfT (hK a) (chartAt Plane (a:M)).open_target
      (hKt a) (hs a i)
  have hgerm (a:A.centers) (i:ι) {x:Plane} (hx:x∈ K a):
      f a i=ᶠ[𝓝 x] (fun y=>ρ i ((chartAt Plane (a:M)).symm y)):=by
    filter_upwards [(hW a i).mem_nhds (hKW a i hx)] with y hy
    exact he a i hy
  obtain ⟨r,hr,hreg,hfinite,htriple⟩:=Zwn f hf K hK U hU hne
  have hcover (p:M): ∃ a:A.centers,p∈ tsupport (A.weight a):=by
    by_contra hn
    push Not at hn
    have hz: ∀ a:A.centers,A.weight a p=0:=
      fun a=>image_eq_zero_of_notMem_tsupport (hn a)
    have hh:=A.partition p
    simp only [hz,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hh
    exact zero_ne_one hh
  have heval (a:A.centers) {p:M} (hp:p∈ tsupport (A.weight a)) (i:ι):
      f a i (chartAt Plane (a:M) p)=ρ i p:=by
    rw [he a i (hKW a i ⟨p,hp,rfl⟩)]
    change ρ i ((chartAt Plane (a:M)).symm (chartAt Plane (a:M) p))=ρ i p
    rw [(chartAt Plane (a:M)).left_inv (hsource a hp)]
  refine ⟨r,hr,?_,?_,?_⟩
  · intro i j hij
    have hfin:(⋃ a:A.centers,(chartAt Plane (a:M)).symm ''
        (K a ∩ {x | f a i x=r i∧f a j x=r j})).Finite:=
      Set.finite_iUnion (fun a=>(hfinite a i j hij).image _)
    apply hfin.subset
    intro p hp
    obtain ⟨a,ha⟩:=hcover p
    exact mem_iUnion.mpr ⟨a,⟨chartAt Plane (a:M) p,
      ⟨⟨p,ha,rfl⟩,by
        change f a i (chartAt Plane (a:M) p)=r i∧f a j (chartAt Plane (a:M) p)=r j
        rw [heval a ha i,heval a ha j]
        exact hp⟩,
      (chartAt Plane (a:M)).left_inv (hsource a ha)⟩⟩
  · intro i j k hij hik hjk p hp
    obtain ⟨a,ha⟩:=hcover p
    apply htriple a i j k hij hik hjk (chartAt Plane (a:M) p) ⟨p,ha,rfl⟩
    simpa only [heval a ha i,heval a ha j,heval a ha k] using hp
  · intro i j hij p hi hj
    obtain ⟨a,ha⟩:=hcover p
    let x:Plane:=chartAt Plane (a:M) p
    have hx:x∈ K a:=⟨p,ha,rfl⟩
    have hh:=hreg a i j hij x hx
      ((heval a ha i).trans hi) ((heval a ha j).trans hj)
    have heq:(fun y=>zjB i j (fun k=>f a k y))=ᶠ[𝓝 x]
        (fun y=>zjB i j (fun k=>ρ k ((chartAt Plane (a:M)).symm y))):=by
      have hevery: ∀ᶠ y in 𝓝 x,∀ k,f a k y=ρ k ((chartAt Plane (a:M)).symm y):=
        eventually_all.mpr (fun k=>hgerm a k hx)
      filter_upwards [hevery] with y hy
      congr 1
      funext k
      exact hy k
    exact ⟨(a:M),hsource a ha,by rw [← heq.fderiv_eq]; exact hh⟩
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace zai
open SM RM
lemma Zrt (A:zaS→L[ℝ] zaS)
    (hA:Function.Surjective A):zbJ A≠ 0:=by
  obtain ⟨x,hx⟩:=hA dx
  obtain ⟨y,hy⟩:=hA dy
  let B:zaS→L[ℝ] zaS:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y
  have he:A.comp B=ContinuousLinearMap.id ℝ zaS:=by
    apply ContinuousLinearMap.ext
    intro v
    change A (v.1 • x+v.2 • y)=v
    rw [map_add,map_smul,map_smul,hx,hy]
    exact (zpI v).symm
  have hd:=congrArg zbJ he
  rw [zza,zJH] at hd
  intro hz
  rw [hz,zero_mul] at hd
  exact zero_ne_one hd
lemma ZOr {f g:zaS→ ℝ} {x:zaS}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x)
    (hreg:Function.Surjective (fderiv ℝ (fun y=>(f y,g y)) x)):
    zde (zaz f x) (zaz g x)≠ 0:=by
  have h:=Zrt _ hreg
  have hd:fderiv ℝ (fun y=>(f y,g y)) x=(fderiv ℝ f x).prod (fderiv ℝ g x):=
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv
  rw [hd] at h
  convert h using 1
  dsimp [zbJ,zde,zaz]
  ring
end zai
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zex zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
variable {ι:Type*} [Fintype ι]
lemma ZTN
    (ρ:ι→ M→ ℝ) (hρ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ρ i))
    (i j:ι) (q:M) {p:M} (hp:p∈ (chartAt Plane q).source)
    (hreg:Function.Surjective (fderiv ℝ (fun y=>zjB i j
      (fun k=>ρ k ((chartAt Plane q).symm y))) (chartAt Plane q p))):
    zde
      (zaz (ρ i ∘ (ccV q).symm) (ccV q p))
      (zaz (ρ j ∘ (ccV q).symm) (ccV q p))≠ 0:=by
  let x:Plane:=chartAt Plane q p
  let z:zaS:=ccV q p
  let F:Plane→ Plane:=fun y=>zjB i j (fun k=>ρ k ((chartAt Plane q).symm y))
  have hx:x∈ (chartAt Plane q).target:=(chartAt Plane q).map_source hp
  have hd (k:ι):DifferentiableAt ℝ (fun y=>ρ k ((chartAt Plane q).symm y)) x:=
    (((hρ k).comp_contMDiffOn (contMDiffOn_chart_symm (I:=pM) (x:=q))).contDiffOn
      x hx).contDiffAt ((chartAt Plane q).open_target.mem_nhds hx) |>.differentiableAt (by simp)
  have hF:DifferentiableAt ℝ F x:=
    (zjB i j).differentiableAt.comp x (differentiableAt_pi.mpr hd)
  have hfx:za9.symm z=x:=by
    change za9.symm (za9 (chartAt Plane q p))=x
    exact za9.symm_apply_apply x
  have heq:(fun y=>(ρ i ((ccV q).symm y),ρ j ((ccV q).symm y)))=
      za9 ∘ F ∘ za9.symm:=by
    funext y
    apply Prod.ext <;> rfl
  have hFx:HasFDerivAt F (fderiv ℝ F x) (za9.symm z):=by
    rw [hfx]
    exact hF.hasFDerivAt
  have hinner:=hFx.comp z za9.symm.hasFDerivAt
  have hcomp:=za9.hasFDerivAt.comp z hinner
  have hsurj:Function.Surjective (fderiv ℝ
      (fun y=>(ρ i ((ccV q).symm y),ρ j ((ccV q).symm y))) z):=by
    rw [heq,hcomp.fderiv]
    exact za9.surjective.comp (hreg.comp za9.symm.surjective)
  have hsmall (k:ι):DifferentiableAt ℝ (ρ k ∘ (ccV q).symm) z:=by
    have hk:DifferentiableAt ℝ (fun y=>ρ k ((chartAt Plane q).symm y))
        (za9.symm z):=by rw [hfx]; exact hd k
    exact hk.comp z za9.symm.differentiableAt
  exact ZOr (hsmall i) (hsmall j) hsurj
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zoD (center base p:M):zaS:=
  zaz ((fun x=>zcn (ccV center center)
    (ccV center x)) ∘ (ccV base).symm) (ccV base p)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zSq (i:A.centers) {r r0:ℝ}
    (hsmall:r^2 < r0^2)
    (hpos: ∀ x,0 < A.weight i x↔x∈ zcf (i:M) r0)
    {p q:M} (hp:p∈ zcL (i:M) r) (hq:p∈ (chartAt Plane q).source):
    zaz (A.zoE i ∘ (ccV q).symm) (ccV q p)=
      zoD (i:M) q p:=by
  have hqs:p∈ (ccV q).source:=by simpa only [zcD] using hq
  have ht:Tendsto (ccV q).symm (𝓝 (ccV q p)) (𝓝 p):=by
    simpa only [(ccV q).left_inv hqs] using
      ((ccV q).continuousAt_symm ((ccV q).map_source hqs)).tendsto
  have he:=(A.zSr i
    (A.zSf i hsmall hpos hp).ne').comp_tendsto ht
  unfold zaz zoD
  rw [he.fderiv_eq]
  rfl
variable {ι:Type*} [Fintype ι]
lemma ZjG
    (index:ι→ A.centers) (r r0:ι→ ℝ) (i j:ι)
    (hsmall: ∀ k,(r k)^2 < (r0 k)^2)
    (hpos: ∀ k x,0 < A.weight (index k) x↔x∈ zcf (index k:M) (r0 k))
    {p q:M} (hp:p∈ zcL (index i:M) (r i) ∩
      zcL (index j:M) (r j)) (hq:p∈ (chartAt Plane q).source)
    (hreg:Function.Surjective (fderiv ℝ (fun y=>zex.zjB i j
      (fun k=>A.zoE (index k) ((chartAt Plane q).symm y))) (chartAt Plane q p))):
    zde (zoD (index i:M) q p)
      (zoD (index j:M) q p)≠ 0:=by
  have hh:=ZTN (fun k=>A.zoE (index k))
    (fun k=>A.zSs (index k)) i j q hq hreg
  rw [A.zSq (index i) (hsmall i) (hpos i) hp.1 hq,
    A.zSq (index j) (hsmall j) (hpos j) hp.2 hq] at hh
  exact hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zex
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zwm
    (index:ι→ A.centers) (r0 lo hi:ι→ ℝ)
    (hlo: ∀ i,0 < lo i) (hlohi: ∀ i,lo i < hi i) (hhi: ∀ i,hi i < r0 i)
    (hpos: ∀ i p,0 < A.weight (index i) p↔p∈ zcf (index i:M) (r0 i)):
    ∃ r:ι→ ℝ,(∀ i,lo i < r i∧r i < hi i)∧
      (∀ i j,i≠ j→ (zcL (index i:M) (r i) ∩
        zcL (index j:M) (r j)).Finite)∧
      (∀ i j k,i≠ j→ i≠ k→ j≠ k→
        zcL (index i:M) (r i) ∩ zcL (index j:M) (r j) ∩
          zcL (index k:M) (r k)= ∅)∧
      (∀ i j,i≠ j→ ∀ p∈ zcL (index i:M) (r i) ∩
          zcL (index j:M) (r j),
        ∃ q:M,p∈ (chartAt Plane q).source∧
          Function.Surjective (fderiv ℝ (fun y=>zjB i j
            (fun k=>A.zoE (index k) ((chartAt Plane q).symm y)))
            (chartAt Plane q p))):=by
  let U:Set (ι→ ℝ):={s | ∀ i,(lo i)^2 < s i∧s i < (hi i)^2}
  have hU:IsOpen U:=by
    have heq:U= ⋂ i,{s:ι→ ℝ | (lo i)^2 < s i∧s i < (hi i)^2}:=by
      ext s
      simp only [mem_iInter,mem_ofPred_eq]
      rfl
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have hUexists:U.Nonempty:=by
    refine ⟨fun i=>((lo i)^2+(hi i)^2)/2,?_⟩
    intro i
    have hl:=hlo i
    have hh:=hlohi i
    constructor <;> nlinarith
  obtain ⟨s,hs,hfinite,htriple,hregular⟩:=Zwq A
    (fun i=>A.zoE (index i)) (fun i=>A.zSs (index i))
    U hU hUexists
  let r:ι→ ℝ:=fun i=>Real.sqrt (s i)
  have hspos (i:ι):0 < s i:=(sq_nonneg (lo i)).trans_lt (hs i).1
  have hrsq (i:ι):(r i)^2=s i:=Real.sq_sqrt (hspos i).le
  have hrpos (i:ι):0 < r i:=Real.sqrt_pos.mpr (hspos i)
  have hb (i:ι):lo i < r i∧r i < hi i:=by
    have hl:=hlo i
    have hh:=hlohi i
    have hsq:=hrsq i
    have hposr:=hrpos i
    have hs':=hs i
    constructor <;> nlinarith
  have hsmall (i:ι):(r i)^2 < (r0 i)^2:=by
    have h1:=(hb i).2
    have h2:=hhi i
    have h3:=hrpos i
    nlinarith
  have heval (i:ι) {p:M} (hp:p∈ zcL (index i:M) (r i)):
      A.zoE (index i) p=s i:=
    (A.Zna (index i) (hsmall i) (hpos i) hp).trans (hrsq i)
  refine ⟨r,hb,?_,?_,?_⟩
  · intro i j hij
    exact (hfinite i j hij).subset (fun p hp=>⟨heval i hp.1,heval j hp.2⟩)
  · intro i j k hij hik hjk
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact htriple i j k hij hik hjk p ⟨heval i hp.1.1,heval j hp.1.2,heval k hp.2⟩
  · intro i j hij p hp
    exact hregular i j hij p (heval i hp.1) (heval j hp.2)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai zex
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zxc
    (index:ι→ A.centers) (r0 lo hi:ι→ ℝ)
    (hlo: ∀ i,0 < lo i) (hlohi: ∀ i,lo i < hi i) (hhi: ∀ i,hi i < r0 i)
    (hpos: ∀ i p,0 < A.weight (index i) p↔p∈ zcf (index i:M) (r0 i)):
    ∃ r:ι→ ℝ,(∀ i,lo i < r i∧r i < hi i)∧
      (∀ i j,i≠ j→ (zcL (index i:M) (r i) ∩
        zcL (index j:M) (r j)).Finite)∧
      (∀ i j k,i≠ j→ i≠ k→ j≠ k→
        zcL (index i:M) (r i) ∩ zcL (index j:M) (r j) ∩
          zcL (index k:M) (r k)= ∅)∧
      (∀ i j,i≠ j→ ∀ p∈ zcL (index i:M) (r i) ∩
          zcL (index j:M) (r j),
        ∃ q:M,p∈ (ccV q).source∧
          zde (zoD (index i:M) q p)
            (zoD (index j:M) q p)≠ 0):=by
  obtain ⟨r,hr,hfinite,htriple,hregular⟩:=
    A.Zwm index r0 lo hi hlo hlohi hhi hpos
  have hsmall (i:ι):(r i)^2 < (r0 i)^2:=by
    have h1:=hlo i
    have h2:=hr i
    have h3:=hhi i
    nlinarith
  refine ⟨r,hr,hfinite,htriple,?_⟩
  intro i j hij p hp
  obtain ⟨q,hq,hreg⟩:=hregular i j hij p hp
  exact ⟨q,by simpa only [zcD] using hq,
    A.ZjG index r r0 i j hsmall hpos hp hq hreg⟩
end SmoothingAtlas
public def znE (center:ι→ M) (r:ι→ ℝ):Set M:=
  ⋃ a:zCi ι,zcL (center a.1.1) (r a.1.1) ∩
    zcL (center a.1.2) (r a.1.2)
omit [IsManifold pM ∞ M] [CompactSpace M] [DecidableEq ι] in
lemma Zne (center:ι→ M) (r:ι→ ℝ)
    (hfinite: ∀ i j,i≠ j→ (zcL (center i) (r i) ∩
      zcL (center j) (r j)).Finite):(znE center r).Finite:=
  Set.finite_iUnion (fun a=>hfinite a.1.1 a.1.2 a.2)
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
namespace zfh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {ι:Type*} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u)
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zVw (N:ℕ) (a:ι) (p:M):
    (d.znP N a p)^2=(N:ℝ)⁻¹*(d.amplitude a p)^2:=by
  rw [znP,div_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  exact div_eq_inv_mul _ _
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zt2 (N:ℕ) (a:ι):
    ContMDiff pM 𝓘(ℝ) ∞ (d.znP N a):=
  (d.smoothAmplitude a).div_const _
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zt1 {N:ℕ} (hN:0 < N) (a:ι) (p:M):
    0 < d.znP N a p↔0 < d.amplitude a p:=
  div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by exact_mod_cast hN))
end zfh
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
open zbh SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance XyZ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zfD
variable {B:SmoothingAtlas M} {N:ℕ} (d:zfD B (Fin N))
public def zx6 (p:M):CT p:=
  ∑ a,(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p
end zfD
end FS
end SR
end
section
open scoped BigOperators
namespace SR
namespace FS
lemma Zyf {V:Type*} [AddCommMonoid V] {N m:ℕ}
    (T:Fin N→ Fin m→ V) (u:V) (hsum: ∀ k,∑ j,T k j=u):
    (∑ a:Fin (N*m),T a.divNat a.modNat)=N • u:=by
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  have hinv (k:Fin N) (j:Fin m):
      (finProdFinEquiv (k,j)).divNat=k∧(finProdFinEquiv (k,j)).modNat=j:=
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k,j))
  simp_rw [(hinv _ _).1,(hinv _ _).2,hsum]
  simp
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
open zbh SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance Xj7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zfD
variable {B:SmoothingAtlas M} {N m:ℕ}
    (d:zfD B (Fin (N*m)))
    {u: ∀ p:M,CT p}
    (f:Fin N→ zfh (Fin m) u)
    (ha: ∀ a p,d.amplitude a p=(f a.divNat).znP N a.modNat p)
    (hp: ∀ a,d.phase a=(f a.divNat).phase a.modNat)
include f ha hp
omit [CompactSpace M] [T2Space M] in
lemma zXt (a:Fin (N*m)) (p:M):
    (d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p=
      (N:ℝ)⁻¹ • (f a.divNat).term a.modNat p:=by
  rw [ha,hp,zfh.zVw]
  simp only [zfh.term,smul_smul]
omit [CompactSpace M] [T2Space M] in
lemma ZhT (hN:0 < N):d.zx6=u:=by
  funext p
  change (∑ a,(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p)=u p
  simp_rw [d.zXt f ha hp]
  rw [← Finset.smul_sum,Zyf (fun a b=>(f a).term b p) (u p)
    (fun a=>(f a).sum_eq p),← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hN)),one_smul]
end zfD
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
omit [CompactSpace M] in
lemma zSx {B:SmoothingAtlas M} (r:B.centers→ ℝ)
    (hreg: ∀ i:B.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)
    (hnon: ∀ i p,0≤ B.weight i p)
    (hpos: ∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (r i))
    (i:B.centers):tsupport (B.weight i) ⊆ zdW (i:M) (r i):=by
  apply closure_minimal _ (zru (i:M) (r i) (hreg i)).isClosed
  intro p hp
  have hd:=(hpos i p).mp (lt_of_le_of_ne (hnon i p) (Ne.symm hp))
  exact (zpP (i:M) (hreg i) p).mpr ⟨hd.1,hd.2.le⟩
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zae zai
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpL (ell:A.centers→ Fin 3→ SM.Base)
    (L:A.centers→ ℝ) (i:A.centers) (j:Fin 3):SM.Base→ ℝ:=
  zce (ell i j) (L i) (ccV (i:M) (i:M))
public def znD (P:A.centers→ zaT)
    (ell:A.centers→ Fin 3→ SM.Base) (L:A.centers→ ℝ)
    (i:A.centers) (y:JP.Base):zaT:=
  zrn (P i) (ell i) (L i) (ccV (i:M) (i:M))
    (JP.pI y)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def zuj:=d.B.zpL (fun i=>(d.P i).ξ) d.L
public def basis:=d.B.znD d.P (fun i=>(d.P i).ξ) d.L
public def zoZ:=d.B.zhf d.zuj
omit [CompactSpace M] in
lemma supported (i:d.B.centers):
    tsupport (d.B.weight i) ⊆ zdW (i:M) (d.radius i):=
  zSx d.radius d.region d.weight_nonneg d.weight_positive i
omit [CompactSpace M] in
lemma ZlF (i:d.B.centers) {p:M} (hp:p∈ tsupport (d.B.weight i)):
    (d.basis i (chart (i:M) p)).ξ=
      fun j=>zaz (d.zuj i j) (ccV (i:M) p):=
  zRQ _ _ _ _ _ (d.admissible i p (d.supported i hp))
omit [CompactSpace M] in
lemma ztq (i:d.B.centers) {p:M} (hp:p∈ tsupport (d.B.weight i)) (j:Fin 3):
    ContDiffAt ℝ ∞ (fun y=>(d.basis i y).Q j) (chart (i:M) p):=by
  exact (zRP _ _ _ _
    (d.admissible i p (d.supported i hp)) j).comp (chart (i:M) p)
      JP.pI.contDiff.contDiffAt
omit [CompactSpace M] in
lemma Zbi (p:M):
    d.B.zhT d.basis (fun a=>d.B.weight a.1) d.zoZ p=
      ContinuousLinearMap.id ℝ (CT p):=
  d.B.ZLu d.basis d.zuj
    (fun _ _=>zku _ _ _) d.outer
    (fun i _ _p hp=>congrFun (d.ZlF i hp) _) p
omit [CompactSpace M] in
lemma ZnZ (i:d.B.centers) {p:M} (hp:p∈ tsupport (d.B.weight i)) (j:Fin 3):
    0 < d.B.zfw d.basis (i,j) p (gref.inner p):=by
  have hm:=d.B.zHi gref i hp
  change d.B.zbw i gref.inner
    (JP.pI.symm (JP.pI (chart (i:M) p)))=
    zbP gref (i:M) (ccV (i:M) p) at hm
  rw [LinearIsometryEquiv.symm_apply_apply] at hm
  rw [d.B.zpu i gref.inner hp] at hm
  change 0 < (d.basis i (chart (i:M) p)).Q j
    (zdx (d.B.zdm d.B.zap i gref.inner p))
  rw [hm]
  exact d.positive i p (d.supported i hp) j
end zdA
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
local instance XCn:NormedAddCommGroup TF:=inferInstance
local instance XCo:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
open zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def zro (i:d.B.centers) (j:Fin 3) (y:JP.Base):TF→L[ℝ] ℝ:=
  ((d.basis i y).Q j).comp zdx
public def zrp (i:d.B.centers) (y:JP.Base):TF:=
  zaU (d.B.zbw i gref.inner y)
lemma zRW (i:d.B.centers) (j:Fin 3):
    ContDiffOn ℝ ∞ (d.zro i j) (d.B.zan i:Set JP.Base):=by
  rintro y ⟨p,hp,rfl⟩
  exact ((d.ztq i hp j).clm_comp contDiffAt_const).contDiffWithinAt
omit [T2Space M] in
lemma zII (i:d.B.centers):ContDiff ℝ ∞ (d.zrp i):=
  zaU.contDiff.comp (d.B.zq3 i gref.contMDiff)
lemma zRV (i:d.B.centers) (j:Fin 3) {y:JP.Base}
    (hy:y∈ (d.B.zan i:Set JP.Base)):
    0 < d.zro i j y (d.zrp i y):=by
  obtain ⟨p,hp,rfl⟩:=hy
  change 0 < (d.basis i (chart (i:M) p)).Q j
    (zdx (zaU (d.B.zbw i gref.inner (chart (i:M) p))))
  rw [zzB,d.B.zpu i gref.inner hp]
  exact d.ZnZ i hp j
 theorem inverse_margin (i:d.B.centers) (j:Fin 3):
    ∃ eps:ℝ,0 < eps∧
      ∀ y∈ (d.B.zan i:Set JP.Base),
      ∀ (T:TF→L[ℝ] TF) (H:TF),
        ‖T-ContinuousLinearMap.id ℝ TF‖ < eps→
        ‖H-d.zrp i y‖ < eps→
        T.IsInvertible∧0 < d.zro i j y (T.inverse H):=by
  let f:=fun y:JP.Base=>
    ((ContinuousLinearMap.id ℝ TF,d.zro i j y),d.zrp i y)
  have hf:ContinuousOn f (d.B.zan i:Set JP.Base):=
    (continuousOn_const.prodMk (d.zRW i j).continuousOn).prodMk
      (d.zII i).continuous.continuousOn
  have hK:=(d.B.zan i).isCompact.image_of_continuousOn hf
  obtain ⟨eps,heps,hmargin⟩:=Zo3 hK
    (by rintro _ ⟨y,hy,rfl⟩; rfl)
    (by rintro _ ⟨y,hy,rfl⟩; exact d.zRV i j hy)
  refine ⟨eps,heps,?_⟩
  intro y hy T H hT hH
  apply hmargin (f y) ⟨y,hy,rfl⟩ ((T,d.zro i j y),H)
  change max (max ‖T-ContinuousLinearMap.id ℝ TF‖
    ‖d.zro i j y-d.zro i j y‖) ‖H-d.zrp i y‖ < eps
  rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
  exact max_lt hT hH
end zdA
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
local instance XCc:NormedAddCommGroup TF:=inferInstance
local instance XCd:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XCa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
 theorem operator_stability: ∃ eps:ℝ,0 < eps∧
    ∀ (T: ∀ p:M,CT p→L[ℝ] CT p)
      (u: ∀ p:M,CT p),
    (∀ i p,p∈ tsupport (d.B.weight i)→
      ‖d.B.zlE i p (T p)-ContinuousLinearMap.id ℝ TF‖ < eps)→
    (∀ i p,p∈ tsupport (d.B.weight i)→
      ‖(d.B.zap i).continuousLinearMapAt ℝ p (u p)-
        d.zrp i (chart (i:M) p)‖ < eps)→
    (∀ p,(T p).IsInvertible)∧
      ∀ (a:d.B.centers × Fin 3) p,p∈ tsupport (d.B.weight a.1)→
        0 < d.B.zfw d.basis a p ((T p).inverse (u p)):=by
  choose e he hmargin using fun a:d.B.centers × Fin 3=>d.inverse_margin a.1 a.2
  obtain ⟨eps,heps,hle⟩:=zww he
  refine ⟨eps,heps,?_⟩
  intro T u hT hu
  have hlocal (a:d.B.centers × Fin 3) (p:M) (hp:p∈ tsupport (d.B.weight a.1)):=
    hmargin a (chart (a.1:M) p) ⟨p,hp,rfl⟩ (d.B.zlE a.1 p (T p))
      ((d.B.zap a.1).continuousLinearMapAt ℝ p (u p))
      ((hT a.1 p hp).trans_le (hle a)) ((hu a.1 p hp).trans_le (hle a))
  constructor
  · intro p
    obtain ⟨i,hi⟩:=d.B.zK0 p
    have hp:=subset_tsupport _ hi
    exact (d.B.ZUu i (d.B.weight_support i hp) (T p)).mp
      (hlocal (i,0) p hp).1
  · intro a p hp
    rw [d.B.ZLn d.basis a.1 (d.B.weight_support a.1 hp) (T p) (u p) a.2]
    exact (hlocal a p hp).2
end zdA
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance XB6:NormedAddCommGroup TF:=inferInstance
local instance XB7:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XB4: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XB8 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zHn (i:B.centers) (u: ∀ p:M,CT p)
    (hu: ∀ p v w,u p v w=u p w v) {p:M} (hp:p∈ tsupport (B.weight i)):
    (B.zap i).continuousLinearMapAt ℝ p (u p)=
      zaU (B.zbw i u (chart (i:M) p)):=by
  rw [B.zpu i u hp]
  apply (ztZ _ ?_).symm
  intro v w
  change B.zdm B.zap i u p v w=B.zdm B.zap i u p w v
  rw [B.zoo i u (B.weight_support i hp),
    B.zoo i u (B.weight_support i hp)]
  exact hu p _ _
end SmoothingAtlas
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma Zak {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F))
    {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ A.WB 1 1 eps (G-F)→
      ∀ i p,p∈ tsupport (d.B.weight i)→
        ‖(d.B.zap i).continuousLinearMapAt ℝ p
          ((g.inner-zaA (r • G)) p)-d.zrp i (chart (i:M) p)‖ < eta:=by
  obtain ⟨eps,heps,hnear⟩:=A.ZBo d.B hF r
    (div_pos heta (show 0 < ‖zaU‖+1 by positivity))
  refine ⟨eps,heps,?_⟩
  intro G hG hb i p hp
  have hsym: ∀ p v w,(g.inner-zaA (r • G)) p v w=
      (g.inner-zaA (r • G)) p w v:=by
    intro p v w
    change g.inner p v w-inner ℝ (mfderiv pM sM (r • G) p v)
      (mfderiv pM sM (r • G) p w)=
      g.inner p w v-inner ℝ (mfderiv pM sM (r • G) p w)
      (mfderiv pM sM (r • G) p v)
    rw [g.symm,real_inner_comm]
  rw [d.B.zHn i _ hsym hp]
  change ‖zaU (d.B.zbw i (g.inner-zaA (r • G)) (chart (i:M) p))-
    zaU (d.B.zbw i gref.inner (chart (i:M) p))‖ < eta
  rw [← map_sub]
  have hread:d.B.zbw i (g.inner-zaA (r • G)) (chart (i:M) p)-
      d.B.zbw i gref.inner (chart (i:M) p)=
      -d.B.zbw i (zaA (r • G)-zaA (r • F)) (chart (i:M) p):=by
    rw [href]
    simp only [d.B.zpu i _ hp,SmoothingAtlas.zdm,
      Pi.sub_apply,map_sub]
    abel
  rw [hread,map_neg,norm_neg]
  have h:=(zaU.le_opNorm
    (d.B.zbw i (zaA (r • G)-zaA (r • F)) (chart (i:M) p)))
  have hn:=hnear G hG hb i (chart (i:M) p)
  have hmul:‖zaU‖ * ‖d.B.zbw i
      (zaA (r • G)-zaA (r • F)) (chart (i:M) p)‖ < eta:=by
    have he:=(lt_div_iff₀ (show 0 < ‖zaU‖+1 by positivity)).mp hn
    nlinarith [norm_nonneg (d.B.zbw i
      (zaA (r • G)-zaA (r • F)) (chart (i:M) p))]
  exact h.trans_lt hmul
end zdA
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zdQ (i:B.centers) (ell:Base) (L:ℝ):M→ ℝ:=
  restore (i:M) (B.outer i)
    (zce ell L (ccV (i:M) i) ∘ JP.pI)
omit [CompactSpace M] [T2Space M] in
lemma zkw (i:B.centers) (ell:Base) (L:ℝ):
    ContMDiff pM 𝓘(ℝ) ∞ (B.zdQ i ell L):=
  ze2 (i:M) (B.outer_smooth i) (B.outer_support i)
    ((zku _ _ _).comp JP.pI.contDiff)
omit [CompactSpace M] [T2Space M] in
lemma Znv (i:B.centers) (ell ell₀:Base) (L:ℝ):
    B.zdQ i ell L-B.zdQ i ell₀ L=
      (ell.1-ell₀.1) • B.zdQ i (1,0) 0+
        (ell.2-ell₀.2) • B.zdQ i (0,1) 0:=by
  funext p
  by_cases hp:p∈ (chart (i:M)).source
  · simp only [zdQ,restore,hp,indicator_of_mem,Function.comp_apply,
      Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zce,
      zec,za5,Prod.fst_sub,Prod.snd_sub,
      add_apply,smul_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    ring
  · simp only [zdQ,restore,indicator_of_notMem hp,Pi.sub_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_self,mul_zero,add_zero]
omit [CompactSpace M] [T2Space M] in
lemma zSp (i:B.centers) (ell ell₀:Base) (L:ℝ) (p:M):
    (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) (B.zdQ i ell L) p)-
      (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) (B.zdQ i ell₀ L) p)=
      (ell.1-ell₀.1) • (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) (B.zdQ i (1,0) 0) p)+
        (ell.2-ell₀.2) • (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) (B.zdQ i (0,1) 0) p):=by
  have h1:=((B.zkw i ell L) p).mdifferentiableAt (by simp)
  have h0:=((B.zkw i ell₀ L) p).mdifferentiableAt (by simp)
  have hx:=((B.zkw i (1,0) 0) p).mdifferentiableAt (by simp)
  have hy:=((B.zkw i (0,1) 0) p).mdifferentiableAt (by simp)
  erw [← mfderiv_sub h1 h0,B.Znv]
  erw [mfderiv_add (hx.const_smul _) (hy.const_smul _),
    const_smul_mfderiv hx,const_smul_mfderiv hy]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma zSo: ∃ D:ℝ,1≤ D∧
    ∀ i j p,p∈ tsupport (B.weight j)→ ∀ (ell ell₀:Base) (L:ℝ),
      ‖B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell L) p)-
        B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell₀ L) p)‖ ≤
        D*‖ell-ell₀‖ :=by
  choose Dx hDx hx using fun i=>B.covectorFrame_bound (B.zdQ i (1,0) 0)
    (B.zkw i (1,0) 0)
  choose Dy hDy hy using fun i=>B.covectorFrame_bound (B.zdQ i (0,1) 0)
    (B.zkw i (0,1) 0)
  let D:=1+∑ i,(Dx i+Dy i)
  have hD:1≤ D:=by
    have:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>add_nonneg (zero_le_one.trans (hDx i))
      (zero_le_one.trans (hDy i)))
    dsimp only [D]; linarith
  refine ⟨D,hD,?_⟩
  intro i j p hp ell ell₀ L
  have he:B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell L) p)-
      B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell₀ L) p)=
      (ell.1-ell₀.1) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (1,0) 0) p)+
      (ell.2-ell₀.2) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (0,1) 0) p):=by
    unfold ze5
    erw [← ContinuousLinearMap.sub_comp,B.zSp]
    erw [ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp]
  rw [he]
  have h1: |ell.1-ell₀.1| ≤ ‖ell-ell₀‖ :=by simpa only [Prod.fst_sub,Real.norm_eq_abs] using norm_fst_le (ell-ell₀)
  have h2: |ell.2-ell₀.2| ≤ ‖ell-ell₀‖ :=by simpa only [Prod.snd_sub,Real.norm_eq_abs] using norm_snd_le (ell-ell₀)
  have hxy:Dx i+Dy i≤ D:=by
    have:=Finset.single_le_sum (fun i _=>add_nonneg (zero_le_one.trans (hDx i))
      (zero_le_one.trans (hDy i))) (Finset.mem_univ i)
    dsimp only [D]; linarith
  calc
    _≤ ‖(ell.1-ell₀.1) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (1,0) 0) p)‖+
        ‖(ell.2-ell₀.2) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (0,1) 0) p)‖ :=norm_add_le _ _
    _≤ ‖ell-ell₀‖*Dx i+‖ell-ell₀‖*Dy i:=by
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul h1 (hx i j p hp) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul h2 (hy i j p hp) (norm_nonneg _) (norm_nonneg _))
    _=(Dx i+Dy i)*‖ell-ell₀‖ :=by ring
    _≤ D*‖ell-ell₀‖ :=mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zai SM
local instance Xvc:NormedAddCommGroup TF:=inferInstance
local instance Xvd:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance Xva: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def ziS (ell:d.B.centers→ Fin 3→ Base):=
  d.B.zhf (d.B.zpL ell d.L)
 theorem circular_operator_metric_stability {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F)):
    ∃ phaseTol weightTol mapTol:ℝ,0 < phaseTol∧0 < weightTol∧0 < mapTol∧
      ∀ (ell:d.B.centers→ Fin 3→ Base) (psi:(d.B.centers × Fin 3)→ M→ ℝ),
      (∀ i j,‖ell i j-(d.P i).ξ j‖ < phaseTol)→
      (∀ a,tsupport (psi a) ⊆ tsupport (d.B.weight a.1))→
      (∀ a p,|psi a p-d.B.weight a.1 p| < weightTol)→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 mapTol (G-F)→
      (∀ p,(d.B.zhT d.basis psi (d.ziS ell) p).IsInvertible)∧
      ∀ (a:d.B.centers × Fin 3) p,p∈ tsupport (d.B.weight a.1)→
        0 < d.B.zfw d.basis a p
          ((d.B.zhT d.basis psi (d.ziS ell) p).inverse
            ((g.inner-zaA (r • G)) p)):=by
  obtain ⟨eta,heta,hstable⟩:=d.operator_stability
  obtain ⟨delta,hdelta,hoperator⟩:=d.B.ZLO d.basis
    (fun a _p hp=>d.ztq a.1 hp a.2) d.zoZ
    (fun a=>d.B.ztS d.zuj
      (fun _ _=>zku _ _ _) a) heta
  obtain ⟨D,hD,hphase⟩:=d.B.zSo
  obtain ⟨mapTol,hmapTol,hmetric⟩:=d.Zak hF r href heta
  have hDpos:0 < D+1:=by linarith
  refine ⟨delta/(D+1),delta,mapTol,div_pos hdelta hDpos,hdelta,hmapTol,?_⟩
  intro ell psi hell hs hw G hG hGF
  apply hstable _ _
  · intro i p hp
    have hdiff: ∀ (j:d.B.centers) (a:d.B.centers × Fin 3) p,p∈ tsupport (d.B.weight j)→
        p∈ tsupport (d.B.weight a.1)→
        ‖d.B.ze5 j p (d.B.zfd (d.ziS ell) a p)-
          d.B.ze5 j p (d.B.zfd d.zoZ a p)‖ < delta:=by
      intro j a p hp _ha
      change ‖d.B.ze5 j p
          (mfderiv pM 𝓘(ℝ) (d.B.zdQ a.1 (ell a.1 a.2) (d.L a.1)) p)-
        d.B.ze5 j p
          (mfderiv pM 𝓘(ℝ) (d.B.zdQ a.1 ((d.P a.1).ξ a.2) (d.L a.1)) p)‖ < delta
      have hbound:=hphase a.1 j p hp (ell a.1 a.2) ((d.P a.1).ξ a.2) (d.L a.1)
      have ht:=(lt_div_iff₀ hDpos).mp (hell a.1 a.2)
      have hn:=norm_nonneg (ell a.1 a.2-(d.P a.1).ξ a.2)
      exact hbound.trans_lt (by nlinarith)
    have hh:=hoperator psi (d.ziS ell) hs hw hdiff i p hp
    have hid:d.B.zlE i p
        (d.B.zhT d.basis (fun a=>d.B.weight a.1) d.zoZ p)=
        ContinuousLinearMap.id ℝ TF:=by
      rw [d.Zbi]
      apply ContinuousLinearMap.ext
      intro H
      change (d.B.zap i).continuousLinearMapAt ℝ p
        ((d.B.zap i).symmL ℝ p H)=H
      exact (d.B.zap i).continuousLinearMapAt_symmL
        (d.B.zb1 i (d.B.weight_support i hp)) H
    rw [hid] at hh
    exact hh
  · exact hmetric G hG hGF
end zdA
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance XCi:NormedAddCommGroup TF:=inferInstance
local instance XCj:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XCg: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XCh: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma Zsu {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F)):
    ∃ phaseTol weightTol mapTol:ℝ,0 < phaseTol∧0 < weightTol∧0 < mapTol∧
      ∀ (ell:d.B.centers→ Fin 3→ SM.Base) (psi:(d.B.centers × Fin 3)→ M→ ℝ),
      (∀ i j,‖ell i j-(d.P i).ξ j‖ < phaseTol)→
      (∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))→
      (∀ a p,0≤ psi a p)→
      (∀ a,tsupport (psi a) ⊆ tsupport (d.B.weight a.1))→
      (∀ a p,|psi a p-d.B.weight a.1 p| < weightTol)→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 mapTol (G-F)→
      ∃ f:zfh (d.B.centers × Fin 3) (g.inner-zaA (r • G)),
        f.phase=d.ziS ell∧
        f.amplitude=d.B.zhs d.basis psi (d.ziS ell)
          (g.inner-zaA (r • G))∧
        (∀ a p,0≤ f.amplitude a p)∧
        (∀ a p,0 < f.amplitude a p↔0 < psi a p)∧
        ∀ a,tsupport (f.amplitude a) ⊆ tsupport (psi a):=by
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hstable⟩:=d.circular_operator_metric_stability hF r href
  refine ⟨pt,wt,mt,hpt,hwt,hmt,?_⟩
  intro ell psi hell hpsi hnon hs hw G hG hnear
  obtain ⟨hinv,hpos⟩:=hstable ell psi hell hs hw G hG hnear
  let phi:=d.ziS ell
  let u:=g.inner-zaA (r • G)
  have hphi (a:d.B.centers × Fin 3):ContMDiff pM 𝓘(ℝ) ∞ (phi a):=
    d.B.ztS (d.B.zpL ell d.L)
      (fun _ _=>zai.zku _ _ _) a
  have hscaled:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)):=
    g.contMDiff.sub_section (A.zgL hscaled)
  have hsym: ∀ p v w,u p v w=u p w v:=by
    intro p v w
    change g.inner p v w-inner ℝ (mfderiv pM sM (r • G) p v)
      (mfderiv pM sM (r • G) p w)=
      g.inner p w v-inner ℝ (mfderiv pM sM (r • G) p w)
      (mfderiv pM sM (r • G) p v)
    rw [g.symm,real_inner_comm]
  have hp: ∀ a p,p∈ tsupport (psi a)→
      0 < d.B.zfw d.basis a p
        (d.B.zli d.basis psi phi u p):=
    fun a p hp=>hpos a p (hs a hp)
  let amp:=d.B.zhs d.basis psi phi u
  let f:zfh (d.B.centers × Fin 3) u:={
    amplitude:=amp
    phase:=phi
    smoothAmplitude:=fun a=>d.B.zUK
      d.basis psi phi hpsi hphi (fun a=>(hs a).trans (d.B.weight_support a.1))
      (fun a p ha=>d.ztq a.1 (hs a ha) a.2) d.outer hinv u hu hp a
    smoothPhase:=hphi
    sum_eq:=d.B.zUJ d.basis psi phi hinv u hsym
      (fun a p ha=>(hp a p ha).le) }
  refine ⟨f,rfl,rfl,?_,?_,?_⟩
  · intro a p
    exact mul_nonneg (hnon a p) (Real.sqrt_nonneg _)
  · exact d.B.Zsm d.basis psi phi u hp
  · intro a
    exact tsupport_mul_subset_left
end zdA
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Countable κ]
lemma Zwl
    (center:ι→ M) (L r:ι→ ℝ) (hr: ∀ i,0 < r i)
    (hreg: ∀ i,zbU (center i) (r i) ⊆ (ccV (center i)).target)
    (first second:κ→ ι) (hdistinct: ∀ k,first k≠ second k)
    (base point:κ→ M)
    (hbase: ∀ k,point k∈ (ccV (base k)).source)
    (hfirst: ∀ k,point k∈ (ccV (center (first k))).source)
    (hsecond: ∀ k,point k∈ (ccV (center (second k))).source)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,
      (∀ i j,(zlO (center i) (center j) (ell i) (L i) (r j) (r i)).Finite)∧
      (∀ k,zde
        (zaz (zfG (center (first k)) (ell (first k)) (L (first k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))
        (zaz (zfG (center (second k)) (ell (second k)) (L (second k)) ∘
          (ccV (base k)).symm) (ccV (base k) (point k)))≠ 0):=by
  let K:ι × ι→ Set ℝ:=fun a=>zyM (center a.1) (center a.2) (r a.2) (r a.1)
  let V:ι × ι→ Set ℝ:=fun a=>zvS (center a.1) (center a.2) (r a.2)
  let u:ι × ι→ ℝ→ zaS:=fun a=>zCU (center a.1) (center a.2) (r a.2)
  have hK (a:ι × ι):IsCompact (K a):=Zm4 _ _ (hreg a.2) (hreg a.1)
  have hV (a:ι × ι):IsOpen (V a):=Zm6 _ _ (hreg a.2)
  have hu (a:ι × ι):ContDiffOn ℝ ∞ (u a) (V a):=Zm8 _ _ (hreg a.2)
  have hKV (a:ι × ι):K a ⊆ V a:=zSb _ _ (hreg a.1)
  have hv (a:ι × ι) (t:ℝ) (ht:t∈ K a):deriv (u a) t≠ 0:=
    Zm7 _ _ (hr a.2) (hreg a.2) (hKV a ht)
  obtain ⟨ell,hell,hfinite,_,hcross⟩:=Zwk center L Prod.fst
    u V hV hu K hK hKV hv first second hdistinct base point hbase hfirst hsecond U hU hne
  refine ⟨ell,hell,?_,hcross⟩
  intro i j
  exact Znu (center i) (center j) (ell i) (L i)
    (hr j) (hreg j) (hreg i) (hfinite (i,j))
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai zex
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zW6
    (index:ι→ A.centers) (r0 lo hi L:ι→ ℝ)
    (hlo: ∀ i,0 < lo i) (hlohi: ∀ i,lo i < hi i) (hhi: ∀ i,hi i < r0 i)
    (hpos: ∀ i p,0 < A.weight (index i) p↔p∈ zcf (index i:M) (r0 i))
    (hreg: ∀ i,zbU (index i:M) (r0 i) ⊆
      (ccV (index i:M)).target)
    (U:Set (ι→ zaS)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ (r:ι→ ℝ) (ell:ι→ zaS),ell∈ U∧
      (∀ i,lo i < r i∧r i < hi i)∧
      (znE (fun i=>(index i:M)) r).Finite∧
      (∀ i j k,i≠ j→ i≠ k→ j≠ k→
        zcL (index i:M) (r i) ∩ zcL (index j:M) (r j) ∩
          zcL (index k:M) (r k)= ∅)∧
      (∀ i j,i≠ j→ ∀ p∈ zcL (index i:M) (r i) ∩
          zcL (index j:M) (r j),
        ∃ q:M,p∈ (ccV q).source∧
          zde (zoD (index i:M) q p)
            (zoD (index j:M) q p)≠ 0)∧
      (∀ i j,(zlO (index i:M) (index j:M)
        (ell i) (L i) (r j) (r i)).Finite)∧
      (∀ i j,i≠ j→ ∀ p∈ znE (fun k=>(index k:M)) r,
        p∈ (ccV (index i:M)).source→
        p∈ (ccV (index j:M)).source→
          zde
            (zaz (zfG (index i:M) (ell i) (L i) ∘
              (ccV (index i:M)).symm) (ccV (index i:M) p))
            (zaz (zfG (index j:M) (ell j) (L j) ∘
              (ccV (index i:M)).symm) (ccV (index i:M) p))≠ 0):=by
  classical
  obtain ⟨r,hr,hpair,htriple,htrans⟩:=A.Zxc index r0 lo hi
    hlo hlohi hhi hpos
  let P:Set M:=znE (fun i=>(index i:M)) r
  have hP:P.Finite:=Zne _ _ hpair
  let:Fintype P:=hP.fintype
  let κ:={a:zCi ι × P //
    (a.2:M)∈ (ccV (index a.1.1.1:M)).source∧
    (a.2:M)∈ (ccV (index a.1.1.2:M)).source}
  let:Fintype κ:=Fintype.ofFinite κ
  let first:κ→ ι:=fun a=>a.1.1.1.1
  let second:κ→ ι:=fun a=>a.1.1.1.2
  let point:κ→ M:=fun a=>a.1.2
  let base:κ→ M:=fun a=>(index (first a):M)
  have hrad (i:ι):0 < r i:=(hlo i).trans (hr i).1
  have hnew (i:ι):zbU (index i:M) (r i) ⊆
      (ccV (index i:M)).target:=by
    have hs:(r i)^2≤ (r0 i)^2:=by
      have h1:=(hr i).2
      have h2:=hhi i
      have h3:=hrad i
      nlinarith
    intro x hx
    exact hreg i (hx.trans hs)
  obtain ⟨ell,hell,htangent,hcross⟩:=Zwl
    (fun i=>(index i:M)) L r hrad hnew first second (fun a=>a.1.1.2)
    base point (fun a=>a.2.1) (fun a=>a.2.1) (fun a=>a.2.2) U hU hne
  refine ⟨r,ell,hell,hr,hP,htriple,htrans,htangent,?_⟩
  intro i j hij p hp hi hj
  let a:κ:=⟨(⟨(i,j),hij⟩,⟨p,hp⟩),hi,hj⟩
  exact hcross a
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zje
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
public def ZYa (d:zje B ι) (amp phi:ι→ M→ ℝ)
    (hamp: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (amp a))
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (hamp0: ∀ a p,0≤ amp a p)
    (hpos: ∀ a p,0 < amp a p↔p∈ zcf ((d.curves a).index:M) (d.radius a))
    (hgerm: ∀ a p,p∈ zcf ((d.curves a).index:M) (d.radius a)→
      phi a=ᶠ[𝓝 p] (fun q=>((d.curves a).phase (chart ((d.curves a).index:M) q)) 0)):
    zfD B ι where
  curves:=d.curves
  radius:=d.radius
  outerRadius:=d.outerRadius
  chartRadius:=d.chartRadius
  linearPart:=d.linearPart
  convexPart:=d.convexPart
  radius_pos:=d.radius_pos
  radius_outer:=d.radius_outer
  radius_chart:=d.radius_chart
  weight_positive:=d.weight_positive
  region:=d.region
  carrier:=d.carrier
  cover:=d.cover
  first_coordinate:=d.first_coordinate
  pair_finite:=d.pair_finite
  triple_empty:=d.triple_empty
  tangencies_finite:=d.tangencies_finite
  independent:=d.independent
  amplitude:=amp
  phase:=phi
  zgP:=hphi
  zgh:=hamp
  amplitude_nonneg:=hamp0
  amplitude_positive:=hpos
  phase_germ:=hgerm
end zje
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
open SM zai zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance Xg2: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma Zx6 {ι:Type*} [Fintype ι] [DecidableEq ι]
    (index:ι→ d.B.centers) (component:ι→ Fin 3)
    (lo hi:ι→ ℝ) (hlo: ∀ a,0 < lo a) (hlohi: ∀ a,lo a < hi a)
    (hhi: ∀ a,hi a < d.radius (index a))
    {eta:ℝ} (heta:0 < eta):
    ∃ q:zje d.B ι,
      (∀ a,lo a < q.radius a∧q.radius a < hi a)∧
      (∀ a,(q.curves a).index=index a)∧
      (∀ a,q.outerRadius a=d.radius (index a))∧
      (∀ a,q.chartRadius a=d.radius (index a))∧
      (∀ a,q.convexPart a=d.L (index a))∧
      (∀ a,‖q.linearPart a-(d.P (index a)).ξ (component a)‖ < eta)∧
      ∀ a,q.linearPart a∈ Metric.closedBall ((d.P (index a)).ξ (component a))
        (d.epsilon (index a)):=by
  classical
  let eps:ι→ ℝ:=fun a=>min eta (d.epsilon (index a))
  let U:Set (ι→ Base):={ell | ∀ a,‖ell a-(d.P (index a)).ξ (component a)‖ < eps a}
  have hU:IsOpen U:=by
    simp only [U,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    exact isOpen_lt (((continuous_apply a).sub continuous_const).norm) continuous_const
  have hne:U.Nonempty:=by
    refine ⟨fun a=>(d.P (index a)).ξ (component a),?_⟩
    intro a
    simpa only [sub_self,norm_zero] using lt_min heta (d.epsilon_pos (index a))
  obtain ⟨r,ell,hell,hr,hcross,htriple,htrans,htangent,hind⟩:=
    d.B.zW6 index (fun a=>d.radius (index a)) lo hi
      (fun a=>d.L (index a)) hlo hlohi hhi
      (fun a=>d.weight_positive (index a)) (fun a=>d.region (index a)) U hU hne
  have hball (a:ι):ell a∈ Metric.closedBall ((d.P (index a)).ξ (component a))
      (d.epsilon (index a)):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact ((hell a).trans_le (min_le_right _ _)).le
  choose e he hei hephase hecover using fun a=>d.charts (index a) (component a) (ell a) (hball a)
  have hrpos (a:ι):0 < r a:=(hlo a).trans (hr a).1
  have hrr (a:ι):r a < d.radius (index a):=(hr a).2.trans (hhi a)
  have hrreg (a:ι):zbU (index a:M) (r a) ⊆
      (ccV (index a:M)).target:=by
    intro x hx
    change zcn (ccV (index a:M) (index a)) x≤ (r a)^2 at hx
    exact d.region (index a) (hx.trans (by nlinarith [hrpos a,hrr a]))
  have hcover (a:ι): ∀ x∈ zbU (index a:M) (r a),
      zac.symm x∈ (e a).source:=by
    intro x hx
    apply hecover a x
    change zcn (ccV (index a:M) (index a)) x≤ (r a)^2 at hx
    change zcn (ccV (index a:M) (index a)) x≤ (d.radius (index a))^2
    exact hx.trans (by nlinarith [hrpos a,hrr a])
  let curves:ι→ zcb d.B:=fun a=>
    d.B.zIO (index a) (hrpos a) (by nlinarith [hrpos a,hrr a])
      (d.weight_positive (index a)) (hrreg a) (e a) (he a) (hei a) (hcover a)
  have hcarrier (a:ι):(curves a).carrier=zcL (index a:M) (r a):=rfl
  have hsub:zdB curves univ ⊆ znE (fun a=>(index a:M)) r:=by
    rintro p ⟨a,_,b,_,hab,hpa,hpb⟩
    exact mem_iUnion.mpr ⟨⟨(a,b),hab⟩,⟨hpa,hpb⟩⟩
  let q:zje d.B ι:={
    curves:=curves,radius:=r,outerRadius:=fun a=>d.radius (index a),
    chartRadius:=fun a=>d.radius (index a),linearPart:=ell,convexPart:=fun a=>d.L (index a),
    radius_pos:=hrpos,radius_outer:=fun a=>by nlinarith [hrpos a,hrr a],
    radius_chart:=hrr,weight_positive:=fun a=>d.weight_positive (index a),
    region:=hrreg,carrier:=hcarrier,cover:=hcover,first_coordinate:=hephase,
    pair_finite:=fun a b hab=>hcross.subset (fun _ hp=>hsub
      (zyB curves (mem_univ a) (mem_univ b) hab hp.1 hp.2)),
    triple_empty:=htriple,tangencies_finite:=htangent,
    independent:=fun a b hab p hp hpa hpb=>hind a b hab p (hsub hp) hpa hpb }
  exact ⟨q,hr,(fun _=>rfl),(fun _=>rfl),(fun _=>rfl),(fun _=>rfl),
    (fun a=>(hell a).trans_le (min_le_left _ _)),hball⟩
end zdA
namespace zfh
variable {u: ∀ p:M,CT p} {ι κ:Type*} [Fintype ι] [Fintype κ]
public def reindex (f:zfh ι u) (e:κ ≃ ι):zfh κ u where
  amplitude:=f.amplitude ∘ e
  phase:=f.phase ∘ e
  smoothAmplitude a:=f.smoothAmplitude (e a)
  smoothPhase a:=f.smoothPhase (e a)
  sum_eq p:=by
    simpa only [Function.comp_apply] using
      (e.sum_comp (fun a=>(f.amplitude a p)^2 •
        SmoothingAtlas.zgt (f.phase a) p)).trans (f.sum_eq p)
end zfh
namespace zje
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
public def zzm (q:zje B ι) (a:ι):M→ ℝ:=
  B.zdQ (q.curves a).index (q.linearPart a) (q.convexPart a)
omit [CompactSpace M] [T2Space M] in
lemma Zsh (q:zje B ι)
    (houter: ∀ i p,p∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 p] (fun _=>1))
    (a:ι) {p:M}
    (hp:p∈ zcf ((q.curves a).index:M) (q.radius a)):
    q.zzm a=ᶠ[𝓝 p]
      (fun x=>((q.curves a).phase (chart ((q.curves a).index:M) x)) 0):=by
  have hw:B.weight (q.curves a).index p≠ 0:=by
    apply ne_of_gt ((q.weight_positive a p).mpr ?_)
    exact ⟨hp.1,hp.2.trans (q.radius_outer a)⟩
  let loc:B.centers→ Fin 3→ Base→ ℝ:=fun i _=>
    zce (q.linearPart a) (q.convexPart a) (ccV (i:M) i)
  have hg:=B.zVm loc ((q.curves a).index,0)
    (houter (q.curves a).index) (subset_tsupport _ hw)
  change q.zzm a=ᶠ[𝓝 p]
    (zce (q.linearPart a) (q.convexPart a)
      (ccV ((q.curves a).index:M) (q.curves a).index) ∘
        ccV ((q.curves a).index:M)) at hg
  apply hg.trans
  apply Filter.Eventually.of_forall
  intro x
  have hh:=q.first_coordinate a (chart ((q.curves a).index:M) x)
  change ((q.curves a).phase (chart ((q.curves a).index:M) x)) 0=_ at hh
  exact hh.symm
omit [CompactSpace M] [T2Space M] in
lemma ZYb {N m:ℕ} (q:zje B (Fin (N*m)))
    {u: ∀ p:M,CT p}
    (f:Fin N→ zfh (Fin m) u) (hN:0 < N)
    (hamp: ∀ k a p,0≤ (f k).amplitude a p)
    (hpos: ∀ a p,0 < (f a.divNat).amplitude a.modNat p↔
      p∈ zcf ((q.curves a).index:M) (q.radius a))
    (hphase: ∀ a,(f a.divNat).phase a.modNat=q.zzm a)
    (houter: ∀ i p,p∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 p] (fun _=>1)):
    ∃ D:zfD B (Fin (N*m)),
      D.curves=q.curves∧D.radius=q.radius∧D.outerRadius=q.outerRadius∧
      D.chartRadius=q.chartRadius∧D.linearPart=q.linearPart∧D.convexPart=q.convexPart∧
      (∀ a p,D.amplitude a p=(f a.divNat).znP N a.modNat p)∧
      (∀ a,D.phase a=(f a.divNat).phase a.modNat)∧D.zx6=u:=by
  let amp:=fun a:Fin (N*m)=>(f a.divNat).znP N a.modNat
  let phi:=fun a:Fin (N*m)=>(f a.divNat).phase a.modNat
  have ha: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (amp a):=
    fun a=>(f a.divNat).Zt2 N a.modNat
  have hp: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a):=
    fun a=>(f a.divNat).smoothPhase a.modNat
  have hn: ∀ a p,0≤ amp a p:=fun a p=>
    div_nonneg (hamp _ _ _) (Real.sqrt_nonneg _)
  have hpos': ∀ a p,0 < amp a p↔
      p∈ zcf ((q.curves a).index:M) (q.radius a):=by
    intro a p
    exact ((f a.divNat).Zt1 hN a.modNat p).trans (hpos a p)
  have hg: ∀ a p,p∈ zcf ((q.curves a).index:M) (q.radius a)→
      phi a=ᶠ[𝓝 p] (fun x=>((q.curves a).phase (chart ((q.curves a).index:M) x)) 0):=by
    intro a p hpa
    change (f a.divNat).phase a.modNat=ᶠ[𝓝 p] _
    rw [hphase a]
    exact q.Zsh houter a hpa
  let D:=q.ZYa amp phi ha hp hn hpos' hg
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ _=>rfl),(fun _=>rfl),?_⟩
  exact D.ZhT f (fun _ _=>rfl) (fun _=>rfl) hN
end zje
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def zp2 {N m:ℕ} (e:Fin m ≃ (d.B.centers × Fin 3))
    (q:zje d.B (Fin (N*m))) (k:Fin N) (i:d.B.centers) (j:Fin 3):Base:=
  q.linearPart (finProdFinEquiv (k,e.symm (i,j)))
public def znQ {N m:ℕ} (e:Fin m ≃ (d.B.centers × Fin 3))
    (q:zje d.B (Fin (N*m))) (k:Fin N) (b:d.B.centers × Fin 3):M→ ℝ:=
  zd5 (b.1:M) (d.B.weight b.1) (d.radius b.1)
    (q.radius (finProdFinEquiv (k,e.symm b)))
lemma Zss {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F))
    {phaseBound weightBound mapBound:ℝ}
    (hphaseBound:0 < phaseBound) (hweightBound:0 < weightBound)
    (hmapBound:0 < mapBound)
    {m:ℕ} (e:Fin m ≃ (d.B.centers × Fin 3)):
    ∃ (mapTol delta:ℝ) (W:ℕ→ ℝ),
      0 < mapTol∧mapTol≤ mapBound∧0 < delta∧
      (∀ i,delta≤ d.radius i/2)∧(∀ j,0≤ W j)∧
      ∀ N:ℕ,0 < N→
      ∃ q:zje d.B (Fin (N*m)),
        (∀ a,(q.curves a).index=(e a.modNat).1)∧
        (∀ a,q.outerRadius a=d.radius (e a.modNat).1)∧
        (∀ a,q.chartRadius a=d.radius (e a.modNat).1)∧
        (∀ a,q.convexPart a=d.L (e a.modNat).1)∧
        (∀ a,‖q.linearPart a‖ ≤ ‖(d.P (e a.modNat).1).ξ‖+1)∧
        (∀ a,‖q.linearPart a-(d.P (e a.modNat).1).ξ (e a.modNat).2‖ < phaseBound)∧
        (∀ k b j,d.B.WB 1 j (W j) (d.znQ e q k b))∧
        (∀ k b p,|d.znQ e q k b p-d.B.weight b.1 p| < weightBound)∧
        ∀ G:M→ Space,ContMDiff pM sM ∞ G→
          A.WB 1 1 mapTol (G-F)→
        ∃ (f:Fin N→ zfh (Fin m) (g.inner-zaA (r • G)))
          (D:zfD d.B (Fin (N*m))),
          (∀ k a,(f k).amplitude a=d.B.zhs d.basis
            (d.znQ e q k) (d.ziS (d.zp2 e q k))
            (g.inner-zaA (r • G)) (e a))∧
          (∀ k a,(f k).phase a=d.ziS (d.zp2 e q k) (e a))∧
          D.curves=q.curves∧D.radius=q.radius∧D.outerRadius=q.outerRadius∧
          D.chartRadius=q.chartRadius∧D.linearPart=q.linearPart∧D.convexPart=q.convexPart∧
          (∀ a p,D.amplitude a p=(f a.divNat).znP N a.modNat p)∧
          (∀ a,D.phase a=(f a.divNat).phase a.modNat)∧
          D.zx6=g.inner-zaA (r • G):=by
  classical
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hcorrect⟩:=d.Zsu hF r href
  obtain ⟨delta,W,hdelta,hdeltaR,hW,hweights⟩:=d.B.ZBd
    (fun b:d.B.centers × Fin 3=>b.1) (fun b=>d.radius b.1)
    (fun b=>d.weight_nonneg b.1) (fun b=>d.radius_pos b.1) (fun b=>d.region b.1)
    (fun b=>d.weight_positive b.1) (lt_min hwt hweightBound)
  refine ⟨min mt mapBound,delta,W,lt_min hmt hmapBound,min_le_right _ _,hdelta,
    (fun i=>hdeltaR (i,0)),hW,?_⟩
  intro N hN
  let ind:=fun a:Fin (N*m)=>(e a.modNat).1
  let cmp:=fun a:Fin (N*m)=>(e a.modNat).2
  let lo:=fun a:Fin (N*m)=>d.radius (ind a)-delta
  let hi:=fun a:Fin (N*m)=>d.radius (ind a)-delta/2
  have hlo (a:Fin (N*m)):0 < lo a:=by
    have hh:=hdeltaR (ind a,cmp a)
    have hp:=d.radius_pos (ind a)
    dsimp only [lo]
    linarith
  have hmid (a:Fin (N*m)):lo a < hi a:=by dsimp only [lo,hi]; linarith
  have hhi (a:Fin (N*m)):hi a < d.radius (ind a):=by dsimp only [hi]; linarith
  obtain ⟨q,hr,hindex,houter,hchart,hL,hell,hball⟩:=
    d.Zx6 ind cmp lo hi hlo hmid hhi (lt_min hpt hphaseBound)
  let copy:=fun (k:Fin N) (b:d.B.centers × Fin 3)=>finProdFinEquiv (k,e.symm b)
  have hcopy (k:Fin N) (b:d.B.centers × Fin 3):
      (copy k b).divNat=k∧e (copy k b).modNat=b:=by
    have hh:=Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k,e.symm b))
    exact ⟨hh.1,by rw [hh.2,e.apply_symm_apply]⟩
  have hcopy' (a:Fin (N*m)):copy a.divNat (e a.modNat)=a:=by
    simp only [copy,e.symm_apply_apply]
    exact finProdFinEquiv.apply_symm_apply a
  let rr:=fun (k:Fin N) (b:d.B.centers × Fin 3)=>q.radius (copy k b)
  let ell:=d.zp2 e q
  let psi:=d.znQ e q
  have hrr (k:Fin N) (b:d.B.centers × Fin 3):
      d.radius b.1-delta < rr k b∧rr k b < d.radius b.1-delta/2:=by
    have hh:=hr (copy k b)
    simpa only [lo,hi,ind,(hcopy k b).2,rr] using hh
  have hpsi (k:Fin N):=hweights (rr k) (hrr k)
  have hrsmall (k:Fin N) (b:d.B.centers × Fin 3):(rr k b)^2 < (d.radius b.1)^2:=by
    have hh:=hrr k b
    have hp:=(hpsi k).1 b
    have hR:=d.radius_pos b.1
    nlinarith
  have hnorm (a:Fin (N*m)):‖q.linearPart a‖ ≤ ‖(d.P (ind a)).ξ‖+1:=
    (d.parameters (ind a) (cmp a) (q.linearPart a) (hball a)).2
  refine ⟨q,hindex,houter,hchart,hL,hnorm,
    (fun a=>(hell a).trans_le (min_le_right _ _)),
    (fun k=>(hpsi k).2.2.2.2.2),
    (fun k b p=>((hpsi k).2.2.2.2.1 b p).trans_le (min_le_right _ _)),?_⟩
  intro G hG hGF
  have hnon (k:Fin N) (b:d.B.centers × Fin 3) (p:M):0≤ psi k b p:=
    (zOR (b.1:M) (d.B.weight b.1)
      (d.weight_nonneg b.1) (hrsmall k b).le p).1
  have hsupp (k:Fin N) (b:d.B.centers × Fin 3):
      tsupport (psi k b) ⊆ tsupport (d.B.weight b.1):=by
    apply closure_mono
    intro p hp
    change psi k b p≠ 0 at hp
    change d.B.weight b.1 p≠ 0
    intro hz
    exact hp (by simp only [psi,znQ,zd5,hz,zero_mul])
  have hell' (k:Fin N) (i:d.B.centers) (j:Fin 3):
      ‖ell k i j-(d.P i).ξ j‖ < pt:=by
    have hh:=(hell (copy k (i,j))).trans_le (min_le_left _ _)
    simpa only [ind,cmp,(hcopy k (i,j)).2,ell,zp2] using hh
  choose fc hphase hamp hnonamp hposamp hsamp using fun k:Fin N=>
    hcorrect (ell k) (psi k) (hell' k) (hpsi k).2.1 (hnon k) (hsupp k)
      (fun b p=>((hpsi k).2.2.2.2.1 b p).trans_le (min_le_left _ _)) G hG
      (fun i=>(hGF i).mono_const (min_le_left _ _))
  let f:=fun k=>(fc k).reindex e
  have hphase' (a:Fin (N*m)):(f a.divNat).phase a.modNat=q.zzm a:=by
    change (fc a.divNat).phase (e a.modNat)=_
    rw [hphase a.divNat]
    change d.B.zdQ (e a.modNat).1
      (ell a.divNat (e a.modNat).1 (e a.modNat).2) (d.L (e a.modNat).1)=_
    rw [show ell a.divNat (e a.modNat).1 (e a.modNat).2=q.linearPart a from by
      change q.linearPart (copy a.divNat (e a.modNat))=q.linearPart a
      rw [hcopy' a]]
    simp only [zje.zzm,hindex a,hL a,ind]
  have hpositive (a:Fin (N*m)) (p:M):
      0 < (f a.divNat).amplitude a.modNat p↔
        p∈ zcf ((q.curves a).index:M) (q.radius a):=by
    change 0 < (fc a.divNat).amplitude (e a.modNat) p↔_
    rw [hposamp a.divNat (e a.modNat) p]
    have hh:=(hpsi a.divNat).2.2.1 (e a.modNat) p
    change 0 < psi a.divNat (e a.modNat) p↔_ at hh
    simpa only [rr,hcopy' a,hindex a,ind] using hh
  obtain ⟨D,hD⟩:=q.ZYb f hN
    (fun k a p=>hnonamp k (e a) p) hpositive hphase' d.outer
  refine ⟨f,D,?_,?_,hD⟩
  · intro k a
    change (fc k).amplitude (e a)=_
    exact congrFun (hamp k) (e a)
  · intro k a
    change (fc k).phase (e a)=_
    exact congrFun (hphase k) (e a)
end zdA
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance Xdo:NormedAddCommGroup TF:=inferInstance
local instance Xdp:NormedSpace ℝ TF:=inferInstance
local instance Xdl:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance Xdn:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
local instance Xdi:NormedAddCommGroup
    (JP.Base→L[ℝ] TF→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ
    (JP.Base→L[ℝ] TF→L[ℝ] ℝ):=inferInstance
local instance:NormedAddCommGroup
    ((TF→L[ℝ] ℝ) × (JP.Base→L[ℝ] TF→L[ℝ] ℝ)):=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xdk: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xdr (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zjl (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) (a:B.centers × Fin 3) (y:JP.Base):TF→L[ℝ] ℝ:=
  B.zmz P i a ((chart (i:M)).symm y)
omit [CompactSpace M] in
lemma ZnU
    (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) (a:B.centers × Fin 3) {p:M}
    (hi:p∈ (chart (i:M)).source) (ha:p∈ (chart (a.1:M)).source)
    (hQ:ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p)):
    ContMDiffAt pM 𝓘(ℝ,TF→L[ℝ] ℝ) ∞ (B.zmz P i a) p:=by
  have hq:=hQ.contMDiffAt.comp p
    ((chart_smooth (a.1:M) p ha).contMDiffAt ((chart (a.1:M)).open_source.mem_nhds ha))
  have hT:=(contMDiffOn_coordChangeL (IB:=pM) (n:= ∞)
    (B.zap i) (B.zap a.1)).contMDiffAt
    ((B.zap i).open_baseSet.inter (B.zap a.1).open_baseSet |>.mem_nhds
      ⟨B.zb1 i hi,B.zb1 a.1 ha⟩)
  have hconst:ContMDiffAt pM 𝓘(ℝ,TF→L[ℝ] zae.Tensor) ∞
      (fun _:M=>zdx) p:=contMDiffAt_const
  apply (hq.clm_comp (hconst.clm_comp hT)).congr_of_eventuallyEq
  filter_upwards [((chart (i:M)).open_source.inter (chart (a.1:M)).open_source).mem_nhds
    ⟨hi,ha⟩] with q hq
  exact B.zIZ P i a hq.1 hq.2
omit [CompactSpace M] in
lemma zIY
    (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) (a:B.centers × Fin 3) {p:M}
    (hi:p∈ (chart (i:M)).source) (ha:p∈ (chart (a.1:M)).source)
    (hQ:ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p)):
    ContDiffAt ℝ ∞ (B.zjl P i a) (chart (i:M) p):=by
  have hx:=(chart (i:M)).map_source hi
  have hsym:=((zd1 (i:M)) _ hx).contMDiffAt
    ((chart (i:M)).open_target.mem_nhds hx)
  have hout:ContMDiffAt pM 𝓘(ℝ,TF→L[ℝ] ℝ) ∞
      (B.zmz P i a) ((chart (i:M)).symm (chart (i:M) p)):=by
    rw [(chart (i:M)).left_inv hi]
    exact B.ZnU P i a hi ha hQ
  have h:=hout.comp (chart (i:M) p) hsym
  exact h.contDiffAt
 theorem coefficientFrameRead_C1_bound
    (P:B.centers→ JP.Base→ zai.zaT)
    (hQ: ∀ (a:B.centers × Fin 3) p,p∈ tsupport (B.weight a.1)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p)):
    ∃ D:ℝ,1≤ D∧ ∀ i a p,
      p∈ tsupport (B.weight i)→ p∈ tsupport (B.weight a.1)→
      ‖B.zjl P i a (chart (i:M) p)‖ ≤ D∧
      ‖fderiv ℝ (B.zjl P i a) (chart (i:M) p)‖ ≤ D:=by
  have hb (i:B.centers) (a:B.centers × Fin 3): ∃ D:ℝ,1≤ D∧
      ∀ p∈ tsupport (B.weight i) ∩ tsupport (B.weight a.1),
        ‖B.zjl P i a (chart (i:M) p)‖ ≤ D∧
        ‖fderiv ℝ (B.zjl P i a) (chart (i:M) p)‖ ≤ D:=by
    let K:=(chart (i:M)) '' (tsupport (B.weight i) ∩ tsupport (B.weight a.1))
    have hK:IsCompact K:=((isClosed_tsupport (B.weight i)).inter
      (isClosed_tsupport (B.weight a.1))).isCompact.image_of_continuousOn
        ((chart (i:M)).continuousOn.mono (fun _ hp=>B.weight_support i hp.1))
    have hc:ContinuousOn (fun y=>(B.zjl P i a y,
        fderiv ℝ (B.zjl P i a) y)) K:=by
      rintro y ⟨p,hp,rfl⟩
      have hs:=B.zIY P i a (B.weight_support i hp.1)
        (B.weight_support a.1 hp.2) (hQ a p hp.2)
      exact (hs.continuousAt.prodMk (hs.continuousAt_fderiv (by simp))).continuousWithinAt
    obtain ⟨D,hD⟩:=hK.exists_bound_of_continuousOn hc
    refine ⟨max 1 D,le_max_left _ _,?_⟩
    intro p hp
    have hh:=(hD _ ⟨p,hp,rfl⟩).trans (le_max_right 1 D)
    exact ⟨(norm_fst_le _).trans hh,(norm_snd_le _).trans hh⟩
  choose D hD hb using fun k:B.centers × (B.centers × Fin 3)=>hb k.1 k.2
  refine ⟨1+∑ k,D k,?_,?_⟩
  · have:=Finset.sum_nonneg (s:=Finset.univ) (fun k _=>zero_le_one.trans (hD k))
    linarith
  · intro i a p hi ha
    have hle:D (i,a)≤ 1+∑ k,D k:=by
      have:=Finset.single_le_sum (fun k _=>zero_le_one.trans (hD k)) (Finset.mem_univ (i,a))
      linarith
    exact ⟨((hb (i,a) p ⟨hi,ha⟩).1).trans hle,((hb (i,a) p ⟨hi,ha⟩).2).trans hle⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma Zr7 {D:ℝ} (hD:0≤ D):
    ∃ E:ℝ,1≤ E∧ ∀ F:M→ V,ContMDiff pM 𝓘(ℝ,V) ∞ F→
      B.WB 1 1 D F→ ∀ i p,p∈ tsupport (B.weight i)→
        ‖F p‖ ≤ E∧‖fderiv ℝ (F ∘ (chart (i:M)).symm) (chart (i:M) p)‖ ≤ E:=by
  classical
  choose R hR hread using fun i:B.centers=>B.zrb (V:=V) i 1
  let E:=1+(∑ i,R i)*D
  have hsum:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>hR i)
  have hE:1≤ E:=by
    dsimp only [E]
    linarith [mul_nonneg hsum hD]
  refine ⟨E,hE,?_⟩
  intro F hF hb i p hp
  have h:=hread i F 1 D zero_lt_one le_rfl hD hF hb
  have hi:R i*D≤ E:=by
    have hh:=mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _=>hR j) (Finset.mem_univ i)) hD
    dsimp only [E]
    linarith
  have hv:=(h.norm_le (mem_univ (chart (i:M) p))).trans hi
  rw [B.zB2 i F ⟨p,hp,rfl⟩,
    (chart (i:M)).left_inv (B.weight_support i hp)] at hv
  refine ⟨hv,?_⟩
  have hd:=h.zgn zero_lt_one le_rfl (mem_univ (chart (i:M) p))
  simp only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] at hd
  rw [B.zHE i hF ⟨p,hp,rfl⟩] at hd
  exact hd.trans hi
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma zp0 (phi:M→ ℝ) (hphi:ContMDiff pM 𝓘(ℝ) ∞ phi)
    (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source):
    B.ze5 i p (mfderiv pM 𝓘(ℝ) phi p)=
      (fderiv ℝ (phi ∘ (chart (i:M)).symm) (chart (i:M) p)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap:=by
  let f:=phi ∘ (chart (i:M)).symm
  have hf:ContDiffOn ℝ ∞ f (chart (i:M)).target:=
    (hphi.comp_contMDiffOn (zd1 (i:M))).contDiffOn
  have hx:=(chart (i:M)).map_source hp
  have hfa:=hf.contDiffAt ((chart (i:M)).open_target.mem_nhds hx)
  have hc:=((chart_smooth (i:M)) p hp).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hp)
  have he:phi=ᶠ[𝓝 p] (f ∘ chart (i:M)):=by
    filter_upwards [(chart (i:M)).open_source.mem_nhds hp] with q hq
    exact congrArg phi ((chart (i:M)).left_inv hq).symm
  have hd:=he.mfderiv_eq (I:=pM) (I':=𝓘(ℝ))
  erw [mfderiv_comp p (hfa.contMDiffAt.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,B.zZd i hp] at hd
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  apply ContinuousLinearMap.ext
  intro v
  change (mfderiv pM 𝓘(ℝ) phi p)
    ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p v)=_
  rw [hd]
  change fderiv ℝ f (chart (i:M) p)
      ((EuclideanSpace.equiv (Fin 2) ℝ)
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p
          ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p v)))=_
  rw [(trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt_symmL ht]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
variable {P X V:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma Zpj {A:Set P} {K:Set X} (hA:IsCompact A) (hK:IsCompact K)
    {F:P × X→ V} (hF: ∀ z∈ A ×ˢ K,ContDiffAt ℝ ∞ F z):
    ∃ D:ℝ,1≤ D∧ ∀ a∈ A,∀ x∈ K,
      ‖F (a,x)‖ ≤ D∧‖fderiv ℝ (fun y=>F (a,y)) x‖ ≤ D:=by
  have hc:ContinuousOn (fun z=>(F z,fderiv ℝ F z)) (A ×ˢ K):=by
    intro z hz
    exact ((hF z hz).continuousAt.prodMk ((hF z hz).continuousAt_fderiv (by simp))).continuousWithinAt
  obtain ⟨C,hC⟩:=(hA.prod hK).exists_bound_of_continuousOn hc
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro a ha x hx
  have hb:=(hC (a,x) ⟨ha,hx⟩).trans (le_max_right 1 C)
  have hv:=(norm_fst_le (F (a,x),fderiv ℝ F (a,x))).trans hb
  have hd:=(norm_snd_le (F (a,x),fderiv ℝ F (a,x))).trans hb
  refine ⟨hv,?_⟩
  have hpair:HasFDerivAt (fun y:X=>(a,y)) (ContinuousLinearMap.inr ℝ P X) x:=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  have he:=((hF (a,x) ⟨ha,hx⟩).differentiableAt (by simp)).hasFDerivAt.comp x hpair
  change ‖fderiv ℝ (F ∘ Prod.mk a) x‖ ≤ max 1 C
  rw [he.fderiv]
  calc
    _≤ ‖fderiv ℝ F (a,x)‖*‖ContinuousLinearMap.inr ℝ P X‖ :=ContinuousLinearMap.opNorm_comp_le _ _
    _≤ ‖fderiv ℝ F (a,x)‖*1:=mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_inr_le_one ℝ P X) (norm_nonneg _)
    _≤ max 1 C:=by simpa only [mul_one] using hd
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zeP (i:B.centers) (phi:M→ ℝ) (y:JP.Base):Plane→L[ℝ] ℝ:=
  (fderiv ℝ (phi ∘ (chart (i:M)).symm) y).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
omit [CompactSpace M] [T2Space M] in
lemma zxf (i:B.centers) (phi:M→ ℝ)
    (hphi:ContMDiff pM 𝓘(ℝ) ∞ phi):
    ContDiffOn ℝ ∞ (B.zeP i phi) (chart (i:M)).target:=by
  have h:=(hphi.comp_contMDiffOn (zd1 (i:M))).contDiffOn
  exact (h.fderiv_of_isOpen (chart (i:M)).open_target (m:= ∞) (by simp)).clm_comp contDiffOn_const
public def zCW (i j:B.centers) (L:ℝ) (z:Base × JP.Base):Plane→L[ℝ] ℝ:=
  B.zeP j (B.zdQ i 0 L) z.2+
    z.1.1 • B.zeP j (B.zdQ i (1,0) 0) z.2+
    z.1.2 • B.zeP j (B.zdQ i (0,1) 0) z.2
omit [CompactSpace M] [T2Space M] in
lemma Znd (i j:B.centers) (L:ℝ):
    ContDiffOn ℝ ∞ (B.zCW i j L)
      (univ ×ˢ (chart (j:M)).target):=by
  have h0:=(B.zxf j _ (B.zkw i 0 L)).comp
    (contDiffOn_snd:ContDiffOn ℝ ∞ (fun z:Base × JP.Base=>z.2)
      (univ ×ˢ (chart (j:M)).target))
    (fun (_:Base × JP.Base) (hz:_∈ univ ×ˢ (chart (j:M)).target)=>hz.2)
  have h1:=(B.zxf j _ (B.zkw i (1,0) 0)).comp
    (contDiffOn_snd:ContDiffOn ℝ ∞ (fun z:Base × JP.Base=>z.2)
      (univ ×ˢ (chart (j:M)).target))
    (fun (_:Base × JP.Base) (hz:_∈ univ ×ˢ (chart (j:M)).target)=>hz.2)
  have h2:=(B.zxf j _ (B.zkw i (0,1) 0)).comp
    (contDiffOn_snd:ContDiffOn ℝ ∞ (fun z:Base × JP.Base=>z.2)
      (univ ×ˢ (chart (j:M)).target))
    (fun (_:Base × JP.Base) (hz:_∈ univ ×ˢ (chart (j:M)).target)=>hz.2)
  have he1:ContDiff ℝ ∞ (fun z:Base × JP.Base=>z.1.1):=contDiff_fst.fst
  have he2:ContDiff ℝ ∞ (fun z:Base × JP.Base=>z.1.2):=contDiff_fst.snd
  exact (h0.add (he1.contDiffOn.smul h1)).add (he2.contDiffOn.smul h2)
omit [CompactSpace M] [T2Space M] in
lemma Znc (i j:B.centers) (ell:Base) (L:ℝ)
    {y:JP.Base} (hy:y∈ (chart (j:M)).target):
    B.zeP j (B.zdQ i ell L) y=B.zCW i j L (ell,y):=by
  let p:=(chart (j:M)).symm y
  have hp:p∈ (chart (j:M)).source:=(chart (j:M)).map_target hy
  have hpy:chart (j:M) p=y:=(chart (j:M)).right_inv hy
  have h:=B.zSp i ell 0 L p
  have hh:=congrArg (fun v:Plane→L[ℝ] ℝ=>B.ze5 j p v) h
  unfold ze5 at hh
  erw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp] at hh
  change B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i ell L) p)-
      B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i 0 L) p)=
    (ell.1-0) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (1,0) 0) p)+
    (ell.2-0) • B.ze5 j p (mfderiv pM 𝓘(ℝ) (B.zdQ i (0,1) 0) p) at hh
  rw [B.zp0 _ (B.zkw i ell L) j hp,
    B.zp0 _ (B.zkw i 0 L) j hp,
    B.zp0 _ (B.zkw i (1,0) 0) j hp,
    B.zp0 _ (B.zkw i (0,1) 0) j hp,hpy] at hh
  change B.zeP j (B.zdQ i ell L) y-
      B.zeP j (B.zdQ i 0 L) y=
    (ell.1-0) • B.zeP j (B.zdQ i (1,0) 0) y+
    (ell.2-0) • B.zeP j (B.zdQ i (0,1) 0) y at hh
  simp only [sub_zero] at hh
  have hh':=congrArg (fun v=>v+B.zeP j (B.zdQ i 0 L) y) hh
  rw [sub_add_cancel] at hh'
  rw [hh']
  unfold zCW
  abel
omit [T2Space M] in
lemma ZnB (i j:B.centers) (L:ℝ)
    {P:Set Base} (hP:IsCompact P):
    ∃ D:ℝ,1≤ D∧ ∀ ell∈ P,∀ y∈ (B.zan j:Set JP.Base),
      ‖B.zeP j (B.zdQ i ell L) y‖ ≤ D∧
      ‖fderiv ℝ (B.zeP j (B.zdQ i ell L)) y‖ ≤ D:=by
  have hK:=(B.zan j).isCompact
  have hsub:(B.zan j:Set JP.Base) ⊆ (chart (j:M)).target:=by
    rintro y ⟨p,hp,rfl⟩
    exact (chart (j:M)).map_source (B.weight_support j hp)
  have hj:=B.Znd i j L
  obtain ⟨D,hD,hbound⟩:=Zpj hP hK
    (fun z hz=>hj.contDiffAt ((isOpen_univ.prod (chart (j:M)).open_target).mem_nhds
      ⟨mem_univ _,hsub hz.2⟩))
  refine ⟨D,hD,?_⟩
  intro ell hell y hy
  have he:B.zeP j (B.zdQ i ell L)=ᶠ[𝓝 y]
      (fun x=>B.zCW i j L (ell,x)):=by
    filter_upwards [(chart (j:M)).open_target.mem_nhds (hsub hy)] with x hx
    exact B.Znc i j ell L hx
  rw [he.self_of_nhds,he.fderiv_eq]
  exact hbound ell hell y hy
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma ZbT: ∃ D:ℝ,1≤ D∧
    ∀ ell:d.B.centers→ Fin 3→ SM.Base,
      (∀ i j,‖ell i j-(d.P i).ξ j‖ ≤ 1)→
      ∀ (i:d.B.centers) (a:d.B.centers × Fin 3) p,
      p∈ tsupport (d.B.weight i)→
        ‖d.B.zeP i (d.ziS ell a) (chart (i:M) p)‖ ≤ D∧
        ‖fderiv ℝ (d.B.zeP i (d.ziS ell a)) (chart (i:M) p)‖ ≤ D:=by
  classical
  choose D hD hbound using fun k:d.B.centers × (d.B.centers × Fin 3)=>
    d.B.ZnB k.2.1 k.1 (d.L k.2.1)
      (isCompact_closedBall ((d.P k.2.1).ξ k.2.2) 1)
  let E:=1+∑ k,D k
  have hsum:=Finset.sum_nonneg (s:=Finset.univ) (fun k _=>zero_le_one.trans (hD k))
  refine ⟨E,by dsimp only [E]; linarith,?_⟩
  intro ell hell i a p hp
  have he:ell a.1 a.2∈ Metric.closedBall ((d.P a.1).ξ a.2) 1:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hell a.1 a.2
  have h:=hbound (i,a) (ell a.1 a.2) he (chart (i:M) p) ⟨p,hp,rfl⟩
  have hle:D (i,a)≤ E:=by
    have hh:=Finset.single_le_sum (fun k _=>zero_le_one.trans (hD k)) (Finset.mem_univ (i,a))
    dsimp only [E]; linarith
  exact ⟨h.1.trans hle,h.2.trans hle⟩
end zdA
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Xq6:NormedAddCommGroup TF:=inferInstance
local instance Xq7:NormedSpace ℝ TF:=inferInstance
local instance:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma ZnY: ∃ k:ℝ,0 < k∧
    ∀ (a:d.B.centers × Fin 3) p,p∈ tsupport (d.B.weight a.1)→
      k≤ d.B.zfw d.basis a p (gref.inner p):=by
  have hlocal (a:d.B.centers × Fin 3): ∃ k:ℝ,0 < k∧
      ∀ y∈ (d.B.zan a.1:Set JP.Base),
        k≤ d.zro a.1 a.2 y (d.zrp a.1 y):=by
    apply (d.B.zan a.1).isCompact.exists_forall_le'
    · exact (d.zRW a.1 a.2).continuousOn.clm_apply
        (d.zII a.1).continuous.continuousOn
    · exact fun y hy=>d.zRV a.1 a.2 hy
  choose k hk hb using hlocal
  obtain ⟨K,hK,hle⟩:=zww hk
  refine ⟨K,hK,?_⟩
  intro a p hp
  have h:=hb a (chart (a.1:M) p) ⟨p,hp,rfl⟩
  change k a≤ (d.basis a.1 (chart (a.1:M) p)).Q a.2
    (zdx (zaU (d.B.zbw a.1 gref.inner (chart (a.1:M) p)))) at h
  rw [zzB,d.B.zpu a.1 gref.inner hp] at h
  exact (hle a).trans h
end zdA
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Zke:NormedAddCommGroup TF:=inferInstance
local instance ZZP:NormedSpace ℝ TF:=inferInstance
local instance ZZN:CompleteSpace TF:=inferInstance
local instance ZZL:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance ZZO:AddCommGroup TF:=Zke.toAddCommGroup
variable {ι:Type*} [Fintype ι]
public abbrev zdv (ι:Type*):=ziC ι × TF
public def zqF (z:zdv ι):TF→L[ℝ] TF:=
  (zeB z.1).inverse
public def zkV (i:ι) (z:zdv ι):ℝ:=
  z.1.1.1 i (zqF z z.2)
public def zhU (i:ι) (z:zdv ι):ℝ:=
  z.1.1.2 i * Real.sqrt (zkV i z)
lemma Zdi {z:zdv ι}
    (hz:(zeB z.1).IsInvertible):
    ContDiffAt ℝ ∞ zqF z:=
  hz.contDiffAt_map_inverse.comp z
    (zA0.contDiffAt.comp z contDiffAt_fst)
lemma ZLD (i:ι) {z:zdv ι}
    (hz:(zeB z.1).IsInvertible):
    ContDiffAt ℝ ∞ (zkV i) z:=by
  have hq:ContDiff ℝ ∞ (fun w:zdv ι=>w.1.1.1 i):=by
    exact (contDiff_apply ℝ (TF→L[ℝ] ℝ) i).comp
      (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
  exact hq.contDiffAt.clm_apply
    ((Zdi hz).clm_apply contDiffAt_snd)
lemma Zdh (i:ι) {z:zdv ι}
    (hz:(zeB z.1).IsInvertible)
    (hp:0 < zkV i z):
    ContDiffAt ℝ ∞ (zhU i) z:=by
  have hw:ContDiff ℝ ∞ (fun w:zdv ι=>w.1.1.2 i):=by
    exact (contDiff_apply ℝ ℝ i).comp
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
  exact hw.contDiffAt.mul ((Real.contDiffAt_sqrt hp.ne').comp z
    (ZLD i hz))
private def zjw (i:ι) (z:zdv ι):=
  (zqF z,
    (fderiv ℝ zqF z,
      (zhU i z,fderiv ℝ (zhU i) z)))
private lemma ZbC (i:ι) {z:zdv ι}
    (hz:(zeB z.1).IsInvertible)
    (hp:0 < zkV i z):
    ContinuousAt (zjw i) z:=by
  have hi:=Zdi hz
  have ha:=Zdh i hz hp
  exact hi.continuousAt.prodMk
    ((hi.continuousAt_fderiv (by simp)).prodMk
      (ha.continuousAt.prodMk (ha.continuousAt_fderiv (by simp))))
lemma Zpv (i:ι) {K:Set (zdv ι)}
    (hK:IsCompact K)
    (hgood: ∀ z∈ K,(zeB z.1).IsInvertible∧
      0 < zkV i z):
    ∃ eps C:ℝ,0 < eps∧1≤ C∧
      ∀ z∈ K,∀ z':zdv ι,‖z'-z‖ < eps→
        (zeB z'.1).IsInvertible∧
        0 < zkV i z'∧
        ‖zqF z'‖ ≤ C∧
        ‖fderiv ℝ zqF z'‖ ≤ C∧
        |zhU i z'| ≤ C∧
        ‖fderiv ℝ (zhU i) z'‖ ≤ C:=by
  have hc:ContinuousOn (zjw i) K:=fun z hz=>
    (ZbC i (hgood z hz).1 (hgood z hz).2).continuousWithinAt
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn (f:=zjw i) hc
  let C:ℝ:=max 1 (B+1)
  let O:Set (zdv ι):={z |
    (zeB z.1).IsInvertible∧
    0 < zkV i z∧‖zjw i z‖ < C}
  have hO:IsOpen O:=by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hg: ∀ᶠ w in 𝓝 z,
        (zeB w.1).IsInvertible∧
          0 < zkV i w:=
      (zY8 i).eventually_mem ⟨hz.1,hz.2.1⟩
    have hnorm:ContinuousAt (fun w=>‖zjw i w‖) z:=
      ContinuousAt.norm (f:=zjw i)
        (ZbC i hz.1 hz.2.1)
    have hn: ∀ᶠ w in 𝓝 z,‖zjw i w‖ < C:=
      hnorm.eventually (gt_mem_nhds hz.2.2)
    exact (hg.and hn).mono (fun _ h=>⟨h.1.1,h.1.2,h.2⟩)
  have hKO:K ⊆ O:=by
    intro z hz
    refine ⟨(hgood z hz).1,(hgood z hz).2,?_⟩
    exact (hB z hz).trans_lt ((lt_add_one B).trans_le (le_max_right _ _))
  obtain ⟨eps,heps,hnear⟩:=hK.exists_thickening_subset_open hO hKO
  refine ⟨eps,C,heps,le_max_left _ _,?_⟩
  intro z hz z' hdist
  have hmem:z'∈ O:=hnear (Metric.mem_thickening_iff.mpr
    ⟨z,hz,by simpa only [dist_eq_norm] using hdist⟩)
  have hb:‖zjw i z'‖ ≤ C:=hmem.2.2.le
  have hinv:=(norm_fst_le (zjw i z')).trans hb
  have hder:=(norm_fst_le (zjw i z').2).trans
    ((norm_snd_le (zjw i z')).trans hb)
  have ha:=(norm_fst_le (zjw i z').2.2).trans
    ((norm_snd_le (zjw i z').2).trans
      ((norm_snd_le (zjw i z')).trans hb))
  have had:=(norm_snd_le (zjw i z').2.2).trans
    ((norm_snd_le (zjw i z').2).trans
      ((norm_snd_le (zjw i z')).trans hb))
  change ‖zhU i z'‖ ≤ C at ha
  exact ⟨hmem.1,hmem.2.1,hinv,hder,by simpa only [Real.norm_eq_abs] using ha,had⟩
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Xfj:NormedAddCommGroup TF:=inferInstance
local instance Xfk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xfh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zjz
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (u: ∀ p:M,CT p) (i:B.centers)
    (S:Set (B.centers × Fin 3)) (y:JP.Base):
    zdv (B.centers × Fin 3):=by
  classical
  exact (((fun a=>if a∈ S then B.zjl P i a y else 0,
    fun a=>psi a ((chart (i:M)).symm y)),
    fun a=>if a∈ S then B.zeP i (phi a) y else 0),
    (B.zap i).continuousLinearMapAt ℝ ((chart (i:M)).symm y)
      (u ((chart (i:M)).symm y)))
omit [CompactSpace M] in
lemma Zdd
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (u: ∀ p:M,CT p) (i:B.centers)
    (S:Set (B.centers × Fin 3)) {p:M} (hp:p∈ (chart (i:M)).source)
    (hz: ∀ a ∉ S,psi a p=0):
    zeB (B.zjz P psi phi u i S (chart (i:M) p)).1=
      B.zlE i p (B.zhT P psi phi p):=by
  classical
  rw [B.zNH P psi phi i hp,
    zJi _ _ _ (fun _=>0) S hz]
  unfold zjz zeB
  rw [(chart (i:M)).left_inv hp]
  simp only [zjl,(chart (i:M)).left_inv hp]
  congr 1
  funext a
  split_ifs with ha
  · exact (B.zp0 (phi a) (hphi a) i hp).symm
  · rfl
omit [CompactSpace M] in
lemma ZnT
    (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) (a:B.centers × Fin 3) {p:M}
    (hp:p∈ (chart (i:M)).source)
    (T:CT p→L[ℝ] CT p) (H:CT p):
    B.zmz P i a p
      ((B.zlE i p T).inverse ((B.zap i).continuousLinearMapAt ℝ p H))=
      B.zfw P a p (T.inverse H):=by
  rw [B.Zhy i hp T H]
  change B.zfw P a p
    ((B.zap i).symmL ℝ p ((B.zap i).continuousLinearMapAt ℝ p (T.inverse H)))=_
  erw [(B.zap i).symmL_continuousLinearMapAt (B.zb1 i hp)]
omit [CompactSpace M] in
lemma ZLo
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (u: ∀ p:M,CT p) (i:B.centers)
    (S:Set (B.centers × Fin 3)) (a:B.centers × Fin 3) (ha:a∈ S)
    {p:M} (hp:p∈ (chart (i:M)).source) (hz: ∀ b ∉ S,psi b p=0):
    zhU a (B.zjz P psi phi u i S (chart (i:M) p))=
      B.zhs P psi phi u a p:=by
  classical
  unfold zhU zkV zqF
  rw [B.Zdd P psi phi hphi u i S hp hz]
  change psi a ((chart (i:M)).symm (chart (i:M) p)) *
    Real.sqrt ((if a∈ S then B.zjl P i a (chart (i:M) p) else 0)
      ((B.zlE i p (B.zhT P psi phi p)).inverse
        ((B.zap i).continuousLinearMapAt ℝ ((chart (i:M)).symm (chart (i:M) p))
          (u ((chart (i:M)).symm (chart (i:M) p))))))=_
  rw [if_pos ha,(chart (i:M)).left_inv hp]
  unfold zjl
  rw [(chart (i:M)).left_inv hp,B.ZnT P i a hp]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance XB0:NormedAddCommGroup TF:=inferInstance
local instance XB1:NormedSpace ℝ TF:=inferInstance
local instance XBX:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XBW: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
public def znL (i:d.B.centers) (p:M):zdv (d.B.centers × Fin 3):=
  d.B.zjz d.basis (fun a=>d.B.weight a.1) d.zoZ gref.inner i
    {a | p∈ tsupport (d.B.weight a.1)} (chart (i:M) p)
omit [CompactSpace M] in
lemma Zr0 (i:d.B.centers) {p:M}
    (hp:p∈ tsupport (d.B.weight i)):
    zeB (d.znL i p).1=ContinuousLinearMap.id ℝ TF:=by
  classical
  unfold znL
  rw [d.B.Zdd d.basis (fun a=>d.B.weight a.1) d.zoZ
    (fun a=>d.B.ztS d.zuj
      (fun _ _=>zai.zku _ _ _) a)
    gref.inner i {a | p∈ tsupport (d.B.weight a.1)} (d.B.weight_support i hp)
    (fun a ha=>image_eq_zero_of_notMem_tsupport ha),d.Zbi]
  apply ContinuousLinearMap.ext
  intro H
  change (d.B.zap i).continuousLinearMapAt ℝ p ((d.B.zap i).symmL ℝ p H)=H
  exact (d.B.zap i).continuousLinearMapAt_symmL (R:=ℝ)
    (d.B.zb1 i (d.B.weight_support i hp)) H
omit [CompactSpace M] [T2Space M] in
lemma ZrZ (i:d.B.centers) (a:d.B.centers × Fin 3)
    {p:M} (hi:p∈ tsupport (d.B.weight i)) (ha:p∈ tsupport (d.B.weight a.1)):
    (d.znL i p).1.1.1 a (d.znL i p).2=
      d.B.zfw d.basis a p (gref.inner p):=by
  classical
  unfold znL SmoothingAtlas.zjz
  simp only [Set.mem_ofPred_eq,if_pos ha]
  unfold SmoothingAtlas.zjl SmoothingAtlas.zmz
  rw [(chart (i:M)).left_inv (d.B.weight_support i hi)]
  change d.B.zfw d.basis a p
    ((d.B.zap i).symmL ℝ p ((d.B.zap i).continuousLinearMapAt ℝ p (gref.inner p)))=_
  erw [(d.B.zap i).symmL_continuousLinearMapAt (d.B.zb1 i (d.B.weight_support i hi))]
lemma ZrY: ∃ D:ℝ,1≤ D∧ ∀ i p,
    p∈ tsupport (d.B.weight i)→ ‖d.znL i p‖ ≤ D:=by
  classical
  obtain ⟨Dq,hDq,hq⟩:=d.B.coefficientFrame_bound d.basis
    (fun a _p hp=>d.ztq a.1 hp a.2)
  choose Dv hDv hv using fun a=>d.B.covectorFrame_bound (d.zoZ a)
    (d.B.ztS d.zuj (fun _ _=>zai.zku _ _ _) a)
  choose H hH using fun i=>(d.B.zan i).isCompact.exists_bound_of_continuousOn
    (d.zII i).continuous.continuousOn
  let D:=1+Dq+(∑ a,Dv a)+(∑ i,|H i|)
  have hsumv:=Finset.sum_nonneg (s:=Finset.univ) (fun a _=>zero_le_one.trans (hDv a))
  have hsumH:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>abs_nonneg (H i))
  have hD:1≤ D:=by dsimp only [D]; linarith
  have hqD:Dq≤ D:=by dsimp only [D]; linarith
  have hvD (a:d.B.centers × Fin 3):Dv a≤ D:=by
    have hh:=Finset.single_le_sum (fun a _=>zero_le_one.trans (hDv a)) (Finset.mem_univ a)
    dsimp only [D]; linarith
  have hHD (i:d.B.centers):H i≤ D:=by
    have hh:=Finset.single_le_sum (fun i _=>abs_nonneg (H i)) (Finset.mem_univ i)
    have:=le_abs_self (H i)
    dsimp only [D]; linarith
  refine ⟨D,hD,?_⟩
  intro i p hp
  have hs:=d.B.weight_support i hp
  have hn:0≤ D:=zero_le_one.trans hD
  unfold znL SmoothingAtlas.zjz
  simp only [(chart (i:M)).left_inv hs]
  apply max_le
  · apply max_le
    · apply max_le
      · apply (pi_norm_le_iff_of_nonneg hn).mpr
        intro a
        change ‖if p∈ tsupport (d.B.weight a.1) then
          d.B.zjl d.basis i a (chart (i:M) p) else 0‖ ≤ D
        split_ifs with ha
        · change ‖d.B.zmz d.basis i a ((chart (i:M)).symm (chart (i:M) p))‖ ≤ D
          rw [(chart (i:M)).left_inv hs]
          exact (hq i a p hp ha).trans hqD
        · simpa only [norm_zero] using hn
      · apply (pi_norm_le_iff_of_nonneg hn).mpr
        intro a
        have hh:=Finset.single_le_sum (fun b _=>sq_nonneg (d.B.weight b p)) (Finset.mem_univ a.1)
        rw [d.B.partition p] at hh
        have hab: |d.B.weight a.1 p| ≤ 1:=by nlinarith [sq_abs (d.B.weight a.1 p),abs_nonneg (d.B.weight a.1 p)]
        exact (show ‖d.B.weight a.1 p‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hab).trans hD
    · apply (pi_norm_le_iff_of_nonneg hn).mpr
      intro a
      change ‖if p∈ tsupport (d.B.weight a.1) then
        d.B.zeP i (d.zoZ a) (chart (i:M) p) else 0‖ ≤ D
      split_ifs with ha
      · have he:=d.B.zp0 (d.zoZ a)
          (d.B.ztS d.zuj (fun _ _=>zai.zku _ _ _) a) i hs
        unfold SmoothingAtlas.zeP
        rw [← he]
        exact (hv a i p hp).trans (hvD a)
      · simpa only [norm_zero] using hn
  · change ‖(d.B.zap i).continuousLinearMapAt ℝ
      ((chart (i:M)).symm (chart (i:M) p))
      (gref.inner ((chart (i:M)).symm (chart (i:M) p)))‖ ≤ D
    rw [(chart (i:M)).left_inv hs,d.B.zHn i gref.inner gref.symm hp]
    exact (hH i (chart (i:M) p) ⟨p,hp,rfl⟩).trans (hHD i)
end zdA
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
local instance ZlP:NormedAddCommGroup TF:=inferInstance
local instance Xcb:NormedSpace ℝ TF:=inferInstance
local instance Xb9:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance Xca:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
local instance Xcc:AddCommGroup TF:=ZlP.toAddCommGroup
local instance:CompleteSpace TF:=inferInstance
local instance Xcl:FiniteDimensional ℝ TF:=inferInstance
local instance Xck:FiniteDimensional ℝ (TF→L[ℝ] ℝ):=inferInstance
local instance Xce:FiniteDimensional ℝ (Plane→L[ℝ] ℝ):=inferInstance
variable {ι:Type*} [Fintype ι]
local instance Xcj:FiniteDimensional ℝ (ι→ TF→L[ℝ] ℝ):=inferInstance
local instance Xcd:FiniteDimensional ℝ (ι→ Plane→L[ℝ] ℝ):=inferInstance
local instance Xcm:FiniteDimensional ℝ (ziC ι):=inferInstance
local instance Xcf:FiniteDimensional ℝ (zdv ι):=inferInstance
local instance Xch:ProperSpace (zdv ι):=
  FiniteDimensional.proper ℝ (zdv ι)
local instance:NormedAddCommGroup (zdv ι):=inferInstance
local instance Xci:NormedSpace ℝ (zdv ι):=inferInstance
public def zIr (i:ι) (D k:ℝ):Set (zdv ι):=
  {z | ‖z‖ ≤ D∧zeB z.1=ContinuousLinearMap.id ℝ TF∧
      k≤ z.1.1.1 i z.2}
lemma ZlQ (i:ι) (D k:ℝ):
    IsCompact (zIr i D k):=by
  have hq:Continuous (fun z:zdv ι=>z.1.1.1 i z.2):=by
    have h:Continuous (fun z:zdv ι=>z.1.1.1 i):=by fun_prop
    exact h.clm_apply continuous_snd
  have hclosed:IsClosed (zIr i D k):=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq (zA0.continuous.comp continuous_fst) continuous_const).inter
        (isClosed_le continuous_const hq))
  exact (isCompact_closedBall (0:zdv ι) D).of_isClosed_subset
    hclosed (fun z hz=>by simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1)
lemma ZlR (i:ι) (D:ℝ) {k:ℝ} (hk:0 < k)
    {z:zdv ι} (hz:z∈ zIr i D k):
    (zeB z.1).IsInvertible∧0 < zkV i z:=by
  change (zeB z.1).IsInvertible∧
    0 < z.1.1.1 i ((zeB z.1).inverse z.2)
  rw [hz.2.1,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply]
  exact ⟨⟨ContinuousLinearEquiv.refl ℝ TF,rfl⟩,hk.trans_le hz.2.2⟩
lemma ZlU (i:ι) (D:ℝ) {k:ℝ} (hk:0 < k):
    ∃ eps C:ℝ,0 < eps∧1≤ C∧
      ∀ z:zdv ι,‖z‖ ≤ D→
      zeB z.1=ContinuousLinearMap.id ℝ TF→
      k≤ z.1.1.1 i z.2→ ∀ z':zdv ι,‖z'-z‖ < eps→
        (zeB z'.1).IsInvertible∧
        0 < zkV i z'∧
        ‖zqF z'‖ ≤ C∧
        ‖fderiv ℝ zqF z'‖ ≤ C∧
        |zhU i z'| ≤ C∧
        ‖fderiv ℝ (zhU i) z'‖ ≤ C:=by
  obtain ⟨eps,C,heps,hC,hbound⟩:=Zpv i
    (ZlQ i D k)
    (fun _ hz=>ZlR i D hk hz)
  exact ⟨eps,C,heps,hC,fun z hn hi hp z' hd=>hbound z ⟨hn,hi,hp⟩ z' hd⟩
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance ZZQ:NormedAddCommGroup TF:=inferInstance
local instance ZZR:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma Zki: ∃ eps R:ℝ,0 < eps∧1≤ R∧
    ∀ i p,p∈ tsupport (d.B.weight i)→ ∀ a:d.B.centers × Fin 3,
      p∈ tsupport (d.B.weight a.1)→ ∀ z:zdv (d.B.centers × Fin 3),
      ‖z-d.znL i p‖ < eps→
        (zeB z.1).IsInvertible∧
        0 < zkV a z∧
        |zhU a z| ≤ R∧
        ‖fderiv ℝ (zhU a) z‖ ≤ R:=by
  classical
  obtain ⟨D,hD,hbound⟩:=d.ZrY
  obtain ⟨k,hk,hlower⟩:=d.ZnY
  choose eps R heps hR hnear using fun a:d.B.centers × Fin 3=>
    ZlU a D hk
  obtain ⟨eta,heta,hle⟩:=zww heps
  let Q:ℝ:=1+∑ a,R a
  have hsum:=Finset.sum_nonneg (s:=Finset.univ) (fun a _=>zero_le_one.trans (hR a))
  refine ⟨eta,Q,heta,by dsimp only [Q]; linarith,?_⟩
  intro i p hp a ha z hz
  have hcoeff:k≤ (d.znL i p).1.1.1 a (d.znL i p).2:=by
    rw [d.ZrZ i a hp ha]
    exact hlower a p ha
  obtain ⟨hi,hpos,_,_,hv,hd⟩:=hnear a (d.znL i p) (hbound i p hp)
    (d.Zr0 i hp) hcoeff z (hz.trans_le (hle a))
  have hRQ:R a≤ Q:=by
    have hh:=Finset.single_le_sum (fun b _=>zero_le_one.trans (hR b)) (Finset.mem_univ a)
    dsimp only [Q]; linarith
  exact ⟨hi,hpos,hv.trans hRQ,hd.trans hRQ⟩
end zdA
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Xfd:NormedAddCommGroup TF:=inferInstance
local instance Xfe:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xfb: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZLs
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi psi0 phi phi0:(B.centers × Fin 3)→ M→ ℝ)
    (u u0: ∀ p:M,CT p) (i:B.centers)
    (S:Set (B.centers × Fin 3)) {p:M} (hp:p∈ (chart (i:M)).source)
    {eps:ℝ} (heps:0 < eps)
    (hw: ∀ a,|psi a p-psi0 a p| < eps)
    (hv: ∀ a∈ S,‖B.zeP i (phi a) (chart (i:M) p)-
      B.zeP i (phi0 a) (chart (i:M) p)‖ < eps)
    (hH:‖(B.zap i).continuousLinearMapAt ℝ p (u p)-
      (B.zap i).continuousLinearMapAt ℝ p (u0 p)‖ < eps):
    ‖B.zjz P psi phi u i S (chart (i:M) p)-
      B.zjz P psi0 phi0 u0 i S (chart (i:M) p)‖ < eps:=by
  classical
  let q:=fun a=>if a∈ S then B.zjl P i a (chart (i:M) p) else 0
  let v:=fun a=>if a∈ S then B.zeP i (phi a) (chart (i:M) p) else 0
  let v0:=fun a=>if a∈ S then B.zeP i (phi0 a) (chart (i:M) p) else 0
  unfold zjz
  rw [(chart (i:M)).left_inv hp]
  change max (max (max ‖q-q‖ ‖(fun a=>psi a p)-(fun a=>psi0 a p)‖) ‖v-v0‖)
    ‖(B.zap i).continuousLinearMapAt ℝ p (u p)-
      (B.zap i).continuousLinearMapAt ℝ p (u0 p)‖ < eps
  rw [sub_self,norm_zero]
  refine max_lt (max_lt (max_lt heps ?_) ?_) hH
  · apply (pi_norm_lt_iff heps).mpr
    intro a
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using hw a
  · apply (pi_norm_lt_iff heps).mpr
    intro a
    dsimp only [v,v0,Pi.sub_apply]
    split_ifs with ha
    · exact hv a ha
    · simpa only [sub_self,norm_zero] using heps
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
local instance ZYG:NormedAddCommGroup TF:=inferInstance
local instance ZYH:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma ZjE {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F)):
    ∃ pt wt mt R:ℝ,0 < pt∧0 < wt∧0 < mt∧1≤ R∧
      ∀ (ell:d.B.centers→ Fin 3→ SM.Base) (psi:(d.B.centers × Fin 3)→ M→ ℝ),
      (∀ i j,‖ell i j-(d.P i).ξ j‖ < pt)→
      (∀ a p,|psi a p-d.B.weight a.1 p| < wt)→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 mt (G-F)→
      ∀ i p,p∈ tsupport (d.B.weight i)→ ∀ a:d.B.centers × Fin 3,
      p∈ tsupport (d.B.weight a.1)→
      let z:=d.B.zjz d.basis psi (d.ziS ell)
        (g.inner-zaA (r • G)) i {b | p∈ tsupport (d.B.weight b.1)} (chart (i:M) p)
      (zeB z.1).IsInvertible∧0 < zkV a z∧
        |zhU a z| ≤ R∧
        ‖fderiv ℝ (zhU a) z‖ ≤ R:=by
  obtain ⟨eps,R,heps,hR,hmargin⟩:=d.Zki
  obtain ⟨D,hD,hphase⟩:=d.B.zSo
  obtain ⟨mt,hmt,hmetric⟩:=d.Zak hF r href heps
  have hDp:0 < D+1:=by linarith
  refine ⟨eps/(D+1),eps,mt,R,div_pos heps hDp,heps,hmt,hR,?_⟩
  intro ell psi hell hw G hG hnear i p hp a ha
  apply hmargin i p hp a ha
  apply d.B.ZLs d.basis psi (fun b=>d.B.weight b.1)
    (d.ziS ell) d.zoZ (g.inner-zaA (r • G)) gref.inner i
    {b | p∈ tsupport (d.B.weight b.1)} (d.B.weight_support i hp) heps (fun b=>hw b p)
  · intro b _hb
    have hs:=d.B.weight_support i hp
    have he:=(d.B.zp0 (d.B.zdQ b.1 (ell b.1 b.2) (d.L b.1))
      (d.B.zkw _ _ _) i hs)
    have he0:=(d.B.zp0 (d.B.zdQ b.1 ((d.P b.1).ξ b.2) (d.L b.1))
      (d.B.zkw _ _ _) i hs)
    change ‖d.B.zeP i (d.B.zdQ b.1 (ell b.1 b.2) (d.L b.1)) (chart (i:M) p)-
      d.B.zeP i (d.B.zdQ b.1 ((d.P b.1).ξ b.2) (d.L b.1)) (chart (i:M) p)‖ < eps
    simp only [SmoothingAtlas.zeP]
    rw [← he,← he0]
    have hb:=hphase b.1 i p hp (ell b.1 b.2) ((d.P b.1).ξ b.2) (d.L b.1)
    have ht:=(lt_div_iff₀ hDp).mp (hell b.1 b.2)
    have hn:=norm_nonneg (ell b.1 b.2-(d.P b.1).ξ b.2)
    exact hb.trans_lt (by nlinarith)
  · have h:=hmetric G hG hnear i p hp
    rw [d.B.zHn i gref.inner gref.symm hp]
    exact h
end zdA
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma Zsk
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (u: ∀ p:M,CT p)
    (hs: ∀ a,tsupport (psi a) ⊆ tsupport (B.weight a.1))
    (i:B.centers) (a:B.centers × Fin 3) {p:M}
    (hi:p∈ (chart (i:M)).source) (ha:p ∉ tsupport (B.weight a.1)):
    B.zhs P psi phi u a p=0∧
      fderiv ℝ (B.zhs P psi phi u a ∘ (chart (i:M)).symm)
        (chart (i:M) p)=0:=by
  have hn:p ∉ tsupport (B.zhs P psi phi u a):=by
    intro hp
    exact ha (hs a (tsupport_mul_subset_left hp))
  have hz:=notMem_tsupport_iff_eventuallyEq.mp hn
  have hc:Tendsto (chart (i:M)).symm (𝓝 (chart (i:M) p)) (𝓝 p):=by
    have h:=((chart (i:M)).continuousOn_symm _ ((chart (i:M)).map_source hi)).continuousAt
      ((chart (i:M)).open_target.mem_nhds ((chart (i:M)).map_source hi))
    simpa only [(chart (i:M)).left_inv hi] using h.tendsto
  have he:(B.zhs P psi phi u a ∘ (chart (i:M)).symm)=ᶠ[𝓝 (chart (i:M) p)]
      (fun _=>0):=hz.comp_tendsto hc
  exact ⟨hz.self_of_nhds,(he.fderiv_eq (𝕜:=ℝ)).trans (fderiv_const_apply _)⟩
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
local instance ZZo:NormedAddCommGroup TF:=inferInstance
local instance ZZp:NormedSpace ℝ TF:=inferInstance
local instance ZZu:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance ZZv:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
local instance ZZr:NormedAddCommGroup (Plane→L[ℝ] ℝ):=inferInstance
local instance ZZs:NormedSpace ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance:T2Space TF:=inferInstance
local instance:T2Space (TF→L[ℝ] ℝ):=inferInstance
local instance:T2Space (Plane→L[ℝ] ℝ):=inferInstance
variable {ι:Type*} [Fintype ι]
local instance ZZl:NormedAddCommGroup (zdv ι):=inferInstance
local instance ZZm:NormedSpace ℝ (zdv ι):=inferInstance
local instance:NormedAddCommGroup (zdv ι→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (zdv ι→L[ℝ] ℝ):=inferInstance
local instance:T2Space (zdv ι):=inferInstance
lemma ZLJ (a:ι)
    (F:JP.Base→ zdv ι) (x:JP.Base)
    (hF:ContDiffAt ℝ ∞ F x) (hi:(zeB (F x).1).IsInvertible)
    (hp:0 < zkV a (F x))
    {R D:ℝ} (hR:‖fderiv ℝ (zhU a) (F x)‖ ≤ R)
    (hD:‖fderiv ℝ F x‖ ≤ D):
    ‖fderiv ℝ (zhU a ∘ F) x‖ ≤ R*D:=by
  have ho:=Zdh a hi hp
  have hRp:0≤ R:=(norm_nonneg (fderiv ℝ (zhU a) (F x))).trans hR
  rw [fderiv_comp x (ho.differentiableAt (by simp)) (hF.differentiableAt (by simp))]
  calc
    _≤ ‖fderiv ℝ (zhU a) (F x)‖*‖fderiv ℝ F x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _≤ R*D:=mul_le_mul hR hD (norm_nonneg _) hRp
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance XGn:NormedAddCommGroup TF:=inferInstance
local instance XGo:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XGl: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XGm: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zxY (i:B.centers) (u: ∀ p:M,CT p)
    (y:JP.Base):TF:=
  (B.zap i).continuousLinearMapAt ℝ ((chart (i:M)).symm y)
    (u ((chart (i:M)).symm y))
omit [CompactSpace M] in
lemma zPI (i:B.centers) (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    ContDiffOn ℝ ∞ (B.zxY i u) (chart (i:M)).target:=by
  have h:=(B.ztt B.zap B.zb1 i hu).comp
    (zd1 (i:M)) (fun _ hx=>(chart (i:M)).map_target hx)
  exact h.contDiffOn
lemma Zhx (i:B.centers) (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (hsym: ∀ p v w,u p v w=u p w v) (m:ℕ)
    {y:JP.Base} (hy:y∈ (B.zan i:Set JP.Base)):
    iteratedFDeriv ℝ m (zaU ∘ B.zbw i u) y=
      iteratedFDeriv ℝ m (B.zxY i u) y:=by
  have hK:tsupport (B.zbk i) ⊆ (chart (i:M)).target:=by
    rw [B.zlN]
    rintro _ ⟨p,hp,rfl⟩
    exact (chart (i:M)).map_source (B.weight_support i hp)
  apply zLR (B.zjk i).continuous
    (chart (i:M)).open_target hK
    (zaU.contDiff.comp (B.zq3 i hu)).contDiffOn
    (B.zPI i u hu) ?_ m
  · rwa [B.zlN]
  · intro y hy
    rw [B.zlN] at hy
    obtain ⟨p,hp,rfl⟩:=hy
    change zaU (B.zbw i u (chart (i:M) p))=
      (B.zap i).continuousLinearMapAt ℝ ((chart (i:M)).symm (chart (i:M) p))
        (u ((chart (i:M)).symm (chart (i:M) p)))
    rw [(chart (i:M)).left_inv (B.weight_support i hp)]
    exact (B.zHn i u hsym hp).symm
lemma ZUn {D:ℝ} (hD:0≤ D):
    ∃ E:ℝ,1≤ E∧ ∀ u: ∀ p:M,CT p,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (u p))→
      (∀ p v w,u p v w=u p w v)→ B.TW 1 1 D u→
      ∀ i p,p∈ tsupport (B.weight i)→
        ‖B.zxY i u (chart (i:M) p)‖ ≤ E∧
        ‖fderiv ℝ (B.zxY i u) (chart (i:M) p)‖ ≤ E:=by
  classical
  choose R hR hread using fun i:B.centers=>B.zPB i 1
  let E:=1+‖zaU‖*(∑ i,R i)*D
  have hsum:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>hR i)
  have hE:1≤ E:=by
    dsimp only [E]
    linarith [mul_nonneg (mul_nonneg (norm_nonneg zaU) hsum) hD]
  refine ⟨E,hE,?_⟩
  intro u hu hsym hb i p hp
  have h:=hread i u 1 D zero_lt_one le_rfl hD hu hb
  have hh:=h.linear uniqueDiffOn_univ (by norm_num:(0:ℝ)≤ 1)
    (B.zq3 i hu).contDiffOn zaU
  have hi:‖zaU‖*(R i*D)≤ E:=by
    have hx:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _=>hR j) (Finset.mem_univ i)) hD) (norm_nonneg zaU)
    dsimp only [E]
    nlinarith
  have hj:=congrArg norm (B.Zhx i u hu hsym 0 ⟨p,hp,rfl⟩)
  simp only [norm_iteratedFDeriv_zero] at hj
  have hv:=(hh.norm_le (mem_univ (chart (i:M) p))).trans hi
  refine ⟨hj ▸ hv,?_⟩
  have hd:=hh.zgn zero_lt_one le_rfl (mem_univ (chart (i:M) p))
  simp only [iteratedFDerivWithin_univ,one_pow,div_one] at hd
  rw [B.Zhx i u hu hsym 1 ⟨p,hp,rfl⟩,
    norm_iteratedFDeriv_one] at hd
  exact hd.trans hi
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Xfx:NormedAddCommGroup TF:=inferInstance
local instance Xfy:NormedSpace ℝ TF:=inferInstance
local instance Xfu:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance Xfw:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xfv: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZLq
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (hs: ∀ a,tsupport (psi a) ⊆ tsupport (B.weight a.1))
    (u: ∀ p:M,CT p) (i:B.centers) {p:M}
    (hp:p∈ (chart (i:M)).source) (a:B.centers × Fin 3)
    (ha:p∈ tsupport (B.weight a.1)):
    let S:Set (B.centers × Fin 3):={b | p∈ tsupport (B.weight b.1)}
    (fun y=>zhU a (B.zjz P psi phi u i S y))=ᶠ[𝓝 (chart (i:M) p)]
      (B.zhs P psi phi u a ∘ (chart (i:M)).symm):=by
  classical
  dsimp only
  have hz: ∀ᶠ q in 𝓝 p,∀ b:B.centers × Fin 3,
      p ∉ tsupport (B.weight b.1)→ psi b q=0:=by
    apply Filter.eventually_all.mpr
    intro b
    by_cases hb:p∈ tsupport (B.weight b.1)
    · exact Filter.Eventually.of_forall (fun _ h=>False.elim (h hb))
    · exact (notMem_tsupport_iff_eventuallyEq.mp (fun h=>hb (hs b h))).mono (fun _ h _=>h)
  have hc:ContinuousAt (chart (i:M)).symm (chart (i:M) p):=
    ((chart (i:M)).continuousOn_symm _ ((chart (i:M)).map_source hp)).continuousAt
      ((chart (i:M)).open_target.mem_nhds ((chart (i:M)).map_source hp))
  have hc':Tendsto (chart (i:M)).symm (𝓝 (chart (i:M) p)) (𝓝 p):=by
    simpa only [(chart (i:M)).left_inv hp] using hc.tendsto
  filter_upwards [hc'.eventually hz,
    (chart (i:M)).open_target.mem_nhds ((chart (i:M)).map_source hp)] with y hy hyT
  have hq:=(chart (i:M)).map_target hyT
  have he:=B.ZLo P psi phi hphi u i
    {b | p∈ tsupport (B.weight b.1)} a ha hq hy
  simpa only [(chart (i:M)).right_inv hyT,Function.comp_apply] using he
lemma ZLr
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (hpsi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (hQ: ∀ (a:B.centers × Fin 3) (p:M),p∈ tsupport (B.weight a.1)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (i:B.centers) {p:M} (hp:p∈ tsupport (B.weight i)):
    let S:Set (B.centers × Fin 3):={b | p∈ tsupport (B.weight b.1)}
    ContDiffAt ℝ ∞ (B.zjz P psi phi u i S) (chart (i:M) p):=by
  classical
  dsimp only
  have hsource:=B.weight_support i hp
  have htarget:=(chart (i:M)).map_source hsource
  have hq (a:B.centers × Fin 3):ContDiffAt ℝ ∞
      (fun y=>if p∈ tsupport (B.weight a.1) then B.zjl P i a y else 0)
      (chart (i:M) p):=by
    by_cases ha:p∈ tsupport (B.weight a.1)
    · simp only [if_pos ha]
      exact B.zIY P i a hsource (B.weight_support a.1 ha) (hQ a p ha)
    · simpa only [if_neg ha] using (contDiffAt_const:ContDiffAt ℝ ∞
        (fun _:JP.Base=>(0:TF→L[ℝ] ℝ)) (chart (i:M) p))
  have hw (a:B.centers × Fin 3):ContDiffAt ℝ ∞
      (psi a ∘ (chart (i:M)).symm) (chart (i:M) p):=
    ((hpsi a).comp_contMDiffOn (zd1 (i:M))).contDiffOn.contDiffAt
      ((chart (i:M)).open_target.mem_nhds htarget)
  have hv (a:B.centers × Fin 3):ContDiffAt ℝ ∞
      (fun y=>if p∈ tsupport (B.weight a.1) then B.zeP i (phi a) y else 0)
      (chart (i:M) p):=by
    by_cases ha:p∈ tsupport (B.weight a.1)
    · simp only [if_pos ha]
      exact (B.zxf i (phi a) (hphi a)).contDiffAt
        ((chart (i:M)).open_target.mem_nhds htarget)
    · simpa only [if_neg ha] using (contDiffAt_const:ContDiffAt ℝ ∞
        (fun _:JP.Base=>(0:Plane→L[ℝ] ℝ)) (chart (i:M) p))
  have hH:=(B.zPI i u hu).contDiffAt
    ((chart (i:M)).open_target.mem_nhds htarget)
  exact (((contDiffAt_pi.mpr hq).prodMk (contDiffAt_pi.mpr hw)).prodMk
    (contDiffAt_pi.mpr hv)).prodMk hH
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
local instance Xjj:NormedAddCommGroup TF:=inferInstance
local instance Xjk:NormedSpace ℝ TF:=inferInstance
local instance Xjg:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance Xjh:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
local instance Xjd:NormedAddCommGroup (Plane→L[ℝ] ℝ):=inferInstance
local instance Xje:NormedSpace ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance Xjl:T2Space TF:=inferInstance
local instance Xji:T2Space (TF→L[ℝ] ℝ):=inferInstance
local instance Xjf:T2Space (Plane→L[ℝ] ℝ):=inferInstance
variable {ι:Type*} [Fintype ι]
local instance:NormedAddCommGroup (zdv ι):=inferInstance
local instance Xjn:NormedSpace ℝ (zdv ι):=inferInstance
local instance Xjo:T2Space (zdv ι):=inferInstance
lemma ZLM
    (q:ι→ JP.Base→ TF→L[ℝ] ℝ)
    (w:ι→ JP.Base→ ℝ)
    (v:ι→ JP.Base→ Plane→L[ℝ] ℝ)
    (H:JP.Base→ TF) (x:JP.Base)
    (hq: ∀ a,DifferentiableAt ℝ (q a) x)
    (hw: ∀ a,DifferentiableAt ℝ (w a) x)
    (hv: ∀ a,DifferentiableAt ℝ (v a) x) (hH:DifferentiableAt ℝ H x)
    {D:ℝ} (hD:0≤ D)
    (hbq: ∀ a,‖fderiv ℝ (q a) x‖ ≤ D)
    (hbw: ∀ a,‖fderiv ℝ (w a) x‖ ≤ D)
    (hbv: ∀ a,‖fderiv ℝ (v a) x‖ ≤ D) (hbH:‖fderiv ℝ H x‖ ≤ D):
    ‖fderiv ℝ (fun y=>(((((fun a=>q a y),fun a=>w a y),fun a=>v a y),H y):
      zdv ι)) x‖ ≤ D:=by
  have hq':=hasFDerivAt_pi.mpr (fun a=>(hq a).hasFDerivAt)
  have hw':=hasFDerivAt_pi.mpr (fun a=>(hw a).hasFDerivAt)
  have hv':=hasFDerivAt_pi.mpr (fun a=>(hv a).hasFDerivAt)
  have he:=((hq'.prodMk hw').prodMk hv').prodMk hH.hasFDerivAt
  change ‖fderiv ℝ (fun y=>((((fun a=>q a y),fun a=>w a y),fun a=>v a y),H y)) x‖ ≤ D
  rw [he.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro y
  have hqy:‖fun a=>fderiv ℝ (q a) x y‖ ≤ D*‖y‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg y))).mpr
      (fun a=>((fderiv ℝ (q a) x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hbq a) (norm_nonneg y)))
  have hwy:‖fun a=>fderiv ℝ (w a) x y‖ ≤ D*‖y‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg y))).mpr
      (fun a=>((fderiv ℝ (w a) x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hbw a) (norm_nonneg y)))
  have hvy:‖fun a=>fderiv ℝ (v a) x y‖ ≤ D*‖y‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg y))).mpr
      (fun a=>((fderiv ℝ (v a) x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hbv a) (norm_nonneg y)))
  have hHy:=((fderiv ℝ H x).le_opNorm y).trans (mul_le_mul_of_nonneg_right hbH (norm_nonneg y))
  exact max_le (max_le (max_le hqy hwy) hvy) hHy
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Xe6:NormedAddCommGroup TF:=inferInstance
local instance Xe7:NormedSpace ℝ TF:=inferInstance
local instance Xe2:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance Xe4:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
local instance XeT:NormedAddCommGroup (Plane→L[ℝ] ℝ):=inferInstance
local instance XeU:NormedSpace ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance:T2Space TF:=inferInstance
local instance:T2Space (TF→L[ℝ] ℝ):=inferInstance
local instance:T2Space (Plane→L[ℝ] ℝ):=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xe3: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
local instance:NormedAddCommGroup (zdv (B.centers × Fin 3)):=inferInstance
local instance XeZ:NormedSpace ℝ (zdv (B.centers × Fin 3)):=inferInstance
local instance:T2Space (zdv (B.centers × Fin 3)):=inferInstance
local instance:NormedAddCommGroup (zdv (B.centers × Fin 3)→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (zdv (B.centers × Fin 3)→L[ℝ] ℝ):=inferInstance
lemma ZLp
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (hpsi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (hQ: ∀ (a:B.centers × Fin 3) (p:M),p∈ tsupport (B.weight a.1)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (i:B.centers) {p:M} (hp:p∈ tsupport (B.weight i))
    {D:ℝ} (hD:0≤ D)
    (hbq: ∀ a,p∈ tsupport (B.weight a.1)→
      ‖fderiv ℝ (B.zjl P i a) (chart (i:M) p)‖ ≤ D)
    (hbw: ∀ a,‖fderiv ℝ (psi a ∘ (chart (i:M)).symm) (chart (i:M) p)‖ ≤ D)
    (hbv: ∀ a,p∈ tsupport (B.weight a.1)→
      ‖fderiv ℝ (B.zeP i (phi a)) (chart (i:M) p)‖ ≤ D)
    (hbH:‖fderiv ℝ (B.zxY i u) (chart (i:M) p)‖ ≤ D):
    ‖fderiv ℝ (B.zjz P psi phi u i
      {a | p∈ tsupport (B.weight a.1)}) (chart (i:M) p)‖ ≤ D:=by
  classical
  let x:=chart (i:M) p
  let q:=fun (a:B.centers × Fin 3) (y:JP.Base)=>if p∈ tsupport (B.weight a.1) then B.zjl P i a y else 0
  let w:=fun a=>psi a ∘ (chart (i:M)).symm
  let v:=fun (a:B.centers × Fin 3) (y:JP.Base)=>if p∈ tsupport (B.weight a.1) then B.zeP i (phi a) y else 0
  have hs:=B.weight_support i hp
  have ht:=(chart (i:M)).map_source hs
  have hq (a:B.centers × Fin 3):DifferentiableAt ℝ (q a) x:=by
    dsimp only [q]
    split_ifs with ha
    · exact (B.zIY P i a hs (B.weight_support a.1 ha)
        (hQ a p ha)).differentiableAt (by simp)
    · exact differentiableAt_const _
  have hw (a:B.centers × Fin 3):DifferentiableAt ℝ (w a) x:=
    (((hpsi a).comp_contMDiffOn (zd1 (i:M))).contDiffOn.contDiffAt
      ((chart (i:M)).open_target.mem_nhds ht)).differentiableAt (by simp)
  have hv (a:B.centers × Fin 3):DifferentiableAt ℝ (v a) x:=by
    dsimp only [v]
    split_ifs with ha
    · exact ((B.zxf i (phi a) (hphi a)).contDiffAt
        ((chart (i:M)).open_target.mem_nhds ht)).differentiableAt (by simp)
    · exact differentiableAt_const _
  have hH:=((B.zPI i u hu).contDiffAt
    ((chart (i:M)).open_target.mem_nhds ht)).differentiableAt (by simp)
  apply ZLM q w v (B.zxY i u) x hq hw hv hH hD
  · intro a
    dsimp only [q]
    split_ifs with ha
    · exact hbq a ha
    · simpa only [fderiv_const_apply,norm_zero] using hD
  · exact hbw
  · intro a
    dsimp only [v]
    split_ifs with ha
    · exact hbv a ha
    · simpa only [fderiv_const_apply,norm_zero] using hD
  · exact hbH
lemma Zsj
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (hpsi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))
    (hphi: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi a))
    (hQ: ∀ (a:B.centers × Fin 3) (p:M),p∈ tsupport (B.weight a.1)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (hs: ∀ a,tsupport (psi a) ⊆ tsupport (B.weight a.1))
    (u: ∀ p:M,CT p)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (i:B.centers) {p:M} (hp:p∈ tsupport (B.weight i))
    (a:B.centers × Fin 3) (ha:p∈ tsupport (B.weight a.1))
    (R D:ℝ)
    (hdata:‖fderiv ℝ (B.zjz P psi phi u i
      {b | p∈ tsupport (B.weight b.1)}) (chart (i:M) p)‖ ≤ D)
    (hparam:let z:zdv (B.centers × Fin 3):=
        B.zjz P psi phi u i {b | p∈ tsupport (B.weight b.1)} (chart (i:M) p);
      (zeB z.1).IsInvertible∧0 < zkV a z∧
        |zhU a z| ≤ R∧
        ‖fderiv ℝ (zhU a) z‖ ≤ R):
    |B.zhs P psi phi u a p| ≤ R∧
      ‖fderiv ℝ (B.zhs P psi phi u a ∘ (chart (i:M)).symm)
        (chart (i:M) p)‖ ≤ R*D:=by
  let F:=B.zjz P psi phi u i {b | p∈ tsupport (B.weight b.1)}
  have hg:=B.ZLq P psi phi hphi hs u i (B.weight_support i hp) a ha
  have hv:=hg.self_of_nhds
  simp only [Function.comp_apply,(chart (i:M)).left_inv (B.weight_support i hp)] at hv
  refine ⟨hv ▸ hparam.2.2.1,?_⟩
  have he:=hg.fderiv_eq (𝕜:=ℝ)
  change fderiv ℝ (zhU a ∘ F) (chart (i:M) p)=_ at he
  rw [← he]
  exact ZLJ a F (chart (i:M) p)
    (B.ZLr P psi phi hpsi hphi hQ u hu i hp)
    hparam.1 hparam.2.1 hparam.2.2.2 hdata
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance ZjD:NormedAddCommGroup TF:=inferInstance
local instance ZYx:NormedSpace ℝ TF:=inferInstance
local instance ZYw:AddCommGroup TF:=ZjD.toAddCommGroup
local instance:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance ZYC:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
local instance ZYm:NormedAddCommGroup (Plane→L[ℝ] ℝ):=inferInstance
local instance ZYn:NormedSpace ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance:T2Space TF:=inferInstance
local instance:T2Space (TF→L[ℝ] ℝ):=inferInstance
local instance:T2Space (Plane→L[ℝ] ℝ):=inferInstance
local instance (ι:Type*) [Fintype ι]:NormedAddCommGroup (zdv ι):=inferInstance
local instance ZYs (ι:Type*) [Fintype ι]:NormedSpace ℝ (zdv ι):=inferInstance
local instance (ι:Type*) [Fintype ι]:T2Space (zdv ι):=inferInstance
local instance (ι:Type*) [Fintype ι]:NormedAddCommGroup (zdv ι→L[ℝ] ℝ):=inferInstance
local instance (ι:Type*) [Fintype ι]:NormedSpace ℝ (zdv ι→L[ℝ] ℝ):=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance ZYu: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance ZYv: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma ZVz {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F)):
    ∃ pt wt mt:ℝ,0 < pt∧0 < wt∧0 < mt∧
      ∀ Dw Du:ℝ,0≤ Dw→ 0≤ Du→ ∃ E:ℝ,1≤ E∧
      ∀ (ell:d.B.centers→ Fin 3→ SM.Base) (psi:(d.B.centers × Fin 3)→ M→ ℝ),
      (∀ i j,‖ell i j-(d.P i).ξ j‖ < pt)→
      (∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))→
      (∀ a,tsupport (psi a) ⊆ tsupport (d.B.weight a.1))→
      (∀ a p,|psi a p-d.B.weight a.1 p| < wt)→
      (∀ a,d.B.WB 1 1 Dw (psi a))→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 mt (G-F)→
      d.B.TW 1 1 Du (g.inner-zaA (r • G))→
      ∀ i a p,p∈ tsupport (d.B.weight i)→
      let amp:=d.B.zhs d.basis psi (d.ziS ell)
        (g.inner-zaA (r • G)) a
      |amp p| ≤ E∧‖fderiv ℝ (amp ∘ (chart (i:M)).symm) (chart (i:M) p)‖ ≤ E:=by
  obtain ⟨pt,wt,mt,R,hpt,hwt,hmt,hR,hparam⟩:=d.ZjE hF r href
  refine ⟨min pt 1,wt,mt,lt_min hpt zero_lt_one,hwt,hmt,?_⟩
  intro Dw Du hDw hDu
  obtain ⟨Dq,hDq,hq⟩:=d.B.coefficientFrameRead_C1_bound d.basis
    (fun a _p hp=>d.ztq a.1 hp a.2)
  obtain ⟨W,hW,hw⟩:=d.B.Zr7 (V:=ℝ) hDw
  obtain ⟨V,hV,hv⟩:=d.ZbT
  obtain ⟨H,hH,hHbound⟩:=d.B.ZUn hDu
  let D:=Dq+W+V+H
  have hD:0≤ D:=by dsimp only [D]; linarith
  have hqD:Dq≤ D:=by dsimp only [D]; linarith
  have hWD:W≤ D:=by dsimp only [D]; linarith
  have hVD:V≤ D:=by dsimp only [D]; linarith
  have hHD:H≤ D:=by dsimp only [D]; linarith
  let E:=R*(1+D)
  have hRE:R≤ E:=by dsimp only [E]; nlinarith
  have hDE:R*D≤ E:=by dsimp only [E]; nlinarith
  refine ⟨E,hR.trans hRE,?_⟩
  intro ell psi hell hpsi hs hclose hbpsi G hG hnear hbu i a p hp
  let u:=g.inner-zaA (r • G)
  let phi:=d.ziS ell
  have hphi (b:d.B.centers × Fin 3):ContMDiff pM 𝓘(ℝ) ∞ (phi b):=
    d.B.ztS (d.B.zpL ell d.L)
      (fun _ _=>zai.zku _ _ _) b
  have hscaled:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)):=
    g.contMDiff.sub_section (A.zgL hscaled)
  have hsym: ∀ p v w,u p v w=u p w v:=by
    intro p v w
    change g.inner p v w-inner ℝ (mfderiv pM sM (r • G) p v)
      (mfderiv pM sM (r • G) p w)=
      g.inner p w v-inner ℝ (mfderiv pM sM (r • G) p w)
      (mfderiv pM sM (r • G) p v)
    rw [g.symm,real_inner_comm]
  have hell1: ∀ i j,‖ell i j-(d.P i).ξ j‖ ≤ 1:=
    fun i j=>(hell i j).le.trans (min_le_right _ _)
  by_cases ha:p∈ tsupport (d.B.weight a.1)
  · have hd:‖fderiv ℝ (d.B.zjz d.basis psi phi u i
        {b | p∈ tsupport (d.B.weight b.1)}) (chart (i:M) p)‖ ≤ D:=by
      apply d.B.ZLp d.basis psi phi hpsi hphi
        (fun b _p hb=>d.ztq b.1 hb b.2) u hu i hp hD
      · intro b hb
        exact (hq i b p hp hb).2.trans hqD
      · intro b
        exact (hw (psi b) (hpsi b) (hbpsi b) i p hp).2.trans hWD
      · intro b _hb
        exact (hv ell hell1 i b p hp).2.trans hVD
      · exact (hHbound u hu hsym hbu i p hp).2.trans hHD
    have hpa:=hparam ell psi (fun i j=>(hell i j).trans_le (min_le_left _ _))
      hclose G hG hnear i p hp a ha
    have hh:=d.B.Zsj d.basis psi phi hpsi hphi
      (fun b _p hb=>d.ztq b.1 hb b.2) hs u hu i hp a ha R D hd hpa
    exact ⟨hh.1.trans hRE,hh.2.trans hDE⟩
  · have hz:=d.B.Zsk d.basis psi phi u hs i a
      (d.B.weight_support i hp) ha
    change |d.B.zhs d.basis psi phi u a p| ≤ E∧_
    rw [hz.1,hz.2,abs_zero,norm_zero]
    exact ⟨zero_le_one.trans (hR.trans hRE),zero_le_one.trans (hR.trans hRE)⟩
end zdA
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCu: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XCy (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZWj (g:SmoothMetric M) (r:ℝ) {D:ℝ} (hD:0≤ D):
    ∃ U:ℝ,0≤ U∧ ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 2 D G→ B.TW 1 1 U (g.inner-zaA (r • G)):=by
  obtain ⟨U,hU,hinduced⟩:=A.zQa (mul_nonneg (abs_nonneg r) hD) 1
  obtain ⟨E,hE,hmetric⟩:=A.zWC 1 g.contMDiff
  obtain ⟨T,hT,hchange⟩:=A.zx2 B 1
  refine ⟨T*(E+U),mul_nonneg hT (add_nonneg hE hU),?_⟩
  intro G hG hbound
  have hscaled:=zqU hG r
  have hmap:=A.zB4 hG hbound r
  have hi:=hinduced (r • G) hscaled hmap
  have hsmooth:=A.zgL hscaled
  have hneg:A.TW 1 1 U (-zaA (r • G)):=by
    simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using
      A.ziV hsmooth hi (-1)
  have hsum:=A.zia g.contMDiff hsmooth.neg_section zero_le_one hmetric hneg
  apply hchange (g.inner-zaA (r • G)) 1 (E+U) zero_lt_one le_rfl
    (add_nonneg hE hU) (g.contMDiff.sub_section hsmooth)
  simpa only [sub_eq_add_neg] using hsum
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
open WE
local instance XGE:NormedAddCommGroup TF:=inferInstance
local instance XGF:NormedSpace ℝ TF:=inferInstance
local instance XGB:NormedAddCommGroup (Plane→L[ℝ] ℝ):=inferInstance
local instance XGD:NormedSpace ℝ (Plane→L[ℝ] ℝ):=inferInstance
private abbrev zCk:=ℝ × (ℝ × (Plane→L[ℝ] ℝ))
private def zuR (z:zCk):TF:=
  (z.1^2*z.2.1^2) • z.2.2.smulRight z.2.2
private lemma Zdf:ContDiff ℝ ∞ zuR:=by
  unfold zuR
  exact ((contDiff_fst.pow 2).mul (contDiff_snd.fst.pow 2)).smul
    (contDiff_snd.snd.smulRight contDiff_snd.snd)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XGA: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XGC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XGG (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZLQ (amp phi:M→ ℝ)
    (hphi:ContMDiff pM 𝓘(ℝ) ∞ phi) (i:B.centers)
    {y:JP.Base} (hy:y∈ (chart (i:M)).target):
    B.zcd B.zap i
      (fun p=>(amp p)^2 • zgt phi p) y=
      zuR (B.zbk i y,
        (amp ((chart (i:M)).symm y),B.zeP i phi y)):=by
  let p:=(chart (i:M)).symm y
  have hp:p∈ (chart (i:M)).source:=(chart (i:M)).map_target hy
  have hpy:chart (i:M) p=y:=(chart (i:M)).right_inv hy
  change (chart (i:M)).target.indicator (fun x=>(B.weight i ((chart (i:M)).symm x))^2 •
    (B.zap i).continuousLinearMapAt ℝ ((chart (i:M)).symm x)
      ((amp ((chart (i:M)).symm x))^2 • zgt phi ((chart (i:M)).symm x))) y=_
  rw [indicator_of_mem hy,map_smul,smul_smul]
  change (B.weight i p^2*amp p^2) •
    (B.zap i).continuousLinearMapAt ℝ p (zgt phi p)=_
  unfold zgt
  erw [B.zPW i hp,B.zp0 phi hphi i hp,hpy]
  simp only [zuR,zbk,indicator_of_mem hy]
  rfl
lemma ZLR {D:ℝ} (hD:0≤ D):
    ∃ E:ℝ,0≤ E∧ ∀ amp phi:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ amp→ ContMDiff pM 𝓘(ℝ) ∞ phi→
      (∀ i p,p∈ tsupport (B.weight i)→
        |amp p| ≤ D∧‖fderiv ℝ (amp ∘ (chart (i:M)).symm) (chart (i:M) p)‖ ≤ D)→
      (∀ i y,y∈ (B.zan i:Set JP.Base)→
        ‖B.zeP i phi y‖ ≤ D∧
          ‖fderiv ℝ (B.zeP i phi) y‖ ≤ D)→
      B.TW 1 1 E (fun p=>(amp p)^2 • zgt phi p):=by
  classical
  have hwcompact (i:B.centers):HasCompactSupport (B.zbk i):=
    (B.zan i).isCompact.of_isClosed_subset (isClosed_tsupport _)
      (B.zGW i).tsupport_subset
  choose W hW hw using fun i=>zoH (B.zjk i) (hwcompact i) 1
  let R:ℝ:=1+D+∑ i:B.centers,W i
  have hsum:0≤ ∑ i:B.centers,W i:=Finset.sum_nonneg (fun i _=>hW i)
  have hR:1≤ R:=by dsimp only [R]; linarith
  have hDR:D≤ R:=by dsimp only [R]; linarith
  have hWR (i:B.centers):W i≤ R:=by
    have hh:=Finset.single_le_sum (fun j _=>hW j) (Finset.mem_univ i)
    dsimp only [R]
    linarith
  obtain ⟨K,hK,hpoly⟩:=zjm uniqueDiffOn_univ
    (isCompact_closedBall (0:zCk) R) (subset_univ _)
    Zdf.contDiffOn 1
  refine ⟨K*R,mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hR),?_⟩
  intro amp phi hamp hphi hampBound hphiBound
  let T: ∀ p:M,CT p:=fun p=>(amp p)^2 • zgt phi p
  have hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p)):=
    (hamp.pow 2).smul_section (B.zAJ phi hphi)
  have hpoint (i:B.centers) (y:JP.Base)
      (hy:y∈ (B.zan i:Set JP.Base)):
      ‖B.zcd B.zap i T y‖ ≤ K*R∧
      ‖fderiv ℝ (B.zcd B.zap i T) y‖ ≤ K*R:=by
    rcases hy with ⟨p,hp,rfl⟩
    have hpS:=B.weight_support i hp
    have hyT:=(chart (i:M)).map_source hpS
    let a:JP.Base→ ℝ:=amp ∘ (chart (i:M)).symm
    let v:JP.Base→ Plane→L[ℝ] ℝ:=B.zeP i phi
    let X:JP.Base→ zCk:=fun x=>(B.zbk i x,(a x,v x))
    have ha:ContDiffAt ℝ ∞ a (chart (i:M) p):=
      ((hamp.comp_contMDiffOn (zd1 (i:M))).contDiffOn).contDiffAt
        ((chart (i:M)).open_target.mem_nhds hyT)
    have hv:ContDiffAt ℝ ∞ v (chart (i:M) p):=
      (B.zxf i phi hphi).contDiffAt
        ((chart (i:M)).open_target.mem_nhds hyT)
    have hw':=(B.zjk i).contDiffAt (x:=chart (i:M) p)
    have hX:ContDiffAt ℝ ∞ X (chart (i:M) p):=hw'.prodMk (ha.prodMk hv)
    have haw:=hampBound i p hp
    have hvw:=hphiBound i (chart (i:M) p) ⟨p,hp,rfl⟩
    have hweight:‖B.zbk i (chart (i:M) p)‖ ≤ R:=
      ((hw i).norm_le (mem_univ _)).trans (hWR i)
    have hweightD:‖fderiv ℝ (B.zbk i) (chart (i:M) p)‖ ≤ R:=by
      have hh:=(hw i).zgn zero_lt_one le_rfl (mem_univ (chart (i:M) p))
      simp only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] at hh
      exact hh.trans (hWR i)
    have ha0:‖a (chart (i:M) p)‖ ≤ R:=by
      simpa only [a,Function.comp_apply,(chart (i:M)).left_inv hpS,Real.norm_eq_abs] using haw.1.trans hDR
    have hXnorm:‖X (chart (i:M) p)‖ ≤ R:=by
      simpa only [X,Prod.norm_def,max_le_iff] using
        And.intro hweight (And.intro ha0 (hvw.1.trans hDR))
    have hDX:‖fderiv ℝ X (chart (i:M) p)‖ ≤ R:=by
      rw [((hw'.differentiableAt (by simp)).hasFDerivAt.prodMk
        ((ha.differentiableAt (by simp)).hasFDerivAt.prodMk
          (hv.differentiableAt (by simp)).hasFDerivAt)).fderiv]
      simp only [ContinuousLinearMap.opNorm_prod,Prod.norm_def,max_le_iff]
      exact ⟨hweightD,haw.2.trans hDR,hvw.2.trans hDR⟩
    have hball:X (chart (i:M) p)∈ Metric.closedBall (0:zCk) R:=by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hXnorm
    have hvalue:‖zuR (X (chart (i:M) p))‖ ≤ K:=by
      simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_zero] using hpoly 0 (by omega) _ hball
    have hderiv:‖fderiv ℝ zuR (X (chart (i:M) p))‖ ≤ K:=by
      simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] using hpoly 1 le_rfl _ hball
    have he:B.zcd B.zap i T=ᶠ[𝓝 (chart (i:M) p)]
        zuR ∘ X:=by
      filter_upwards [(chart (i:M)).open_target.mem_nhds hyT] with x hx
      exact B.ZLQ amp phi hphi i hx
    refine ⟨?_,?_⟩
    · rw [he.self_of_nhds]
      exact hvalue.trans (le_mul_of_one_le_right (zero_le_one.trans hK) hR)
    · rw [he.fderiv_eq,fderiv_comp (chart (i:M) p)
        (Zdf.differentiable (by simp) _)
        (hX.differentiableAt (by simp))]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hderiv hDX (norm_nonneg _) (zero_le_one.trans hK))
  intro i j hj y _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  by_cases hy:y∈ (B.zan i:Set JP.Base)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa only [norm_iteratedFDeriv_zero] using (hpoint i y hy).1
    · simpa only [norm_iteratedFDeriv_one] using (hpoint i y hy).2
  · have hz:iteratedFDeriv ℝ j (B.zcd B.zap i T) y=0:=by
      apply image_eq_zero_of_notMem_tsupport
      intro hh
      exact hy ((zAb (i:M) (B.weight_support i) _)
        (tsupport_iteratedFDeriv_subset j hh))
    rw [hz,norm_zero]
    exact mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hR)
lemma Zdn (A:SmoothingAtlas M) {D:ℝ} (hD:0≤ D):
    ∃ E:ℝ,0≤ E∧ ∀ amp phi:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ amp→ ContMDiff pM 𝓘(ℝ) ∞ phi→
      (∀ i p,p∈ tsupport (B.weight i)→
        |amp p| ≤ D∧‖fderiv ℝ (amp ∘ (chart (i:M)).symm) (chart (i:M) p)‖ ≤ D)→
      (∀ i y,y∈ (B.zan i:Set JP.Base)→
        ‖B.zeP i phi y‖ ≤ D∧
          ‖fderiv ℝ (B.zeP i phi) y‖ ≤ D)→
      A.TW 1 1 E (fun p=>(amp p)^2 • zgt phi p):=by
  obtain ⟨E,hE,hbound⟩:=B.ZLR hD
  obtain ⟨C,hC,hchange⟩:=B.zx2 A 1
  refine ⟨C*E,mul_nonneg hC hE,?_⟩
  intro amp phi hamp hphi ha hp
  exact hchange _ 1 E zero_lt_one le_rfl hE
    ((hamp.pow 2).smul_section (B.zAJ phi hphi))
    (hbound amp phi hamp hphi ha hp)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zdA
variable {A:SmoothingAtlas M} {gref g:SmoothMetric M} {c C:ℝ}
  (d:zdA A gref g c C)
lemma ZVO {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ)
    (href:gref.inner=g.inner-zaA (r • F)) {D:ℝ} (hD:0≤ D):
    ∃ pt wt mt:ℝ,0 < pt∧0 < wt∧0 < mt∧
      ∀ Dw:ℝ,0≤ Dw→ ∃ E:ℝ,0≤ E∧
      ∀ (ell:d.B.centers→ Fin 3→ SM.Base) (psi:(d.B.centers × Fin 3)→ M→ ℝ),
      (∀ i j,‖ell i j-(d.P i).ξ j‖ < pt)→
      (∀ a,ContMDiff pM 𝓘(ℝ) ∞ (psi a))→
      (∀ a,tsupport (psi a) ⊆ tsupport (d.B.weight a.1))→
      (∀ a p,|psi a p-d.B.weight a.1 p| < wt)→
      (∀ a,d.B.WB 1 1 Dw (psi a))→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 mt (G-F)→ A.WB 1 2 D G→
      ∀ f:zfh (d.B.centers × Fin 3) (g.inner-zaA (r • G)),
      f.phase=d.ziS ell→
      f.amplitude=d.B.zhs d.basis psi (d.ziS ell)
        (g.inner-zaA (r • G))→
      ∀ a,A.TW 1 1 E (f.term a):=by
  obtain ⟨pt,wt,mt,hpt,hwt,hmt,hamp⟩:=d.ZVz hF r href
  obtain ⟨Du,hDu,hu⟩:=A.ZWj d.B g r hD
  obtain ⟨V,hV,hv⟩:=d.ZbT
  refine ⟨min pt 1,wt,mt,lt_min hpt zero_lt_one,hwt,hmt,?_⟩
  intro Dw hDw
  obtain ⟨R,hR,hampBound⟩:=hamp Dw Du hDw hDu
  let T:=max R V
  have hT:0≤ T:=(zero_le_one.trans hR).trans (le_max_left _ _)
  obtain ⟨E,hE,hterm⟩:=d.B.Zdn A hT
  refine ⟨E,hE,?_⟩
  intro ell psi hell hpsi hs hclose hbpsi G hG hnear hGbound f hfphase hfamp a
  have hampa:=hampBound ell psi (fun i j=>(hell i j).trans_le (min_le_left _ _))
    hpsi hs hclose hbpsi G hG hnear (hu G hG hGbound)
  apply hterm (f.amplitude a) (f.phase a) (f.smoothAmplitude a) (f.smoothPhase a)
  · intro i p hp
    rw [hfamp]
    have h:=hampa i a p hp
    exact ⟨h.1.trans (le_max_left _ _),h.2.trans (le_max_left _ _)⟩
  · intro i y hy
    obtain ⟨p,hp,rfl⟩:=hy
    rw [hfphase]
    have h:=hv ell (fun i j=>(hell i j).le.trans (min_le_right _ _)) i a p hp
    exact ⟨h.1.trans (le_max_right _ _),h.2.trans (le_max_right _ _)⟩
end zdA
end FS
end SR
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
open Set
noncomputable section
local instance : NormedAddCommGroup TF := inferInstance
local instance : NormedSpace ℝ TF := inferInstance
local instance {P : Type} [TopologicalSpace P] [ChartedSpace Plane P] :
    ∀ p : P, ContinuousAdd (TangentSpace pM p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance {P : Type} [TopologicalSpace P] [ChartedSpace Plane P] :
    ∀ p : P, ContinuousSMul ℝ (TangentSpace pM p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance {P : Type} [TopologicalSpace P] [ChartedSpace Plane P] (p : P) :
    NormedAddCommGroup (CT p) :=
  inferInstanceAs (NormedAddCommGroup TF)
local instance {P : Type} [TopologicalSpace P] [ChartedSpace Plane P] (p : P) :
    NormedSpace ℝ (CT p) :=
  inferInstanceAs (NormedSpace ℝ TF)

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H1_R1.H2 := by
  intro ⟨hRefStart, hRefAtlas, hPathBnd⟩ hIndep M _ _ _ _ _ _ g hsph
  obtain ⟨I, hI, hunit, hImm⟩ := hsph
  classical
  obtain ⟨A⟩ := exists_smoothingAtlas (M := M)
  obtain ⟨r, D, c, hr, hr1, hD, hc, _hIb, _hIm, hIs, hstart⟩ :=
    hRefStart A g hI hunit hImm zero_lt_one
  have hsmul : ∀ (F : M → Space), ContMDiff I₂ I₄ ∞ F → ∀ s : ℝ, ContMDiff I₂ I₄ ∞ (s • F) :=
    fun F hF s => (s • ContinuousLinearMap.id ℝ Space).contDiff.contMDiff.comp hF
  let gref := A.znj g (hsmul I hI r) hIs
  have href : gref.inner = g.inner - zaA (r • I) := rfl
  obtain ⟨C, hC, huniform⟩ := hPathBnd A g (mul_nonneg (abs_nonneg r) hD) 1
  obtain ⟨d⟩ := hRefAtlas A gref g hc (show 0 ≤ C + 1 by linarith)
  obtain ⟨pt, wt, mt, hpt, hwt, hmt, hterm⟩ := d.ZVO hI r href hD
  let m := Fintype.card (d.B.centers × Fin 3)
  let e : Fin m ≃ (d.B.centers × Fin 3) := (Fintype.equivFin _).symm
  obtain ⟨mapTol, delta, W, hmapTol, hmapLe, _hdelta, _hdeltaR, hW, hcycles⟩ :=
    d.Zss hI r href hpt hwt hmt e
  obtain ⟨E, hE, hterms⟩ := hterm (W 1) (hW 1)
  obtain ⟨N, hN, hrealize⟩ := hIndep A g c C d.B
    d.radius d.L (fun i => ‖(d.P i).ξ‖ + 1) d.L_pos d.region
    d.weight_nonneg d.weight_positive d.convex m E hE
  obtain ⟨q, hindex, houter, _hchart, hpart, hell, hphase, hweights, hweightClose, hcorrect⟩ :=
    hcycles N hN
  obtain ⟨G, g₀, normal, hG, _hu, hG₀, hg₀, ⟨good⟩, _hn, hnear, hGb, hlower, _hgm, hshort, hgeom⟩ :=
    hstart (N * m) d.B q mapTol hmapTol
  obtain ⟨f, dCirc, hamp, hphi, hcurves, _hrad, _houter', _hchart', hlinear, hconvex, hcycle, hcyclePhase, _htotal⟩ :=
    hcorrect G hG hnear
  have hnear' : A.WB 1 1 mt (G - I) := fun i => (hnear i).mono_const hmapLe
  have hcopy (k : Fin N) (b : d.B.centers × Fin 3) :
      (finProdFinEquiv (k, e.symm b)).divNat = k ∧
        e (finProdFinEquiv (k, e.symm b)).modNat = b := by
    have hh := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k, e.symm b))
    exact ⟨hh.1, by rw [hh.2, e.apply_symm_apply]⟩
  have hell' (k : Fin N) (i : d.B.centers) (j : Fin 3) :
      ‖d.zp2 e q k i j - (d.P i).ξ j‖ < pt := by
    have h := hphase (finProdFinEquiv (k, e.symm (i, j)))
    simpa only [zdA.zp2, (hcopy k (i, j)).2] using h
  have htermBound (k : Fin N) (a : Fin m) :
      A.TW 1 1 E ((f k).term a) := by
    let f' := (f k).reindex e.symm
    have hp' : f'.phase = d.ziS (d.zp2 e q k) := by
      funext b
      exact (hphi k (e.symm b)).trans (congrArg _ (e.apply_symm_apply b))
    have ha' : f'.amplitude = d.B.zhs d.basis
        (d.znQ e q k) (d.ziS (d.zp2 e q k))
        (g.inner - zaA (r • G)) := by
      funext b
      exact (hamp k (e.symm b)).trans (congrArg _ (e.apply_symm_apply b))
    have hnon (b : d.B.centers × Fin 3) :
        ContMDiff pM 𝓘(ℝ) ∞ (d.znQ e q k b) := by
      let a : Fin (N * m) := finProdFinEquiv (k, e.symm b)
      have hh : e a.modNat = b := (hcopy k b).2
      have hrsmall : (q.radius a) ^ 2 < (d.radius b.1) ^ 2 := by
        have hrpos := q.radius_pos a
        have hro := q.radius_outer a
        rw [houter a, hh] at hro
        nlinarith [d.radius_pos b.1]
      exact (ZfH (b.1 : M) (d.B.weight b.1) (d.B.weight_smooth b.1)
        (d.region b.1) hrsmall).1
    have hsupp (b : d.B.centers × Fin 3) :
        tsupport (d.znQ e q k b) ⊆ tsupport (d.B.weight b.1) := by
      apply closure_mono
      intro x hx
      change zd5 (b.1 : M) (d.B.weight b.1) (d.radius b.1)
        (q.radius (finProdFinEquiv (k, e.symm b))) x ≠ 0 at hx
      change d.B.weight b.1 x ≠ 0
      intro hz
      exact hx (by simp only [zd5, hz, zero_mul])
    have hb := hterms (d.zp2 e q k) (d.znQ e q k) (hell' k)
      hnon hsupp (hweightClose k) (fun b => hweights k b 1) G hG hnear' hGb f' hp' ha' (e a)
    change A.TW 1 1 E ((f k).term (e.symm (e a))) at hb
    simpa only [e.symm_apply_apply] using hb
  have hshort' : ∀ p v, zcy (r • G) p v v ≤ (1 / 2 : ℝ) * g.inner p v v := by
    intro p v
    change zaA (r • G) p v v ≤ _
    rw [← hg₀]
    exact hshort p v
  have hpBound (k : Fin N) : A.TW 1 1 C
      (g₀.inner + ((k.val : ℝ) / (N : ℝ)) • (g.inner - zaA (r • G))) := by
    rw [hg₀]
    exact huniform (r • G) (hsmul G hG r) (IsSmoothIsometricImmersion.mfderiv_injective hG₀) hshort' (A.zB4 hG hGb r) _
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ((div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast k.isLt.le))
  have hcv (a : Fin (N * m)) : dCirc.convexPart a = d.L (dCirc.curves a).index := by
    rw [hconvex, hpart, hcurves, hindex]
  have hlin (a : Fin (N * m)) : ‖dCirc.linearPart a‖ ≤ ‖(d.P (dCirc.curves a).index).ξ‖ + 1 := by
    rw [hlinear, hcurves, hindex]
    exact hell a
  have htarget : g.inner = g₀.inner + (g.inner - zaA (r • G)) := by
    rw [hg₀]
    abel
  have hgeom' : zgf dCirc.curves
      (zdB dCirc.curves univ) (r • G) normal := by
    rw [hcurves]
    exact hgeom
  obtain ⟨F, hF, _hgood⟩ := hrealize g₀ hlower _ f htermBound hpBound dCirc
    hcycle hcyclePhase hcv hlin g htarget (r • G) normal hG₀ good hgeom'
  exact ⟨F, hF⟩

end
end

