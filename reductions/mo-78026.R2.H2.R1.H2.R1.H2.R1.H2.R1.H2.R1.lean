import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology Matrix
namespace SR
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ztL {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (mfderiv pM sM F p))
    (q:M) {x:SM.Base} (hx:x∈ zeA q):
    Function.Injective (fderiv ℝ (zaG F q) x):=by
  have hi:=((zrJ q) x hx).contMDiffAt
    ((zhJ q).mem_nhds hx)
  have hm:=(hF (zdn q x)).mdifferentiableAt (by simp)
  have hic:=hi.mdifferentiableAt (by simp)
  have hd:=mfderiv_comp x hm hic
  rw [mfderiv_eq_fderiv] at hd
  have hs:DifferentiableAt ℝ (F ∘ zdn q) x:=
    (hm.comp x hic).differentiableAt
  change Function.Injective (fderiv ℝ (sC ∘ (F ∘ zdn q)) x)
  rw [fderiv_comp x sC.differentiableAt hs,sC.fderiv,hd]
  exact sC.injective.comp ((hI _).comp (zUr q hx))
lemma ZaI {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (q p:M)
    (hp:p∈ (ccV q).source)
    (hI:Function.Injective (fderiv ℝ (zaG F q) (ccV q p)))
    {ξ:SM.Base}
    (hg:Good (zak (zaG F q) (ccV q p)) ξ):
    ∃ v w:SM.Base,
      zaf (zaG F p) v w (zbd p)≠ 0:=by
  let B:=zak (zaG F q) (ccV q p)
  have hB:B≠ 0:=by
    intro h
    exact hg.2 (by simp only [B,h,zaF,Pi.zero_apply,smul_zero,add_zero])
  have hbn:0 < ‖B‖ :=norm_pos_iff.mpr hB
  have hqn:0 < ‖zaF B (-ξ.2,ξ.1)‖ :=norm_pos_iff.mpr hg.2
  let ε:=‖zaF B (-ξ.2,ξ.1)‖/‖B‖
  have hε:0 < ε:=div_pos hqn hbn
  have hm:ε*‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖ :=
    le_of_eq (div_mul_cancel₀ _ hbn.ne')
  have hpp:p∈ (ccV p).source:=by
    rw [zcD]
    exact mem_chart_source Plane p
  have hx:zbd p∈ (zbL q p).source:=by
    have hh:=znM q p hpp hp
    simpa only [zzd,zIF] using hh
  obtain ⟨d,C,hd,hC,hbound⟩:=zDv q p
    (isCompact_singleton (x:=zbd p)) (singleton_subset_iff.mpr hx)
  have hb:=hbound (zbd p) (mem_singleton _)
  have he:zbL q p (zbd p)=ccV q p:=by
    have hh:=zwh q p hpp
    simpa only [zzd,zIF] using hh
  have hD:=zfX (fderiv ℝ (zaG F q) (ccV q p)) hI
  have ht:=zHV hF q p hx ξ hd hC hε
    (by simpa only [he,zaa] using hD) hb.1 hb.2
    (by simpa only [he] using hB) (by simpa only [he] using hm)
  have hn:zak (zaG F p) (zbd p)≠ 0:=ht.2.2.2
  by_contra! hzero
  apply hn
  funext i
  fin_cases i
  · exact hzero dx dx
  · exact hzero dx dy
  · exact hzero dy dy
namespace FS.SmoothingAtlas
open JP
variable [CompactSpace M] (A:SmoothingAtlas M)
lemma zYp (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {p:M}
    (hp:p∈ tsupport (A.weight i))
    (hI:Function.Injective (fderiv ℝ (sC ∘ A.zab i F)
      (pI (chart (i:M) p)))):
    Function.Injective (mfderiv pM sM F p):=by
  have hread:Function.Injective (fderiv ℝ (A.zab i F)
      (pI (chart (i:M) p))):=by
    have he:=(sC.hasFDerivAt.comp (pI (chart (i:M) p))
      ((A.zbl i hF).differentiable (by simp)
        (pI (chart (i:M) p))).hasFDerivAt).fderiv
    rw [he] at hI
    intro v w hv
    apply hI
    exact congrArg sC hv
  change Function.Injective (zbB F p)
  rw [A.zB3 i hF hp]
  exact hread.comp (pI.injective.comp
    ((zjK (i:M)).mfderiv_injective (A.weight_support i hp)))
lemma zEo {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (houter: ∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hgeom: ∀ p:M,∃ i:A.centers,p∈ tsupport (A.weight i)∧
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))∧
      ∃ ξ:SM.Base,
        Good (zak (sC ∘ A.zab i F)
          (pI (chart (i:M) p))) ξ):
    (∀ p,Function.Injective (mfderiv pM sM F p))∧
    (∀ p,∃ v w:SM.Base,
      zaf (zaG F p) v w (zbd p)≠ 0):=by
  constructor
  · intro p
    obtain ⟨i,hp,hi,_⟩:=hgeom p
    exact A.zYp i hF hp hi
  · intro p
    obtain ⟨i,hp,hi,ξ,hg⟩:=hgeom p
    have he:=A.zki F i (houter i) hp
    have hpoint:ccV (i:M) p=pI (chart (i:M) p):=by
      rw [zuL]
      rfl
    have hI:Function.Injective (fderiv ℝ (zaG F (i:M))
        (ccV (i:M) p)):=by
      rw [hpoint,← he.fderiv_eq]
      exact hi
    have hgood:Good (zak (zaG F (i:M))
        (ccV (i:M) p)) ξ:=by
      rw [hpoint,← (zg8 he).eq_of_nhds]
      exact hg
    exact ZaI hF (i:M) p
      (by simpa [zcD,chart] using A.weight_support i hp) hI hgood
end FS.SmoothingAtlas
end SR
end
section
open Manifold Filter
open scoped Topology
open scoped ContDiff
namespace SR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public structure zct (F:M→ Space) where
  vector:M→ Space
  smooth:ContMDiff pM sM ∞ vector
  unit: ∀ p,‖vector p‖ =1
  normal: ∀ p (v:TangentSpace pM p),
    inner ℝ (show Space from mfderiv pM sM F p v) (vector p)=0
lemma ZSu {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1)
    (p:M) (v:TangentSpace pM p):
    inner ℝ (show Space from mfderiv pM sM F p v) (-F p)=0:=by
  let q:Space→ ℝ:=fun y=>inner ℝ y y
  have hq:ContDiff ℝ ∞ q:=contDiff_id.inner ℝ contDiff_id
  have he:q ∘ F=fun _=>(1:ℝ):=by
    funext x
    change inner ℝ (F x) (F x)=1
    rw [real_inner_self_eq_norm_sq,hunit]
    norm_num
  have heq:q ∘ F=ᶠ[𝓝 p] (fun _=>(1:ℝ)):=Filter.Eventually.of_forall (congrFun he)
  have hd:=heq.mfderiv_eq (I:=pM) (I':=𝓘(ℝ))
  rw [mfderiv_comp p (hq.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,mfderiv_eq_fderiv] at hd
  have hv:=congrArg (fun L:TangentSpace pM p→L[ℝ] ℝ=>L v) hd
  let w:Space:=mfderiv pM sM F p v
  simp only [mfderiv_const] at hv
  change fderiv ℝ q (F p) w=0 at hv
  have hderiv:fderiv ℝ q (F p) w=2 * inner ℝ w (F p):=by
    change fderiv ℝ (fun y:Space=>inner ℝ y y) (F p) w=_
    rw [fderiv_inner_apply ℝ (f:=fun y:Space=>y) (g:=fun y:Space=>y)
      differentiableAt_id differentiableAt_id]
    simp only [fderiv_fun_id,ContinuousLinearMap.id_apply]
    change inner ℝ (F p) w + inner ℝ w (F p)=_
    rw [real_inner_comm (F p) w]
    ring
  change inner ℝ w (-F p)=0
  rw [inner_neg_right]
  linarith
public def zGQ {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1):
    zct F where
  vector p:= -F p
  smooth:=hF.neg
  unit p:=by simpa only [norm_neg] using hunit p
  normal:=ZSu hF hunit
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zmV (i:A.centers) (n:M→ Space):RField 4:=
  sC ∘ localize (i:M) (A.weight i) n ∘ pI.symm
public def zl2 (i:A.centers) (F n:M→ Space):RField 4:=fun x=>
  zaQ
    (zaa dx (sC ∘ A.zab i F) x)
    (zaa dy (sC ∘ A.zab i F) x)
    (A.zmV i n x)
lemma ZDP (i:A.centers) {n:M→ Space}
    (hn:ContMDiff pM sM ∞ n):
    ContDiff ℝ ∞ (A.zmV i n):=
  sC.contDiff.comp
    ((zdf (i:M) (A.weight_smooth i) (A.weight_support i) hn).comp
      pI.symm.contDiff)
omit [CompactSpace M] in
lemma ZDQ (i:A.centers) (n:M→ Space):
    tsupport (A.zmV i n) ⊆ tsupport (A.zaY i):=by
  apply closure_mono
  intro x hx
  contrapose! hx
  apply not_not.mpr
  have hw:A.zaY i x=0:=by
    simpa only [Function.mem_support,not_not] using hx
  clear hx
  have hx:=hw
  dsimp [zmV]
  by_cases hxt:pI.symm x∈ (chart (i:M)).target
  · simp only [zaY,zbk,Function.comp_apply,indicator_of_mem hxt] at hx
    simp [localize,hxt,hx]
  · simp [localize,hxt]
lemma ZDu (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ x∈ tsupport (A.zaY i),
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0):
    ContDiff ℝ ∞ (A.zl2 i F n):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport (A.zaY i)
  · exact zgI
      (zbK (sC.contDiff.comp (A.zbl i hF)) dx).contDiffAt
      (zbK (sC.contDiff.comp (A.zbl i hF)) dy).contDiffAt
      (A.ZDP i hn).contDiffAt (hD x hx)
  · have hz:A.zmV i n=ᶠ[𝓝 x] 0:=
      notMem_tsupport_iff_eventuallyEq.mp (fun hs=>hx (A.ZDQ i n hs))
    apply (contDiffAt_const (c:=(0:RVec 4))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp [zl2,hy,zaQ]
public def ze7 (F n:M→ Space):M→ Space:=
  A.zff (fun i=>sC.symm ∘ A.zl2 i F n)
lemma zNN {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0):
    ContMDiff pM sM ∞ (A.ze7 F n):=
  A.ztg _ (fun i=>sC.symm.contDiff.comp
    (A.ZDu i hF hn (hD i)))
omit [CompactSpace M] in
lemma zL3 (i:A.centers) (F n:M→ Space) {x:SM.Base}
    (hx:A.zaY i x=0):A.zl2 i F n x=0:=by
  have hz:A.zmV i n x=0:=by
    dsimp [zmV]
    by_cases hxt:pI.symm x∈ (chart (i:M)).target
    · simp only [zaY,zbk,Function.comp_apply,indicator_of_mem hxt] at hx
      simp [localize,hxt,hx]
    · simp [localize,hxt]
  simp [zl2,hz,zaQ]
lemma ZW4 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {p:M} (hp:p∈ tsupport (A.weight i)):
    fderiv ℝ (A.zab i F) (pI (chart (i:M) p))=
      (mfderiv pM sM F p).comp
        ((mfderiv 𝓘(ℝ,JP.Base) pM (chart (i:M)).symm
          (chart (i:M) p)).comp pI.symm.toContinuousLinearEquiv.toContinuousLinearMap):=by
  have hs:=A.weight_support i hp
  unfold zab
  rw [fderiv_comp _ ((A.zcx i hF).differentiable (by simp) _)
    pI.symm.differentiableAt]
  simp only [LinearIsometryEquiv.symm_apply_apply,pI.symm.fderiv]
  rw [A.zHE i hF ⟨p,hp,rfl⟩,
    zEc (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M) ((chart (i:M)).map_source hs),
    (chart (i:M)).left_inv hs]
  rfl
lemma zHF (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:M→ Space)
    (hn: ∀ p v,inner ℝ (show Space from mfderiv pM sM F p v) (n p)=0)
    {p:M} (hp:p∈ tsupport (A.weight i)) (u:SM.Base):
    zaa u (sC ∘ A.zab i F)
      (pI (chart (i:M) p)) ⬝ᵥ sC (n p)=0:=by
  rw [zaa,fderiv_comp _ sC.differentiableAt
    ((A.zbl i hF).differentiable (by simp) _),sC.fderiv,
    ContinuousLinearMap.comp_apply,A.ZW4 i hF hp]
  change sC (zbB F p _) ⬝ᵥ sC (n p)=0
  rw [zeQ]
  exact hn p _
lemma ZDt (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:M→ Space)
    (p:M) (hp:p∈ tsupport (A.weight i))
    (hD:gramDet
      (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    (v:TangentSpace pM p):
    inner ℝ (show Space from mfderiv pM sM F p v)
      (sC.symm (A.zl2 i F n
        (pI (chart (i:M) p))))=0:=by
  let x:=pI (chart (i:M) p)
  let u:=pI (zbB (chart (i:M)) p v)
  have hd:=congrArg (fun L:TangentSpace pM p→L[ℝ] Space=>L v)
    (A.zB3 i hF hp)
  simp only [ContinuousLinearMap.comp_apply] at hd
  have hc:=fderiv_comp x sC.differentiableAt
    ((A.zbl i hF).differentiable (by simp) x)
  have hpj:=zgb
    (zaa dx (sC ∘ A.zab i F) x)
    (zaa dy (sC ∘ A.zab i F) x)
    (A.zmV i n x) hD
  rw [← zeQ,ContinuousLinearEquiv.apply_symm_apply]
  change sC (zbB F p v) ⬝ᵥ _=0
  rw [hd]
  change sC (fderiv ℝ (A.zab i F) x u) ⬝ᵥ
    A.zl2 i F n x=0
  have heval:zaa u (sC ∘ A.zab i F) x=
      sC (fderiv ℝ (A.zab i F) x u):=by
    rw [zaa,hc,sC.fderiv]
    rfl
  rw [← heval,zh1]
  simp only [add_dotProduct,smul_dotProduct,zl2,hpj.1,hpj.2,
    smul_eq_mul,mul_zero,add_zero]
lemma Zdr {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:M→ Space)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0)
    (p:M) (v:TangentSpace pM p):
    inner ℝ (show Space from mfderiv pM sM F p v) (A.ze7 F n p)=0:=by
  classical
  change inner ℝ (zbB F p v) (A.ze7 F n p)=0
  unfold ze7 zff
  rw [Finset.sum_apply,inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hz:A.weight i p=0
  · by_cases hs:p∈ (chart (i:M)).source
    · have hx:A.zaY i (pI (chart (i:M) p))=0:=by
        simp [zaY,zbk,(chart (i:M)).map_source hs,
          (chart (i:M)).left_inv hs,hz]
      simp [restore,hs,A.zL3 i F n hx]
    · simp [restore,hs]
  · have hp:=subset_tsupport (A.weight i) hz
    have hs:=A.weight_support i hp
    have hx:pI (chart (i:M) p)∈ tsupport (A.zaY i):=by
      apply subset_tsupport
      simpa [zaY,zbk,(chart (i:M)).map_source hs,
        (chart (i:M)).left_inv hs] using hz
    simp only [restore,indicator_of_mem hs,Function.comp_apply,real_inner_smul_right]
    have hn:=A.ZDt i hF n p hp (hD i _ hx) v
    change inner ℝ (zbB F p v)
      (sC.symm (A.zl2 i F n
        (pI (chart (i:M) p))))=0 at hn
    rw [hn,mul_zero]
lemma XA1 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:M→ Space)
    (hn: ∀ p v,inner ℝ (show Space from mfderiv pM sM F p v) (n p)=0):
    A.ze7 F n=n:=by
  funext p
  have he (i:A.centers):
      restore (i:M) (A.outer i)
        ((sC.symm ∘ A.zl2 i F n) ∘ pI) p=
        (A.weight i p)^2 • n p:=by
    by_cases hs:p∈ (chart (i:M)).source
    · simp only [restore,indicator_of_mem hs,Function.comp_apply]
      by_cases hz:A.weight i p=0
      · have hx:A.zaY i (pI (chart (i:M) p))=0:=by
          simp [zaY,zbk,(chart (i:M)).map_source hs,
            (chart (i:M)).left_inv hs,hz]
        simp [A.zL3 i F n hx,hz]
      · have hp:=subset_tsupport (A.weight i) hz
        rw [A.outer_one i p hp,one_smul]
        have hL:A.zmV i n (pI (chart (i:M) p))=
            (A.weight i p)^2 • sC (n p):=by
          simp [zmV,localize,(chart (i:M)).map_source hs,
            (chart (i:M)).left_inv hs]
        rw [zl2,hL,(zmh _ _).map_smul,
          zxv _ _ _ (A.zHF i hF n hn hp dx)
            (A.zHF i hF n hn hp dy),map_smul,
          ContinuousLinearEquiv.symm_apply_apply]
    · have hz:A.weight i p=0:=image_eq_zero_of_notMem_tsupport
        (fun hp=>hs (A.weight_support i hp))
      simp [restore,hs,hz]
  simp only [ze7,zff,Finset.sum_apply,he,
    ← Finset.sum_smul,A.partition,one_smul]
public def XA2 {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0)
    (hne: ∀ p,A.ze7 F n p≠ 0):zct F where
  vector p:=‖A.ze7 F n p‖⁻¹ • A.ze7 F n p
  smooth:=by
    have hP:=A.zNN hF hn hD
    intro p
    have hi:=((contDiffAt_norm ℝ (n:=(∞ :ℕ∞ω)) (hne p)).inv
      (norm_ne_zero_iff.mpr (hne p))).contMDiffAt.comp p (hP p)
    exact hi.smul (hP p)
  unit p:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p))]
  normal p v:=by
    rw [real_inner_smul_right,A.Zdr hF n hD p v,mul_zero]
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open NF RM VF
lemma Xd6 {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {A B n:X→ Vec} (hA:Continuous A) (hB:Continuous B) (hn:Continuous n)
    (hD: ∀ x,gramDet (A x) (B x)≠ 0)
    (hunit: ∀ x,n x ⬝ᵥ n x=1)
    (hAn: ∀ x,A x ⬝ᵥ n x=0) (hBn: ∀ x,B x ⬝ᵥ n x=0)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ x,∀ A' B':Vec,
      ‖A'-A x‖ < δ→ ‖B'-B x‖ < δ→
      gramDet A' B'≠ 0∧zaQ A' B' (n x)≠ 0∧
      ‖normalize (zaQ A' B' (n x))-n x‖ < ε:=by
  let J:X→ zbI:=fun x=> ![A x,B x,n x,0,0]
  have hJ:Continuous J:=by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hn
    · exact continuous_const
    · exact continuous_const
  have hnormal (x:X):zpg (J x)=n x:=
    zxv _ _ _ (hAn x) (hBn x)
  have hreg (x:X):J x∈ zcG:=by
    refine ⟨hD x,?_⟩
    rw [hnormal]
    intro hz
    have hh:=hunit x
    norm_num [hz] at hh
  have hpref (x:X):zbt (J x)=n x:=by
    change normalize (zpg (J x))=n x
    rw [hnormal,zFa (hunit x)]
  obtain ⟨δ,hδ,hclose⟩:=zvY (isCompact_range hJ)
    (by rintro _ ⟨x,rfl⟩; exact hreg x) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x A' B' hA' hB'
  let H:zbI:= ![A',B',n x,0,0]
  have herr:‖H-J x‖ < δ:=by
    have hbnd:‖H-J x‖ ≤ max ‖A'-A x‖ ‖B'-B x‖ :=by
      apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp [H,J]
      · simp [H,J]
      · simp [H,J]
    exact hbnd.trans_lt (max_lt hA' hB')
  obtain ⟨hregular,hnear⟩:=hclose (J x) (mem_range_self x) H herr
  have hnnear:‖zbt H-zbt (J x)‖ < ε:=by
    exact ((norm_fst_le (zjA H-zjA (J x)).1).trans
      (norm_fst_le (zjA H-zjA (J x)))).trans_lt hnear
  rw [hpref] at hnnear
  exact ⟨hregular.1,hregular.2,hnnear⟩
lemma Xt5 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U:Set E} (hU:IsOpen U) {A B n:E→ Vec}
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U) (hn:ContDiffOn ℝ ∞ n U)
    (hD: ∀ x∈ U,gramDet (A x) (B x)≠ 0)
    (hp: ∀ x∈ U,zaQ (A x) (B x) (n x)≠ 0):
    ContDiffOn ℝ ∞ (fun x=>normalize (zaQ (A x) (B x) (n x))) U:=by
  intro x hx
  exact (zoa
    (zgI (hA.contDiffAt (hU.mem_nhds hx))
      (hB.contDiffAt (hU.mem_nhds hx)) (hn.contDiffAt (hU.mem_nhds hx)) (hD x hx))
    (hp x hx)).contDiffWithinAt
end SR.za2
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR.FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpN (i:A.centers) (F n:M→ Space) (p:M):Space:=
  sC.symm (zaQ
    (zaa dx (sC ∘ A.zab i F)
      (pI (chart (i:M) p)))
    (zaa dy (sC ∘ A.zab i F)
      (pI (chart (i:M) p))) (sC (n p)))
lemma ZDO (i:A.centers) (n:M→ Space) {p:M}
    (hp:p∈ (chart (i:M)).source):
    A.zmV i n (pI (chart (i:M) p))=
      (A.weight i p)^2 • sC (n p):=by
  simp [zmV,localize,(chart (i:M)).map_source hp,
    (chart (i:M)).left_inv hp]
lemma ZPm (i:A.centers) (F n:M→ Space) (p:M):
    restore (i:M) (A.outer i)
      ((sC.symm ∘ A.zl2 i F n) ∘ pI) p=
        (A.weight i p)^2 • A.zpN i F n p:=by
  by_cases hs:p∈ (chart (i:M)).source
  · simp only [restore,indicator_of_mem hs,Function.comp_apply]
    by_cases hz:A.weight i p=0
    · have hx:A.zaY i (pI (chart (i:M) p))=0:=by
        simp [zaY,zbk,(chart (i:M)).map_source hs,
          (chart (i:M)).left_inv hs,hz]
      simp [A.zL3 i F n hx,hz]
    · have hp:=subset_tsupport (A.weight i) hz
      rw [A.outer_one i p hp,one_smul,zl2,
        A.ZDO i n hs,(zmh _ _).map_smul,
        map_smul]
      rfl
  · have hz:A.weight i p=0:=image_eq_zero_of_notMem_tsupport
      (fun hp=>hs (A.weight_support i hp))
    simp [restore,hs,hz]
lemma ZL3 (F n:M→ Space) (p:M):
    A.ze7 F n p=
      ∑ i:A.centers,(A.weight i p)^2 • A.zpN i F n p:=by
  unfold ze7 zff
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact A.ZPm i F n p
lemma ZL6 (F n:M→ Space) (p:M):
    A.ze7 F n p - n p=
      ∑ i:A.centers,(A.weight i p)^2 • (A.zpN i F n p - n p):=by
  rw [A.ZL3]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,A.partition,one_smul]
lemma ZL5 (F n:M→ Space) (p:M) {ε:ℝ}
    (hlocal: ∀ i:A.centers,A.weight i p≠ 0→
      ‖A.zpN i F n p - n p‖ ≤ ε):
    ‖A.ze7 F n p - n p‖ ≤ ε:=by
  rw [A.ZL6]
  calc
    _≤ ∑ i:A.centers,‖(A.weight i p)^2 • (A.zpN i F n p - n p)‖ :=
      norm_sum_le _ _
    _≤ ∑ i:A.centers,(A.weight i p)^2 * ε:=by
      apply Finset.sum_le_sum
      intro i _
      by_cases hz:A.weight i p=0
      · simp [hz]
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hlocal i hz) (sq_nonneg _)
    _=ε:=by rw [← Finset.sum_mul,A.partition,one_mul]
lemma ZL4 (F n:M→ Space) (p:M)
    (hn:‖n p‖ =1) (hclose:‖A.ze7 F n p - n p‖ < 1):
    A.ze7 F n p≠ 0:=by
  intro hz
  simp [hz,hn] at hclose
end SmoothingAtlas
end SR.FS
namespace SR.za2
open RM NF VF
lemma ZpA {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {A B n:X→ Vec} (hA:Continuous A) (hB:Continuous B) (hn:Continuous n)
    (hD: ∀ x,gramDet (A x) (B x)≠ 0)
    (hunit: ∀ x,n x ⬝ᵥ n x=1)
    (hAn: ∀ x,A x ⬝ᵥ n x=0) (hBn: ∀ x,B x ⬝ᵥ n x=0)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ x,∀ A' B':Vec,
      ‖A'-A x‖ < δ→ ‖B'-B x‖ < δ→
      gramDet A' B'≠ 0∧‖zaQ A' B' (n x)-n x‖ < ε:=by
  let J:X→ zbI:=fun x=> ![A x,B x,n x,0,0]
  have hJ:Continuous J:=by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hn
    · exact continuous_const
    · exact continuous_const
  have he (x:X):zpg (J x)=n x:=
    zxv _ _ _ (hAn x) (hBn x)
  have hreg:Set.range J ⊆ zcG:=by
    rintro _ ⟨x,rfl⟩
    refine ⟨hD x,?_⟩
    rw [he]
    intro hz
    have hh:=hunit x
    norm_num [hz] at hh
  have hK:=isCompact_range hJ
  obtain ⟨r,hr,hsub⟩:=hK.exists_cthickening_subset_open zz1 hreg
  have hc:ContinuousOn zpg (Metric.cthickening r (Set.range J)):=
    fun H hH=>(zyW (hsub hH).1).continuousAt.continuousWithinAt
  obtain ⟨d,hd,hclose⟩:=Metric.uniformContinuousOn_iff.mp
    (hK.cthickening.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro x A' B' hA' hB'
  let H:zbI:= ![A',B',n x,0,0]
  have herr:‖H-J x‖ < min r d:=by
    have hbnd:‖H-J x‖ ≤ max ‖A'-A x‖ ‖B'-B x‖ :=by
      apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp [H,J]
      · simp [H,J]
      · simp [H,J]
    exact hbnd.trans_lt (max_lt hA' hB')
  have hH:H∈ Metric.cthickening r (Set.range J):=
    Metric.thickening_subset_cthickening r (Set.range J)
      (Metric.mem_thickening_iff.mpr ⟨J x,mem_range_self x,by
        simpa only [dist_eq_norm] using herr.trans_le (min_le_left r d)⟩)
  have hJ':J x∈ Metric.cthickening r (Set.range J):=
    Metric.self_subset_cthickening (Set.range J) (mem_range_self x)
  have hh:=hclose H hH (J x) hJ' (by
    simpa only [dist_eq_norm] using herr.trans_le (min_le_right r d))
  refine ⟨(hsub hH).1,?_⟩
  change ‖zpg H-n x‖ < ε
  simpa only [dist_eq_norm,he] using hh
end SR.za2
end
section
open Set Manifold
open scoped ContDiff
namespace SR.zcR
lemma ZM3 {u:Space} (hu:u≠ 0):‖zdr u‖ =1:=by
  rw [zdr,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
lemma ZM2 {u v:Space} (hu:u≠ 0) (hv:‖v‖ =1):
    ‖zdr u-v‖ ≤ 2*‖u-v‖ :=by
  have hn:0 < ‖u‖ :=norm_pos_iff.mpr hu
  have he:‖zdr u-u‖ = |1-‖u‖| :=by
    have he:‖u‖⁻¹ • u-u=(‖u‖⁻¹-1) • u:=by rw [sub_smul,one_smul]
    rw [zdr,he,norm_smul,Real.norm_eq_abs]
    calc
      |‖u‖⁻¹-1| *‖u‖ = |(‖u‖⁻¹-1)*‖u‖| :=by rw [abs_mul,abs_of_nonneg hn.le]
      _= |1-‖u‖| :=by congr 1; field_simp
  have habs: |1-‖u‖| ≤ ‖u-v‖ :=by
    rw [abs_sub_comm,← hv]
    exact abs_norm_sub_norm_le u v
  calc
    ‖zdr u-v‖ ≤ ‖zdr u-u‖+‖u-v‖ :=norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤ 2*‖u-v‖ :=by rw [he]; linarith
end SR.zcR
namespace SR.FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zef (F n:M→ Space):M→ Space:=
  zcR.zdr ∘ A.ze7 F n
lemma Zip {F n:M→ Space} {U:Set M}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0)
    (hne: ∀ p∈ U,A.ze7 F n p≠ 0):
    ContMDiffOn pM sM ∞ (A.zef F n) U∧
      (∀ p∈ U,‖A.zef F n p‖ =1)∧
      (∀ p∈ U,∀ v:TangentSpace pM p,
        inner ℝ (zbB F p v) (A.zef F n p)=0):=by
  have hP:=A.zNN hF hn hD
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact ((zcR.zBa (hne p hp)).contMDiffAt.comp p (hP p)).contMDiffWithinAt
  · intro p hp
    exact zcR.ZM3 (hne p hp)
  · intro p hp v
    change inner ℝ (zbB F p v)
      (‖A.ze7 F n p‖⁻¹ • A.ze7 F n p)=0
    have hh:=A.Zdr hF n hD p v
    change inner ℝ (zbB F p v) (A.ze7 F n p)=0 at hh
    rw [real_inner_smul_right,hh,mul_zero]
omit [CompactSpace M] in
lemma ZWw {F n:M→ Space} {p:M} {δ:ℝ}
    (hn:‖n p‖ =1) (hδ:δ < 1)
    (hlocal: ∀ i:A.centers,A.weight i p≠ 0→
      ‖A.zpN i F n p - n p‖ ≤ δ):
    A.ze7 F n p≠ 0∧
      ‖A.zef F n p-n p‖ ≤ 2*δ:=by
  have hb:=A.ZL5 F n p hlocal
  have hne:=A.ZL4 F n p hn (hb.trans_lt hδ)
  exact ⟨hne,(zcR.ZM2 hne hn).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zou (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hunit: ∀ p,‖n p‖ =1)
    (hN: ∀ p v,inner ℝ (zbB F p v) (n p)=0)
    (hD: ∀ p∈ tsupport (A.weight i),
      gramDet (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ G:M→ Space,∀ p∈ tsupport (A.weight i),
      ‖zaa dx (sC ∘ A.zab i G)
        (pI (chart (i:M) p))-
        zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p))‖ < δ→
      ‖zaa dy (sC ∘ A.zab i G)
        (pI (chart (i:M) p))-
        zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p))‖ < δ→
      ‖A.zpN i G n p-n p‖ < ε:=by
  let S:={p:M // p∈ tsupport (A.weight i)}
  let:CompactSpace S:=isCompact_iff_compactSpace.mp (isClosed_tsupport (A.weight i)).isCompact
  let c:S→ SM.Base:=fun p=>pI (chart (i:M) p.1)
  have hc:Continuous c:=pI.continuous.comp
    (((chart (i:M)).continuousOn.mono (A.weight_support i)).domRestrict)
  have hread:=sC.contDiff.comp (A.zbl i hF)
  have hX:=(zbK hread dx).continuous.comp hc
  have hY:=(zbK hread dy).continuous.comp hc
  have hnn:Continuous (fun p:S=>sC (n p.1)):=
    sC.continuous.comp (hn.continuous.comp continuous_subtype_val)
  let L:=‖sC.symm.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  obtain ⟨δ,hδ,hnear⟩:=za2.ZpA hX hY hnn
    (fun p=>hD p.1 p.2) (fun p=>by
      rw [zeQ,real_inner_self_eq_norm_sq,hunit]; norm_num)
    (fun p=>A.zHF i hF n hN p.2 dx)
    (fun p=>A.zHF i hF n hN p.2 dy) (div_pos hε (by positivity:0 < L+1))
  refine ⟨δ,hδ,?_⟩
  intro G p hp hx hy
  have hh:=(hnear ⟨p,hp⟩ _ _ hx hy).2
  let r:=zaQ
    (zaa dx (sC ∘ A.zab i G) (c ⟨p,hp⟩))
    (zaa dy (sC ∘ A.zab i G) (c ⟨p,hp⟩))
    (sC (n p))-sC (n p)
  change ‖r‖ < ε/(L+1) at hh
  have he:A.zpN i G n p-n p=sC.symm r:=by
    simp only [r,zpN,map_sub,ContinuousLinearEquiv.symm_apply_apply,c]
  rw [he]
  calc
    ‖sC.symm r‖ ≤ L*‖r‖ :=sC.symm.toContinuousLinearMap.le_opNorm r
    _≤ (L+1)*‖r‖ :=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L+1)*(ε/(L+1)):=mul_lt_mul_of_pos_left hh (by positivity)
    _=ε:=mul_div_cancel₀ _ (by positivity)
lemma zSH {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hunit: ∀ p,‖n p‖ =1)
    (hN: ∀ p v,inner ℝ (zbB F p v) (n p)=0)
    (hD: ∀ i p,p∈ tsupport (A.weight i)→
      gramDet (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ G:M→ Space,∀ p:M,
      (∀ i:A.centers,A.weight i p≠ 0→ ∀ v∈ ({dx,dy}:Set SM.Base),
        ‖zaa v (sC ∘ A.zab i G)
          (pI (chart (i:M) p))-
          zaa v (sC ∘ A.zab i F)
          (pI (chart (i:M) p))‖ < δ)→
      A.ze7 G n p≠ 0∧
        ‖A.zef G n p-n p‖ < ε:=by
  classical
  let η:=min (1/2:ℝ) (ε/3)
  have hη:0 < η:=lt_min (by norm_num) (by positivity)
  have hi:=fun i=>A.Zou i hF hn hunit hN (hD i) hη
  choose d hd hnear using hi
  obtain ⟨δ,hδ,_,hle⟩:=zgo d hd
  refine ⟨δ,hδ,?_⟩
  intro G p hp
  have hh:=A.ZWw (F:=G) (p:=p) (hunit p)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num:(1/2:ℝ)<1)) (fun i hz=>
      (hnear i G p (subset_tsupport _ hz)
        ((hp i hz dx (by simp)).trans_le (hle i))
        ((hp i hz dy (by simp)).trans_le (hle i))).le)
  exact ⟨hh.1,hh.2.trans_lt (by have:=min_le_right (1/2:ℝ) (ε/3); dsimp [η] at *; linarith)⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai
lemma zai.Good.ZUM {n:ℕ} {B:Fin 3→ RVec n} {ξ:Base}
    (h:Good B ξ):B≠ 0:=by
  intro hz
  apply h.2
  simp [hz,zaF]
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZjO {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (q p:M) {a:M}
    (hap:a∈ (ccV p).source) (haq:a∈ (ccV q).source)
    (ξ:Base)
    (hD:NF.gramDet
      (zaa dx (zaG F q) (ccV q a))
      (zaa dy (zaG F q) (ccV q a))≠ 0)
    (hgood:Good (zak (zaG F q) (ccV q a)) ξ):
    Good (zak (zaG F p) (ccV p a))
      (zcE q p ξ a):=by
  let B:=zak (zaG F q) (ccV q a)
  let c:=‖zaF B (-ξ.2,ξ.1)‖
  let ε:=c/(‖B‖+1)
  have hc:0 < c:=norm_pos_iff.mpr hgood.2
  have hd:0 < ‖B‖+1:=by positivity
  have hε:0 < ε:=div_pos hc hd
  have hm:ε*‖B‖ ≤ c:=by
    calc
      ε*‖B‖ ≤ ε*(‖B‖+1):=mul_le_mul_of_nonneg_left (by linarith) hε.le
      _=c:=by dsimp [ε]; field_simp
  obtain ⟨η,L,_,_,ht⟩:=Zph
    (K:=({a}:Set M)) isCompact_singleton q p
    (fun x hx=>by simpa only [mem_singleton_iff.mp hx] using hap)
    (fun x hx=>by simpa only [mem_singleton_iff.mp hx] using haq)
  have hx:ccV p a∈ ccV p '' ({a}:Set M):=
    ⟨a,by simp,rfl⟩
  have he:=zwh q p hap
  have hresult:=ht F hF (ccV p a) hx ξ ε hε
    (by simpa only [he] using hD)
    (by simpa only [he] using hgood.ZUM)
    (by simpa only [he] using hm)
  have hx':=znM q p hap haq
  simpa only [zcE,zQ0 q p ξ hx'] using hresult.2.2.1
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai
open JP (pI)
open JP.Perturbation (zad)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zZz {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (Q:A.centers→ zaT)
    (houter: ∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hImm: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hpure: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (a:A.centers × Fin 3) (k:A.centers)
    {p:M} (hpa:p∈ tsupport (A.weight a.1)) (hpk:p∈ tsupport (A.weight k)):
    Good (zak (sC ∘ A.zab k F) (ccV (k:M) p))
      (zaz (A.zab k (A.zej Q (fun _ _=>1) a))
        (ccV (k:M) p)):=by
  have hpA:p∈ (ccV (a.1:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support a.1 hpa
  have hpK:p∈ (ccV (k:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support k hpk
  have hxA:ccV (a.1:M) p∈
      (zad (A.zan a.1):Set SM.Base):=by
    exact ⟨chart (a.1:M) p,⟨p,hpa,rfl⟩,rfl⟩
  have heA:=A.zki F a.1 (houter a.1) hpa
  have hdA:=heA.fderiv_eq (𝕜:=ℝ)
  have hsA:=(zg8 heA).eq_of_nhds
  have hi:=hImm a.1 _ hxA
  have hg:=hpure a.1 a.2 _ hxA
  change fderiv ℝ (sC ∘ A.zab a.1 F) (ccV (a.1:M) p)=
    fderiv ℝ (zaG F (a.1:M)) (ccV (a.1:M) p) at hdA
  change zak (sC ∘ A.zab a.1 F) (ccV (a.1:M) p)=
    zak (zaG F (a.1:M)) (ccV (a.1:M) p) at hsA
  rw [hdA] at hi
  rw [hsA] at hg
  have ht:=ZjO hF (a.1:M) (k:M) hpK hpA ((Q a.1).ξ a.2)
    (zfX _ hi) hg
  have heK:=A.zki F k (houter k) hpk
  have hsK:=(zg8 heK).eq_of_nhds
  change zak (sC ∘ A.zab k F) (ccV (k:M) p)=
    zak (zaG F (k:M)) (ccV (k:M) p) at hsK
  rw [hsK,A.ZDd Q (fun _ _=>1) a k houter hpa hpk,
    one_smul]
  exact ht
end SmoothingAtlas
end SR.FS
end
section
open Set
namespace SR.zai
open SM RM
lemma Zyy {ι X:Type*} [TopologicalSpace X] {n:ℕ}
    (K:ι→ ι→ Set X) (hK: ∀ a b,IsCompact (K a b))
    (hKs: ∀ a b,K a b=K b a)
    (B:X→ Fin 3→ RVec n) (ξ:ι→ X→ Base)
    (hB:Continuous B) (hξ: ∀ a,Continuous (ξ a))
    (hgood: ∀ a b,a≠ b→ ∀ x∈ K a b,Good (B x) (ξ a x))
    (s:Finset ι):
    ∃ w:ι→ ℝ,(∀ a∈ s,0 < w a)∧
      ∀ a∈ s,∀ b∈ s,a≠ b→ ∀ x∈ K a b,
        Good (B x) (w a • ξ a x + w b • ξ b x)∧
        Good (B x) (w a • ξ a x - w b • ξ b x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>
      refine ⟨fun _=>1,?_,?_⟩ <;> simp
  | @insert a s ha ih=>
      obtain ⟨w,hw,hpairs⟩:=ih
      let: ∀ b:{b // b∈ s},CompactSpace (K a b.1):=
        fun b=>isCompact_iff_compactSpace.mp (hK a b.1)
      obtain ⟨lam,hlam,hdominant⟩:=zWs
        (ι:={b // b∈ s}) (X:=fun b=>K a b.1)
        (fun _ x=>B x.1) (fun _ x=>ξ a x.1) (fun b x=>ξ b.1 x.1)
        (fun _=>hB.comp continuous_subtype_val)
        (fun _=>(hξ a).comp continuous_subtype_val)
        (fun b=>(hξ b.1).comp continuous_subtype_val)
        (fun b x=>hgood a b.1 (fun hab=>ha (hab.symm ▸ b.2)) x.1 x.2)
        (fun b=>w b.1)
      let w':=Function.update w a lam
      have hw'a:w' a=lam:=Function.update_self a lam w
      have hw'old (b:ι) (hb:b∈ s):w' b=w b:=by
        exact Function.update_of_ne (fun hba:b=a=>ha (hba ▸ hb)) lam w
      refine ⟨w',?_,?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with hba | hb
        · rw [hba,hw'a]
          exact hlam
        · rw [hw'old b hb]
          exact hw b hb
      · intro b hb c hc hbc x hx
        rcases Finset.mem_insert.mp hb with hba | hb
        · subst b
          have hc':c∈ s:=(Finset.mem_insert.mp hc).resolve_left hbc.symm
          rw [hw'a,hw'old c hc']
          exact hdominant ⟨c,hc'⟩ ⟨x,hx⟩
        · rcases Finset.mem_insert.mp hc with hca | hc
          · subst c
            have hxa:x∈ K a b:=by rwa [hKs a b]
            have hh:=hdominant ⟨b,hb⟩ ⟨x,hxa⟩
            rw [hw'old b hb,hw'a]
            refine ⟨?_,?_⟩
            · simpa only [add_comm] using hh.1
            · simpa only [neg_sub] using zub hh.2
          · rw [hw'old b hb,hw'old c hc]
            exact hpairs b hb c hc hbc x hx
lemma Zx4 {ι X:Type*} [Finite ι] [TopologicalSpace X] {n:ℕ}
    (K:ι→ ι→ Set X) (hK: ∀ a b,IsCompact (K a b))
    (hKs: ∀ a b,K a b=K b a)
    (B:X→ Fin 3→ RVec n) (ξ:ι→ X→ Base)
    (hB:Continuous B) (hξ: ∀ a,Continuous (ξ a))
    (hgood: ∀ a b,a≠ b→ ∀ x∈ K a b,Good (B x) (ξ a x)):
    ∃ w:ι→ ℝ,(∀ a,0 < w a)∧
      ∀ a b,a≠ b→ ∀ x∈ K a b,
        Good (B x) (w a • ξ a x + w b • ξ b x)∧
        Good (B x) (w a • ξ a x - w b • ξ b x):=by
  classical
  let:Fintype ι:=Fintype.ofFinite ι
  obtain ⟨w,hw,hpairs⟩:=Zyy K hK hKs B ξ hB hξ hgood
    (Finset.univ:Finset ι)
  exact ⟨w,fun a=>hw a (Finset.mem_univ a),
    fun a b=>hpairs a (Finset.mem_univ a) b (Finset.mem_univ b)⟩
end SR.zai
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai
open JP.Perturbation (zad)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZwD {ι:Type*} [Finite ι]
    {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (φ:ι→ M→ ℝ) (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a))
    (hImm: ∀ k p,p∈ tsupport (A.weight k)→ Function.Injective
      (fderiv ℝ (sC ∘ A.zab k F) (ccV (k:M) p)))
    (hgood: ∀ k a p,p∈ tsupport (A.weight k)→ p∈ S a→
      Good (zak (sC ∘ A.zab k F)
        (ccV (k:M) p))
        (zaz (A.zab k (φ a)) (ccV (k:M) p))):
    ∃ w:ι→ ℝ,(∀ a,0 < w a)∧
      ∀ k a b,a≠ b→ ∀ p,p∈ tsupport (A.weight k)→ p∈ S a→ p∈ S b→
        Good (zak (sC ∘ A.zab k F)
          (ccV (k:M) p))
          (w a • zaz (A.zab k (φ a)) (ccV (k:M) p) +
           w b • zaz (A.zab k (φ b)) (ccV (k:M) p))∧
        Good (zak (sC ∘ A.zab k F)
          (ccV (k:M) p))
          (w a • zaz (A.zab k (φ a)) (ccV (k:M) p) -
           w b • zaz (A.zab k (φ b)) (ccV (k:M) p)):=by
  classical
  let X:=Σ k:A.centers,↥(tsupport (A.weight k))
  let: ∀ k:A.centers,CompactSpace ↥(tsupport (A.weight k)):=
    fun k=>isCompact_iff_compactSpace.mp (isClosed_tsupport (A.weight k)).isCompact
  let point:X→ M:=fun x=>x.2.1
  have hpoint:Continuous point:=continuous_sigma fun _=>continuous_subtype_val
  let B:X→ Fin 3→ RVec 4:=fun x=>
    zak (sC ∘ A.zab x.1 F)
      (ccV (x.1:M) x.2.1)
  let ξ:ι→ X→ Base:=fun a x=>
    zaz (A.zab x.1 (φ a)) (ccV (x.1:M) x.2.1)
  have hc (k:A.centers):Continuous
      (fun p: ↥(tsupport (A.weight k))=>ccV (k:M) p.1):=
    (ccV (k:M)).continuousOn.comp_continuous continuous_subtype_val
      (fun p=>by simpa only [zcD,chart_source] using A.weight_support k p.2)
  have hB:Continuous B:=by
    apply continuous_sigma
    intro k
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ContinuousAt.comp (f:=fun p: ↥(tsupport (A.weight k))=>
      ccV (k:M) p.1) ((zv4
      (sC.contDiff.comp (A.zbl k hF)) _
      (zfX _ (hImm k p.1 p.2))).continuousAt) (hc k).continuousAt
  have hξ (a:ι):Continuous (ξ a):=continuous_sigma fun k=>
    (zv7 (A.zbl k (hφ a))).comp (hc k)
  let K:ι→ ι→ Set X:=fun a b=>point ⁻¹' (S a ∩ S b)
  have hK (a b:ι):IsCompact (K a b):=
    ((hS a).inter (hS b)).preimage hpoint |>.isCompact
  have hKs (a b:ι):K a b=K b a:=by simp only [K,inter_comm]
  obtain ⟨w,hw,hpairs⟩:=Zx4 K hK hKs B ξ hB hξ
    (fun a _ _ x hx=>hgood x.1 a x.2.1 x.2.2 hx.1)
  refine ⟨w,hw,?_⟩
  intro k a b hab p hp hpa hpb
  exact hpairs a b hab ⟨k,⟨p,hp⟩⟩ ⟨hpa,hpb⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
lemma ZIF (c:ℝ) (ξ:SM.Base):
    za5 (c • ξ)=c • za5 ξ:=by
  apply ContinuousLinearMap.ext
  intro x
  change za5 (c • ξ) x=c * za5 ξ x
  simp only [zg6,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
namespace FS
open zai
open JP (pI)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zz8 (Q:A.centers→ zaT)
    (w:A.centers→ Fin 3→ ℝ) (a:A.centers × Fin 3):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zej Q w a):=
  ze2 (a.1:M) (A.outer_smooth a.1) (A.outer_support a.1)
    ((za5 (w a.1 a.2 • (Q a.1).ξ a.2)).contDiff.comp pI.contDiff)
lemma ZDe (Q:A.centers→ zaT)
    (w:A.centers→ Fin 3→ ℝ) (a:A.centers × Fin 3):
    A.zej Q w a=w a.1 a.2 • A.zej Q (fun _ _=>1) a:=by
  unfold zej
  simp only [one_smul]
  have he:za5 (w a.1 a.2 • (Q a.1).ξ a.2) ∘ pI=
      w a.1 a.2 • (za5 ((Q a.1).ξ a.2) ∘ pI):=by
    funext x
    rw [ZIF]
    rfl
  rw [he,ZeL]
lemma ZW7 {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k:A.centers) (c:ℝ) (F:M→ V):
    A.zab k (c • F)=c • A.zab k F:=by
  funext x
  change localize (k:M) (A.outer k) (c • F) (pI.symm x)=_
  rw [zuk]
  rfl
variable [CompactSpace M]
lemma ZDb (Q:A.centers→ zaT)
    (w:A.centers→ Fin 3→ ℝ) (a:A.centers × Fin 3) (k:A.centers)
    (x:SM.Base):
    zaz (A.zab k (A.zej Q w a)) x=
      w a.1 a.2 •
        zaz (A.zab k (A.zej Q (fun _ _=>1) a)) x:=by
  rw [A.ZDe Q w a,A.ZW7]
  exact zqB
    ((A.zbl k (A.zz8 Q (fun _ _=>1) a)).differentiable
      (by simp) x) _
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai
open JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zwt {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (Q:A.centers→ zaT)
    (houter: ∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hImm: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hpure: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j)):
    ∃ w:A.centers→ Fin 3→ ℝ,(∀ i j,0 < w i j)∧
      ∀ k l x,x∈ (zad
        (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
          (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
        Good (zak (sC ∘ A.zab k F) x)
          (zaz (zaB (A.zc8 (A.zej Q w) k l)) x):=by
  classical
  let φ:=A.zej Q (fun _ _=>1)
  have hφ (a:A.centers × Fin 3):ContMDiff pM 𝓘(ℝ) ∞ (φ a):=
    A.zz8 Q (fun _ _=>1) a
  have hpoint (k:A.centers) (p:M) (hp:p∈ tsupport (A.weight k)):
      ccV (k:M) p∈ (zad (A.zan k):Set SM.Base):=
    ⟨chart (k:M) p,⟨p,hp,rfl⟩,rfl⟩
  obtain ⟨v,hv,hpairs⟩:=A.ZwD hF φ hφ
    (fun a:A.centers × Fin 3=>tsupport (A.weight a.1)) (fun _=>isClosed_tsupport _)
    (fun k p hp=>hImm k _ (hpoint k p hp))
    (fun k a p hpk hpa=>A.zZz hF Q houter hImm hpure a k hpa hpk)
  let w:A.centers→ Fin 3→ ℝ:=fun i j=>v (i,j)
  refine ⟨w,fun i j=>hv (i,j),?_⟩
  intro k l x hx
  change x∈ pI '' ((chart (k:M)) ''
    (tsupport (A.weight k) ∩ zr6
      (fun a:A.centers × Fin 3=>tsupport (A.weight a.1)) l)) at hx
  rcases hx with ⟨y,⟨p,⟨hpk,hpl⟩,rfl⟩,rfl⟩
  have he:zaB (A.zc8 (A.zej Q w) k l)=
      zgv (fun a=>A.zab k (A.zej Q w a)) l:=by
    funext z
    simp only [zaB,zc8,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  change Good (zak (sC ∘ A.zab k F)
    (ccV (k:M) p))
    (zaz (zgv (fun a=>A.zab k (A.zej Q w a)) l)
      (ccV (k:M) p))
  have hd (a:A.centers × Fin 3):=
    (A.zbl k (A.zz8 Q w a)).differentiable (by simp)
      (ccV (k:M) p)
  have hscale (a:A.centers × Fin 3):
      zaz (A.zab k (A.zej Q w a)) (ccV (k:M) p)=
        v a • zaz (A.zab k (φ a)) (ccV (k:M) p):=by
    exact A.ZDb Q w a k _
  rcases l with a | ⟨a,b,c⟩
  · change Good _ (zaz ((2:ℝ) • A.zab k (A.zej Q w a)) _)
    rw [zqB (hd a) 2,hscale]
    exact zqg (by norm_num:(2:ℝ)≠ 0)
      (zqg (hv a).ne' (A.zZz hF Q houter hImm hpure a k hpl hpk))
  · have hpairs':=hpairs k a b.1 b.2.symm p hpk hpl.1 hpl.2
    cases c
    · change Good _ (zaz
        (A.zab k (A.zej Q w a) +
         A.zab k (A.zej Q w b.1)) _)
      rw [zM9 (hd a) (hd b.1),hscale,hscale]
      exact hpairs'.1
    · change Good _ (zaz
        (A.zab k (A.zej Q w a) -
         A.zab k (A.zej Q w b.1)) _)
      rw [zNb (hd a) (hd b.1),hscale,hscale]
      exact hpairs'.2
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open zae
open JP (pI)
open JP.Perturbation (zad)
local instance XsH:NormedAddCommGroup TF:=inferInstance
local instance XsI:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XsF: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XsG: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XsJ (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XsK (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma ZFe (g:SmoothMetric M):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (g.inner p)):=g.contMDiff
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zhs (g:SmoothMetric M) (i:A.centers)
    {p:M} (hp:p∈ (chart (i:M)).source) (v w:Plane):
    A.zdm A.zap i g.inner p v w=
      evaluate (zbP g (i:M) (ccV (i:M) p))
        (za9 v) (za9 w):=by
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  have hp':p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using hp
  have hc:=A.zPE i g.inner hp
    ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p v)
    ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p w)
  simp only [Trivialization.continuousLinearMapAt_symmL _ ht] at hc
  have hm:=zDr g (i:M) hp'
    ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p v)
    ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p w)
  rw [A.zze i hp] at hm
  change evaluate (zbP g (i:M) (ccV (i:M) p))
      (za9
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p
          ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p v)))
      (za9
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p
          ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p w)))=
      g.inner p
        ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p v)
        ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p w) at hm
  simp only [Trivialization.continuousLinearMapAt_symmL _ ht] at hm
  exact hc.trans hm.symm
lemma zHi (g:SmoothMetric M) (i:A.centers)
    {p:M} (hp:p∈ tsupport (A.weight i)):
    A.zaw i g.inner (pI (chart (i:M) p))=
      zbP g (i:M) (ccV (i:M) p):=by
  change A.zbw i g.inner
    (pI.symm (pI (chart (i:M) p)))=_
  rw [LinearIsometryEquiv.symm_apply_apply,A.zpu i g.inner hp]
  ext k
  rw [zK3,A.Zhs g i (A.weight_support i hp)]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases k <;> simp [evaluate,zbV,zbW,SM.dx,SM.dy]
variable [CompactSpace M]
lemma zxZ (g:SmoothMetric M) (i:A.centers)
    {x:SM.Base} (hx:x∈ (zad (A.zan i):Set SM.Base)):
    A.zaw i g.inner x=zbP g (i:M) x:=by
  change x∈ pI '' ((chart (i:M)) '' tsupport (A.weight i)) at hx
  rcases hx with ⟨y,⟨p,hp,rfl⟩,rfl⟩
  exact A.zHi g i hp
lemma zPN (g:SmoothMetric M) (i:A.centers):
    ContDiff ℝ ∞ (A.zaw i g.inner):=
  A.zkg i (ZFe g)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai
open JP.Perturbation (zad)
local instance XrC:NormedAddCommGroup TF:=inferInstance
local instance XrD:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
local instance XrA: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XrB: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XrE (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XrF (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma ZwA (g:SmoothMetric M) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p))
    (hB: ∀ p,∃ v w:SM.Base,
      zaf (zaG F p) v w (zbd p)≠ 0):
    ∃ (A:SmoothingAtlas M)
      (P: ∀ p,zpC F (zbP g p) p),
      (∀ i:A.centers,tsupport (A.weight i) ⊆ (P (i:M)).V)∧
      (∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))∧
      ∀ (i:A.centers) (x:SM.Base),
        x∈ (zad (A.zan i):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)∧
        (∀ j,0 < (P (i:M)).zuG.Q j (A.zaw i g.inner x))∧
        (∀ j,Good (zak (sC ∘ A.zab i F) x)
          ((P (i:M)).zuG.ξ j))∧
        (∀ j k,j≠ k→
          Good (zak (sC ∘ A.zab i F) x)
            ((P (i:M)).zuG.ξ j + (P (i:M)).zuG.ξ k)∧
          Good (zak (sC ∘ A.zab i F) x)
            ((P (i:M)).zuG.ξ j - (P (i:M)).zuG.ξ k)):=by
  obtain ⟨A,P,hsub,houter,hgood⟩:=Zwu hF hImm hB
    (zbP g) (zDq g)
    (fun p=>(zrK g p).1)
    (fun p=>(zrK g p).2)
  refine ⟨A,P,hsub,houter,?_⟩
  intro i x hx
  obtain ⟨hi,hpos,hpure,hmixed⟩:=hgood i x hx
  refine ⟨hi,?_,hpure,hmixed⟩
  intro j
  rw [A.zxZ g i hx]
  exact hpos j
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai
open JP JP.Perturbation
local instance Xr0:NormedAddCommGroup TF:=inferInstance
local instance Xr1:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XrY: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XrZ: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xr2 (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xr3 (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public structure zaI (g:SmoothMetric M) (F:M→ Space) where
  A:SmoothingAtlas M
  Q:A.centers→ zaT
  w:A.centers→ Fin 3→ ℝ
  weight_pos: ∀ i j,0 < w i j
  outer_locally_one: ∀ i x,x∈ tsupport (A.weight i)→
    A.outer i=ᶠ[𝓝 x] (fun _=>1)
  immersion: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
    Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)
  pure_good: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
    Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j)
  metric_positive: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
    0 < (Q i).Q j (A.zaw i g.inner x)
  quadratic_good: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
    Good (zak (sC ∘ A.zab k F) x)
      (zaz (zaB (A.zc8 (A.zej Q w) k l)) x)
namespace zaI
variable [T2Space M]
lemma nonempty (g:SmoothMetric M) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p))
    (hB: ∀ p,∃ v w:SM.Base,
      zaf (zaG F p) v w (zbd p)≠ 0):
    Nonempty (zaI g F):=by
  obtain ⟨A,P,_,houter,hgeometry⟩:=ZwA g hF hImm hB
  let Q:A.centers→ zaT:=fun i=>(P (i:M)).zuG
  have hi: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x):=
    fun i x hx=>(hgeometry i x hx).1
  have hp: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j):=
    fun i j x hx=>(hgeometry i x hx).2.2.1 j
  obtain ⟨w,hw,hquad⟩:=A.Zwt hF Q houter hi hp
  exact ⟨{
    A:=A
    Q:=Q
    w:=w
    weight_pos:=hw
    outer_locally_one:=houter
    immersion:=hi
    pure_good:=hp
    metric_positive:=fun i j x hx=>(hgeometry i x hx).2.1 j
    quadratic_good:=hquad
  }⟩
end zaI
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai WE
open JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zS6 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (i:A.centers)
    (K:TopologicalSpace.Compacts SM.Base) (φ:SM.Base→ ℝ)
    (hφ:ContDiff ℝ ∞ φ)
    (hImm: ∀ x∈ (K:Set SM.Base),
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ x∈ (K:Set SM.Base),
      Good (zak (sC ∘ A.zab i F) x) (zaz φ x)):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      ∀ b:ℝ,0≤ b→ b < ρ→ A.WB 1 2 b (G-F)→
      ∀ x∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (sC ∘ A.zab i G) x)∧
        Good (zak (sC ∘ A.zab i G) x) (zaz φ x):=by
  obtain ⟨r,hr,hnear⟩:=ZoX
    (sC.contDiff.comp (A.zbl i hF)) hφ K hImm hgood
  obtain ⟨D,hD,hd⟩:=A.ziW (V:=Space) i 2
  let L:=‖sC.toContinuousLinearMap‖*D
  have hL:0≤ L:=mul_nonneg (norm_nonneg _) hD
  have hLp:0 < 1+L:=by linarith
  refine ⟨r/(1+L),div_pos hr hLp,?_⟩
  intro G hG b hb hbr hclose
  have hread:=hd (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose
  have hlocal:=hread.linear uniqueDiffOn_univ zero_le_one
    (A.zbl i (hG.sub hF)).contDiffOn sC.toContinuousLinearMap
  change WE.WB univ 1 2 _
    (sC ∘ A.zab i (G-F)) at hlocal
  have he:sC ∘ A.zab i (G-F)=
      (sC ∘ A.zab i G) - (sC ∘ A.zab i F):=by
    rw [A.zor]
    funext x
    exact map_sub sC _ _
  rw [he] at hlocal
  have hsize:L*b < r:=by
    have hh:=(lt_div_iff₀ hLp).mp hbr
    nlinarith
  exact hnear (sC ∘ A.zab i G)
    (sC.contDiff.comp (A.zbl i hG)) (L*b)
    (mul_nonneg hL hb) hsize (by simpa only [L,mul_assoc] using hlocal)
end SmoothingAtlas
private lemma Zb4 (ξ x:SM.Base):
    zaz (za5 ξ) x=ξ:=by
  unfold zaz
  rw [(za5 ξ).hasFDerivAt.fderiv]
  ext <;> simp [zg6,dx,dy]
namespace zaI
lemma zP6 {g:SmoothMetric M} {F:M→ Space}
    (d:zaI g F) (hF:ContMDiff pM sM ∞ F):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      ∀ b:ℝ,0≤ b→ b < ρ→ d.A.WB 1 2 b (G-F)→
      (∀ i x,x∈ (zad (d.A.zan i):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ d.A.zab i G) x))∧
      (∀ i j x,x∈ (zad (d.A.zan i):Set SM.Base)→
        Good (zak (sC ∘ d.A.zab i G) x) ((d.Q i).ξ j))∧
      (∀ k l x,x∈ (zad
        (d.A.zcT (fun a:d.A.centers × Fin 3=>tsupport (d.A.weight a.1))
          (fun a=>isClosed_tsupport (d.A.weight a.1)) k l):Set SM.Base)→
        Good (zak (sC ∘ d.A.zab k G) x)
          (zaz (zaB (d.A.zc8
            (d.A.zej d.Q d.w) k l)) x)):=by
  classical
  have hpure (a:d.A.centers × Fin 3):=d.A.zS6 hF a.1
    (zad (d.A.zan a.1)) (za5 ((d.Q a.1).ξ a.2))
    (za5 ((d.Q a.1).ξ a.2)).contDiff (d.immersion a.1)
    (fun x hx=>by simpa only [Zb4] using d.pure_good a.1 a.2 x hx)
  choose rp hrp hp using hpure
  let J:=d.A.centers × zb4 (d.A.centers × Fin 3)
  have hquad (a:J):=d.A.zS6 hF a.1
    (zad (d.A.zcT
      (fun b:d.A.centers × Fin 3=>tsupport (d.A.weight b.1))
      (fun b=>isClosed_tsupport (d.A.weight b.1)) a.1 a.2))
    (zaB (d.A.zc8 (d.A.zej d.Q d.w) a.1 a.2))
    ((d.A.zLr (d.A.zej d.Q d.w)
      (d.A.zz8 d.Q d.w) a.1 a.2).comp pI.symm.contDiff)
    (fun x hx=>d.immersion a.1 x (Set.image_mono (d.A.zph
      (fun b:d.A.centers × Fin 3=>tsupport (d.A.weight b.1))
      (fun b=>isClosed_tsupport (d.A.weight b.1)) a.1 a.2) hx))
    (d.quadratic_good a.1 a.2)
  choose rq hrq hq using hquad
  obtain ⟨ρp,hρp,_,hρps⟩:=zgo rp hrp
  obtain ⟨ρq,hρq,_,hρqs⟩:=zgo rq hrq
  refine ⟨min ρp ρq,lt_min hρp hρq,?_⟩
  intro G hG b hb hbr hclose
  have hbp (a:d.A.centers × Fin 3):b < rp a:=
    (hbr.trans_le (min_le_left _ _)).trans_le (hρps a)
  have hbq (a:J):b < rq a:=
    (hbr.trans_le (min_le_right _ _)).trans_le (hρqs a)
  refine ⟨?_,?_,?_⟩
  · intro i x hx
    exact (hp (i,0) G hG b hb (hbp (i,0)) hclose x hx).1
  · intro i j x hx
    have hh:=(hp (i,j) G hG b hb (hbp (i,j)) hclose x hx).2
    simpa only [Zb4] using hh
  · intro i l x hx
    exact (hq (i,l) G hG b hb (hbq (i,l)) hclose x hx).2
end zaI
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zaE RM zbh
open SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zB1 (i:A.centers) (F:M→ Space):
    (fun q=>zaE.toEuclidean
      ((sC ∘ A.zab i F) (zac q)))=A.zay i F:=by
  funext q
  change sC.symm (sC
    (A.zay i F (pI.symm (zac q))))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [show zac q=pI q from rfl,
    LinearIsometryEquiv.symm_apply_apply]
lemma ZJf (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (p:JP.Base) {c:ℝ} (hc:0 < c)
    (hD:
      let H:=zeC (A.zay i F) p
      NF.gramDet (H 0) (H 1)≠ 0)
    (hN:
      let H:=zeC (A.zay i F) p
      c < ‖zaQ (H 0) (H 1) (H 2)‖):
    Function.Injective (fderiv ℝ (sC ∘ A.zab i F) (zac p))∧
      zai.Good (zak (sC ∘ A.zab i F) (zac p))
        SM.dx∧
      c < ‖zaf (sC ∘ A.zab i F)
        SM.dy SM.dy (zac p)‖ :=by
  have hFs:=sC.contDiff.comp (A.zbl i hF)
  have hn:zaQ (zeC (A.zay i F) p 0)
      (zeC (A.zay i F) p 1)
      (zeC (A.zay i F) p 2)≠ 0:=norm_pos_iff.mp (hc.trans hN)
  have hg:=zLw hFs p
    (by rw [A.zB1]; exact hD)
    (by rw [A.zB1]; exact hn)
  refine ⟨hg.1,hg.2,?_⟩
  have he:=zNI hFs p
  rw [A.zB1] at he
  dsimp only at hN
  rw [he] at hN
  exact hN
lemma Zfp (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (p:JP.Base) {c:ℝ} (hc:0 < c)
    (hD:
      let H:=zeC (A.zay i F) p
      NF.gramDet (H 0) (H 1)≠ 0)
    (hN:
      let H:=zeC (A.zay i F) p
      c < ‖zaQ (H 0) (H 1) (H 2)‖):
    c < ‖zak (sC ∘ A.zab i F) (zac p)‖ :=by
  have h:=(A.ZJf i hF p hc hD hN).2.2
  exact h.trans_le (norm_le_pi_norm
    (zak (sC ∘ A.zab i F) (zac p)) (2:Fin 3))
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma ZrG {F G:M→ Space} {p:M}
    (hFG:F=ᶠ[𝓝 p] G) (q:M) (hp:p∈ (ccV q).source):
    zaG F q=ᶠ[𝓝 (ccV q p)] zaG G q:=by
  have ht:Tendsto (ccV q).symm (𝓝 (ccV q p)) (𝓝 p):=by
    simpa only [(ccV q).left_inv hp] using
      ((ccV q).continuousAt_symm ((ccV q).map_source hp)).tendsto
  filter_upwards [hFG.comp_tendsto ht] with x hx
  change sC (F (zdn q x))=sC (G (zdn q x))
  rw [← zoP]
  exact congrArg sC hx
namespace FS
open JP JP.Perturbation zaE zbh SV.Loop
variable [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zxk {F G:M→ Space} {p:M}
    (hFG:F=ᶠ[𝓝 p] G) (i:A.centers) (hp:p∈ tsupport (A.weight i))
    (houter: ∀ x∈ tsupport (A.weight i),A.outer i=ᶠ[𝓝 x] (fun _=>1)):
    (sC ∘ A.zab i F)=ᶠ[
      𝓝 (pI (chart (i:M) p))]
        (sC ∘ A.zab i G):=by
  have he:=ZrG hFG (i:M)
    (by simpa [zcD,chart] using A.weight_support i hp)
  have hpoint:ccV (i:M) p=pI (chart (i:M) p):=by
    rw [zuL]
    rfl
  rw [hpoint] at he
  exact (A.zki F i houter hp).trans
    (he.trans (A.zki G i houter hp).symm)
end SmoothingAtlas
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZgV (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (i:data.A.centers):
    ∃ ρ:ℝ,0 < ρ∧
      ∀ (G V:M→ Space),ContMDiff pM sM ∞ G→
        ContMDiff pM sM ∞ V→ ∀ b:ℝ,0≤ b→ b < ρ→
      data.A.WB 1 2 b (G-F)→
      (∀ p∈ tsupport (data.A.weight i),
        let H:=zeC (data.A.zay i V) (chart (i:M) p)
        NF.gramDet (H 0) (H 1)≠ 0∧zaQ (H 0) (H 1) (H 2)≠ 0)→
      (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)→
      (∀ p,Function.Injective (mfderiv pM sM V p))∧
      (∀ p,∃ v w:SM.Base,
        zaf (zaG V p) v w (zbd p)≠ 0):=by
  obtain ⟨ρ,hρ,hnear⟩:=data.zP6 hF
  refine ⟨ρ,hρ,?_⟩
  intro G V hG hV b hb hbρ hclose hnormal hexterior
  obtain ⟨hImm,hgood,_⟩:=hnear G hG b hb hbρ hclose
  apply data.A.zEo hV data.outer_locally_one
  intro p
  by_cases hp:p∈ tsupport (data.A.weight i)
  · obtain ⟨hD,hN⟩:=hnormal p hp
    have hh:=zLw
      (sC.contDiff.comp (data.A.zbl i hV))
      (chart (i:M) p)
      (by rw [data.A.zB1]; exact hD)
      (by rw [data.A.zB1]; exact hN)
    exact ⟨i,hp,hh.1,dx,hh.2⟩
  · obtain ⟨j,hj⟩: ∃ j:data.A.centers,data.A.weight j p≠ 0:=by
      by_contra! hzero
      have hh:=data.A.partition p
      simp only [hzero,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hh
      norm_num at hh
    have hjp:p∈ tsupport (data.A.weight j):=subset_tsupport _ hj
    have hx:pI (chart (j:M) p)∈
        (zad (data.A.zan j):Set SM.Base):=
      ⟨chart (j:M) p,⟨p,hjp,rfl⟩,rfl⟩
    have he:=data.A.zxk (hexterior p hp) j hjp
      (data.outer_locally_one j)
    refine ⟨j,hjp,?_,(data.Q j).ξ 0,?_⟩
    · rw [he.fderiv_eq]
      exact hImm j _ hx
    · rw [(zg8 he).eq_of_nhds]
      exact hgood j 0 _ hx
end zaI
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zWE (j:A.centers)
    (houter: ∀ x∈ tsupport (A.weight j),A.outer j=ᶠ[𝓝 x] (fun _=>1)):
    ∃ D:ℝ,0≤ D∧ ∀ F G V W:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ContMDiff pM sM ∞ V→ ContMDiff pM sM ∞ W→
      ∀ b c:ℝ,0≤ b→ 0≤ c→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ p∈ tsupport (A.weight j),V=ᶠ[𝓝 p] G→
      ∀ m≤ 2,
      ‖iteratedFDeriv ℝ m (sC ∘ A.zab j (W-F))
        (pI (chart (j:M) p))‖ ≤ D*(b+c):=by
  obtain ⟨D,hD,hd⟩:=A.ziW (V:=Space) j 2
  refine ⟨‖sC.toContinuousLinearMap‖*D,
    mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV p hp he m hm
  let H:=(G-F)+(W-V)
  have hH:ContMDiff pM sM ∞ H:=(hG.sub hF).add (hW.sub hV)
  have hbound:A.WB 1 2 (b+c) H:=by
    intro i
    change WE.WB univ 1 2 (b+c)
      (localize (i:M) (A.weight i) ((G-F)+(W-V)))
    rw [zwS]
    exact WE.WB.add uniqueDiffOn_univ zero_le_one
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) (hG.sub hF)).contDiffOn
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) (hW.sub hV)).contDiffOn
      (hGF i) (hWV i)
  have hread:=hd H 1 (b+c) zero_lt_one le_rfl (add_nonneg hb hc) hH hbound
  have hlinear:=hread.linear uniqueDiffOn_univ zero_le_one
    (A.zbl j hH).contDiffOn sC.toContinuousLinearMap
  change WE.WB univ 1 2 _
    (sC ∘ A.zab j H) at hlinear
  have he':W-F=ᶠ[𝓝 p] H:=by
    filter_upwards [he] with x hx
    dsimp [H]
    rw [hx]
    abel
  have hjet:=(A.zxk he' j hp houter).iteratedFDeriv ℝ m
  rw [hjet.eq_of_nhds]
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,mul_assoc] using
    hlinear m hm (pI (chart (j:M) p)) (mem_univ _)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR.FS
open JP RM SM NF WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zxn {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hunit: ∀ p,‖n p‖ =1)
    (hN: ∀ p v,inner ℝ (zbB F p v) (n p)=0)
    (hD: ∀ i p,p∈ tsupport (A.weight i)→
      gramDet (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {ε:ℝ} (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ p,V=ᶠ[𝓝 p] G→
      A.ze7 W n p≠ 0∧‖A.zef W n p-n p‖ < ε:=by
  classical
  obtain ⟨δ,hδ,hnear⟩:=A.zSH hF hn hunit hN hD hε
  choose D hD0 hbound using fun i=>A.zWE i (houter i)
  obtain ⟨ρ,hρ,_,hle⟩:=zgo (fun i=>δ/(D i+1))
    (fun i=>div_pos hδ (by have:=hD0 i; positivity))
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV p he
  apply hnear W p
  intro i hi v hv
  have hp:=subset_tsupport (A.weight i) hi
  have hd:=hbound i F G V W hF hG hV hW b c hb hc hGF hWV p hp he 1 (by omega)
  rw [norm_iteratedFDeriv_one] at hd
  have hs:D i*(b+c) < δ:=by
    have ht:=(lt_div_iff₀ (by have:=hD0 i; positivity:0 < D i+1)).mp
      (hbc.trans_le (hle i))
    nlinarith
  have hnV:‖v‖ ≤ 1:=by
    rcases hv with rfl | hv
    · simp [dx]
    · have hv':v=dy:=by simpa only [mem_singleton_iff] using hv
      subst v
      simp [dy]
  have hre:sC ∘ A.zab i (W-F)=
      (sC ∘ A.zab i W)-(sC ∘ A.zab i F):=by
    rw [A.zor]
    funext y
    exact map_sub sC _ _
  rw [hre,fderiv_sub
    (sC.differentiableAt.comp _ ((A.zbl i hW).differentiable (by simp) _))
    (sC.differentiableAt.comp _ ((A.zbl i hF).differentiable (by simp) _))] at hd
  change ‖((fderiv ℝ (sC ∘ A.zab i W) _)-
    (fderiv ℝ (sC ∘ A.zab i F) _)) v‖ < δ
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_left hnV (norm_nonneg _)).trans (by simpa only [mul_one] using hd))).trans_lt hs
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR.FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zAS {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:A.centers) {p:M} (hp:p∈ tsupport (A.weight i)):
    gramDet (zaa dx (sC ∘ A.zab i F)
      (pI (chart (i:M) p)))
    (zaa dy (sC ∘ A.zab i F)
      (pI (chart (i:M) p)))≠ 0:=by
  have he:=A.zki F i (houter i) hp
  change gramDet (fderiv ℝ (sC ∘ A.zab i F) _ dx)
    (fderiv ℝ (sC ∘ A.zab i F) _ dy)≠ 0
  rw [he.fderiv_eq]
  apply zfX
  apply ztL hF hI (i:M)
  change pI (chart (i:M) p)∈ (ccV (i:M)).target
  rw [zuL]
  exact (ccV (i:M)).map_source (A.weight_support i hp)
lemma ZcD {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:A.centers) {x:SM.Base} (hx:x∈ tsupport (A.zaY i)):
    gramDet (zaa dx (sC ∘ A.zab i F) x)
      (zaa dy (sC ∘ A.zab i F) x)≠ 0:=by
  have hh:=(A.zer i).tsupport_subset hx
  rcases hh with ⟨q,hq,rfl⟩
  rcases hq with ⟨p,hp,rfl⟩
  exact A.zAS hF hI houter i hp
lemma XiS {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p)) (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {ε:ℝ} (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→
      (∀ p,Function.Injective (zbB W p))→
      ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ U:Set M,(∀ p∈ U,V=ᶠ[𝓝 p] G)→
      ContMDiffOn pM sM ∞ (A.zef W n.vector) U∧
      (∀ p∈ U,‖A.zef W n.vector p‖ =1)∧
      (∀ p∈ U,∀ v:TangentSpace pM p,
        inner ℝ (zbB W p v) (A.zef W n.vector p)=0)∧
      (∀ p∈ U,‖A.zef W n.vector p-n.vector p‖ < ε):=by
  obtain ⟨ρ,hρ,hclose⟩:=A.Zxn hF n.smooth n.unit n.normal
    (fun i p hp=>A.zAS hF hI houter i hp) houter hε
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW hWI b c hb hc hbc hGF hWV U hext
  have hc:=fun p hp=>hclose G V W hG hV hW b c hb hc hbc hGF hWV p (hext p hp)
  obtain ⟨hs,hu,hn⟩:=A.Zip hW n.smooth
    (fun i x hx=>A.ZcD hW hWI houter i hx) (fun p hp=>(hc p hp).1)
  exact ⟨hs,hu,hn,fun p hp=>(hc p hp).2⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZWW (i:A.centers) (F:M→ Space)
    {p:M} (hp:p∈ (chart (i:M)).source)
    (houter:A.outer i=ᶠ[𝓝 p] fun _=>(1:ℝ)):
    F=ᶠ[𝓝 p] A.zay i F ∘ chart (i:M):=by
  filter_upwards [(chart (i:M)).open_source.mem_nhds hp,houter] with q hq hone
  simp only [Function.comp_apply,zay,localize,
    indicator_of_mem ((chart (i:M)).map_source hq),
    (chart (i:M)).left_inv hq,hone,one_pow,one_smul]
lemma ZWX (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {p:M} (hp:p∈ (chart (i:M)).source)
    (houter:A.outer i=ᶠ[𝓝 p] fun _=>(1:ℝ)):
    zbB F p=(fderiv ℝ (A.zay i F) (chart (i:M) p)).comp
      (zbB (chart (i:M)) p):=by
  have hc:=((chart_smooth (i:M)) p hp).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hp)
  have he:=A.ZWW i F hp houter
  unfold zbB
  rw [he.mfderiv_eq,mfderiv_comp p
    ((A.zcx i hF).differentiable (by simp) _).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
lemma zKw {u v:Vec}
    (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1) (hne:u≠ -v): -1 < u ⬝ᵥ v:=by
  have hsum:u+v≠ 0:=by
    intro hz
    exact hne (eq_neg_of_add_eq_zero_left hz)
  have hp:=zhu hsum
  simp only [add_dotProduct,dotProduct_add,hu,hv,dotProduct_comm v u] at hp
  linarith
lemma zXo {u v w:Vec} {t:ℝ}
    (ht:t∈ Icc (0:ℝ) 1) (hu:0 < w ⬝ᵥ u) (hv:0 < w ⬝ᵥ v):
    0 < w ⬝ᵥ first u v t:=by
  have hp:0 < w ⬝ᵥ blend u v t:=by
    simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul]
    by_cases ht0:t=0
    · simpa only [ht0,sub_zero,one_mul,zero_mul,add_zero] using hu
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) hu.le) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hv)
  have hn:blend u v t≠ 0:=by
    intro hz
    rw [hz,dotProduct_zero] at hp
    exact lt_irrefl 0 hp
  change 0 < w ⬝ᵥ normalize (blend u v t)
  rw [normalize,dotProduct_smul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (zhu hn))) hp
lemma Xt0 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U:Set E} (hU:IsOpen U) {u v:E→ Vec} {t:E→ ℝ}
    (hu:ContDiffOn ℝ ∞ u U) (hv:ContDiffOn ℝ ∞ v U) (ht:ContDiffOn ℝ ∞ t U)
    (hu1: ∀ x∈ U,u x ⬝ᵥ u x=1) (hv1: ∀ x∈ U,v x ⬝ᵥ v x=1)
    (hne: ∀ x∈ U,u x≠ -v x) (htr: ∀ x∈ U,t x∈ Icc (0:ℝ) 1):
    let n:=fun x=>first (u x) (v x) (t x)
    ContDiffOn ℝ ∞ n U∧(∀ x∈ U,n x ⬝ᵥ n x=1)∧
      (∀ x∈ U,t x=0→ n x=u x)∧
      (∀ x∈ U,t x=1→ n x=v x)∧
      (∀ x∈ U,∀ w:Vec,w ⬝ᵥ u x=0→ w ⬝ᵥ v x=0→ w ⬝ᵥ n x=0)∧
      (∀ x∈ U,∀ w:Vec,0 < w ⬝ᵥ u x→ 0 < w ⬝ᵥ v x→ 0 < w ⬝ᵥ n x):=by
  dsimp only
  have hdot (x:E) (hx:x∈ U): -1 < u x ⬝ᵥ v x:=
    zKw (hu1 x hx) (hv1 x hx) (hne x hx)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (zLd (hu.contDiffAt (hU.mem_nhds hx))
      (hv.contDiffAt (hU.mem_nhds hx)) (ht.contDiffAt (hU.mem_nhds hx))
      (hu1 x hx) (hv1 x hx) (hdot x hx) (htr x hx)).contDiffWithinAt
  · intro x hx
    exact zEi (hu1 x hx) (hv1 x hx) (hdot x hx) (htr x hx)
  · intro x hx hzero
    rw [hzero,zzF (hu1 x hx)]
  · intro x hx hone
    rw [hone,zLc (hv1 x hx)]
  · intro x _ w hwu hwv
    exact zoU hwu hwv _
  · intro x hx w hwu hwv
    exact zXo (htr x hx) hwu hwv
end SR.VF
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR.VF
open NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZyS {a b:M→ Vec} {t:M→ ℝ} {p:M}
    (ha:ContMDiffAt pM 𝓘(ℝ,Vec) ∞ a p)
    (hb:ContMDiffAt pM 𝓘(ℝ,Vec) ∞ b p)
    (ht:ContMDiffAt pM 𝓘(ℝ) ∞ t p)
    (ha1:a p ⬝ᵥ a p=1) (hb1:b p ⬝ᵥ b p=1)
    (hne:a p≠ -b p) (htr:t p∈ Icc (0:ℝ) 1):
    ContMDiffAt pM 𝓘(ℝ,Vec) ∞ (fun x=>first (a x) (b x) (t x)) p:=by
  let H:Vec × (Vec × ℝ)→ Vec:=fun x=>first x.1 x.2.1 x.2.2
  have hH:ContDiffAt ℝ ∞ H (a p,b p,t p):=
    zLd contDiffAt_fst (contDiffAt_snd.fst) (contDiffAt_snd.snd)
      ha1 hb1 (zKw ha1 hb1 hne) htr
  have hm:ContMDiffAt 𝓘(ℝ,Vec × (Vec × ℝ)) 𝓘(ℝ,Vec) ∞ H (a p,b p,t p):=
    hH.contMDiffAt
  have hout:=hm.comp (g:=H) p (ha.prodMk_space (hb.prodMk_space ht))
  exact hout
lemma ZGg {U V:Set M} (hU:IsOpen U) (hV:IsOpen V)
    {a b:M→ Vec} {chi:M→ ℝ}
    (ha:ContMDiffOn pM 𝓘(ℝ,Vec) ∞ a U)
    (hb:ContMDiffOn pM 𝓘(ℝ,Vec) ∞ b V)
    (hchi:ContMDiff pM 𝓘(ℝ) ∞ chi)
    (hchiu:tsupport chi ⊆ U) (hchiv:tsupport (fun x=>1-chi x) ⊆ V)
    (hchi01: ∀ x,chi x∈ Icc (0:ℝ) 1)
    (ha1: ∀ x∈ U,a x ⬝ᵥ a x=1) (hb1: ∀ x∈ V,b x ⬝ᵥ b x=1)
    (hne: ∀ x∈ U ∩ V,b x≠ -a x):
    let g:=fun x=>first (b x) (a x) (chi x)
    ContMDiff pM 𝓘(ℝ,Vec) ∞ g∧(∀ x,g x ⬝ᵥ g x=1)∧
      (∀ x,chi x=1→ g x=a x)∧(∀ x,chi x=0→ g x=b x)∧
      (∀ x (w:Vec),(x∈ U→ w ⬝ᵥ a x=0)→
        (x∈ V→ w ⬝ᵥ b x=0)→ w ⬝ᵥ g x=0)∧
      (∀ x (w:Vec),(x∈ U→ 0 < w ⬝ᵥ a x)→
        (x∈ V→ 0 < w ⬝ᵥ b x)→ 0 < w ⬝ᵥ g x):=by
  dsimp only
  have ha_mem (x:M) (hx:chi x≠ 0):x∈ U:=
    hchiu (subset_tsupport chi hx)
  have hb_mem (x:M) (hx:chi x≠ 1):x∈ V:=by
    apply hchiv
    apply subset_tsupport
    change 1-chi x≠ 0
    exact sub_ne_zero.mpr (Ne.symm hx)
  have ha_eq (x:M) (hx:chi x=1):first (b x) (a x) (chi x)=a x:=by
    rw [hx,zLc (ha1 x (ha_mem x (by simpa only [hx] using one_ne_zero)))]
  have hb_eq (x:M) (hx:chi x=0):first (b x) (a x) (chi x)=b x:=by
    rw [hx,zzF (hb1 x (hb_mem x (by simpa only [hx] using zero_ne_one)))]
  refine ⟨?_,?_,ha_eq,hb_eq,?_,?_⟩
  · intro x
    by_cases hxU:x∈ U
    · by_cases hxV:x∈ V
      · exact ZyS (hb.contMDiffAt (hV.mem_nhds hxV))
          (ha.contMDiffAt (hU.mem_nhds hxU)) (hchi x) (hb1 x hxV) (ha1 x hxU)
          (hne x ⟨hxU,hxV⟩) (hchi01 x)
      · have hz:(fun y=>1-chi y)=ᶠ[𝓝 x] 0:=
          notMem_tsupport_iff_eventuallyEq.mp (fun hs=>hxV (hchiv hs))
        apply (ha.contMDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
        filter_upwards [hz] with y hy
        exact ha_eq y (sub_eq_zero.mp hy).symm
    · have hz:chi=ᶠ[𝓝 x] 0:=
        notMem_tsupport_iff_eventuallyEq.mp (fun hs=>hxU (hchiu hs))
      have hxV:x∈ V:=hb_mem x (by rw [hz.eq_of_nhds]; exact zero_ne_one)
      apply (hb.contMDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      exact hb_eq y hy
  · intro x
    by_cases h0:chi x=0
    · rw [hb_eq x h0]; exact hb1 x (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1:chi x=1
    · rw [ha_eq x h1]; exact ha1 x (ha_mem x h0)
    exact zEi (hb1 x (hb_mem x h1)) (ha1 x (ha_mem x h0))
      (zKw (hb1 x (hb_mem x h1)) (ha1 x (ha_mem x h0))
        (hne x ⟨ha_mem x h0,hb_mem x h1⟩)) (hchi01 x)
  · intro x w hwa hwb
    by_cases h0:chi x=0
    · rw [hb_eq x h0]; exact hwb (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1:chi x=1
    · rw [ha_eq x h1]; exact hwa (ha_mem x h0)
    exact zoU (hwb (hb_mem x h1)) (hwa (ha_mem x h0)) _
  · intro x w hwa hwb
    by_cases h0:chi x=0
    · rw [hb_eq x h0]; exact hwb (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1:chi x=1
    · rw [ha_eq x h1]; exact hwa (ha_mem x h0)
    exact zXo (hchi01 x) (hwb (hb_mem x h1)) (hwa (ha_mem x h0))
end SR.VF
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR
open RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zUC {v:Space} (hv:‖v‖ =1):
    sC v ⬝ᵥ sC v=1:=by
  rw [zeQ,real_inner_self_eq_norm_sq,hv]
  norm_num
lemma ZaJ {v:NF.Vec} (hv:v ⬝ᵥ v=1):
    ‖sC.symm v‖ =1:=by
  have he:‖sC.symm v‖^2=(1:ℝ)^2:=by
    rw [← real_inner_self_eq_norm_sq,← zeQ,
      ContinuousLinearEquiv.apply_symm_apply,hv,one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp he
lemma ZKZ {F a b:M→ Space} {U V:Set M}
    (hU:IsOpen U) (hV:IsOpen V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ U ∩ V,b p≠ -a p)
    {chi:M→ ℝ} (hchi:ContMDiff pM 𝓘(ℝ) ∞ chi)
    (hchiu:tsupport chi ⊆ U) (hchiv:tsupport (fun p=>1-chi p) ⊆ V)
    (hchi01: ∀ p,chi p∈ Icc (0:ℝ) 1):
    ∃ N:zct F,
      (∀ p,chi p=1→ N.vector p=a p)∧
      (∀ p,chi p=0→ N.vector p=b p)∧
      (∀ p (w:Space),(p∈ U→ 0 < inner ℝ w (a p))→
        (p∈ V→ 0 < inner ℝ w (b p))→ 0 < inner ℝ w (N.vector p)):=by
  let ac:=sC ∘ a
  let bc:=sC ∘ b
  have hac:ContMDiffOn pM 𝓘(ℝ,NF.Vec) ∞ ac U:=
    sC.contDiff.contMDiff.comp_contMDiffOn ha
  have hbc:ContMDiffOn pM 𝓘(ℝ,NF.Vec) ∞ bc V:=
    sC.contDiff.contMDiff.comp_contMDiffOn hb
  have hne': ∀ p∈ U ∩ V,bc p≠ -ac p:=by
    intro p hp hh
    apply hne p hp
    apply sC.injective
    simpa only [ac,bc,Function.comp_apply,map_neg] using hh
  obtain ⟨hsmooth,hunit,h1,h0,hperp,hpos⟩:=ZGg hU hV hac hbc hchi hchiu hchiv
    hchi01 (fun p hp=>zUC (ha1 p hp))
    (fun p hp=>zUC (hb1 p hp)) hne'
  let n:M→ Space:=fun p=>sC.symm (first (bc p) (ac p) (chi p))
  let hn:zct F:={
    vector:=n
    smooth:=sC.symm.contDiff.contMDiff.comp hsmooth
    unit:=fun p=>ZaJ (hunit p)
    normal:=by
      intro p v
      change inner ℝ (zbB F p v) (n p)=0
      rw [← zeQ]
      change sC (zbB F p v) ⬝ᵥ first (bc p) (ac p) (chi p)=0
      apply hperp
      · intro hp
        exact (zeQ _ _).trans (haN p hp v)
      · intro hp
        exact (zeQ _ _).trans (hbN p hp v)
  }
  refine ⟨hn,?_,?_,?_⟩
  · intro p hp
    change sC.symm (first (bc p) (ac p) (chi p))=a p
    exact (congrArg sC.symm (h1 p hp)).trans
      (sC.symm_apply_apply (a p))
  · intro p hp
    change sC.symm (first (bc p) (ac p) (chi p))=b p
    exact (congrArg sC.symm (h0 p hp)).trans
      (sC.symm_apply_apply (b p))
  · intro p w hwa hwb
    change inner ℝ w (n p) > 0
    rw [← zeQ]
    change 0 < sC w ⬝ᵥ first (bc p) (ac p) (chi p)
    apply hpos
    · intro hp
      simpa only [ac,Function.comp_apply,zeQ] using hwa hp
    · intro hp
      simpa only [bc,Function.comp_apply,zeQ] using hwb hp
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP zbh RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma XvV (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:M} (hp:p∈ tsupport (A.weight i))
    (hx:chart (i:M) p∈ e.source) (n:NF.Vec)
    (hn: ∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F)
        (zac (e (chart (i:M) p))) ⬝ᵥ n=0)
    (v:TangentSpace pM p):
    inner ℝ (zbB F p v) (sC.symm n)=0:=by
  let x:=chart (i:M) p
  let H:JP.Base→ JP.Space:=
    (sC ∘ A.zay i F) ∘ e.symm
  have hH:ContDiff ℝ ∞ H:=
    (sC.contDiff.comp (A.zcx i hF)).comp hi
  have hHnormal (u:JP.Base):fderiv ℝ H (e x) u ⬝ᵥ n=0:=by
    have hh:=hn (zac u)
    change fderiv ℝ (H ∘ zac.symm) (zac (e x)) (zac u) ⬝ᵥ n=0 at hh
    rw [fderiv_comp _ (hH.differentiable (by simp) _) zac.symm.differentiableAt,
      zac.symm.fderiv,ContinuousLinearMap.comp_apply] at hh
    simpa only [zac.symm_apply_apply,ContinuousLinearEquiv.coe_coe] using hh
  have hrel:H ∘ e=ᶠ[𝓝 x] sC ∘ A.zay i F:=by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [H,Function.comp_apply,e.left_inv hy]
  have hd:=hrel.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (hH.differentiable (by simp) _) (he.differentiable (by simp) _)] at hd
  have hd':=fderiv_comp x sC.differentiableAt
    ((A.zcx i hF).differentiable (by simp) _)
  rw [sC.fderiv] at hd'
  have hnormal (u:JP.Base):
      sC (fderiv ℝ (A.zay i F) x u) ⬝ᵥ n=0:=by
    have hh:=hHnormal (fderiv ℝ e x u)
    have hh':=congrArg (fun L:JP.Base→L[ℝ] JP.Space=>L u) hd
    rw [hd'] at hh'
    change fderiv ℝ H (e x) (fderiv ℝ e x u)=
      sC (fderiv ℝ (A.zay i F) x u) at hh'
    rw [← hh']
    exact hh
  rw [← zeQ,sC.apply_symm_apply,
    A.zHD i hF hp]
  exact hnormal (zbB (chart (i:M)) p v)
lemma ZI2 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:M} (hp:p∈ (chart (i:M)).source)
    (houter:A.outer i=ᶠ[𝓝 p] fun _=>(1:ℝ))
    (hx:chart (i:M) p∈ e.source) (n:NF.Vec)
    (hn: ∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F)
        (zac (e (chart (i:M) p))) ⬝ᵥ n=0)
    (v:TangentSpace pM p):
    inner ℝ (zbB F p v) (sC.symm n)=0:=by
  let x:=chart (i:M) p
  let H:JP.Base→ JP.Space:=
    (sC ∘ A.zay i F) ∘ e.symm
  have hH:ContDiff ℝ ∞ H:=
    (sC.contDiff.comp (A.zcx i hF)).comp hi
  have hHnormal (u:JP.Base):fderiv ℝ H (e x) u ⬝ᵥ n=0:=by
    have hh:=hn (zac u)
    change fderiv ℝ (H ∘ zac.symm) (zac (e x)) (zac u) ⬝ᵥ n=0 at hh
    rw [fderiv_comp _ (hH.differentiable (by simp) _) zac.symm.differentiableAt,
      zac.symm.fderiv,ContinuousLinearMap.comp_apply] at hh
    simpa only [zac.symm_apply_apply,ContinuousLinearEquiv.coe_coe] using hh
  have hrel:H ∘ e=ᶠ[𝓝 x] sC ∘ A.zay i F:=by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [H,Function.comp_apply,e.left_inv hy]
  have hd:=hrel.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (hH.differentiable (by simp) _) (he.differentiable (by simp) _)] at hd
  have hd':=fderiv_comp x sC.differentiableAt
    ((A.zcx i hF).differentiable (by simp) _)
  rw [sC.fderiv] at hd'
  have hnormal (u:JP.Base):
      sC (fderiv ℝ (A.zay i F) x u) ⬝ᵥ n=0:=by
    have hh:=hHnormal (fderiv ℝ e x u)
    have hh':=congrArg (fun L:JP.Base→L[ℝ] JP.Space=>L u) hd
    rw [hd'] at hh'
    change fderiv ℝ H (e x) (fderiv ℝ e x u)=
      sC (fderiv ℝ (A.zay i F) x u) at hh'
    rw [← hh']
    exact hh
  rw [← zeQ,sC.apply_symm_apply,
    A.ZWX i hF hp houter]
  exact hnormal (zbB (chart (i:M)) p v)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP zbh RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zm7 (i:A.centers) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (n:SM.Base→ NF.Vec):M→ Space:=
  fun p=>sC.symm (n (zac (e (chart (i:M) p))))
lemma ZIK (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {U:Set SM.Base} {W:Set M} {n:SM.Base→ NF.Vec}
    (hn:ContDiffOn ℝ ∞ n U) (hnunit: ∀ x∈ U,n x ⬝ᵥ n x=1)
    (hnnormal: ∀ x∈ U,∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F) x ⬝ᵥ n x=0)
    (hW:W ⊆ (chart (i:M)).source)
    (hWe:MapsTo (chart (i:M)) W e.source)
    (hWU:MapsTo (fun p=>zac (e (chart (i:M) p))) W U)
    (houter: ∀ p∈ W,A.outer i=ᶠ[𝓝 p] fun _=>(1:ℝ)):
    ContMDiffOn pM sM ∞ (A.zm7 i e n) W∧
      (∀ p∈ W,‖A.zm7 i e n p‖ =1)∧
      ∀ p∈ W,∀ v:TangentSpace pM p,
        inner ℝ (zbB F p v) (A.zm7 i e n p)=0:=by
  have hcoord:ContMDiffOn pM 𝓘(ℝ,SM.Base) ∞
      (fun p=>zac (e (chart (i:M) p))) W:=
    (zac.contDiff.comp he).contMDiff.comp_contMDiffOn ((chart_smooth (i:M)).mono hW)
  have hlift:=sC.symm.contDiff.contMDiff.comp_contMDiffOn
    (hn.contMDiffOn.comp hcoord hWU)
  refine ⟨hlift,?_,?_⟩
  · intro p hp
    exact ZaJ (hnunit _ (hWU hp))
  · intro p hp v
    exact A.ZI2 i hF e he hi (hW hp) (houter p hp) (hWe hp)
      (n (zac (e (chart (i:M) p)))) (hnnormal _ (hWU hp)) v
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zAM (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (ν:SM.Base→ NF.Vec) (p:M):
    sC (A.zm7 i e ν p)=ν (zac (e (chart (i:M) p))):=
  sC.apply_symm_apply _
lemma ZJe (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {U₀:Set SM.Base} (hU₀:IsOpen U₀) {ν:SM.Base→ NF.Vec}
    (hν:ContDiffOn ℝ ∞ ν U₀) (hunit: ∀ x∈ U₀,ν x ⬝ᵥ ν x=1)
    (hnormal: ∀ x∈ U₀,∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F) x ⬝ᵥ ν x=0)
    {K:Set M}
    (hKs:K ⊆ (chart (i:M)).source)
    (hKe:MapsTo (chart (i:M)) K e.source)
    (hKU:MapsTo (fun p=>zac (e (chart (i:M) p))) K U₀)
    (hKw: ∀ p∈ K,A.weight i p≠ 0):
    ∃ U:Set M,IsOpen U∧K ⊆ U∧U ⊆ (chart (i:M)).source∧
      MapsTo (chart (i:M)) U e.source∧
      MapsTo (fun p=>zac (e (chart (i:M) p))) U U₀∧
      ContMDiffOn pM sM ∞ (A.zm7 i e ν) U∧
      (∀ p∈ U,‖A.zm7 i e ν p‖ =1)∧
      ∀ p∈ U,∀ v:TangentSpace pM p,
        inner ℝ (zbB F p v) (A.zm7 i e ν p)=0:=by
  let V:=e.source ∩ (fun x=>zac (e x)) ⁻¹' U₀
  have hV:IsOpen V:=e.open_source.inter
    (hU₀.preimage (zac.continuous.comp he.continuous))
  let U:=((chart (i:M)).source ∩ (chart (i:M)) ⁻¹' V) ∩ {p | A.weight i p≠ 0}
  have hU:IsOpen U:=((chart (i:M)).isOpen_inter_preimage hV).inter
    (isOpen_ne.preimage (A.weight_smooth i).continuous)
  have hKU':K ⊆ U:=fun p hp=>⟨⟨hKs hp,⟨hKe hp,hKU hp⟩⟩,hKw p hp⟩
  have hUs:U ⊆ (chart (i:M)).source:=fun _ hp=>hp.1.1
  have hUe:MapsTo (chart (i:M)) U e.source:=fun _ hp=>hp.1.2.1
  have hUU:MapsTo (fun p=>zac (e (chart (i:M) p))) U U₀:=fun _ hp=>hp.1.2.2
  obtain ⟨hs,hu,hn⟩:=A.ZIK i hF e he hi hν hunit hnormal hUs hUe hUU
    (fun p hp=>A.zxa i hp.2)
  exact ⟨U,hU,hKU',hUs,hUe,hUU,hs,hu,hn⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma ZRG {U V:Set M} (hU:IsOpen U) (hV:IsOpen V)
    (hcover:U ∪ V=univ):
    ∃ χ:M→ ℝ,ContMDiff pM 𝓘(ℝ) ∞ χ∧
      tsupport χ ⊆ U∧tsupport (fun p=>1-χ p) ⊆ V∧
      ∀ p,χ p∈ Icc (0:ℝ) 1:=by
  have hd:Disjoint Uᶜ Vᶜ:=by
    apply disjoint_left.mpr
    intro p hpU hpV
    have hp:p∈ U ∪ V:=by rw [hcover]; trivial
    exact hp.elim hpU hpV
  obtain ⟨χ,hzero,hone,hrange⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
    pM hU.isClosed_compl hV.isClosed_compl hd (n:=(⊤ :ℕ∞))
  refine ⟨χ,χ.contMDiff,?_,?_,hrange⟩
  · intro p hp
    by_contra hnot
    have hz:(χ:M→ ℝ)=ᶠ[𝓝 p] 0:=hzero.filter_mono (nhds_le_nhdsSet hnot)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp
  · intro p hp
    by_contra hnot
    have ho:=hone.filter_mono (nhds_le_nhdsSet hnot)
    have hz:(fun q=>1-χ q)=ᶠ[𝓝 p] (0:M→ ℝ):=by
      filter_upwards [ho] with q hq
      simp only [hq,sub_self,Pi.zero_apply]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp
end SR
end
section
namespace SR.za2
public def frameXX (S D N L k:ℝ):ℝ × ℝ:=((k+D^2+N^2)/S,L)
public def frameXY (D N:ℝ):ℝ × ℝ:=(D,N)
public def frameYY (S:ℝ):ℝ × ℝ:=(S,0)
public def zis (S D N L k b c:ℝ):ℝ × ℝ:=
  b^2 • frameXX S D N L k + (2*b*c) • frameXY D N + c^2 • frameYY S
public def zcH (S D N L k t:ℝ):ℝ × ℝ:=
  ((N^2+k+(D+S*t)^2)/S,L+2*N*t)
public def zhA (S D N L k t u:ℝ):ℝ × ℝ:=
  ((N^2+k+(D+S*t)*(D+S*u))/S,L+N*(t+u))
lemma Xkz {S D N L k:ℝ} (hS:S≠ 0):
    (frameXX S D N L k).1*S-((frameXY D N).1^2+(frameXY D N).2^2)=k:=by
  dsimp [frameXX,frameXY]
  field_simp; ring
lemma Zdx {S D N L k b c:ℝ} (hS:S≠ 0):
    S*(zis S D N L k b c).1=(D*b+S*c)^2+(k+N^2)*b^2:=by
  dsimp [zis,frameXX,frameXY,frameYY]
  field_simp; ring
lemma XA9 (S D N L k b c:ℝ):
    (zis S D N L k b c).2=L*b^2+2*N*b*c:=by
  simp only [zis,frameXX,frameXY,frameYY,Prod.snd_add,
    Prod.smul_snd,smul_eq_mul]
  ring
lemma ZMl {S D N L k t:ℝ} (hS:S≠ 0):
    zis S D N L k 1 t=zcH S D N L k t:=by
  ext <;> dsimp [zis,frameXX,frameXY,frameYY,zcH] <;> field_simp <;> ring
lemma zMq {S D N L k t u:ℝ} (hS:S≠ 0):
    zhA S D N L k t u-zcH S D N L k t=
      (u-t) • (D+S*t,N):=by
  ext <;> dsimp [zhA,zcH] <;> field_simp <;> ring
lemma Xs8 {S D N L k t u:ℝ} (hS:S≠ 0):
    zhA S D N L k t u-zcH S D N L k u=
      (t-u) • (D+S*u,N):=by
  ext <;> dsimp [zhA,zcH] <;> field_simp <;> ring
end SR.za2
end
section
namespace SR.za2
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma zMp {P Z:E} (hP:P≠ 0):
    ‖P‖-‖Z-P‖ ≤ inner ℝ Z (‖P‖⁻¹ • P):=by
  have hp:0 < ‖P‖ :=norm_pos_iff.mpr hP
  have hi: -‖Z-P‖*‖P‖ ≤ inner ℝ (Z-P) P:=by
    have h:=(neg_abs_le (inner ℝ (Z-P) P)).trans' (neg_le_neg (abs_real_inner_le_norm (Z-P) P))
    simpa only [neg_mul] using h
  have he:inner ℝ Z P=inner ℝ (Z-P) P+‖P‖^2:=by
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    ring
  rw [real_inner_smul_right,he]
  calc
    ‖P‖-‖Z-P‖ =(‖P‖^2-‖Z-P‖*‖P‖)/‖P‖ :=by field_simp
    _≤ (inner ℝ (Z-P) P+‖P‖^2)/‖P‖ :=
      div_le_div_of_nonneg_right (by linarith) hp.le
    _=‖P‖⁻¹*(inner ℝ (Z-P) P+‖P‖^2):=by ring
public def zcg (n m:E) (v:ℝ × ℝ):E:=v.1 • n+v.2 • m
lemma zLj (n m:E) (v w:ℝ × ℝ):
    zcg n m (v-w)=zcg n m v-zcg n m w:=by
  simp only [zcg,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel
lemma zLi (n m:E) (a:ℝ) (v:ℝ × ℝ):
    zcg n m (a • v)=a • zcg n m v:=by
  simp only [zcg,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul]
lemma zLh {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1) (v:ℝ × ℝ):
    ‖zcg n m v‖ ≤ |v.1|+|v.2| :=by
  simpa only [zcg,norm_smul,Real.norm_eq_abs,hn,hm,mul_one] using
    norm_add_le (v.1 • n) (v.2 • m)
lemma zEk {n m:E} (hn:‖n‖ =1) (hmn:inner ℝ m n=0)
    (v:ℝ × ℝ):inner ℝ (zcg n m v) n=v.1:=by
  simp only [zcg,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hn,one_pow,hmn,mul_one,mul_zero,add_zero]
lemma Ztp {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1)
    (hmn:inner ℝ m n=0) {S D N L k t u:ℝ} (hS:S≠ 0)
    (hp:0 < (zcH S D N L k t).1):
    (zcH S D N L k t).1-|u-t| *(|D+S*t|+|N|)≤
      inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  let P:=zcg n m (zcH S D N L k t)
  let Z:=zcg n m (zhA S D N L k t u)
  have hip:inner ℝ P n=(zcH S D N L k t).1:=zEk hn hmn _
  have hP:P≠ 0:=by
    intro h
    rw [h,inner_zero_left] at hip
    linarith
  have hPn:(zcH S D N L k t).1≤ ‖P‖ :=by
    rw [← hip]
    simpa only [hn,mul_one] using real_inner_le_norm P n
  have he:Z-P=(u-t) • zcg n m (D+S*t,N):=by
    change zcg n m (zhA S D N L k t u)-
      zcg n m (zcH S D N L k t)=_
    rw [← zLj,zMq hS,zLi]
  have hdiff:‖Z-P‖ ≤ |u-t| *(|D+S*t|+|N|):=by
    rw [he,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (zLh hn hm _) (abs_nonneg _)
  exact (sub_le_sub hPn hdiff).trans (zMp hP)
end SR.za2
end
section
namespace SR.za2
lemma Ztm {S D N L k t sLo sHi K:ℝ}
    (hmin:0 < sLo) (hSmin:sLo≤ S) (hSmax:S≤ sHi) (hK:0≤ K) (hk: -K≤ k):
    N^2/sHi-K/sLo≤ (zcH S D N L k t).1:=by
  have hS:0 < S:=hmin.trans_le hSmin
  have hN:=div_le_div_of_nonneg_left (sq_nonneg N) hS hSmax
  have hK':=div_le_div_of_nonneg_left hK hmin hSmin
  have hk':=div_le_div_of_nonneg_right hk hS.le
  have hsquare:=div_nonneg (sq_nonneg (D+S*t)) hS.le
  change _≤ (N^2+k+(D+S*t)^2)/S
  rw [add_div,add_div]
  rw [neg_div] at hk'
  linarith
lemma zKd {S D N t u sHi d T:ℝ}
    (hS:0≤ S) (hSmax:S≤ sHi) (hd: |D| ≤ d)
    (ht: |t| ≤ T) (hu: |u| ≤ T):
    |u-t| * (|D+S*t|+|N|)≤ 2*T*(d+sHi*T+|N|):=by
  have hT:0≤ T:=(abs_nonneg t).trans ht
  have hsHi:0≤ sHi:=hS.trans hSmax
  have hdiff: |u-t| ≤ 2*T:=by
    have hh:=(abs_sub u t).trans (add_le_add hu ht)
    linarith
  have hlinear: |D+S*t| ≤ d+sHi*T:=by
    calc
      |D+S*t| ≤ |D|+|S*t| :=abs_add_le _ _
      _= |D|+S*|t| :=by rw [abs_mul,abs_of_nonneg hS]
      _≤ d+sHi*T:=add_le_add hd (mul_le_mul hSmax ht (abs_nonneg _) hsHi)
  exact mul_le_mul hdiff (add_le_add hlinear le_rfl) (by positivity) (by positivity)
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZVP {n m:E}
    (hn:‖n‖ =1) (hm:‖m‖ =1) (hmn:inner ℝ m n=0)
    {S D N L k t u sLo sHi K d T:ℝ}
    (hmin:0 < sLo) (hSmin:sLo≤ S) (hSmax:S≤ sHi)
    (hK:0≤ K) (hk: -K≤ k) (hd: |D| ≤ d) (ht: |t| ≤ T) (hu: |u| ≤ T)
    (hlarge:K/sLo < N^2/sHi):
    0 < (zcH S D N L k t).1∧
    N^2/sHi-K/sLo-2*T*(d+sHi*T+|N|)≤
      inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  have hfirst:=Ztm (N:=N) (D:=D) (L:=L) (t:=t) hmin hSmin hSmax hK hk
  have hpos:0 < (zcH S D N L k t).1:=by linarith
  refine ⟨hpos,?_⟩
  have hbound:=zKd (N:=N) (hmin.le.trans hSmin) hSmax hd ht hu
  exact (sub_le_sub hfirst hbound).trans
    (Ztp hn hm hmn (hmin.trans_le hSmin).ne' hpos)
end SR.za2
end
section
namespace SR.za2
lemma ZMW (A P Q R:ℝ)
    (hA:0 < A) (hQ:0≤ Q) (hR:0≤ R):
    ∃ H:ℝ,0 < H∧ ∀ N:ℝ,H < |N| → R < N^2/A-Q-P*|N| :=by
  let H:=max 1 (A*(P+Q+R+1))
  refine ⟨H,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro N hN
  have hx1:1 < |N| :=(le_max_left _ _).trans_lt hN
  have hx:0 < |N| :=zero_lt_one.trans hx1
  have hlin:A*(P+Q+R+1) < |N| :=(le_max_right _ _).trans_lt hN
  have hdiv:P+Q+R+1 < |N|/A:=(lt_div_iff₀ hA).mpr (by simpa only [mul_comm] using hlin)
  have hmul:=mul_lt_mul_of_pos_right hdiv hx
  have hsq: |N|/A*|N| =N^2/A:=by rw [div_mul_eq_mul_div,← sq,sq_abs]
  rw [hsq] at hmul
  have hsmall:P*|N|+Q+R < (P+Q+R+1)*|N| :=by
    nlinarith [mul_nonneg (add_nonneg hQ hR) (sub_nonneg.mpr hx1.le)]
  linarith
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Zh6 (sLo sHi K d T R:ℝ)
    (hmin:0 < sLo) (hmax:0 < sHi) (hK:0≤ K)
    (hd:0≤ d) (hT:0≤ T) (hR:0≤ R):
    ∃ H:ℝ,0 < H∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→
      |t| ≤ T→ |u| ≤ T→ H < |N| →
      0 < (zcH S D N L k t).1∧
      R < inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  let Q:=K/sLo+2*T*(d+sHi*T)
  have hQ:0≤ Q:=by dsimp [Q]; positivity
  obtain ⟨H,hH,hh⟩:=ZMW sHi (2*T) Q R hmax hQ hR
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  have hlarge:=hh N hN
  have he:N^2/sHi-Q-(2*T)*|N| =N^2/sHi-K/sLo-2*T*(d+sHi*T+|N|):=by
    dsimp [Q]; ring
  rw [he] at hlarge
  have htail:0≤ 2*T*(d+sHi*T+|N|):=by positivity
  have hfirst:K/sLo < N^2/sHi:=by linarith
  obtain ⟨hp,hbound⟩:=ZVP hn hm hmn
    hmin hSmin hSmax hK hk hDb htb hub hfirst
  exact ⟨hp,hlarge.trans_le hbound⟩
end SR.za2
end
section
namespace SR.za2
lemma zDI {K T k t u p:ℝ}
    (hK:0≤ K) (hk: -K≤ k) (ht: |t| ≤ T) (hu: |u| ≤ T)
    (hp:Real.sqrt (K*(2*T)^2)+1 < p):0 < p^2+k*(t-u)^2:=by
  have hab: |t-u| ≤ 2*T:=by
    have hh:=(abs_sub t u).trans (add_le_add ht hu)
    linarith
  have hsq:(t-u)^2≤ (2*T)^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t-u)) hab 2
  have hcurv: -K*(2*T)^2≤ k*(t-u)^2:=by
    have h₁:=mul_le_mul_of_nonneg_left hsq hK
    have h₂:=mul_le_mul_of_nonneg_right hk (sq_nonneg (t-u))
    nlinarith
  have hs:=Real.sq_sqrt (mul_nonneg hK (sq_nonneg (2*T)))
  have hs0:=Real.sqrt_nonneg (K*(2*T)^2)
  nlinarith
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zo6 (n m:E) (S D N L k t u:ℝ):ℝ:=
  (inner ℝ (zcg n m (zhA S D N L k t u))
    (‖zcg n m (zcH S D N L k t)‖⁻¹ •
      zcg n m (zcH S D N L k t)))^2+k*(t-u)^2
lemma ZHs (sLo sHi K d T:ℝ)
    (hmin:0 < sLo) (hmax:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→
      |t| ≤ T→ |u| ≤ T→ H < |N| →
      0 < (zcH S D N L k t).1∧0 < (zcH S D N L k u).1∧
      0 < zo6 n m S D N L k t u∧
      0 < zo6 n m S D N L k u t:=by
  let R:=Real.sqrt (K*(2*T)^2)+1
  have hR:0≤ R:=by dsimp [R]; positivity
  obtain ⟨H,hH,hh⟩:=Zh6 (E:=E) sLo sHi K d T R hmin hmax hK hd hT hR
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  obtain ⟨hpt,hqt⟩:=hh n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  obtain ⟨hpu,hqu⟩:=hh n m hn hm hmn S D N L k u t hSmin hSmax hk hDb hub htb hN
  exact ⟨hpt,hpu,zDI hK hk htb hub hqt,
    zDI hK hk hub htb hqu⟩
end SR.za2
end
section
namespace SR.za2
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma zEl {n m:E} (hm:‖m‖ =1) (hmn:inner ℝ m n=0)
    (v:ℝ × ℝ):inner ℝ (zcg n m v) m=v.2:=by
  have hnm:inner ℝ n m=0:=by rw [real_inner_comm]; exact hmn
  simp only [zcg,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hm,one_pow,hnm,mul_one,mul_zero,zero_add]
lemma Ztq {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1)
    {S D N L k t u:ℝ} (hS:S≠ 0)
    (hP:zcg n m (zcH S D N L k t)≠ 0):
    ‖zcg n m (zcH S D N L k t)‖-|u-t| * (|D+S*t|+|N|)≤
      inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  let P:=zcg n m (zcH S D N L k t)
  let Z:=zcg n m (zhA S D N L k t u)
  have he:Z-P=(u-t) • zcg n m (D+S*t,N):=by
    change zcg n m (zhA S D N L k t u)-
      zcg n m (zcH S D N L k t)=_
    rw [← zLj,zMq hS,zLi]
  have hdiff:‖Z-P‖ ≤ |u-t| * (|D+S*t|+|N|):=by
    rw [he,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (zLh hn hm _) (abs_nonneg _)
  exact (sub_le_sub_left hdiff ‖P‖).trans (zMp hP)
lemma zZW {n m:E} (hm:‖m‖ =1) (hmn:inner ℝ m n=0)
    {S D N L k t B T:ℝ} (hB:0≤ B) (hN: |N| ≤ B) (ht: |t| ≤ T):
    |L|-2*B*T≤ ‖zcg n m (zcH S D N L k t)‖ :=by
  let P:=zcg n m (zcH S D N L k t)
  have hi:inner ℝ P m=L+2*N*t:=zEl hm hmn _
  have hnorm: |L+2*N*t| ≤ ‖P‖ :=by
    rw [← hi]
    simpa only [hm,mul_one] using abs_real_inner_le_norm P m
  have hadd:=abs_sub (L+2*N*t) (2*N*t)
  have hNt: |2*N*t| ≤ 2*B*T:=by
    simp only [abs_mul,show |(2:ℝ)| =2 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht (abs_nonneg _) (by positivity)
  simp only [add_sub_cancel_right] at hadd
  linarith
lemma ZD1 (sHi d B T R:ℝ)
    (hsHi:0≤ sHi) (hd:0≤ d) (hB:0≤ B) (hT:0≤ T) (hR:0≤ R):
    ∃ H:ℝ,0 < H∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,0 < S→ S≤ sHi→ |D| ≤ d→ |N| ≤ B→
      |t| ≤ T→ |u| ≤ T→ H < |L| →
      R < inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  let H:=R+2*T*(d+sHi*T+2*B)+1
  have hH:0 < H:=by dsimp [H]; positivity
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hS hSmax hDb hNb htb hub hL
  have hp:=zZW (S:=S) (D:=D) (L:=L) (k:=k) hm hmn hB hNb htb
  have hP:zcg n m (zcH S D N L k t)≠ 0:=by
    intro hz
    rw [hz,norm_zero] at hp
    have hrest:0≤ 2*T*(d+sHi*T):=by positivity
    dsimp [H] at hL
    nlinarith
  have hdiff:=zKd hS.le hSmax hDb htb hub (N:=N)
  have hbd: |u-t| * (|D+S*t|+|N|)≤ 2*T*(d+sHi*T+B):=
    hdiff.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hNb) (by positivity))
  have hproj:=Ztq hn hm hS.ne' hP (u:=u)
  dsimp [H] at hL
  nlinarith
end SR.za2
end
section
open Set
namespace SR.za2
lemma Zon {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) {A N₀:X→ ℝ}
    (hA:Continuous A) (hN₀:Continuous N₀) (H:ℝ)
    (hturn: ∀ x∈ K,A x=0→ H+2 < |N₀ x|):
    ∃ δ:ℝ,0 < δ∧ ∀ x∈ K,|N₀ x| ≤ H+1→ δ≤ |A x| :=by
  let C:=K ∩ {x | |N₀ x| ≤ H+1}
  have hC:IsCompact C:=hK.inter_right (isClosed_le hN₀.abs continuous_const)
  by_cases hne:C.Nonempty
  · obtain ⟨x,hx,hmin⟩:=hC.exists_isMinOn hne hA.abs.continuousOn
    have hp:0 < |A x| :=by
      apply abs_pos.mpr
      intro hz
      have hh:=hturn x hx.1 hz
      have hxN: |N₀ x| ≤ H+1:=hx.2
      linarith
    exact ⟨|A x|,hp,fun y hy hn=>hmin ⟨hy,hn⟩⟩
  · refine ⟨1,by norm_num,?_⟩
    intro x hx hn
    exact False.elim (hne ⟨x,hx,hn⟩)
lemma zOX {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) {A N₀:X→ ℝ}
    (hA:Continuous A) (hN₀:Continuous N₀) (H J:ℝ) (hJ:0≤ J)
    (hturn: ∀ x∈ K,A x=0→ H+2 < |N₀ x|):
    ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→
      ∀ x∈ K,∀ N L:ℝ,|N-N₀ x| < 1→ |z*L-A x| < η→
        H < |N| ∨ J < |L| :=by
  obtain ⟨δ,hδ,haway⟩:=Zon hK hA hN₀ H hturn
  let η:=δ/(2*(J+1))
  have hη:0 < η:=div_pos hδ (by positivity)
  have heq:η*(J+1)=δ/2:=by
    dsimp [η]
    field_simp
  refine ⟨η,hη,?_⟩
  intro z hz hzη x hx N L hN hL
  by_cases hn:H < |N|
  · exact Or.inl hn
  · right
    by_contra hl
    have hn': |N| ≤ H:=le_of_not_gt hn
    have hl': |L| ≤ J:=le_of_not_gt hl
    have hn₀: |N₀ x| ≤ H+1:=by
      have hh:=abs_sub_le (N₀ x) N 0
      simp only [sub_zero,abs_sub_comm] at hh
      linarith
    have ha:=haway x hx hn₀
    have hb: |A x| ≤ |z*L-A x|+z*|L| :=by
      have hh:=abs_sub_le (A x) (z*L) 0
      simpa only [sub_zero,abs_sub_comm,abs_mul,abs_of_pos hz] using hh
    have hmul:=mul_le_mul_of_nonneg_left hl' hz.le
    have hmul':=mul_le_mul_of_nonneg_right hzη.le hJ
    nlinarith
end SR.za2
end
section
namespace SR.za2
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZDZ (sHi K d B T:ℝ)
    (hsHi:0≤ sHi) (hK:0≤ K) (hd:0≤ d) (hB:0≤ B) (hT:0≤ T):
    ∃ J:ℝ,0 < J∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,0 < S→ S≤ sHi→ -K≤ k→ |D| ≤ d→ |N| ≤ B→
      |t| ≤ T→ |u| ≤ T→ J < |L| →
      0 < zo6 n m S D N L k t u∧
      0 < zo6 n m S D N L k u t:=by
  let R:=Real.sqrt (K*(2*T)^2)+1
  have hR:0≤ R:=by dsimp [R]; positivity
  obtain ⟨J,hJ,hproj⟩:=ZD1
    (E:=E) sHi d B T R hsHi hd hB hT hR
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hS hSmax hk hD hN ht hu hL
  exact ⟨zDI hK hk ht hu
      (hproj n m hn hm hmn S D N L k t u hS hSmax hD hN ht hu hL),
    zDI hK hk hu ht
      (hproj n m hn hm hmn S D N L k u t hS hSmax hD hN hu ht hL)⟩
lemma ZVv (sLo sHi K d T:ℝ)
    (hmin:0 < sLo) (hmax:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ B:ℝ,0≤ B→ ∃ J:ℝ,0 < J∧
    ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→ |N| ≤ B→
      |t| ≤ T→ |u| ≤ T→ (H < |N| ∨ J < |L|)→
      0 < zo6 n m S D N L k t u∧
      0 < zo6 n m S D N L k u t:=by
  obtain ⟨H,hH,hturn⟩:=ZHs (E:=E) sLo sHi K d T
    hmin hmax hK hd hT
  refine ⟨H,hH,?_⟩
  intro B hB
  obtain ⟨J,hJ,hlong⟩:=ZDZ (E:=E)
    sHi K d B T hmax.le hK hd hB hT
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hD hN ht hu halt
  rcases halt with hlargeN | hlargeL
  · exact (hturn n m hn hm hmn S D N L k t u hSmin hSmax hk hD ht hu hlargeN).2.2
  · exact hlong n m hn hm hmn S D N L k t u (hmin.trans_le hSmin)
      hSmax hk hD hN ht hu hlargeL
end SR.za2
end
section
open Set
namespace SR.za2
variable {E X:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
lemma ZoE (sLo sHi K d T:ℝ)
    (hmin:0 < sLo) (hmax:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ (C:Set X),IsCompact C→
    ∀ A N₀:X→ ℝ,Continuous A→ Continuous N₀→
    (∀ x∈ C,A x=0→ H+2 < |N₀ x|)→
    ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ C,
    ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→
      |t| ≤ T→ |u| ≤ T→ |N-N₀ x| < η→ |z*L-A x| < η→
      0 < zo6 n m S D N L k t u∧
      0 < zo6 n m S D N L k u t:=by
  obtain ⟨H,hH,hthreshold⟩:=ZVv (E:=E)
    sLo sHi K d T hmin hmax hK hd hT
  refine ⟨H,hH,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩:=(hC.image hN₀.abs).bddAbove
  let B₀:=max 0 B
  have hB₀:0≤ B₀:=le_max_left _ _
  have hbound: ∀ x∈ C,|N₀ x| ≤ B₀:=fun x hx=>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  obtain ⟨J,hJ,hcross⟩:=hthreshold (B₀+1) (by positivity)
  obtain ⟨η₀,hη₀,hdichotomy⟩:=zOX hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min (by norm_num) hη₀,?_⟩
  intro z hz hzη x hx n m hn hm hmn S D N L k t u hSmin hSmax hk hD ht hu hN hL
  have hNsmall: |N-N₀ x| < 1:=hN.trans_le (min_le_left _ _)
  have hNbound: |N| ≤ B₀+1:=by
    have ha:=abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at ha
    linarith [hbound x hx]
  apply hcross n m hn hm hmn S D N L k t u hSmin hSmax hk hD hNbound ht hu
  exact hdichotomy z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
    (hL.trans_le (min_le_right _ _))
end SR.za2
end
section
namespace SR.za2
lemma ZRh {S D N L k t K:ℝ} (hS:0 < S)
    (hk: -K≤ k) (hN:K < N^2):0 < (zcH S D N L k t).1:=by
  change 0 < (N^2+k+(D+S*t)^2)/S
  exact div_pos (by nlinarith [sq_nonneg (D+S*t)]) hS
lemma ZRi {sLo S D N L k t K d B:ℝ}
    (hmin:0 < sLo) (hS:sLo≤ S) (hK:0≤ K) (hk: -K≤ k)
    (hd: |D| ≤ d) (hB:0≤ B) (hN: |N| ≤ B)
    (hL:2*B*((Real.sqrt K+d)/sLo) < |L|):
    0 < (zcH S D N L k t).1 ∨ (zcH S D N L k t).2≠ 0:=by
  by_cases hp:0 < (zcH S D N L k t).1
  · exact Or.inl hp
  · right
    intro hz
    have hSpos:0 < S:=hmin.trans_le hS
    have hnum:N^2+k+(D+S*t)^2≤ 0:=by
      have hh:(N^2+k+(D+S*t)^2)/S≤ 0:=le_of_not_gt hp
      simpa only [zero_mul] using (div_le_iff₀ hSpos).mp hh
    have hsq:(D+S*t)^2≤ K:=by nlinarith [sq_nonneg N]
    have hsqrt:=Real.sq_sqrt hK
    have habs: |D+S*t| ≤ Real.sqrt K:=by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      simpa only [sq_abs,hsqrt] using hsq
    have hSt:S*|t| ≤ Real.sqrt K+d:=by
      have hh:=abs_sub_le (D+S*t) 0 D
      simp only [sub_zero,zero_sub,abs_neg,add_sub_cancel_left,abs_mul,abs_of_pos hSpos] at hh
      linarith
    have ht: |t| ≤ (Real.sqrt K+d)/sLo:=by
      apply (le_div_iff₀ hmin).mpr
      nlinarith [mul_le_mul_of_nonneg_right hS (abs_nonneg t)]
    have hLt:L= -(2*N*t):=by
      change L+2*N*t=0 at hz
      linarith
    have hprod: |L| ≤ 2*B*((Real.sqrt K+d)/sLo):=by
      rw [hLt,abs_neg,abs_mul,abs_mul]
      norm_num only [show |(2:ℝ)| =2 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht
        (abs_nonneg _) (by positivity)
    linarith
lemma ZMk {S D N L k b t:ℝ} (hS:S≠ 0):
    zis S D N L k b (b*t)=b^2 • zcH S D N L k t:=by
  ext <;> dsimp [zis,frameXX,frameXY,frameYY,zcH] <;>
    field_simp <;> ring
lemma ZMm {S D N L k c:ℝ} (hS:0 < S) (hc:c≠ 0):
    0 < (zis S D N L k 0 c).1:=by
  have h:=Zdx (D:=D) (N:=N) (L:=L) (k:=k)
    (b:=0) (c:=c) hS.ne'
  have hsq:0 < (S*c)^2:=sq_pos_of_ne_zero (mul_ne_zero hS.ne' hc)
  simp only [mul_zero,zero_add,zero_pow (by norm_num:2≠ 0),mul_zero,add_zero] at h
  nlinarith
lemma ZMj {S D N L k b c:ℝ} (hS:0 < S)
    (hv:b≠ 0 ∨ c≠ 0)
    (hslopes: ∀ t:ℝ,0 < (zcH S D N L k t).1 ∨
      (zcH S D N L k t).2≠ 0):
    0 < (zis S D N L k b c).1 ∨
      (zis S D N L k b c).2≠ 0:=by
  by_cases hb:b=0
  · subst b
    exact Or.inl (ZMm hS (hv.resolve_left (by simp)))
  · have hc:b*(c/b)=c:=by field_simp
    rw [← hc,ZMk hS.ne']
    rcases hslopes (c/b) with hp | hz
    · exact Or.inl (mul_pos (sq_pos_of_ne_zero hb) hp)
    · exact Or.inr (mul_ne_zero (pow_ne_zero 2 hb) hz)
end SR.za2
end
section
open Set
namespace SR.za2
lemma ZMh {S D N L k b c:ℝ} (hS:0 < S)
    (hcollar:0 < (D*b+S*c)^2+k*b^2):
    0 < (zis S D N L k b c).1:=by
  have hid:=Zdx (D:=D) (N:=N) (L:=L) (k:=k)
    (b:=b) (c:=c) hS.ne'
  nlinarith [mul_nonneg (sq_nonneg N) (sq_nonneg b)]
lemma ZoF {X:Type*} [TopologicalSpace X]
    (sLo K d:ℝ) (hmin:0 < sLo) (hK:0≤ K) (hd:0≤ d):
    ∃ H:ℝ,0 < H∧ ∀ C:Set X,IsCompact C→
    ∀ A N₀:X→ ℝ,Continuous A→ Continuous N₀→
    (∀ x∈ C,A x=0→ H+2 < |N₀ x|)→
    ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ C,
    ∀ S D N L k b c:ℝ,sLo≤ S→ -K≤ k→ |D| ≤ d→
      (b≠ 0 ∨ c≠ 0)→ |N-N₀ x| < η→ |z*L-A x| < η→
      0 < (zis S D N L k b c).1 ∨
        (zis S D N L k b c).2≠ 0:=by
  let H:=K+2
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩:=(hC.image hN₀.abs).bddAbove
  let B₀:=max 0 B+1
  have hB₀:0≤ B₀:=by dsimp [B₀]; positivity
  have hbound: ∀ x∈ C,|N₀ x| ≤ max 0 B:=fun x hx=>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  let J:=2*B₀*((Real.sqrt K+d)/sLo)+1
  have hJ:0 < J:=by dsimp [J]; positivity
  obtain ⟨η₀,hη₀,halt⟩:=zOX hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min (by norm_num) hη₀,?_⟩
  intro z hz hzη x hx S D N L k b c hS hk hD hv hN hL
  have hNsmall: |N-N₀ x| < 1:=hN.trans_le (min_le_left _ _)
  have hNbound: |N| ≤ B₀:=by
    have hh:=abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at hh
    dsimp [B₀]
    linarith [hbound x hx]
  apply ZMj (hmin.trans_le hS) hv
  intro t
  rcases halt z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
      (hL.trans_le (min_le_right _ _)) with hlargeN | hlargeL
  · apply Or.inl
    apply ZRh (hmin.trans_le hS) hk
    dsimp [H] at hlargeN
    nlinarith [sq_abs N,abs_nonneg N]
  · exact ZRi hmin hS hK hk hD hB₀ hNbound
      (by dsimp [J] at hlargeL; linarith)
end SR.za2
end
section
open scoped ContDiff Matrix
namespace SR.za2
open SM RM
lemma zkc (v w:RVec 4):
    inner ℝ (sC.symm v) (sC.symm w)=v ⬝ᵥ w:=by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (zeQ (sC.symm v) (sC.symm w)).symm
lemma zxS {v:RVec 4} (hv:v ⬝ᵥ v=1):
    ‖sC.symm v‖ =1:=by
  have h:=zkc v v
  rw [real_inner_self_eq_norm_sq,hv] at h
  nlinarith [norm_nonneg (sC.symm v)]
namespace zkn
variable {F:RField 4} {p:Base} {k:ℝ} (d:zkn F p k)
lemma Zdw (hF:ContDiff ℝ ∞ F) (b c:ℝ):
    zaf F (b,c) (b,c) p=
      (zis d.S d.D d.N d.L k b c).1 • d.n+
        (zis d.S d.D d.N d.L k b c).2 • d.m:=by
  rw [zoi hF]
  simp only [zak,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    d.xx,d.xy,d.yy]
  ext j
  simp only [zis,frameXX,frameXY,frameYY,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma Zdy (hF:ContDiff ℝ ∞ F) (b c:ℝ):
    sC.symm (zaf F (b,c) (b,c) p)=
      zcg (sC.symm d.n) (sC.symm d.m)
        (zis d.S d.D d.N d.L k b c):=by
  rw [d.Zdw hF]
  simp only [map_add,map_smul,zcg]
lemma zBB (hF:ContDiff ℝ ∞ F) (t:ℝ):
    sC.symm (zaf F (1,t) (1,t) p)=
      zcg (sC.symm d.n) (sC.symm d.m)
        (zcH d.S d.D d.N d.L k t):=by
  rw [d.Zdy hF,ZMl d.size_pos.ne']
lemma ZFn (hF:ContDiff ℝ ∞ F) (t u:ℝ):
    sC.symm (zaf F (1,t) (1,u) p)=
      zcg (sC.symm d.n) (sC.symm d.m)
        (zhA d.S d.D d.N d.L k t u):=by
  have hvec:zaf F (1,t) (1,u) p=
      (zhA d.S d.D d.N d.L k t u).1 • d.n+
        (zhA d.S d.D d.N d.L k t u).2 • d.m:=by
    rw [zoi hF]
    simp only [zak,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
      d.xx,d.xy,d.yy]
    ext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zhA]
    field_simp [d.size_pos.ne']
    ring
  rw [hvec]
  simp only [map_add,map_smul,zcg]
end zkn
end SR.za2
end
section
open scoped ContDiff Matrix
namespace SR.za2
open SM RM VF
lemma ZSi (v:RVec 4):
    ‖sC.symm v‖ =Real.sqrt (v ⬝ᵥ v):=by
  rw [← zkc,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
lemma Zgr (v:RVec 4):
    sC.symm (normalize v)=‖sC.symm v‖⁻¹ • sC.symm v:=by
  simp only [VF.normalize,map_smul,ZSi]
namespace zkn
variable {F:RField 4} {p:Base} {k:ℝ} (d:zkn F p k)
lemma Zbm (hF:ContDiff ℝ ∞ F) (κ t u:ℝ)
    (hk:k=κ*NF.gramDet (zaa dx F p) (zaa dy F p)):
    zbs F (1,t) (1,u) p κ=
      zo6 (sC.symm d.n) (sC.symm d.m)
        d.S d.D d.N d.L k t u:=by
  have hg:NF.gramDet (zaa (1,t) F p) (zaa (1,u) F p)=
      (u-t)^2*NF.gramDet (zaa dx F p) (zaa dy F p):=by
    rw [zh1 F (1,t),zh1 F (1,u)]
    simpa only [one_mul,mul_one] using zuc (zaa dx F p)
      (zaa dy F p) 1 t 1 u
  unfold zbs
  rw [← zkc,Zgr,
    d.ZFn hF,d.zBB hF,hg]
  unfold zo6
  congr 1
  rw [hk]
  ring
end zkn
end SR.za2
end
section
open scoped ContDiff Matrix
namespace SR.za2
open SM RM VF
lemma Zzn {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1) (hmn:inner ℝ m n=0)
    {v:ℝ × ℝ} (hv:0 < v.1 ∨ v.2≠ 0):
    zcg n m v≠ 0∧‖zcg n m v‖⁻¹ • zcg n m v≠ -n:=by
  let P:=zcg n m v
  have hfirst:inner ℝ P n=v.1:=zEk hn hmn v
  have hsecond:inner ℝ P m=v.2:=zEl hm hmn v
  have hP:P≠ 0:=by
    intro hz
    rw [hz,inner_zero_left] at hfirst hsecond
    rcases hv with hp | hs
    · linarith
    · exact hs hsecond.symm
  refine ⟨hP,?_⟩
  intro heq
  have hscale:‖P‖ • (‖P‖⁻¹ • P)=P:=by
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hP),one_smul]
  have hPeq:P=(-‖P‖) • n:=by
    rw [heq] at hscale
    simpa only [smul_neg,neg_smul] using hscale.symm
  have hnm:inner ℝ n m=0:=by rw [real_inner_comm]; exact hmn
  rw [hPeq,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at hfirst
  rw [hPeq,real_inner_smul_left,hnm,mul_zero] at hsecond
  rcases hv with hp | hs
  · linarith [norm_nonneg P]
  · exact hs hsecond.symm
namespace zkn
variable {F:RField 4} {p:Base} {k:ℝ} (d:zkn F p k)
lemma zQX (hF:ContDiff ℝ ∞ F) (b c:ℝ)
    (hcomp:0 < (zis d.S d.D d.N d.L k b c).1 ∨
      (zis d.S d.D d.N d.L k b c).2≠ 0):
    zaf F (b,c) (b,c) p≠ 0∧
      normalize (zaf F (b,c) (b,c) p)≠ -d.n:=by
  have hmn:inner ℝ (sC.symm d.m) (sC.symm d.n)=0:=by
    rw [zkc,dotProduct_comm]
    exact d.orthogonal
  obtain ⟨hneq,hanti⟩:=Zzn
    (zxS d.unit_n) (zxS d.unit_m) hmn hcomp
  rw [← d.Zdy hF b c] at hneq hanti
  constructor
  · intro hz
    rw [hz,map_zero] at hneq
    exact hneq rfl
  · intro heq
    apply hanti
    have he:=congrArg sC.symm heq
    simpa only [Zgr,map_neg] using he
end zkn
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
lemma zux {v m:Vec} (h:0 < v ⬝ᵥ m):v≠ 0:=by
  intro hz
  rw [hz,zero_dotProduct] at h
  exact (lt_irrefl _ h)
lemma zsv {v m:Vec} (h:0 < v ⬝ᵥ m):0 < normalize v ⬝ᵥ m:=by
  have hv:=zux h
  have hnorm:0 < Real.sqrt (v ⬝ᵥ v):=Real.sqrt_pos.mpr (zhu hv)
  simpa only [normalize,smul_dotProduct,smul_eq_mul] using mul_pos (inv_pos.mpr hnorm) h
lemma zU8 {n p m:Vec} {t:ℝ} (hn:n ⬝ᵥ n=1)
    (hnm:n ⬝ᵥ m=0) (hp:0 < p ⬝ᵥ m) (ht:t∈ Icc (0:ℝ) 1):
    blend n (normalize p) t≠ 0:=by
  by_cases ht0:t=0
  · intro hz
    have hzero:n=0:=by simpa only [blend,ht0,sub_zero,one_smul,zero_smul,add_zero] using hz
    rw [hzero,zero_dotProduct] at hn
    norm_num at hn
  · have htp:0 < t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
    apply zux (m:=m)
    simp only [blend,add_dotProduct,smul_dotProduct,smul_eq_mul,hnm,mul_zero,zero_add]
    exact mul_pos htp (zsv hp)
lemma zKc {n p q m:Vec} (hn:n ⬝ᵥ n=1)
    (hnm:n ⬝ᵥ m=0) (hp:0 < p ⬝ᵥ m) (hq:0 < q ⬝ᵥ m)
    {t:ℝ} (ht:t∈ Icc (0:ℝ) 1):
    first n (normalize p) t ⬝ᵥ first n (normalize p) t=1∧
    first n (normalize p) t≠ -normalize p∧
    first n (normalize p) t≠ -normalize q:=by
  have hb:=zU8 hn hnm hp ht
  have hbm:0≤ blend n (normalize p) t ⬝ᵥ m:=by
    simp only [blend,add_dotProduct,smul_dotProduct,smul_eq_mul,hnm,mul_zero,zero_add]
    exact mul_nonneg ht.1 (zsv hp).le
  have hfm:0≤ first n (normalize p) t ⬝ᵥ m:=by
    change 0≤ normalize (blend n (normalize p) t) ⬝ᵥ m
    simp only [normalize,smul_dotProduct,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hbm
  refine ⟨zo8 hb,?_,?_⟩
  · intro he
    rw [he,neg_dotProduct] at hfm
    linarith [zsv hp]
  · intro he
    rw [he,neg_dotProduct] at hfm
    linarith [zsv hq]
lemma zU9 {n p q m:Vec}
    (hp:0 < p ⬝ᵥ m) (hpq:0 < p ⬝ᵥ q):
    0 < p ⬝ᵥ first n (normalize p) 1∧0 < q ⬝ᵥ first n (normalize p) 1:=by
  rw [zLc (zo8 (zux hp))]
  constructor
  · rw [dotProduct_comm]
    exact zsv (zhu (zux hp))
  · rw [dotProduct_comm]
    exact zsv hpq
lemma zVa {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n p m:E→ Vec} {t:E→ ℝ} {x:E}
    (hn:ContDiffAt ℝ ∞ n x) (hp:ContDiffAt ℝ ∞ p x) (ht:ContDiffAt ℝ ∞ t x)
    (hnn:n x ⬝ᵥ n x=1) (hnm:n x ⬝ᵥ m x=0)
    (hpm:0 < p x ⬝ᵥ m x) (ht01:t x∈ Icc (0:ℝ) 1):
    ContDiffAt ℝ ∞ (fun y=>first (n y) (normalize (p y)) (t y)) x:=
  zXp hn (zoa hp (zux hpm)) ht
    (zU8 hnn hnm hpm ht01)
end SR.VF
end
section
open Set Manifold
open scoped ContDiff
namespace SR
open VF NF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zMv {w n:Vec} (hp:0 < w ⬝ᵥ n):
    n≠ -normalize w:=by
  have hw:w≠ 0:=zux hp
  have hs:0 < normalize w ⬝ᵥ w:=zsv (zhu hw)
  intro he
  rw [he,dotProduct_neg,dotProduct_comm w (normalize w)] at hp
  linarith
lemma ZK0 {F a b:M→ Space} {U V:Set M}
    (hU:IsOpen U) (hV:IsOpen V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ U ∩ V,b p≠ -a p)
    {χ:M→ ℝ} (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (hχU:tsupport χ ⊆ U) (hχV:tsupport (fun p=>1-χ p) ⊆ V)
    (hχ01: ∀ p,χ p∈ Icc (0:ℝ) 1)
    (C:κ→ Set M) (B:κ→ M→ Vec)
    (haAvoid: ∀ k p,p∈ C k→ p∈ U→ sC (a p)≠ -normalize (B k p))
    (hbAvoid: ∀ k p,p∈ C k→ p∈ V→ sC (b p)≠ -normalize (B k p))
    (hpositive: ∀ k p,p∈ C k→ 0 < χ p→ χ p < 1→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p)):
    ∃ N:zct F,
      (∀ p,χ p=1→ N.vector p=a p)∧
      (∀ p,χ p=0→ N.vector p=b p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨N,hNa,hNb,hNp⟩:=ZKZ hU hV ha hb ha1 hb1 haN hbN hne
    hχ hχU hχV hχ01
  refine ⟨N,hNa,hNb,?_⟩
  intro k p hp
  by_cases h0:χ p=0
  · rw [hNb p h0]
    apply hbAvoid k p hp
    apply hχV
    apply subset_tsupport
    change 1-χ p≠ 0
    simp only [h0,sub_zero,ne_eq,one_ne_zero,not_false_eq_true]
  by_cases h1:χ p=1
  · rw [hNa p h1]
    exact haAvoid k p hp (hχU (subset_tsupport χ (by change χ p≠ 0; rw [h1]; exact one_ne_zero)))
  have hpos:=hpositive k p hp (lt_of_le_of_ne (hχ01 p).1 (Ne.symm h0))
    (lt_of_le_of_ne (hχ01 p).2 h1)
  have hglobal:=hNp p (sC.symm (B k p)) (fun _=>hpos.1) (fun _=>hpos.2)
  apply zMv
  simpa only [← zeQ,sC.apply_symm_apply] using hglobal
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
open VF NF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma ZK1 {F a b:M→ Space} {U V:Set M}
    (hU:IsOpen U) (hV:IsOpen V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ U ∩ V,b p≠ -a p)
    (hcover:U ∪ V=univ)
    (C:κ→ Set M) (B:κ→ M→ Vec)
    (haAvoid: ∀ k p,p∈ C k→ p∈ U→ sC (a p)≠ -normalize (B k p))
    (hbAvoid: ∀ k p,p∈ C k→ p∈ V→ sC (b p)≠ -normalize (B k p))
    (hpositive: ∀ k p,p∈ C k→ p∈ U ∩ V→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p)):
    ∃ N:zct F,
      (∀ p∈ U \ V,N.vector p=a p)∧
      (∀ p∈ V \ U,N.vector p=b p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨χ,hχ,hχU,hχV,hχ01⟩:=ZRG hU hV hcover
  obtain ⟨N,hNa,hNb,havoid⟩:=ZK0 hU hV ha hb ha1 hb1 haN hbN hne
    hχ hχU hχV hχ01 C B haAvoid hbAvoid (by
      intro k p hp h0 h1
      apply hpositive k p hp
      constructor
      · exact hχU (subset_tsupport χ (by change χ p≠ 0; exact h0.ne'))
      · apply hχV
        apply subset_tsupport
        change 1-χ p≠ 0
        linarith)
  refine ⟨N,?_,?_,havoid⟩
  · intro p hp
    apply hNa
    have hz:1-χ p=0:=image_eq_zero_of_notMem_tsupport (f:=fun q:M=>(1:ℝ)-χ q) (fun h=>hp.2 (hχV h))
    linarith
  · intro p hp
    exact hNb p (image_eq_zero_of_notMem_tsupport (fun h=>hp.2 (hχU h)))
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
variable {M κ:Type*} [TopologicalSpace M] [Fintype κ]
lemma ZGf {D U V:Set M} (hD:IsOpen D) (hU:IsOpen U) (hV:IsOpen V)
    (hDU:closure D ⊆ U) (hDV:Dᶜ ⊆ V)
    {a b:M→ Space} (ha:ContinuousOn a U) (hb:ContinuousOn b V)
    (hne: ∀ p∈ frontier D,b p≠ -a p)
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Space)
    (hB: ∀ k,ContinuousOn (B k) (U ∩ V))
    (hpositive: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < inner ℝ (B k p) (a p)∧0 < inner ℝ (B k p) (b p)):
    ∃ W:Set M,IsOpen W∧frontier D ⊆ W∧W ⊆ U ∩ V∧
      (∀ p∈ W,b p≠ -a p)∧
      ∀ k p,p∈ C k→ p∈ W→
        0 < inner ℝ (B k p) (a p)∧0 < inner ℝ (B k p) (b p):=by
  classical
  have hfUV:frontier D ⊆ U ∩ V:=by
    intro p hp
    refine ⟨hDU (frontier_subset_closure hp),hDV ?_⟩
    change p ∉ D
    simpa only [hD.interior_eq] using hp.2
  let Ω:=U ∩ V
  have hΩ:IsOpen Ω:=hU.inter hV
  let O:=Ω ∩ (fun p=>b p-(-a p)) ⁻¹' ({0}:Set Space)ᶜ
  have hO:IsOpen O:=((hb.mono inter_subset_right).sub
    (ha.mono inter_subset_left).neg).isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  let P:κ→ Set M:=fun k=>Ω ∩
    (fun p=>(inner ℝ (B k p) (a p),inner ℝ (B k p) (b p))) ⁻¹' (Ioi 0 ×ˢ Ioi 0)
  have hP (k:κ):IsOpen (P k):=
    (((hB k).inner (ha.mono inter_subset_left)).prodMk
      ((hB k).inner (hb.mono inter_subset_right))).isOpen_inter_preimage hΩ
      (isOpen_Ioi.prod isOpen_Ioi)
  let W:=O ∩ ⋂ k:κ,(C k)ᶜ ∪ P k
  refine ⟨W,hO.inter (isOpen_iInter_of_finite (fun k=>(hC k).isOpen_compl.union (hP k))),?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨⟨hfUV hp,sub_ne_zero.mpr (hne p hp)⟩,mem_iInter.mpr ?_⟩
    intro k
    by_cases hpk:p∈ C k
    · exact Or.inr ⟨hfUV hp,hpositive k p hpk hp⟩
    · exact Or.inl hpk
  · exact fun _ hp=>hp.1.1
  · intro p hp
    exact sub_ne_zero.mp hp.1.2
  · intro k p hpC hpW
    exact (Or.resolve_left (mem_iInter.mp hpW.2 k) (not_not.mpr hpC)).2
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
open VF NF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] [Fintype κ]
lemma Zc8 {F a b:M→ Space} {D U V:Set M}
    (O:Set M) (hO:IsOpen O) (hfO:frontier D ⊆ O)
    (hD:IsOpen D) (hU:IsOpen U) (hV:IsOpen V)
    (hDU:closure D ⊆ U) (hDV:Dᶜ ⊆ V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ frontier D,b p≠ -a p)
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Vec)
    (hB: ∀ k,ContinuousOn (B k) (U ∩ V))
    (haAvoid: ∀ k p,p∈ C k→ p∈ D→ sC (a p)≠ -normalize (B k p))
    (hbAvoid: ∀ k p,p∈ C k→ p ∉ closure D→ sC (b p)≠ -normalize (B k p))
    (hpositive: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p)):
    ∃ W:Set M,IsOpen W∧frontier D ⊆ W∧W ⊆ O∧ ∃ N:zct F,
      (∀ p∈ D \ W,N.vector p=a p)∧
      (∀ p∈ (closure D)ᶜ \ W,N.vector p=b p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨W₀,hW₀,hfW₀,hW₀UV,hneW₀,hposW₀⟩:=ZGf hD hU hV hDU hDV
    ha.continuousOn hb.continuousOn hne C hC (fun k p=>sC.symm (B k p))
    (fun k=>sC.symm.continuous.comp_continuousOn (hB k)) hpositive
  let W:=W₀ ∩ O
  have hW:IsOpen W:=hW₀.inter hO
  have hfW:frontier D ⊆ W:=fun _ hp=>⟨hfW₀ hp,hfO hp⟩
  have hWUV:W ⊆ U ∩ V:=fun _ hp=>hW₀UV hp.1
  have hneW: ∀ p∈ W,b p≠ -a p:=fun p hp=>hneW₀ p hp.1
  have hposW: ∀ k p,p∈ C k→ p∈ W→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p):=
    fun k p hpC hpW=>hposW₀ k p hpC hpW.1
  let U':=D ∪ W
  let V':=(closure D)ᶜ ∪ W
  have hU':IsOpen U':=hD.union hW
  have hV':IsOpen V':=isClosed_closure.isOpen_compl.union hW
  have hUU:U' ⊆ U:=by
    intro p hp
    rcases hp with hp | hp
    · exact hDU (subset_closure hp)
    · exact (hWUV hp).1
  have hVV:V' ⊆ V:=by
    intro p hp
    rcases hp with hp | hp
    · exact hDV (fun h=>hp (subset_closure h))
    · exact (hWUV hp).2
  have hcover:U' ∪ V'=univ:=by
    apply eq_univ_of_forall
    intro p
    by_cases hp:p∈ D
    · exact Or.inl (Or.inl hp)
    by_cases hpc:p∈ closure D
    · have hf:p∈ frontier D:=by
        rw [hD.frontier_eq]
        exact ⟨hpc,hp⟩
      exact Or.inl (Or.inr (hfW hf))
    · exact Or.inr (Or.inl hpc)
  have hUV':U' ∩ V' ⊆ W:=by
    intro p hp
    rcases hp.1 with hpD | hpW
    · rcases hp.2 with hpcl | hpW
      · exact False.elim (hpcl (subset_closure hpD))
      · exact hpW
    · exact hpW
  have havoidW (k:κ) (p:M) (hpC:p∈ C k) (hpW:p∈ W):
      sC (a p)≠ -normalize (B k p)∧
      sC (b p)≠ -normalize (B k p):=by
    have hh:=hposW k p hpC hpW
    have hid (t:Space):B k p ⬝ᵥ sC t=inner ℝ (sC.symm (B k p)) t:=by
      rw [← zeQ,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨zMv (by rw [hid]; exact hh.1),
      zMv (by rw [hid]; exact hh.2)⟩
  obtain ⟨N,hNa,hNb,havoid⟩:=ZK1 hU' hV' (ha.mono hUU) (hb.mono hVV)
    (fun p hp=>ha1 p (hUU hp)) (fun p hp=>hb1 p (hVV hp))
    (fun p hp=>haN p (hUU hp)) (fun p hp=>hbN p (hVV hp))
    (fun p hp=>hneW p (hUV' hp)) hcover C B
    (by
      intro k p hpC hpU
      rcases hpU with hpD | hpW
      · exact haAvoid k p hpC hpD
      · exact (havoidW k p hpC hpW).1)
    (by
      intro k p hpC hpV
      rcases hpV with hpcl | hpW
      · exact hbAvoid k p hpC hpcl
      · exact (havoidW k p hpC hpW).2)
    (fun k p hpC hpUV=>hposW k p hpC (hUV' hpUV))
  refine ⟨W,hW,hfW,inter_subset_right,N,?_,?_,havoid⟩
  · intro p hp
    exact hNa p ⟨Or.inl hp.1,by
      intro h
      rcases h with hcl | hW
      · exact hcl (subset_closure hp.1)
      · exact hp.2 hW⟩
  · intro p hp
    exact hNb p ⟨Or.inl hp.1,by
      intro h
      rcases h with hD | hW
      · exact hp.1 (subset_closure hD)
      · exact hp.2 hW⟩
lemma XyX {F a b:M→ Space} {D U V:Set M}
    (hD:IsOpen D) (hU:IsOpen U) (hV:IsOpen V)
    (hDU:closure D ⊆ U) (hDV:Dᶜ ⊆ V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ frontier D,b p≠ -a p)
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Vec)
    (hB: ∀ k,ContinuousOn (B k) (U ∩ V))
    (haAvoid: ∀ k p,p∈ C k→ p∈ D→ sC (a p)≠ -normalize (B k p))
    (hbAvoid: ∀ k p,p∈ C k→ p ∉ closure D→ sC (b p)≠ -normalize (B k p))
    (hpositive: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p)):
    ∃ W:Set M,IsOpen W∧frontier D ⊆ W∧ ∃ N:zct F,
      (∀ p∈ D \ W,N.vector p=a p)∧
      (∀ p∈ (closure D)ᶜ \ W,N.vector p=b p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨W,hW,hfW,_,N,hNa,hNb,havoid⟩:=Zc8
    univ isOpen_univ (subset_univ _) hD hU hV hDU hDV ha hb ha1 hb1 haN hbN hne
    C hC B hB haAvoid hbAvoid hpositive
  exact ⟨W,hW,hfW,N,hNa,hNb,havoid⟩
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh NF VF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zcs (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (hn:ContMDiff pM sM ∞ n)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (O:Set M) (hO:IsOpen O)
    {D:Set M} (hD:IsOpen D) (hfO:frontier D ⊆ O)
    {U₀:Set SM.Base} (hU₀:IsOpen U₀) {ν:SM.Base→ Vec}
    (hν:ContDiffOn ℝ ∞ ν U₀) (hunit: ∀ x∈ U₀,ν x ⬝ᵥ ν x=1)
    (hnormal: ∀ x∈ U₀,∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F) x ⬝ᵥ ν x=0)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDU:MapsTo (fun p=>zac (e (chart (i:M) p))) (closure D) U₀)
    (hDw: ∀ p∈ closure D,A.weight i p≠ 0)
    (hproj: ∀ p ∉ D,A.ze7 F n p≠ 0)
    (hanti: ∀ p∈ frontier D,sC (A.zef F n p)≠
      -ν (zac (e (chart (i:M) p))))
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Vec)
    (hB: ∀ k,Continuous (B k))
    (hin: ∀ k p,p∈ C k→ p∈ D→
      ν (zac (e (chart (i:M) p)))≠ -normalize (B k p))
    (hout: ∀ k p,p∈ C k→ p ∉ closure D→
      sC (A.zef F n p)≠ -normalize (B k p))
    (hpair: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < B k p ⬝ᵥ ν (zac (e (chart (i:M) p)))∧
      0 < B k p ⬝ᵥ sC (A.zef F n p)):
    ∃ W:Set M,IsOpen W∧frontier D ⊆ W∧W ⊆ O∧ ∃ N:zct F,
      (∀ p∈ D \ W,N.vector p=A.zm7 i e ν p)∧
      (∀ p∈ (closure D)ᶜ \ W,N.vector p=A.zef F n p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨U,hU,hDU',_,_,_,ha,haunit,hanormal⟩:=
    A.ZJe i hF e he hi hU₀ hν hunit hnormal hDs hDe hDU hDw
  let V:={p | A.ze7 F n p≠ 0}
  have hgram:=fun (j:A.centers) (x:SM.Base) (hx:x∈ tsupport (A.zaY j))=>
    A.ZcD hF hI houter j hx
  have hV:IsOpen V:=isOpen_ne.preimage (A.zNN hF hn hgram).continuous
  have hDV:Dᶜ ⊆ V:=hproj
  obtain ⟨hb,hbunit,hbnormal⟩:=A.Zip hF hn hgram
    (show ∀ p∈ V,A.ze7 F n p≠ 0 from fun _ hp=>hp)
  apply Zc8 O hO hfO hD hU hV hDU' hDV ha hb haunit hbunit hanormal hbnormal
    ?_ C hC B (fun k=>(hB k).continuousOn) ?_ hout ?_
  · intro p hp heq
    apply hanti p hp
    have h:=congrArg sC heq
    simpa only [map_neg,A.zAM] using h
  · intro k p hp hpd
    rw [A.zAM]
    exact hin k p hp hpd
  · intro k p hp hpf
    have hh:=hpair k p hp hpf
    constructor
    · rw [← zeQ,sC.apply_symm_apply,A.zAM]
      exact hh.1
    · rw [← zeQ,sC.apply_symm_apply]
      exact hh.2
lemma XvX (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (hn:ContMDiff pM sM ∞ n)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D)
    {U₀:Set SM.Base} (hU₀:IsOpen U₀) {ν:SM.Base→ Vec}
    (hν:ContDiffOn ℝ ∞ ν U₀) (hunit: ∀ x∈ U₀,ν x ⬝ᵥ ν x=1)
    (hnormal: ∀ x∈ U₀,∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F) x ⬝ᵥ ν x=0)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDU:MapsTo (fun p=>zac (e (chart (i:M) p))) (closure D) U₀)
    (hDw: ∀ p∈ closure D,A.weight i p≠ 0)
    (hproj: ∀ p ∉ D,A.ze7 F n p≠ 0)
    (hanti: ∀ p∈ frontier D,sC (A.zef F n p)≠
      -ν (zac (e (chart (i:M) p))))
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Vec)
    (hB: ∀ k,Continuous (B k))
    (hin: ∀ k p,p∈ C k→ p∈ D→
      ν (zac (e (chart (i:M) p)))≠ -normalize (B k p))
    (hout: ∀ k p,p∈ C k→ p ∉ closure D→
      sC (A.zef F n p)≠ -normalize (B k p))
    (hpair: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < B k p ⬝ᵥ ν (zac (e (chart (i:M) p)))∧
      0 < B k p ⬝ᵥ sC (A.zef F n p)):
    ∃ W:Set M,IsOpen W∧frontier D ⊆ W∧ ∃ N:zct F,
      (∀ p∈ D \ W,N.vector p=A.zm7 i e ν p)∧
      (∀ p∈ (closure D)ᶜ \ W,N.vector p=A.zef F n p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨W,hW,hfW,_,N,hNa,hNb,havoid⟩:=A.Zcs i
    hF hI hn houter e he hi univ isOpen_univ hD (subset_univ _) hU₀ hν hunit hnormal
    hDs hDe hDU hDw hproj hanti C hC B hB hin hout hpair
  exact ⟨W,hW,hfW,N,hNa,hNb,havoid⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xsr:NormedAddCommGroup TF:=inferInstance
local instance Xss:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xsp: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xsq: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xst (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xsu (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zag (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {p:M}
    (hp:p∈ tsupport (A.weight i)):
    A.zdm A.zap i (zaA F) p=
      zaU (RM.za7 (sC ∘ A.zab i F)
        (pI (chart (i:M) p))):=by
  have hsource:=A.weight_support i hp
  let f:Base→ TF:=fun y=>zaU
    (RM.za7 (sC ∘ A.zab i F)
      (pI y))
  have he:A.zaL A.zap i f p=zaA F p:=by
    ext v w
    rw [A.zoq i f hsource,A.outer_one i p hp,one_mul]
    change zaU
      (RM.za7 (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)
      ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p w)=
        zcy F p v w
    rw [zlY]
    have hd:=A.zB3 i hF hp
    rw [A.zFH i hsource] at hd
    have hv:=congrArg (fun L=>L v) hd
    have hw:=congrArg (fun L=>L w) hd
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [zzv (A.zab i F)
      ((A.zbl i hF).differentiable (by simp) _)]
    exact congrArg₂ (inner ℝ) hv.symm hw.symm
  have hc:=congrArg ((A.zap i).continuousLinearMapAt ℝ p) he
  simp only [zaL,A.outer_one i p hp,one_smul,
    (A.zap i).continuousLinearMapAt_symmL (A.zb1 i hsource)] at hc
  exact hc.symm
lemma Zan (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {x:Base}
    (hx:A.zbk i x≠ 0):
    RM.za7 (A.zaj i F ∘ pI.symm)
        (pI x)=A.zbw i (zaA F) x:=by
  have hxt:x∈ (chart (i:M)).target:=by
    by_contra hn
    exact hx (by simp only [zbk,indicator_of_notMem hn])
  have hw:A.weight i ((chart (i:M)).symm x)≠ 0:=by
    simpa only [zbk,indicator_of_mem hxt] using hx
  have hp:=subset_tsupport (A.weight i) hw
  have hread:=A.zpu i (zaA F) hp
  rw [(chart (i:M)).right_inv hxt,A.Zag i hF hp,
    zzB,(chart (i:M)).right_inv hxt] at hread
  exact hread.symm
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (Base pI)
open zae
local instance XF4:NormedAddCommGroup TF:=inferInstance
local instance XF5:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XF2: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XF3: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XF6 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XF7 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZhB
    {f:ℝ→ A.centers→ SM.Base→ Tensor}
    {f':A.centers→ SM.Base→ Tensor} {s:ℝ} (p:M)
    (hf: ∀ i,HasDerivAt (fun r=>f r i (pI (chart (i:M) p)))
      (f' i (pI (chart (i:M) p))) s):
    HasDerivAt (fun r=>A.zba (f r) p) (A.zba f' p) s:=by
  have hi (i:A.centers):=
    (((A.zap i).symmL ℝ p).hasFDerivAt.comp_hasDerivAt s
      (zaU.hasFDerivAt.comp_hasDerivAt s (hf i))).const_smul (A.outer i p)
  exact HasDerivAt.fun_sum (fun i _=>hi i)
lemma Zhp
    {f:ℝ→ ∀ p:M,CT p}
    {f': ∀ p:M,CT p} {s:ℝ} (i:A.centers) (x:Base)
    (hf:HasDerivAt (fun r=>f r ((chart (i:M)).symm x))
      (f' ((chart (i:M)).symm x)) s):
    HasDerivAt (fun r=>A.zbw i (f r) x) (A.zbw i f' x) s:=by
  by_cases hx:x∈ (chart (i:M)).target
  · have hc:=(((A.zap i).continuousLinearMapAt ℝ ((chart (i:M)).symm x)).hasFDerivAt).comp_hasDerivAt s hf
    have h:=zdx.hasFDerivAt.comp_hasDerivAt s
      (hc.const_smul ((A.outer i ((chart (i:M)).symm x))^2))
    simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_mem hx,zdm]
    exact h
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_notMem hx,map_zero]
    exact hasDerivAt_const s 0
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
lemma zUw {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k l,(P k l).zam univ)
    (ε t:ℝ) {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (x:Base):
    HasDerivAt (fun s:ℝ=>zb5 P ε (G+s • H) t
        (pI x))
      (zeY P ε G (H ∘ pI.symm) t
        (pI x)) 0:=by
  have hcomp:(H ∘ pI.symm) ∘ pI=H:=by
    funext y
    simp only [Function.comp_apply,pI.symm_apply_apply]
  apply hasDerivAt_pi.mpr
  intro k
  have hd:=zBZ isOpen_univ (hP k) ε hG hH (x,t) (mem_univ _)
  simp only [zb5,zeY,linearized,variation,
    eval,hcomp,pI.symm_apply_apply] at hd ⊢
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have hts:=hasDerivAt_iff_tendsto_slope.mp hd
  refine hts.congr (fun s=> ?_)
  simp only [slope_def_module,smul_eq_mul]
  rfl
lemma zUz {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k l,(P k l).zam univ)
    (ε t:ℝ) {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (x:Base):
    HasDerivAt (fun s:ℝ=>zeY P ε (G+s • H)
        (H ∘ pI.symm) t (pI x))
      ((2:ℝ) • zc5 P ε G (H ∘ pI.symm) t
        (pI x)) 0:=by
  have hf: ∀ i:Fin 4,ContDiff ℝ ∞ (![G,H,H,0] i):=by
    intro i
    fin_cases i
    · exact hG
    · exact hH
    · exact hH
    · exact contDiff_const
  apply hasDerivAt_pi.mpr
  intro k
  have hd:=HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>
    ((P k l).ZQB isOpen_univ (hP k l) hf
      (x,t) (mem_univ _)).const_mul (ε^(l.val+1)))
  change HasDerivAt (fun s:ℝ=> ∑ l,ε^(l.val+1) *
    (P k l).variation (G+s • H) H (x,t))
    (∑ l,ε^(l.val+1) * ((P k l).variations 1).eval ![G,H,H,0] (x,t)) 0 at hd
  have hcomp:(H ∘ pI.symm) ∘ pI=H:=by
    funext y
    simp only [Function.comp_apply,pI.symm_apply_apply]
  have hsecond:((2:ℝ) • zc5 P ε G
      (H ∘ pI.symm) t (pI x)) k=
      ∑ l,ε^(l.val+1) * ((P k l).variations 1).eval ![G,H,H,0] (x,t):=by
    simp only [zc5,hcomp,
      pI.symm_apply_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hsecond]
  simpa only [zeY,linearized,hcomp,
    pI.symm_apply_apply] using hd
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xw3:NormedAddCommGroup TF:=inferInstance
local instance Xw4:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xw1: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xw2: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xw5 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xw6 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zEH (i:A.centers) (F X:M→ Space) (s:ℝ):
    A.zaj i (F+s • X)=A.zaj i F+s • A.zaj i X:=by
  rw [A.zql]
  congr 1
  funext x
  change sC (localize (i:M) (A.outer i) (s • X) x)=
    s • sC (localize (i:M) (A.outer i) X x)
  rw [zuk]
  exact map_smul sC s _
lemma ZkW {n:A.centers→ ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) (ε:ℝ)
    {F X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hX:ContMDiff pM sM ∞ X) (p:M):
    HasDerivAt (fun s:ℝ=>A.zen P ε (F+s • X) p)
      (A.zdP P ε F X p) 0:=by
  unfold zen zdP
  apply A.ZhB
  intro i
  simp only [A.zEH]
  exact zUw (hP i) ε 0
    (A.za3 i hF) (A.za3 i hX) (chart (i:M) p)
lemma ZkX {n:A.centers→ ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) (ε:ℝ)
    {F X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hX:ContMDiff pM sM ∞ X) (p:M):
    HasDerivAt (fun s:ℝ=>A.zdP P ε (F+s • X) X p)
      ((2:ℝ) • A.zdq P ε F X p) 0:=by
  have hd:=A.ZhB
    (f:=fun s i=>zeY (P i) ε
      (A.zaj i F+s • A.zaj i X)
      (A.zaj i X ∘ pI.symm) 0)
    (f':=fun i=>(2:ℝ) • zc5 (P i) ε (A.zaj i F)
      (A.zaj i X ∘ pI.symm) 0) p (fun i=>
    zUz (hP i) ε 0
      (A.za3 i hF) (A.za3 i hX) (chart (i:M) p))
  change HasDerivAt _ (A.zba ((2:ℝ) • fun i=>
    zc5 (P i) ε (A.zaj i F)
      (A.zaj i X ∘ pI.symm) 0) p) 0 at hd
  rw [A.zx0] at hd
  simpa only [zdP,zdq,A.zEH,
    Pi.smul_apply] using hd
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR.JP
public def zcA (f:Base→ ℝ) (v:Fin 2):Base→ ℝ:=
  fun x=>fderiv ℝ f x (cvV v)
lemma zjs {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f) (v:Fin 2):
    ContDiff ℝ ∞ (zcA f v):=
  (hf.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
private lemma Zr6 (v:Base):
    v= ∑ i:Fin 2,v i • cvV i:=by
  ext i
  simp [cvV,Pi.single_apply]
private lemma ZrP {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v i:Fin 2) (x:Base):
    zcA (fun y=>T y i) v x=(fderiv ℝ T x (cvV v)) i:=by
  have h:=congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV v))
    (fderiv_apply (hT.differentiable (by simp) x) i)
  simpa only [zcA,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] using h
lemma zJT {f:Base→ ℝ} {T:Base→ Base}
    (hf:ContDiff ℝ ∞ f) (hT:ContDiff ℝ ∞ T) (v:Fin 2) (x:Base):
    zcA (f ∘ T) v x=
      ∑ i:Fin 2,zcA (fun y=>T y i) v x * zcA f i (T x):=by
  change fderiv ℝ (f ∘ T) x (cvV v)=_
  rw [fderiv_comp x (hf.differentiable (by simp) _) (hT.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
  conv_lhs=>arg 2; rw [Zr6 (fderiv ℝ T x (cvV v))]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ZrP hT]
  rfl
lemma ZrQ {f:Base→ ℝ} {T:Base→ Base}
    (hf:ContDiff ℝ ∞ f) (hT:ContDiff ℝ ∞ T) (v w:Fin 2) (x:Base):
    zcA (zcA (f ∘ T) w) v x=
      ∑ i:Fin 2,
        (zcA (fun y=>T y i) w x *
          (∑ j:Fin 2,zcA (fun y=>T y j) v x *
            zcA (zcA f i) j (T x)) +
        zcA (zcA (fun y=>T y i) w) v x *
          zcA f i (T x)):=by
  have he:zcA (f ∘ T) w=fun y=>
      ∑ i:Fin 2,zcA (fun z=>T z i) w y * zcA f i (T y):=
    funext (zJT hf hT w)
  have hTi (i:Fin 2):ContDiff ℝ ∞ (zcA (fun y=>T y i) w):=
    zjs (contDiff_pi.mp hT i) w
  have hfi (i:Fin 2):ContDiff ℝ ∞ (fun y=>zcA f i (T y)):=
    (zjs hf i).comp hT
  change fderiv ℝ (zcA (f ∘ T) w) x (cvV v)=_
  rw [he,fderiv_fun_sum (fun i _=>((hTi i).mul (hfi i)).differentiable (by simp) x)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul ((hTi i).differentiable (by simp) x) ((hfi i).differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change zcA (fun y=>T y i) w x *
      zcA (zcA f i ∘ T) v x +
      zcA f i (T x) *
        zcA (zcA (fun y=>T y i) w) v x=_
  rw [zJT (zjs hf i) hT]
  ring
public def znW:Fin 2→ Fin 7:= ![1,2]
public def zBy:Fin 2→ Fin 2→ Fin 7:= ![![3,4],![5,6]]
lemma zEV (G:Base→ Space) (v:Fin 2) (a:Fin 4) (x:Base):
    lowJet G x (.inr (znW v,a))=zcA (fun y=>G y a) v x:=by
  fin_cases v <;> rfl
lemma zZZ (G:Base→ Space) (v w:Fin 2) (a:Fin 4) (x:Base):
    lowJet G x (.inr (zBy v w,a))=
      zcA (zcA (fun y=>G y a) w) v x:=by
  fin_cases v <;> fin_cases w <;> rfl
public def zzc (T:Base→ Base) (x:Base) (J:LowJet)
    (v:Fin 2) (a:Fin 4):ℝ:=
  ∑ i:Fin 2,zcA (fun y=>T y i) v x * J (.inr (znW i,a))
public def ztI (T:Base→ Base) (x:Base) (J:LowJet)
    (v w:Fin 2) (a:Fin 4):ℝ:=
  ∑ i:Fin 2,
    (zcA (fun y=>T y i) w x *
      (∑ j:Fin 2,zcA (fun y=>T y j) v x * J (.inr (zBy j i,a))) +
    zcA (zcA (fun y=>T y i) w) v x * J (.inr (znW i,a)))
public def zAd (T:Base→ Base) (p:Base × LowJet):LowJet
  | .inl i=>p.1 i
  | .inr (w,a)=> ![p.2 (.inr (0,a)),
      zzc T p.1 p.2 0 a,
      zzc T p.1 p.2 1 a,
      ztI T p.1 p.2 0 0 a,
      ztI T p.1 p.2 0 1 a,
      ztI T p.1 p.2 1 0 a,
      ztI T p.1 p.2 1 1 a] w
lemma zUj {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v:Fin 2) (a:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>zzc T p.1 p.2 v a):=by
  apply ContDiff.sum
  intro i _
  exact ((zjs (contDiff_pi.mp hT i) v).comp contDiff_fst).mul
    ((ContinuousLinearMap.proj (.inr (znW i,a)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd)
lemma zDn {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v w:Fin 2) (a:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>ztI T p.1 p.2 v w a):=by
  apply ContDiff.sum
  intro i _
  apply ContDiff.add
  · apply ContDiff.mul
    · exact (zjs (contDiff_pi.mp hT i) w).comp contDiff_fst
    · apply ContDiff.sum
      intro j _
      exact ((zjs (contDiff_pi.mp hT j) v).comp contDiff_fst).mul
        ((ContinuousLinearMap.proj (.inr (zBy j i,a)):LowJet→L[ℝ] ℝ).contDiff.comp
          contDiff_snd)
  · exact ((zjs
      (zjs (contDiff_pi.mp hT i) w) v).comp contDiff_fst).mul
      ((ContinuousLinearMap.proj (.inr (znW i,a)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd)
lemma ZEi {T:Base→ Base} (hT:ContDiff ℝ ∞ T):
    ContDiff ℝ ∞ (zAd T):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>
    exact (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).contDiff.comp
      (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Base × LowJet→ Base))
  | inr i=>
    rcases i with ⟨w,a⟩
    fin_cases w
    · exact (ContinuousLinearMap.proj (.inr (0,a)):LowJet→L[ℝ] ℝ).contDiff.comp
        (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Base × LowJet→ LowJet))
    · exact zUj hT 0 a
    · exact zUj hT 1 a
    · exact zDn hT 0 0 a
    · exact zDn hT 0 1 a
    · exact zDn hT 1 0 a
    · exact zDn hT 1 1 a
lemma ZEf {G:Base→ Space} {T:Base→ Base}
    (hG:ContDiff ℝ ∞ G) (hT:ContDiff ℝ ∞ T) (x:Base):
    zAd T (x,lowJet G (T x))=lowJet (G ∘ T) x:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    rcases i with ⟨w,a⟩
    have hfirst (v:Fin 2):zzc T x (lowJet G (T x)) v a=
        zcA ((fun y=>G y a) ∘ T) v x:=by
      rw [zJT (contDiff_pi.mp hG a) hT]
      simp only [zzc,zEV]
    have hsecond (v w:Fin 2):ztI T x (lowJet G (T x)) v w a=
        zcA (zcA ((fun y=>G y a) ∘ T) w) v x:=by
      rw [ZrQ (contDiff_pi.mp hG a) hT]
      simp only [ztI,zEV,zZZ]
    fin_cases w
    · rfl
    · exact hfirst 0
    · exact hfirst 1
    · exact hsecond 0 0
    · exact hsecond 0 1
    · exact hsecond 1 0
    · exact hsecond 1 1
private lemma ZCf {f g:Base→ ℝ} {x:Base}
    (h:f=ᶠ[𝓝 x] g) (vs:List Base):
    WE.zcw vs f=ᶠ[𝓝 x]
      WE.zcw vs g:=by
  induction vs with
  | nil=>exact h
  | cons v vs ih=>
    filter_upwards [ih.fderiv (𝕜:=ℝ)] with y hy
    exact congrArg (fun L:Base→L[ℝ] ℝ=>L v) hy
lemma zMa {G H:Base→ Space} {x:Base}
    (h:G=ᶠ[𝓝 x] H):lowJet G x=lowJet H x:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    have ha:(fun y=>G y i.2)=ᶠ[𝓝 x] (fun y=>H y i.2):=
      h.mono (fun _ he=>congrFun he i.2)
    exact (ZCf ha ((lowWord i.1).map cvV)).self_of_nhds
lemma ZEg {G H:Base→ Space} {T S:Base→ Base}
    (hH:ContDiff ℝ ∞ H) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hrel:(H ∘ S)=ᶠ[𝓝 (T x)] G):
    zAd S (T x,lowJet H x)=lowJet G (T x):=by
  have h:=ZEf hH hS (T x)
  rw [hST] at h
  exact h.trans (zMa hrel)
lemma ZEh {G H:Base→ Space} {T S:Base→ Base}
    (hH:ContDiff ℝ ∞ H) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hTS:(T ∘ S)=ᶠ[𝓝 (T x)] id)
    (hrel:H=ᶠ[𝓝 x] (G ∘ T)):
    zAd S (T x,lowJet H x)=lowJet G (T x):=by
  apply ZEg hH hS x hST
  have ht:Filter.Tendsto S (𝓝 (T x)) (𝓝 x):=by
    have hc:ContinuousAt S (T x):=hS.continuous.continuousAt
    change Filter.Tendsto S (𝓝 (T x)) (𝓝 (S (T x))) at hc
    rw [hST] at hc
    exact hc
  filter_upwards [hrel.comp_tendsto ht,hTS] with y hy hz
  change H (S y)=G y
  change H (S y)=G (T (S y)) at hy
  change T (S y)=y at hz
  simpa only [hz] using hy
end SR.JP
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR.JP
public def zjX:LowJet→L[ℝ] Base:=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (.inl i))
@[simp] lemma zwY (G:Base→ Space) (x:Base):
    zjX (lowJet G x)=x:=rfl
public def zLO (T S:Base→ Base) (i k:Fin 2):LowJet × ℝ→ ℝ:=
  fun z=>(fderiv ℝ S (T (zjX z.1)) (cvV i)) k
lemma ZBV {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (i k:Fin 2):
    ContDiff ℝ ∞ (zLO T S i k):=by
  have hs:ContDiff ℝ ∞ (fun x=>(fderiv ℝ S x (cvV i)) k):=
    contDiff_pi.mp ((hS.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const) k
  exact hs.comp (hT.comp (zjX.contDiff.comp contDiff_fst))
public def zqm (T S:Base→ Base):List (Fin 2)→ Fin 4→ Expression
  | [],a=> .coeff (fun z=>z.1 (.inr (0,a)))
  | i::w,a=>Expression.sumList Finset.univ.toList (fun k:Fin 2=>
      (Expression.coeff (zLO T S i k)).mul ((zqm T S w a).slow k))
lemma zZg {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (w:List (Fin 2)) (a:Fin 4):
    (zqm T S w a).zam univ:=by
  induction w with
  | nil=>
    change ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>z.1 (.inr (0,a))) (univ ×ˢ univ)
    exact ((ContinuousLinearMap.proj (.inr (0,a)):LowJet→L[ℝ] ℝ).contDiff.comp
      (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:LowJet × ℝ→ LowJet))).contDiffOn
  | cons i w ih=>
    apply Expression.zxP
    intro k _
    exact Expression.zlA (ZBV hT hS i k).contDiffOn
      (Expression.zlB isOpen_univ k ih)
lemma ZCA (T S:Base→ Base) (w:List (Fin 2)) (a:Fin 4):
    (zqm T S w a).order≤ w.length+2:=by
  induction w with
  | nil=>exact le_rfl
  | cons i w ih=>
    apply Expression.zw9 _ _ _ (by simp)
    intro k _
    apply (Expression.zsy _ _).trans
    apply max_le
    · simp [Expression.order]
    · exact (Expression.zm2 k _).trans (by
        simp only [List.length_cons]
        omega)
lemma Xqe (T S:Base→ Base) (w:List (Fin 2)) (a:Fin 4):
    (zqm T S w a).loss≤ w.length:=by
  induction w with
  | nil=>exact Nat.zero_le _
  | cons i w ih=>
    apply Expression.zwW
    intro k _
    apply (Expression.zun _ _).trans
    simp only [Expression.loss,zero_add,List.length_cons]
    exact (Expression.zEU k _).trans (Nat.add_le_add_right ih 1)
lemma Zr8 (v:Base):
    (∑ k:Fin 2,v k • cvV k)=v:=by
  ext i
  simp [cvV,Pi.single_apply]
lemma ZCz {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hinv: ∀ x∈ U,(fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (w:List (Fin 2)) (a:Fin 4) (t:ℝ):
    ∀ x∈ U,(zqm T S w a).eval H (x,t)=jet G w a (T x):=by
  induction w with
  | nil=>
    intro x hx
    change H x a=G (T x) a
    exact congrFun (hrel x hx) a
  | cons i w ih=>
    intro x hx
    have heq:(fun y=>(zqm T S w a).eval H (y,t))=ᶠ[𝓝 x]
        (fun y=>jet G w a (T y)):=by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    have hs:=zim hG w a
    have hd:fderiv ℝ (fun y=>(zqm T S w a).eval H (y,t)) x=
        (fderiv ℝ (jet G w a) (T x)).comp (fderiv ℝ T x):=by
      rw [heq.fderiv_eq]
      exact fderiv_comp x (hs.differentiable (by simp) _) (hT.differentiable (by simp) x)
    rw [zqm,Expression.ztX,← List.sum_toFinset _ Finset.univ.nodup_toList,
      Finset.toList_toFinset]
    simp only [Expression.eval_mul,Expression.eval,zLO,zwY]
    simp_rw [Expression.zD7 isOpen_univ hU hH (mapsTo_univ _ _) _
      (zZg hT hS w a) hx,hd,ContinuousLinearMap.comp_apply]
    have hsum:(∑ k:Fin 2,(fderiv ℝ S (T x) (cvV i)) k *
        fderiv ℝ (jet G w a) (T x) (fderiv ℝ T x (cvV k)))=
        fderiv ℝ (jet G w a) (T x)
          (fderiv ℝ T x (fderiv ℝ S (T x) (cvV i))):=by
      conv_rhs=>rw [← Zr8 (fderiv ℝ S (T x) (cvV i))]
      simp only [map_sum,map_smul,smul_eq_mul]
    rw [hsum]
    have hi:=congrArg (fun L:Base→L[ℝ] Base=>L (cvV i)) (hinv x hx)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hi
    rw [hi]
    rfl
namespace Expression
public def zjQ (T S:Base→ Base) (K:LowJet→ LowJet):Expression→ Expression
  | .coeff c=> .coeff (fun z=>c (K z.1,z.2))
  | .atom w a e=>(zqm T S w a).mul (zjQ T S K e)
  | .add e f=> .add (zjQ T S K e) (zjQ T S K f)
lemma XfD (T S:Base→ Base) (K:LowJet→ LowJet)
    (e:Expression):(e.zjQ T S K).order≤ e.order+2:=by
  induction e with
  | coeff c=>simp [zjQ,order]
  | atom w a e ih=>
    apply (zsy _ _).trans
    simp only [order]
    exact max_le
      ((ZCA T S w a).trans (by omega)) (ih.trans (by omega))
  | add e f ihe ihf=>simp only [zjQ,order] at *; omega
lemma zJV {T S:Base→ Base} {K:LowJet→ LowJet}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (hK:ContDiff ℝ ∞ K)
    {e:Expression} (he:e.zam univ):
    (e.zjQ T S K).zam univ:=by
  induction e with
  | coeff c=>
    have hc:ContDiff ℝ ∞ c:=contDiffOn_univ.mp (by simpa only [zam,univ_prod_univ] using he)
    exact (hc.comp ((hK.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  | atom w a e ih=>exact zlA (zZg hT hS w a) (ih he)
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
lemma zJU {T S:Base→ Base} {K:LowJet→ LowJet}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hinv: ∀ x∈ U,(fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (hjet: ∀ x∈ U,lowJet G (T x)=K (lowJet H x))
    (e:Expression) (t:ℝ) {x:Base} (hx:x∈ U):
    (e.zjQ T S K).eval H (x,t)=e.eval G (T x,t):=by
  induction e with
  | coeff c=>
    change c (K (lowJet H x),t)=c (lowJet G (T x),t)
    rw [hjet x hx]
  | atom w a e ih=>
    rw [zjQ,eval_mul,ZCz hT hS hU hinv hG hH hrel w a t x hx,ih]
    rfl
  | add e f ihe ihf=>
    change (e.zjQ T S K).eval H (x,t)+
      (f.zjQ T S K).eval H (x,t)=_
    rw [ihe,ihf]
    rfl
end Expression
end SR.JP
end
section
open Set
open scoped ContDiff Topology
namespace SR.JP
public def zUs (T S:Base→ Base) (J:LowJet):LowJet:=
  zAd S (T (zjX J),J)
lemma ZrD {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S):
    ContDiff ℝ ∞ (zUs T S):=
  (ZEi hS).comp
    ((hT.comp zjX.contDiff).prodMk contDiff_id)
lemma ZBZ {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hTS:(T ∘ S)=ᶠ[𝓝 (T x)] id):
    (fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base:=by
  have hd:=hTS.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp (T x) (hT.differentiable (by simp) _) (hS.differentiable (by simp) _),
    hST,fderiv_id] at hd
  exact hd
namespace Expression
public def zwR (e:Expression) (T S:Base→ Base):Expression:=
  e.zjQ T S (zUs T S)
lemma zZL {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {e:Expression} (he:e.zam univ):
    (e.zwR T S).zam univ:=
  zJV hT hS (ZrD hT hS) he
lemma zZK {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (e:Expression) (t:ℝ) {x:Base} (hx:x∈ U):
    (e.zwR T S).eval H (x,t)=e.eval G (T x,t):=by
  apply zJU hT hS hU
    (fun y hy=>ZBZ hT hS y (hST y hy) (hTS y hy))
    hG hH hrel _ e t hx
  intro y hy
  have hgerm:H=ᶠ[𝓝 y] (G ∘ T):=by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hrel z hz
  exact (ZEh hH hS y (hST y hy) (hTS y hy) hgerm).symm
lemma ZDs {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {x:Base} (hx:x∈ U) (hrel:H=ᶠ[𝓝 x] (G ∘ T))
    (e:Expression) (t:ℝ):
    (e.zwR T S).eval H (x,t)=e.eval G (T x,t):=by
  have hn:{y | H y=G (T y)} ∩ U∈ 𝓝 x:=
    Filter.inter_mem hrel (hU.mem_nhds hx)
  obtain ⟨V,hVsub,hV,hxV⟩:=mem_nhds_iff.mp hn
  exact zZK hT hS hV
    (fun y hy=>hST y (hVsub hy).2) (fun y hy=>hTS y (hVsub hy).2)
    hG hH (fun y hy=>(hVsub hy).1) e t hxV
end Expression
end SR.JP
end
section
open Set
open scoped ContDiff BigOperators Matrix Topology
namespace SR.JP
public abbrev zhY:=Fin 3→ Expression
public def zpv (T:Base→ Base) (x:Base):
    SM.Base→L[ℝ] SM.Base:=
  pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ T x).comp
      pI.symm.toContinuousLinearEquiv.toContinuousLinearMap)
public def zhD (T:Base→ Base) (x:Base):
    zae.Tensor→L[ℝ] zae.Tensor:=
  zae.pullback (zpv T x)
public def zs3 (T:Base→ Base) (k l:Fin 3) (x:Base):ℝ:=
  let u:=fderiv ℝ T x (pI.symm (zae.zbV k))
  let v:=fderiv ℝ T x (pI.symm (zae.zbW k))
  ![u 0 * v 0,u 0 * v 1 + u 1 * v 0,u 1 * v 1] l
lemma Zhu {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (k l:Fin 3):ContDiff ℝ ∞ (zs3 T k l):=by
  have hd (v:Base) (a:Fin 2):ContDiff ℝ ∞ (fun x=>fderiv ℝ T x v a):=
    contDiff_pi.mp ((hT.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const) a
  fin_cases l
  · exact (hd _ 0).mul (hd _ 0)
  · exact ((hd _ 0).mul (hd _ 1)).add ((hd _ 1).mul (hd _ 0))
  · exact (hd _ 1).mul (hd _ 1)
lemma zPF (T:Base→ Base) (x:Base)
    (A:zae.Tensor) (k:Fin 3):
    (∑ l:Fin 3,zs3 T k l x * A l)=
      zhD T x A k:=by
  rw [Fin.sum_univ_three]
  let u:=fderiv ℝ T x (pI.symm (zae.zbV k))
  let v:=fderiv ℝ T x (pI.symm (zae.zbW k))
  change u 0 * v 0 * A 0 + (u 0 * v 1 + u 1 * v 0) * A 1 + u 1 * v 1 * A 2=
    A 0 * u 0 * v 0 + A 1 * (u 0 * v 1 + u 1 * v 0) + A 2 * u 1 * v 1
  ring
public def zHe (T:Base→ Base) (k l:Fin 3):LowJet × ℝ→ ℝ:=
  fun z=>zs3 T k l (zjX z.1)
lemma ZUo {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (k l:Fin 3):ContDiff ℝ ∞ (zHe T k l):=
  (Zhu hT k l).comp (zjX.contDiff.comp contDiff_fst)
namespace zhY
public def eval (E:zhY) (G:Base→ Space) (z:Base × ℝ):zae.Tensor:=
  fun k=>(E k).eval G z
public def zjQ (E:zhY) (T S:Base→ Base):zhY:=
  fun k=>Expression.ziy Finset.univ (fun l:Fin 3=>
    (Expression.coeff (zHe T k l)).mul ((E l).zwR T S))
lemma zJV {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {E:zhY} (hE: ∀ k,(E k).zam univ) (k:Fin 3):
    (zjQ E T S k).zam univ:=by
  apply Expression.zsW
  intro l _
  exact Expression.zlA (ZUo hT k l).contDiffOn
    (Expression.zZL hT hS (hE l))
lemma zJU {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (E:zhY) (t:ℝ) {x:Base} (hx:x∈ U):
    eval (zjQ E T S) H (x,t)=
      zhD T x (eval E G (T x,t)):=by
  funext k
  change (Expression.ziy Finset.univ (fun l:Fin 3=>
    (Expression.coeff (zHe T k l)).mul ((E l).zwR T S))).eval
      H (x,t)=_
  rw [Expression.ziy,Expression.ztX,
    ← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  simp only [Expression.eval_mul,Expression.eval,zHe,zwY]
  simp_rw [Expression.zZK hT hS hU hST hTS hG hH hrel _ t hx]
  exact zPF T x (eval E G (T x,t)) k
end zhY
namespace Perturbation
public def zk4 {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (T S:Base→ Base):Fin 3→ Fin n→ Expression:=
  fun k r=>zhY.zjQ (fun l=>P l r) T S k
lemma zHk {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k r,(P k r).zam univ)
    {T S:Base→ Base} (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    (k:Fin 3) (r:Fin n):
    (zk4 P T S k r).zam univ:=
  zhY.zJV hT hS (fun l=>hP l r) k
lemma zDt {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space) (t:ℝ) (x:Base):
    zb5 P ε G t (pI x)=
      ∑ r:Fin n,ε ^ (r.val+1) • zhY.eval (fun k=>P k r) G (x,t):=by
  funext k
  simp only [zb5,LinearIsometryEquiv.symm_apply_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zhY.eval]
lemma ZhD {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (ε t:ℝ) {x:Base} (hx:x∈ U):
    zb5 (zk4 P T S) ε H t
        (pI x)=
      zhD T x
        (zb5 P ε G t (pI (T x))):=by
  rw [zDt,zDt,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  congr 1
  exact zhY.zJU hT hS hU hST hTS hG hH hrel
    (fun k=>P k r) t hx
end Perturbation
end SR.JP
end
section
open Set
open scoped ContDiff Topology
namespace SR.JP
lemma zI9
    (e:OpenPartialHomeomorph Base Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {K:Set Base} (hK:IsCompact K) (hKe:K ⊆ e.source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧U ⊆ e.source∧
      ∃ T S:Base→ Base,ContDiff ℝ ∞ T∧ContDiff ℝ ∞ S∧EqOn T e U∧
        (∀ x∈ U,S (T x)=x)∧
        (∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id):=by
  obtain ⟨W,hW,hKW,hWe,T,hT,hTe⟩:=
    zax.zfT hK e.open_source hKe he
  have himage:IsCompact (e '' K):=hK.image_of_continuousOn (e.continuousOn.mono hKe)
  obtain ⟨V,hV,hKV,hVe,S,hS,hSe⟩:=
    zax.zfT himage e.open_target
      (by rintro y ⟨x,hx,rfl⟩; exact e.map_source (hKe hx)) hi
  let U:=W ∩ T ⁻¹' V
  have hU:IsOpen U:=hW.inter (hV.preimage hT.continuous)
  have hUK:K ⊆ U:=by
    intro x hx
    refine ⟨hKW hx,?_⟩
    change T x∈ V
    rw [hTe (hKW hx)]
    exact hKV (mem_image_of_mem e hx)
  have hST: ∀ x∈ U,S (T x)=x:=by
    intro x hx
    rw [hSe hx.2,hTe hx.1,e.left_inv (hWe hx.1)]
  refine ⟨U,hU,hUK,fun _ hx=>hWe hx.1,T,S,hT,hS,
    fun _ hx=>hTe hx.1,hST,?_⟩
  intro x hx
  have hn:T x∈ S ⁻¹' W:=by
    change S (T x)∈ W
    rw [hST x hx]
    exact hx.1
  filter_upwards [hV.mem_nhds hx.2,(hW.preimage hS.continuous).mem_nhds hn] with y hy hsy
  change T (S y)=y
  rw [hTe hsy,hSe hy,e.right_inv (hVe hy)]
lemma Xen {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ)
    (e:OpenPartialHomeomorph Base Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {K:Set Base} (hK:IsCompact K) (hKe:K ⊆ e.source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧U ⊆ e.source∧
        ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
          ∀ (G H:Base→ Space),ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→
            (∀ x∈ U,H x=G (e x))→ ∀ (ε t:ℝ) (x:Base),x∈ U→
              Perturbation.zb5 P' ε H t (pI x)=
                zhD e x
                  (Perturbation.zb5 P ε G t
                    (pI (e x))):=by
  obtain ⟨U,hU,hKU,hUe,T,S,hT,hS,hTe,hST,hTS⟩:=
    zI9 e he hi hK hKe
  refine ⟨U,hU,hKU,hUe,
    Perturbation.zk4 P T S,
    Perturbation.zHk hP hT hS,?_⟩
  intro G H hG hH hrel ε t x hx
  have hr: ∀ y∈ U,H y=G (T y):=by
    intro y hy
    rw [hTe hy]
    exact hrel y hy
  have heq:T=ᶠ[𝓝 x] e:=by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hTe hy
  have hd:zhD T x=zhD e x:=by
    unfold zhD zpv
    rw [heq.fderiv_eq]
  simpa only [hTe hx,hd] using
    Perturbation.ZhD P hT hS hU hST hTS hG hH hr ε t hx
end SR.JP
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.JP
lemma zDs {a f:Base→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hf:ContDiff ℝ ∞ f) (v:Fin 2) (x:Base):
    zcA (fun y=>a y * f y) v x=
      a x * zcA f v x + f x * zcA a v x:=by
  change fderiv ℝ (fun y=>a y * f y) x (cvV v)=_
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rfl
lemma ZrR {a f:Base→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hf:ContDiff ℝ ∞ f) (v w:Fin 2) (x:Base):
    zcA (zcA (fun y=>a y * f y) w) v x=
      a x * zcA (zcA f w) v x +
      zcA f w x * zcA a v x +
      zcA a w x * zcA f v x +
      f x * zcA (zcA a w) v x:=by
  have he:zcA (fun y=>a y * f y) w=
      fun y=>a y * zcA f w y + f y * zcA a w y:=
    funext (zDs ha hf w)
  change fderiv ℝ (zcA (fun y=>a y * f y) w) x (cvV v)=_
  rw [he,fderiv_fun_add
    ((ha.mul (zjs hf w)).differentiable (by simp) x)
    ((hf.mul (zjs ha w)).differentiable (by simp) x)]
  simp only [add_apply]
  change zcA (fun y=>a y * zcA f w y) v x +
      zcA (fun y=>f y * zcA a w y) v x=_
  rw [zDs ha (zjs hf w),
    zDs hf (zjs ha w)]
  ring
public def zBu (a:Base→ ℝ) (x:Base) (J:LowJet) (v:Fin 2) (k:Fin 4):ℝ:=
  a x * J (.inr (znW v,k)) + J (.inr (0,k)) * zcA a v x
public def zu2 (a:Base→ ℝ) (x:Base) (J:LowJet)
    (v w:Fin 2) (k:Fin 4):ℝ:=
  a x * J (.inr (zBy v w,k)) +
    J (.inr (znW w,k)) * zcA a v x +
    zcA a w x * J (.inr (znW v,k)) +
    J (.inr (0,k)) * zcA (zcA a w) v x
public def zL8 (a:Base→ ℝ) (p:Base × LowJet):LowJet
  | .inl i=>p.1 i
  | .inr (w,k)=> ![a p.1 * p.2 (.inr (0,k)),
      zBu a p.1 p.2 0 k,
      zBu a p.1 p.2 1 k,
      zu2 a p.1 p.2 0 0 k,
      zu2 a p.1 p.2 0 1 k,
      zu2 a p.1 p.2 1 0 k,
      zu2 a p.1 p.2 1 1 k] w
lemma Zfa {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (v:Fin 2) (k:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>zBu a p.1 p.2 v k):=by
  exact ((ha.comp contDiff_fst).mul
    ((ContinuousLinearMap.proj (.inr (znW v,k)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd)).add
    (((ContinuousLinearMap.proj (.inr (0,k)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd).mul
      ((zjs ha v).comp contDiff_fst))
lemma zGw {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (v w:Fin 2) (k:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>zu2 a p.1 p.2 v w k):=by
  have hp (i:Fin 7):ContDiff ℝ ∞ (fun p:Base × LowJet=>p.2 (.inr (i,k))):=
    (ContinuousLinearMap.proj (.inr (i,k)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact ((((ha.comp contDiff_fst).mul (hp (zBy v w))).add
    ((hp (znW w)).mul ((zjs ha v).comp contDiff_fst))).add
    (((zjs ha w).comp contDiff_fst).mul (hp (znW v)))).add
    ((hp 0).mul ((zjs (zjs ha w) v).comp contDiff_fst))
lemma ZEl {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a):
    ContDiff ℝ ∞ (zL8 a):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>
    exact (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).contDiff.comp
      (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Base × LowJet→ Base))
  | inr i=>
    rcases i with ⟨w,k⟩
    fin_cases w
    · have hp:ContDiff ℝ ∞
          (fun p:Base × LowJet=>p.2 (Sum.inr ((0:Fin 7),k))):=
        (ContinuousLinearMap.proj (Sum.inr ((0:Fin 7),k):zlI):LowJet→L[ℝ] ℝ).contDiff.comp
          (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Base × LowJet→ LowJet))
      exact (ha.comp
        (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Base × LowJet→ Base))).mul hp
    · exact Zfa ha 0 k
    · exact Zfa ha 1 k
    · exact zGw ha 0 0 k
    · exact zGw ha 0 1 k
    · exact zGw ha 1 0 k
    · exact zGw ha 1 1 k
lemma ZEk {a:Base→ ℝ} {G:Base→ Space}
    (ha:ContDiff ℝ ∞ a) (hG:ContDiff ℝ ∞ G) (x:Base):
    zL8 a (x,lowJet G x)=lowJet (fun y=>a y • G y) x:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    rcases i with ⟨w,k⟩
    have hfirst (v:Fin 2):zBu a x (lowJet G x) v k=
        zcA (fun y=>a y * G y k) v x:=by
      rw [zDs ha (contDiff_pi.mp hG k)]
      simp only [zBu,zEV]
      rfl
    have hsecond (v w:Fin 2):zu2 a x (lowJet G x) v w k=
        zcA (zcA (fun y=>a y * G y k) w) v x:=by
      rw [ZrR ha (contDiff_pi.mp hG k)]
      simp only [zu2,zEV,zZZ]
      rfl
    fin_cases w
    · rfl
    · exact hfirst 0
    · exact hfirst 1
    · exact hsecond 0 0
    · exact hsecond 0 1
    · exact hsecond 1 0
    · exact hsecond 1 1
public def zBv (a:Base→ ℝ) (J:LowJet):LowJet:=
  zL8 a (zjX J,J)
lemma ZPU {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a):
    ContDiff ℝ ∞ (zBv a):=
  (ZEl ha).comp (zjX.contDiff.prodMk contDiff_id)
@[simp] lemma ZPT {a:Base→ ℝ} {G:Base→ Space}
    (ha:ContDiff ℝ ∞ a) (hG:ContDiff ℝ ∞ G) (x:Base):
    zBv a (lowJet G x)=lowJet (fun y=>a y • G y) x:=by
  simpa only [zBv,zwY] using ZEk ha hG x
public def zxD (a:Base→ ℝ):List (Fin 2)→ Fin 4→ Expression
  | [],k=> .atom [] k (.coeff (fun z=>a (zjX z.1)))
  | v::w,k=>(zxD a w k).slow v
lemma Zfb {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (w:List (Fin 2)) (k:Fin 4):(zxD a w k).zam univ:=by
  induction w with
  | nil=>exact (ha.comp (zjX.contDiff.comp contDiff_fst)).contDiffOn
  | cons v w ih=>exact Expression.zlB isOpen_univ v ih
lemma ZPV {a:Base→ ℝ} {G:Base→ Space}
    (ha:ContDiff ℝ ∞ a) (hG:ContDiff ℝ ∞ G)
    (w:List (Fin 2)) (k:Fin 4) (t:ℝ) (x:Base):
    (zxD a w k).eval G (x,t)=jet (fun y=>a y • G y) w k x:=by
  induction w generalizing x with
  | nil=>
    change G x k * a (zjX (lowJet G x))=a x * G x k
    rw [zwY]
    ring
  | cons v w ih=>
    rw [zxD,Expression.zD7 isOpen_univ isOpen_univ hG
      (mapsTo_univ _ _) v (Zfb ha w k) (mem_univ x) t]
    have he:(fun y=>(zxD a w k).eval G (y,t))=
        jet (fun y=>a y • G y) w k:=funext ih
    rw [he]
    rfl
namespace Expression
public def zqQ (a:Base→ ℝ):Expression→ Expression
  | .coeff c=> .coeff (fun z=>c (zBv a z.1,z.2))
  | .atom w k e=>(zxD a w k).mul (zqQ a e)
  | .add e f=> .add (zqQ a e) (zqQ a f)
lemma ZPX {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {e:Expression} (he:e.zam univ):
    (zqQ a e).zam univ:=by
  induction e with
  | coeff c=>
    have hc:ContDiff ℝ ∞ c:=
      contDiffOn_univ.mp (by simpa only [zam,univ_prod_univ] using he)
    exact (hc.comp (((ZPU ha).comp contDiff_fst).prodMk
      contDiff_snd)).contDiffOn
  | atom w k e ih=>exact zlA (Zfb ha w k) (ih he)
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
lemma ZPW {a:Base→ ℝ} {G:Base→ Space}
    (ha:ContDiff ℝ ∞ a) (hG:ContDiff ℝ ∞ G) (e:Expression) (t:ℝ) (x:Base):
    (zqQ a e).eval G (x,t)=e.eval (fun y=>a y • G y) (x,t):=by
  induction e with
  | coeff c=>
    change c (zBv a (lowJet G x),t)=_
    rw [ZPT ha hG]
    rfl
  | atom w k e ih=>
    rw [zqQ,eval_mul,ZPV ha hG,ih]
    rfl
  | add e f ihe ihf=>
    change (zqQ a e).eval G (x,t) +
      (zqQ a f).eval G (x,t)=_
    rw [ihe,ihf]
    rfl
end Expression
end SR.JP
end
section
open Set
open scoped ContDiff Topology BigOperators
namespace SR.JP
namespace Expression
public def zET (e:Expression) (T S:Base→ Base)
    (a:Base→ ℝ):Expression:=
  (e.zwR T S).zqQ a
lemma ZDN {T S:Base→ Base} {a:Base→ ℝ}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (ha:ContDiff ℝ ∞ a)
    {e:Expression} (he:e.zam univ):
    (e.zET T S a).zam univ:=
  ZPX ha (zZL hT hS he)
lemma ZDM {T S:Base→ Base} {a:Base→ ℝ}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (ha:ContDiff ℝ ∞ a)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {x:Base} (hx:x∈ U)
    (hrel:(fun y=>a y • H y)=ᶠ[𝓝 x] (G ∘ T))
    (e:Expression) (t:ℝ):
    (e.zET T S a).eval H (x,t)=e.eval G (T x,t):=by
  rw [zET,ZPW ha hH]
  exact ZDs hT hS hU hST hTS hG (ha.smul hH) hx hrel e t
end Expression
namespace Perturbation
public def zAc {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (T S:Base→ Base) (a:Base→ ℝ):Fin 3→ Fin n→ Expression:=
  fun k r=>(P k r).zET T S a
lemma zZT {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k r,(P k r).zam univ)
    {T S:Base→ Base} {a:Base→ ℝ}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (ha:ContDiff ℝ ∞ a)
    (k:Fin 3) (r:Fin n):
    (zAc P T S a k r).zam univ:=
  Expression.ZDN hT hS ha (hP k r)
lemma zZS {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    {T S:Base→ Base} {a:Base→ ℝ}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (ha:ContDiff ℝ ∞ a)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {x:Base} (hx:x∈ U)
    (hrel:(fun y=>a y • H y)=ᶠ[𝓝 x] (G ∘ T)) (ε t:ℝ):
    zb5 (zAc P T S a) ε H t
        (pI x)=
      zb5 P ε G t (pI (T x)):=by
  funext k
  simp only [zb5,LinearIsometryEquiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [zAc,
    Expression.ZDM hT hS ha hU hST hTS hG hH hx hrel]
end Perturbation
end SR.JP
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base Expression)
open JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zpt (i j:A.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ)
    {K:Set Base} (hK:IsCompact K)
    (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
        ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
          ∀ (x:Base),x∈ U→ A.weight i ((chart (i:M)).symm x)≠ 0→
            ∀ ε t:ℝ,
              zb5 P' ε (A.zaj i F) t (JP.pI x)=
                zb5 P ε (A.zaj j F) t
                  (JP.pI (transition (i:M) (j:M) x)):=by
  let e:=transition (i:M) (j:M)
  have hei:ContDiffOn ℝ ∞ e.symm e.target:=by
    have hs:e.symm=transition (j:M) (i:M):=by
      simp [e,transition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    rw [hs]
    exact zjd (j:M) (i:M)
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,T,S,hT,hS,hTe,hST,hTS⟩:=
    JP.zI9 e (zjd (i:M) (j:M)) hei hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,a,ha,hae,_,hrel⟩:=A.Zo4 i j hK hKe
  let U:=U₁ ∩ U₂
  refine ⟨U,hU₁.inter hU₂,fun x hx=>⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx=>hU₁e hx.1,zAc P T S a,
    zZT hP hT hS ha,?_⟩
  intro F hF x hx hw ε t
  have hgerm:(fun y=>a y • A.zaj i F y)=ᶠ[𝓝 x]
      (A.zaj j F ∘ T):=by
    filter_upwards [hrel F x hx.2 hw,hU₁.mem_nhds hx.1] with y hy hyU
    change a y • A.zaj i F y=A.zaj j F (T y)
    rw [hTe hyU]
    exact hy.symm
  have hv:=zZS P hT hS ha hU₁ hST hTS
    (A.za3 j hF) (A.za3 i hF) hx.1 hgerm ε t
  simpa only [hTe hx.1] using hv
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.JP
public def zHf (L:Base→ zae.Tensor→L[ℝ] zae.Tensor)
    (k l:Fin 3):LowJet × ℝ→ ℝ:=
  fun z=>L (zjX z.1) (Pi.single l 1) k
lemma ZUp
    {L:Base→ zae.Tensor→L[ℝ] zae.Tensor}
    (hL:ContDiff ℝ ∞ L) (k l:Fin 3):
    ContDiff ℝ ∞ (zHf L k l):=by
  have hs:ContDiff ℝ ∞ (fun x=>L x (Pi.single l 1) k):=
    contDiff_pi.mp (hL.clm_apply contDiff_const) k
  exact hs.comp (zjX.contDiff.comp contDiff_fst)
namespace zhY
public def zMb (L:Base→ zae.Tensor→L[ℝ] zae.Tensor)
    (E:zhY):zhY:=fun k=>
  Expression.ziy Finset.univ (fun l:Fin 3=>
    (Expression.coeff (zHf L k l)).mul (E l))
lemma ZEs {L:Base→ zae.Tensor→L[ℝ] zae.Tensor}
    (hL:ContDiff ℝ ∞ L) {E:zhY}
    (hE: ∀ k,(E k).zam univ) (k:Fin 3):
    (zMb L E k).zam univ:=by
  apply Expression.zsW
  intro l _
  exact Expression.zlA (ZUp hL k l).contDiffOn (hE l)
lemma ZEr (L:Base→ zae.Tensor→L[ℝ] zae.Tensor)
    (E:zhY) (G:Base→ Space) (x:Base) (t:ℝ):
    eval (zMb L E) G (x,t)=L x (eval E G (x,t)):=by
  have hb:(∑ l:Fin 3,(eval E G (x,t)) l • Pi.single l (1:ℝ))=eval E G (x,t):=by
    ext k
    simp [Pi.single_apply]
  rw [← hb,map_sum]
  funext k
  change (Expression.ziy Finset.univ (fun l:Fin 3=>
    (Expression.coeff (zHf L k l)).mul (E l))).eval G (x,t)=_
  rw [Expression.ziy,Expression.ztX,
    ← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  simp only [Expression.eval_mul,Expression.eval,zHf,zwY,
    map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _
end zhY
namespace Perturbation
public def zup {n:ℕ} (L:Base→ zae.Tensor→L[ℝ] zae.Tensor)
    (P:Fin 3→ Fin n→ Expression):Fin 3→ Fin n→ Expression:=
  fun k r=>zhY.zMb L (fun l=>P l r) k
lemma zAf {n:ℕ}
    {L:Base→ zae.Tensor→L[ℝ] zae.Tensor} (hL:ContDiff ℝ ∞ L)
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k r,(P k r).zam univ)
    (k:Fin 3) (r:Fin n):(zup L P k r).zam univ:=
  zhY.ZEs hL (fun l=>hP l r) k
lemma zAe {n:ℕ}
    (L:Base→ zae.Tensor→L[ℝ] zae.Tensor) (P:Fin 3→ Fin n→ Expression)
    (ε:ℝ) (G:Base→ Space) (t:ℝ) (x:Base):
    zb5 (zup L P) ε G t (pI x)=
      L x (zb5 P ε G t (pI x)):=by
  rw [zDt,zDt,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  congr 1
  exact zhY.ZEr L (fun l=>P l r) G x t
end Perturbation
end SR.JP
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base Expression)
open JP.Perturbation
local instance XDl:NormedAddCommGroup TF:=inferInstance
local instance XDm:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XDj: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XDk: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDn (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDo (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZpJ (i j:A.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ)
    {K:Set Base} (hK:IsCompact K)
    (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
        ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
          ∀ (x:Base),x∈ U→ A.weight i ((chart (i:M)).symm x)≠ 0→
            ∀ ε t:ℝ,
              zb5 P' ε (A.zaj i F) t
                  (JP.pI x)=
                A.zbw i (A.zaL A.zap j
                  (fun y=>zaU (zb5 P ε
                    (A.zaj j F) t (JP.pI y)))) x:=by
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,Q,hQ,hvalue⟩:=
    A.Zpt i j P hP hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,L,hL,hLe,_⟩:=
    A.zTk i j hK hKe
  refine ⟨U₁ ∩ U₂,hU₁.inter hU₂,fun x hx=>⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx=>hU₁e hx.1,zup L Q,
    zAf hL hQ,?_⟩
  intro F hF x hx hw ε t
  have hq:=hvalue F hF x hx.1 hw ε t
  have hr:=A.Zhq i j
    (fun y=>zb5 P ε (A.zaj j F) t
      (JP.pI y)) (hU₁e hx.1)
    (A.outer_one i _ (subset_tsupport (A.weight i) hw))
  calc
    _=L x (zb5 Q ε (A.zaj i F) t
        (JP.pI x)):=
      zAe L Q ε (A.zaj i F) t x
    _=L x (zb5 P ε (A.zaj j F) t
        (JP.pI (transition (i:M) (j:M) x))):=
      congrArg (L x) hq
    _=A.zx1 i j x
        (zb5 P ε (A.zaj j F) t
          (JP.pI (transition (i:M) (j:M) x))):=
      congrArg (fun C:zae.Tensor→L[ℝ] zae.Tensor=>C
        (zb5 P ε (A.zaj j F) t
          (JP.pI (transition (i:M) (j:M) x)))) (hLe hx.2)
    _=_:=hr.symm
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base Expression)
open JP.Perturbation
local instance XC9:NormedAddCommGroup TF:=inferInstance
local instance XDa:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XC7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XC8: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDb (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDc (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZT6 (i j:A.centers) (f:Base→ TF)
    {x:Base} (hx:x∈ (chart (i:M)).target)
    (hz:A.outer j ((chart (i:M)).symm x)=0):
    A.zbw i (A.zaL A.zap j f) x=0:=by
  simp only [zbw,Function.comp_apply,zhr,localize,
    indicator_of_mem hx,zdm,zaL,hz,zero_smul,map_zero,smul_zero]
lemma ZPq (i j:A.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ):
    ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ (x:Base),A.zbk i x≠ 0→ ∀ ε t:ℝ,
          zb5 P' ε (A.zaj i F) t (JP.pI x)=
            A.zbw i (A.zaL A.zap j
              (fun y=>zaU (zb5 P ε
                (A.zaj j F) t (JP.pI y)))) x:=by
  obtain ⟨U,hU,hKU,hUe,Q,hQ,hread⟩:=A.ZpJ i j P hP
    (A.zxb i j) (A.zxc i j)
  obtain ⟨χ,hχ,_,_,hχU,hχone⟩:=
    zax.zky (A.zxb i j) hU hKU
  let L:Base→ zae.Tensor→L[ℝ] zae.Tensor:=
    fun x=>χ x • ContinuousLinearMap.id ℝ zae.Tensor
  have hL:ContDiff ℝ ∞ L:=hχ.smul contDiff_const
  refine ⟨zup L Q,zAf hL hQ,?_⟩
  intro F hF x hx ε t
  have hxt:x∈ (chart (i:M)).target:=by
    by_contra hn
    exact hx (by simp only [zbk,indicator_of_notMem hn])
  have hw:A.weight i ((chart (i:M)).symm x)≠ 0:=by
    simpa only [zbk,indicator_of_mem hxt] using hx
  have hvalue:=zAe L Q ε (A.zaj i F) t x
  rw [hvalue]
  change χ x • zb5 Q ε (A.zaj i F) t
    (JP.pI x)=_
  by_cases hz:A.outer j ((chart (i:M)).symm x)=0
  · have hzero:=A.ZT6 i j
      (fun y=>zaU (zb5 P ε (A.zaj j F) t
        (JP.pI y))) hxt hz
    by_cases hxU:x∈ U
    · rw [hread F hF x hxU hw ε t,hzero,smul_zero]
    · have hχx:χ x=0:=
        image_eq_zero_of_notMem_tsupport (fun h=>hxU (hχU h))
      rw [hχx,zero_smul,hzero]
  · have hxK:x∈ A.zAC i j:=by
      refine ⟨(chart (i:M)).symm x,⟨subset_tsupport _ hw,subset_tsupport _ hz⟩,?_⟩
      exact (chart (i:M)).right_inv hxt
    rw [hχone x hxK,one_smul,hread F hF x (hKU hxK) hw ε t]
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.JP
namespace Expression
lemma ZvD {ι:Type*} (s:Finset ι) (e:ι→ Expression)
    (G:Base→ Space) (z:Base × ℝ):
    (ziy s e).eval G z= ∑ i∈ s,(e i).eval G z:=by
  classical
  rw [ziy,ztX,← List.sum_toFinset _ s.nodup_toList,
    Finset.toList_toFinset]
end Expression
namespace Perturbation
private lemma ZSV {α:Type*} [AddCommMonoid α]
    {n N:ℕ} (hnN:n≤ N) (f:Fin n→ α):
    (∑ r:Fin N,if h:r.val < n then f ⟨r.val,h⟩ else 0)= ∑ r:Fin n,f r:=by
  classical
  let g:ℕ→ α:=fun r=>if h:r < n then f ⟨r,h⟩ else 0
  calc
    (∑ r:Fin N,if h:r.val < n then f ⟨r.val,h⟩ else 0)=
        ∑ r∈ Finset.range N,g r:=Fin.sum_univ_eq_sum_range g N
    _= ∑ r∈ Finset.range n,g r:=by
      symm
      apply Finset.sum_subset (Finset.range_mono hnN)
      intro r _ hr
      have hn: ¬ r < n:=fun h=>hr (Finset.mem_range.mpr h)
      simp only [g,dif_neg hn]
    _= ∑ r:Fin n,f r:=by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      change (if h:r.val < n then f ⟨r.val,h⟩ else 0)=f r
      rw [dif_pos r.isLt]
public def zsA {n N:ℕ} (P:Fin 3→ Fin n→ Expression):
    Fin 3→ Fin N→ Expression:=
  fun k r=>if h:r.val < n then P k ⟨r.val,h⟩ else .coeff (fun _=>0)
lemma ZHB {n N:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k r,(P k r).zam univ) (k:Fin 3) (r:Fin N):
    (zsA P k r).zam univ:=by
  unfold zsA
  split
  · exact hP _ _
  · exact contDiffOn_const
lemma ZHC {n N:ℕ} (P:Fin 3→ Fin n→ Expression)
    (hnN:n≤ N) (ε:ℝ) (G:Base→ Space) (t:ℝ):
    zb5 (zsA (N:=N) P) ε G t=
      zb5 P ε G t:=by
  classical
  funext p k
  change (∑ r:Fin N,ε ^ (r.val+1) * (zsA P k r).eval G
      (pI.symm p,t))=
    ∑ r:Fin n,ε ^ (r.val+1) * (P k r).eval G (pI.symm p,t)
  calc
    _= ∑ r:Fin N,if h:r.val < n then
        ε ^ (r.val+1) * (P k ⟨r.val,h⟩).eval G (pI.symm p,t)
        else 0:=by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr:r.val < n
      · simp only [zsA,dif_pos hr]
      · simp only [zsA,dif_neg hr,Expression.eval,mul_zero]
    _=_:=ZSV hnN
      (fun r=>ε ^ (r.val+1) * (P k r).eval G (pI.symm p,t))
public def zl9 {ι:Type*} [Fintype ι] (n:ι→ ℕ):ℕ:=
  Finset.univ.sup n
lemma ZCU {ι:Type*} [Fintype ι] (n:ι→ ℕ) (i:ι):
    n i≤ zl9 n:=
  Finset.le_sup (f:=n) (Finset.mem_univ i)
public def zGS {ι:Type*} [Fintype ι] {n:ι→ ℕ}
    (P:(i:ι)→ Fin 3→ Fin (n i)→ Expression):
    Fin 3→ Fin (zl9 n)→ Expression:=
  fun k r=>Expression.ziy Finset.univ (fun i=>zsA (P i) k r)
lemma ZgH {ι:Type*} [Fintype ι] {n:ι→ ℕ}
    {P:(i:ι)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k r,(P i k r).zam univ) (k:Fin 3)
    (r:Fin (zl9 n)):
    (zGS P k r).zam univ:=by
  apply Expression.zsW
  intro i _
  exact ZHB (hP i) k r
lemma ZgI {ι:Type*} [Fintype ι] {n:ι→ ℕ}
    (P:(i:ι)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G:Base→ Space) (t:ℝ):
    zb5 (zGS P) ε G t=
      ∑ i,zb5 (P i) ε G t:=by
  classical
  funext p k
  simp only [Finset.sum_apply]
  change (∑ r:Fin (zl9 n),ε ^ (r.val+1) *
      (Expression.ziy Finset.univ (fun i=>zsA (P i) k r)).eval G
        (pI.symm p,t))=
    ∑ i,zb5 (P i) ε G t p k
  simp_rw [Expression.ZvD,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun (ZHC (P i)
    (ZCU n i) ε G t) p) k
end Perturbation
end SR.JP
end
section
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (Base Expression)
open JP.Perturbation
local instance Xwh:NormedAddCommGroup TF:=inferInstance
local instance Xwi:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xwf: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xwg: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xwj (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xwk (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zPD {ι:Type*} [Fintype ι] (i:A.centers)
    (u:ι→ ∀ p:M,CT p):
    A.zbw i (∑ k,u k)= ∑ k,A.zbw i (u k):=by
  classical
  funext x
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_mem hx,zdm,Finset.sum_apply,map_sum,Finset.smul_sum]
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_notMem hx,map_zero,Finset.sum_apply,Finset.sum_const_zero]
lemma Zlg {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ (x:Base),A.zbk i x≠ 0→ ∀ ε:ℝ,
          zb5 Q ε (A.zaj i F) 0 (JP.pI x)=
            A.zbw i (A.zen P ε F) x:=by
  classical
  choose Q hQ hvalue using fun j:A.centers=>
    A.ZPq i j (P j) (hP j)
  refine ⟨zGS Q,ZgH hQ,?_⟩
  intro F hF x hx ε
  have hrestore:A.zen P ε F=
      ∑ j:A.centers,A.zaL A.zap j
        (fun y=>zaU (zb5 (P j) ε (A.zaj j F) 0
          (JP.pI y))):=by
    funext p
    simp only [zen,zba,Finset.sum_apply]
  rw [ZgI,hrestore,A.zPD]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact hvalue j F hF x hx ε 0
end SmoothingAtlas
end SR.FS
end
end
section
namespace SR.zbr
open Filter
open scoped Topology
lemma Zj5 {x:ℕ→ ℝ} {a b:ℝ} (ha:0≤ a) (N:ℕ)
    (hstep: ∀ n,N≤ n→ x (n + 1)≤ a * x n + b) (j:ℕ):
    x (N + j)≤ arithGeom a b (x N) j:=by
  induction j with
  | zero=>simp
  | succ j hj=>
    calc
      x (N + (j + 1))≤ a * x (N + j) + b:=hstep (N + j) (by omega)
      _≤ a * arithGeom a b (x N) j + b:=by gcongr
      _=arithGeom a b (x N) (j + 1):=rfl
lemma zWl {x:ℕ→ ℝ} {a b L:ℝ}
    (ha:0≤ a) (ha1:a < 1) (hL:b / (1 - a) < L) (N:ℕ)
    (hstep: ∀ n,N≤ n→ x (n + 1)≤ a * x n + b):
    ∀ᶠ n in atTop,x n < L:=by
  have ht:Tendsto (arithGeom a b (x N)) atTop (𝓝 (b / (1 - a))):=
    tendsto_arithGeom_nhds_of_lt_one ha ha1
  obtain ⟨K,hK⟩:=eventually_atTop.mp (ht.eventually (gt_mem_nhds hL))
  filter_upwards [eventually_ge_atTop (N + K)] with n hn
  have hNK:N + (n - N)=n:=by omega
  have hbound:=Zj5 ha N hstep (n - N)
  rw [hNK] at hbound
  exact lt_of_le_of_lt hbound (hK (n - N) (by omega))
lemma ZvJ {x c:ℕ→ ℝ} {A L:ℝ}
    (hx: ∀ n,0≤ x n) (hA:0≤ A)
    (hc:Tendsto c atTop (𝓝 0))
    (hstep: ∀ n,x (n + 1)≤ A + c n * (1 + x n)) (hAL:A < L):
    ∀ᶠ n in atTop,x n < L:=by
  let a:ℝ:=(L - A) / (2 * (L + 1))
  have hL:0 < L:=lt_of_le_of_lt hA hAL
  have hden:0 < 2 * (L + 1):=by positivity
  have ha:0 < a:=div_pos (sub_pos.mpr hAL) hden
  have ha1:a < 1:=by
    dsimp [a]
    apply (div_lt_one hden).mpr
    linarith
  have hafix:(A + a) / (1 - a) < L:=by
    apply (div_lt_iff₀ (sub_pos.mpr ha1)).mpr
    have heq:a * (L + 1)=(L - A) / 2:=by
      dsimp [a]
      field_simp
    nlinarith
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hc.eventually (gt_mem_nhds ha))
  apply zWl ha.le ha1 hafix N
  intro n hn
  calc
    x (n + 1)≤ A + c n * (1 + x n):=hstep n
    _≤ A + a * (1 + x n):=by
      have hn0:0≤ 1 + x n:=by linarith [hx n]
      have hm:=mul_le_mul_of_nonneg_right (hN n hn).le hn0
      exact add_le_add_right hm A
    _=a * x n + (A + a):=by ring
lemma XhA {x c:ℕ→ ℝ} {B:ℝ}
    (hB:0 < B) (hx: ∀ n,0≤ x n) (hc:Tendsto c atTop (𝓝 0))
    (hstep: ∀ n,x (n + 1)≤ B / 4 + c n * (1 + x n)):
    ∀ᶠ n in atTop,x n < B:=
  ZvJ hx (by positivity) hc hstep (by linarith)
lemma Xht {k:ℝ} (hk:10≤ k):
    0 < (13 * k + 8) / 5∧
    0 < (3 * k - 18) / 5∧
    0 < (18 * k + 8) / 5∧
    0 < (38 * k + 28) / 5∧
    0 < (13 * k + 8) / 5∧
    0 < (33 * k + 28) / 5:=by
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> linarith
end SR.zbr
end
section
namespace SR.zbr
lemma zGx {t:ℝ} (ht:0 < t) (a b c:ℝ):
    (t ^ a * t ^ b) / t ^ c=t ^ (a + b - c):=by
  rw [← Real.rpow_add ht,Real.rpow_sub ht]
lemma zGy {t:ℝ} (ht:0 < t) (a b c d e:ℝ):
    (t ^ a * (t ^ b / t ^ c) ^ d) / (t ^ e) ^ (2:ℕ)=
      t ^ (a + (b - c) * d - 2 * e):=by
  rw [← Real.rpow_sub ht,← Real.rpow_mul ht.le]
  rw [← Real.rpow_natCast (t ^ e) 2,← Real.rpow_mul ht.le]
  rw [zGx ht]
  congr 1
  ring
lemma zGz {t:ℝ} (ht:0 < t) (a b d e:ℝ):
    (t ^ a * (t ^ b / t) ^ d) / (t ^ e) ^ (2:ℕ)=
      t ^ (a + (b - 1) * d - 2 * e):=by
  simpa only [Real.rpow_one] using zGy ht a b 1 d e
lemma zOJ {t:ℝ} (ht:0 < t) (a b c:ℝ):
    ((t ^ a) ^ (3:ℕ) / t ^ b) / (t ^ c) ^ (2:ℕ)=
      t ^ (3 * a - b - 2 * c):=by
  rw [← Real.rpow_natCast (t ^ a) 3,← Real.rpow_mul ht.le]
  rw [← Real.rpow_natCast (t ^ c) 2,← Real.rpow_mul ht.le]
  rw [← Real.rpow_sub ht,← Real.rpow_sub ht]
  congr 1
  ring
lemma Zvc {k:ℝ} (hk:10≤ k):
    (1 / 5:ℝ)≤ (13 * k + 8) / 5∧
    (1 / 5:ℝ)≤ (3 * k - 18) / 5∧
    (1 / 5:ℝ)≤ (18 * k + 8) / 5∧
    (1 / 5:ℝ)≤ (38 * k + 28) / 5∧
    (1 / 5:ℝ)≤ (13 * k + 8) / 5∧
    (1 / 5:ℝ)≤ (33 * k + 28) / 5:=by
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> linarith
lemma ZGG {t:ℝ} (ht:0 < t) (k:ℝ):
    (t ^ k * (t ^ (6 / 5:ℝ) / t ^ (11 / 10:ℝ)) ^ (40 * (k + 1))) /
      (t ^ ((6 / 5:ℝ) * (k + 1))) ^ (2:ℕ)=t ^ ((13 * k + 8) / 5):=by
  rw [zGy ht]
  congr 1
  ring
lemma ZGC {t:ℝ} (ht:0 < t) (k:ℝ):
    ((t ^ k) ^ (3:ℕ) / t ^ (6 / 5:ℝ)) /
      (t ^ ((6 / 5:ℝ) * (k + 1))) ^ (2:ℕ)=t ^ ((3 * k - 18) / 5):=by
  rw [zOJ ht]
  congr 1
  ring
lemma Za8 {t:ℝ} (ht:0 < t) (k:ℝ):
    ((t ^ k) ^ (2:ℕ) * (t ^ (11 / 10:ℝ) / t) ^ (40 * (k + 1))) /
        (t ^ ((6 / 5:ℝ) * (k + 1))) ^ (2:ℕ)=t ^ ((18 * k + 8) / 5)∧
    ((t ^ k) ^ (2:ℕ) * (t ^ (6 / 5:ℝ) / t) ^ (40 * (k + 1))) /
        (t ^ ((6 / 5:ℝ) * (k + 1))) ^ (2:ℕ)=t ^ ((38 * k + 28) / 5):=by
  rw [← Real.rpow_natCast (t ^ k) 2,← Real.rpow_mul ht.le]
  constructor
  · rw [zGz ht]
    congr 1
    ring
  · rw [zGz ht]
    congr 1
    ring
lemma Za7 {t:ℝ} (ht:0 < t) (k:ℝ):
    (t ^ k * (t ^ (11 / 10:ℝ) / t) ^ (40 * (k + 1))) /
        (t ^ ((6 / 5:ℝ) * (k + 1))) ^ (2:ℕ)=t ^ ((13 * k + 8) / 5)∧
    (t ^ k * (t ^ (6 / 5:ℝ) / t) ^ (40 * (k + 1))) /
        (t ^ ((6 / 5:ℝ) * (k + 1))) ^ (2:ℕ)=t ^ ((33 * k + 28) / 5):=by
  constructor
  · rw [zGz ht]
    congr 1
    ring
  · rw [zGz ht]
    congr 1
    ring
end SR.zbr
end
section
open Set Filter
open scoped Topology BigOperators
namespace SR.zbr
lemma zdK (c p b:ℝ) (hp:0 < p) (hb:0 < b):
    ∃ ε:ℝ,0 < ε∧ε≤ 1∧ ∀ t:ℝ,0 < t→ t < ε→ c*t^p < b:=by
  have hf:ContinuousAt (fun t:ℝ=>c*t^p) 0:=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 p (Or.inr hp.le))
  have he: ∀ᶠ t in 𝓝 (0:ℝ),c*t^p < b:=
    hf.eventually (gt_mem_nhds (by simpa only [Real.zero_rpow hp.ne',mul_zero] using hb))
  obtain ⟨ε,hε,heε⟩:=Metric.eventually_nhds_iff.mp he
  refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,?_⟩
  intro t ht hsmall
  apply heε
  simpa only [Real.dist_eq,sub_zero,abs_of_pos ht] using hsmall.trans_le (min_le_left ε 1)
lemma Zy9 (k:ℕ) (hk:10≤ k)
    (ρ a η D B K:ℝ) (hρ:0 < ρ) (ha:0 < a) (hη:0 < η)
    (_hD:0≤ D) (_hB:0≤ B) (_hK:0≤ K) (C:ℕ→ ℝ):
    ∃ ε:ℝ,0 < ε∧ε≤ 1∧ ∀ t:ℝ,0 < t→ t < ε→
      t^(6/5:ℝ)/t^(11/10:ℝ)≤ η∧
      D*B*(t^(11/10:ℝ)/t)^(40*(k+1))≤ min (ρ/4) (a/8)∧
      (t^((6/5:ℝ)*((k:ℝ)+1))/t^(k:ℝ))^(2:ℕ)*K≤ a/8∧
      ∀ m≤ k/2,C m*(t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^m≤ ρ*t:=by
  have hk':(10:ℝ)≤ k:=by exact_mod_cast hk
  let M:=1 + ∑ m∈ Finset.range (k/2+1),|C m|
  have hM:0 < M:=by
    have hh:0≤ ∑ m∈ Finset.range (k/2+1),|C m| :=
      Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    dsimp [M]
    linarith
  have hCM (m:ℕ) (hm:m≤ k/2):C m≤ M:=by
    have hh:=Finset.single_le_sum (fun j (_:j∈ Finset.range (k/2+1))=>abs_nonneg (C j))
      (Finset.mem_range.mpr (by omega:m < k/2+1))
    have hc:=le_abs_self (C m)
    dsimp [M]
    linarith
  obtain ⟨ε₁,hε₁,hε₁1,h₁⟩:=zdK 1 (1/10) η (by norm_num) hη
  obtain ⟨ε₂,hε₂,_,h₂⟩:=zdK (D*B) (4*((k:ℝ)+1))
    (min (ρ/4) (a/8)) (by linarith) (lt_min (by positivity) (by positivity))
  obtain ⟨ε₃,hε₃,_,h₃⟩:=zdK K ((2*(k:ℝ)+12)/5)
    (a/8) (by linarith) (by positivity)
  obtain ⟨ε₄,hε₄,_,h₄⟩:=zdK M (1/10) ρ (by norm_num) hρ
  let ε:=min ε₁ (min ε₂ (min ε₃ ε₄))
  have hε:0 < ε:=lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄))
  have hε1:ε≤ ε₁:=min_le_left _ _
  have hε2:ε≤ ε₂:=(min_le_right _ _).trans (min_le_left _ _)
  have hε3:ε≤ ε₃:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4:ε≤ ε₄:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hε,hε1.trans hε₁1,?_⟩
  intro t ht hsmall
  have ht1:t≤ 1:=(hsmall.trans_le hε1).le.trans hε₁1
  have hr:t^(6/5:ℝ)/t^(11/10:ℝ)=t^(1/10:ℝ):=by
    rw [← Real.rpow_sub ht]
    norm_num
  have hs:t^(11/10:ℝ)/t=t^(1/10:ℝ):=by
    conv_lhs=>rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_sub ht]
    norm_num
  have hpow:(t^(11/10:ℝ)/t)^(40*(k+1))=t^(4*((k:ℝ)+1)):=by
    rw [hs,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  have hδ:(t^((6/5:ℝ)*((k:ℝ)+1))/t^(k:ℝ))^(2:ℕ)=
      t^((2*(k:ℝ)+12)/5):=by
    rw [← Real.rpow_sub ht,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [hr]
    simpa only [one_mul] using (h₁ t ht (hsmall.trans_le hε1)).le
  · rw [hpow]
    exact (h₂ t ht (hsmall.trans_le hε2)).le
  · rw [hδ,mul_comm]
    exact (h₃ t ht (hsmall.trans_le hε3)).le
  · intro m hm
    let e:ℝ:=(k:ℝ) + (1/5:ℝ) - (6/5:ℝ)*(m:ℝ)
    have hmk:2*m≤ k:=by omega
    have hmk':(2:ℝ)*(m:ℝ)≤ (k:ℝ):=by exact_mod_cast hmk
    have he:(1/10:ℝ)≤ e:=by dsimp [e]; linarith
    have hratio:(t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^m=t^e*t:=by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,zGx ht]
      conv_rhs=>rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]
      congr 1
      dsimp [e]
      ring
    have hbound:C m*t^e≤ ρ:=by
      calc
        _≤ M*t^e:=mul_le_mul_of_nonneg_right (hCM m hm) (Real.rpow_nonneg ht.le _)
        _≤ M*t^(1/10:ℝ):=mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht ht1 he) hM.le
        _≤ ρ:=(h₄ t ht (hsmall.trans_le hε4)).le
    calc
      _=C m*((t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^m):=by ring
      _=(C m*t^e)*t:=by rw [hratio]; ring
      _≤ ρ*t:=mul_le_mul_of_nonneg_right hbound ht.le
lemma Xj6 (k:ℕ) (hk:10≤ k)
    (ρ a η D B K:ℝ) (hρ:0 < ρ) (ha:0 < a) (hη:0 < η)
    (hD:0≤ D) (hB:0≤ B) (hK:0≤ K) (C:ℕ→ ℝ):
    ∃ ε:ℝ,0 < ε∧ε≤ 1∧ ∀ t:ℝ,0 < t→ t < ε→
      ∀ j:ℕ,k≤ j→ j≤ k+1→
      t^(6/5:ℝ)/t^(11/10:ℝ)≤ η∧
      D*B*(t^(11/10:ℝ)/t)^(40*(k+1))≤ min (ρ/4) (a/8)∧
      (t^((6/5:ℝ)*(j:ℝ))/t^(k:ℝ))^(2:ℕ)*K≤ a/8∧
      (∀ m≤ k/2,C m*(t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^m≤ ρ*t)∧
      t^((6/5:ℝ)*(j:ℝ))≤ t^(k:ℝ)∧
      t^((6/5:ℝ)*((k:ℝ)+1))≤ t^((6/5:ℝ)*(j:ℝ)):=by
  obtain ⟨ε₀,hε₀,hε₀1,hbase⟩:=Zy9 k hk ρ a η D B K
    hρ ha hη hD hB hK C
  have hk':(10:ℝ)≤ k:=by exact_mod_cast hk
  obtain ⟨ε₁,hε₁,_,hhold⟩:=zdK K ((2/5:ℝ)*(k:ℝ))
    (a/8) (by linarith) (by positivity)
  refine ⟨min ε₀ ε₁,lt_min hε₀ hε₁,(min_le_left _ _).trans hε₀1,?_⟩
  intro t ht htε j hkj hjk
  have htε₀:t < ε₀:=htε.trans_le (min_le_left _ _)
  have htε₁:t < ε₁:=htε.trans_le (min_le_right _ _)
  have ht1:t≤ 1:=htε₀.le.trans hε₀1
  obtain ⟨hηt,htail,_,hderiv⟩:=hbase t ht htε₀
  have hkj':(k:ℝ)≤ j:=by exact_mod_cast hkj
  have hjk':(j:ℝ)≤ (k:ℝ)+1:=by exact_mod_cast hjk
  have hamplitude:t^((6/5:ℝ)*(j:ℝ))≤ t^((6/5:ℝ)*(k:ℝ)):=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hratio:t^((6/5:ℝ)*(j:ℝ))/t^(k:ℝ)≤
      t^((6/5:ℝ)*(k:ℝ))/t^(k:ℝ):=
    div_le_div_of_nonneg_right hamplitude (Real.rpow_nonneg ht.le _)
  have hholdpow:(t^((6/5:ℝ)*(k:ℝ))/t^(k:ℝ))^(2:ℕ)=
      t^((2/5:ℝ)*(k:ℝ)):=by
    rw [← Real.rpow_sub ht,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    ring
  refine ⟨hηt,htail,?_,hderiv,?_,?_⟩
  · calc
      _≤ (t^((6/5:ℝ)*(k:ℝ))/t^(k:ℝ))^(2:ℕ)*K:=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (div_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)) hratio 2) hK
      _=K*t^((2/5:ℝ)*(k:ℝ)):=by rw [hholdpow,mul_comm]
      _≤ a/8:=(hhold t ht htε₁).le
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
end SR.zbr
end
section
namespace SR.zbr
lemma Zsy {A B a N L:ℝ} (hAB:A < B) (ha:0 < a):
    ∃ ε:ℝ,0 < ε∧ε≤ 1∧ ∀ t:ℝ,0 < t→ t < ε→
      A+N*t^(1/5:ℝ)*(1+B)≤ B∧L*(1+2*B)*t^(1/5:ℝ)≤ a/8:=by
  obtain ⟨ε₁,hε₁,hε₁1,h₁⟩:=zdK (N*(1+B)) (1/5) (B-A)
    (by norm_num) (sub_pos.mpr hAB)
  obtain ⟨ε₂,hε₂,_,h₂⟩:=zdK (L*(1+2*B)) (1/5) (a/8)
    (by norm_num) (by positivity)
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,(min_le_left _ _).trans hε₁1,?_⟩
  intro t ht htε
  have hb:=(h₁ t ht (htε.trans_le (min_le_left _ _))).le
  have hm:=(h₂ t ht (htε.trans_le (min_le_right _ _))).le
  exact ⟨by nlinarith,hm⟩
end SR.zbr
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai
open JP JP.Perturbation
local instance XfI:NormedAddCommGroup TF:=inferInstance
local instance XfJ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XfG: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XfH: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XfK (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XfL (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public structure znv (_g:SmoothMetric M) (_F:M→ Space) where
  A:SmoothingAtlas M
  outer_locally_one: ∀ i x,x∈ tsupport (A.weight i)→
    A.outer i=ᶠ[𝓝 x] (fun _=>1)
namespace zaI
public abbrev toznv {g:SmoothMetric M} {F:M→ Space}
    (d:zaI g F):znv g F:=
  ⟨d.A,d.outer_locally_one⟩
public instance {g:SmoothMetric M} {F:M→ Space}:
    Coe (zaI g F) (znv g F):=⟨toznv⟩
end zaI
end SR.FS
end
section
open Set
open scoped ContDiff
namespace SR.WE
lemma ZFF (j:ℕ) {x:ℝ} (hx:x≠ 0):
    ‖iteratedFDerivWithin ℝ j (fun y:ℝ=>y⁻¹) ({0}ᶜ) x‖ =
      (j.factorial:ℝ)*‖x⁻¹‖^(j+1):=by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h:=iteratedDerivWithin_one_div j isOpen_compl_singleton
    (show x∈ ({0}ᶜ:Set ℝ) from hx)
  simp only [one_div] at h
  rw [h,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Real.norm_natCast,norm_zpow]
  have he:(-1-(j:ℤ))= -((j+1:ℕ):ℤ):=by omega
  rw [he,zpow_neg,zpow_natCast,← inv_pow,← norm_inv]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WB.zwN {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} {f:E→ ℝ}
    (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    (hf:ContDiffOn ℝ ∞ f U) (hne: ∀ x∈ U,f x≠ 0)
    (hInv: ∀ x∈ U,‖(f x)⁻¹‖ ≤ K) (hb:WB U s m C f):
    WB U s m ((m.factorial:ℝ)^2*K^(m+1)*C^m) (fun x=>(f x)⁻¹):=by
  have hV:UniqueDiffOn ℝ ({0}ᶜ:Set ℝ):=isOpen_compl_singleton.uniqueDiffOn
  have hg:ContDiffOn ℝ ∞ (fun x:ℝ=>x⁻¹) ({0}ᶜ):=
    contDiffOn_id.inv (fun x hx=>hx)
  have hD:0≤ (m.factorial:ℝ)*K^(m+1):=by positivity
  have hd: ∀ j≤ m,∀ x∈ U,
      ‖iteratedFDerivWithin ℝ j (fun y:ℝ=>y⁻¹) ({0}ᶜ) (f x)‖ ≤
        (m.factorial:ℝ)*K^(m+1):=by
    intro j hj x hx
    rw [ZFF j (hne x hx)]
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hj
    · exact (pow_le_pow_left₀ (norm_nonneg _) (hInv x hx) _).trans
        (pow_le_pow_right₀ hK (by omega))
    · positivity
    · positivity
  have hh:=hb.comp hU hV hs hC hD hf hg (fun x hx=>hne x hx) hd
  convert hh using 1 <;> first | rfl | ring
end SR.WE
end
section
open Set Polynomial
open scoped ContDiff BigOperators
namespace SR.WE
lemma ZFG (j:ℕ) {x:ℝ} (hx:0 < x):
    ‖iteratedFDerivWithin ℝ j (fun y:ℝ=>y^(-1/2:ℝ)) (Ioi 0) x‖ =
      ‖(descPochhammer ℝ j).eval (-1/2)‖*x^(-1/2-(j:ℝ)):=by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioi hx,Real.iter_deriv_rpow_const]
  simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx _)]
lemma zY4 {x K:ℝ} (hx:0 < x) (hK:1≤ K)
    (hi:x⁻¹≤ K) {j m:ℕ} (hj:j≤ m):
    x^(-1/2-(j:ℝ))≤ K^(m+1):=by
  have he:x^(-1/2-(j:ℝ))=(x⁻¹)^((j:ℝ)+1/2):=by
    rw [← Real.rpow_neg_one x,← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [he]
  have hj0:0≤ (j:ℝ)+1/2:=by positivity
  calc
    (x⁻¹)^((j:ℝ)+1/2)≤ K^((j:ℝ)+1/2):=
      Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hi hj0
    _≤ K^((m+1:ℕ):ℝ):=Real.rpow_le_rpow_of_exponent_le hK (by
      have hj':(j:ℝ)≤ m:=by exact_mod_cast hj
      push_cast
      linarith)
    _=K^(m+1):=Real.rpow_natCast _ _
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zi0 (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ {U:Set E},UniqueDiffOn ℝ U→
      ∀ {s C K:ℝ} {f:E→ ℝ},0 < s→ 1≤ C→ 1≤ K→
      ContDiffOn ℝ ∞ f U→ (∀ x∈ U,0 < f x)→
      (∀ x∈ U,(f x)⁻¹≤ K)→ WB U s m C f→
      WB U s m ((m.factorial:ℝ)*D*K^(m+1)*C^m)
        (fun x=>(Real.sqrt (f x))⁻¹):=by
  let D:ℝ:=1+∑ j∈ Finset.range (m+1),‖(descPochhammer ℝ j).eval (-1/2)‖
  have hD:1≤ D:=by
    have hh:0≤ ∑ j∈ Finset.range (m+1),‖(descPochhammer ℝ j).eval (-1/2)‖ :=
      Finset.sum_nonneg (fun _ _=>norm_nonneg _)
    dsimp only [D]
    linarith
  have hDj {j:ℕ} (hj:j≤ m):‖(descPochhammer ℝ j).eval (-1/2)‖ ≤ D:=by
    have hh:=Finset.single_le_sum (fun i (_:i∈ Finset.range (m+1))=>
      norm_nonneg ((descPochhammer ℝ i).eval (-1/2))) (Finset.mem_range.mpr (by omega:j < m+1))
    dsimp only [D]
    linarith
  refine ⟨D,hD,?_⟩
  intro U hU s C K f hs hC hK hf hpos hi hb
  have hg:ContDiffOn ℝ ∞ (fun y:ℝ=>y^(-1/2:ℝ)) (Ioi 0):=by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have hd: ∀ j≤ m,∀ x∈ U,
      ‖iteratedFDerivWithin ℝ j (fun y:ℝ=>y^(-1/2:ℝ)) (Ioi 0) (f x)‖ ≤ D*K^(m+1):=by
    intro j hj x hx
    rw [ZFG j (hpos x hx)]
    exact mul_le_mul (hDj hj) (zY4 (hpos x hx) hK (hi x hx) hj)
      (Real.rpow_nonneg (hpos x hx).le _) (zero_le_one.trans hD)
  have hbound:=hb.comp hU isOpen_Ioi.uniqueDiffOn hs hC (by positivity:0≤ D*K^(m+1))
    hf hg hpos hd
  have hbound':WB U s m ((m.factorial:ℝ)*D*K^(m+1)*C^m)
      ((fun y:ℝ=>y^(-1/2:ℝ)) ∘ f):=by
    convert hbound using 1
    ring
  apply hbound'.congr
  intro x hx
  simp only [Function.comp_apply,Real.sqrt_eq_rpow]
  rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg (hpos x hx).le]
end SR.WE
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zdM {ι:Type*} [Fintype ι] {U:Set E} {f g:E→ ι→ ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U):
    ContDiffOn ℝ ∞ (fun x=>dotProduct (f x) (g x)) U:=
  ContDiffOn.sum (fun i _=>(contDiffOn_pi.mp hf i).mul (contDiffOn_pi.mp hg i))
lemma WB.zsY {ι:Type*} [Fintype ι] {U:Set E}
    (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ} {f:E→ ℝ} {g:E→ ι→ ℝ}
    (hs:0 < s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2^m*C*D) (fun x=>f x • g x):=by
  apply WB.pi hU hs (by positivity)
  · intro i
    exact hf.mul (contDiffOn_pi.mp hg i)
  · intro i
    exact hbf.mul_real hU hs.le hC hD hf (contDiffOn_pi.mp hg i)
      (hbg.component hU hs.le hD hg i)
end SR.WE
end
section
open Set
open scoped ContDiff
namespace SR.RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zfl (m:ℕ) (C:ℝ):ℝ:=4*(2^m*C*C)
public def zoh (m:ℕ) (C:ℝ):ℝ:=1+2*(2^m*zfl m C*zfl m C)
public def zo2 (m:ℕ) (C K:ℝ):ℝ:=
  (m.factorial:ℝ)^2*K^(m+1)*(zoh m C)^m
public def zmT (m:ℕ) (C K:ℝ):ℝ:=2^m*zoh m C*zo2 m C K
public def zfK (m:ℕ) (C K:ℝ):ℝ:=C+2*(2^m*zmT m C K*C)
lemma zrT (m:ℕ) {C:ℝ} (hC:0≤ C):0≤ zfl m C:=by
  unfold zfl
  positivity
lemma zA3 (m:ℕ) {C:ℝ} (hC:0≤ C):1≤ zoh m C:=by
  have hd:=zrT m hC
  unfold zoh
  have hh:0≤ 2*(2^m*zfl m C*zfl m C):=by positivity
  linarith
lemma zzY (m:ℕ) {C K:ℝ} (hC:0≤ C) (hK:0≤ K):
    0≤ zo2 m C K:=by
  have hd:=(zA3 m hC).trans' zero_le_one
  unfold zo2
  positivity
lemma zEN (m:ℕ) {C K:ℝ} (hC:0≤ C) (hK:0≤ K):
    0≤ zmT m C K:=by
  have hq:=(zA3 m hC).trans' zero_le_one
  have hi:=zzY m hC hK
  unfold zmT
  positivity
lemma zyk {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    {X Y Z W:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hZ:ContDiffOn ℝ ∞ Z U) (hW:ContDiffOn ℝ ∞ W U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bZ:WB U s m C Z) (bW:WB U s m C W):
    WB U s m (zoh m C)
      (fun x=>(X x ⬝ᵥ Y x)*(Z x ⬝ᵥ W x)-(X x ⬝ᵥ Z x)*(Y x ⬝ᵥ W x)):=by
  have hd:=zrT m hC
  have bd (A B:E→ RVec 4) (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U)
      (bA:WB U s m C A) (bB:WB U s m C B):
      WB U s m (zfl m C) (fun x=>A x ⬝ᵥ B x):=
    bA.znS hU hs hC hC hA hB bB
  have hleft:=(bd X Y hX hY bX bY).mul_real hU hs hd hd
    (zdM hX hY) (zdM hZ hW) (bd Z W hZ hW bZ bW)
  have hright:=(bd X Z hX hZ bX bZ).mul_real hU hs hd hd
    (zdM hX hZ) (zdM hY hW) (bd Y W hY hW bY bW)
  exact (hleft.sub hU hs
    ((zdM hX hY).mul (zdM hZ hW))
    ((zdM hX hZ).mul (zdM hY hW)) hright).mono_const (by
      unfold zoh
      linarith)
lemma Zja {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    {X Y W:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hW:ContDiffOn ℝ ∞ W U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bW:WB U s m C W)
    (hne: ∀ x∈ U,NF.gramDet (X x) (Y x)≠ 0)
    (hInv: ∀ x∈ U,‖(NF.gramDet (X x) (Y x))⁻¹‖ ≤ K):
    WB U s m (zfK m C K) (fun x=>zaQ (X x) (Y x) (W x)):=by
  have hC0:0≤ C:=zero_le_one.trans hC
  have hK0:0≤ K:=zero_le_one.trans hK
  have hquad:=zA3 m hC0
  have hq0:=zero_le_one.trans hquad
  have hG:ContDiffOn ℝ ∞ (fun x=>NF.gramDet (X x) (Y x)) U:=
    ((zdM hX hX).mul (zdM hY hY)).sub
      ((zdM hX hY).pow 2)
  have bG:WB U s m (zoh m C)
      (fun x=>NF.gramDet (X x) (Y x)):=by
    convert zyk hU hs.le hC0 hX hX hY hY bX bX bY bY using 1
    funext x
    unfold NF.gramDet
    ring
  have bInv:WB U s m (zo2 m C K)
      (fun x=>(NF.gramDet (X x) (Y x))⁻¹):=
    bG.zwN hU hs hquad hK hG hne hInv
  have hGI:=hG.inv hne
  have bnX:=zyk hU hs.le hC0 hY hY hX hW bY bY bX bW
  have bnY:=zyk hU hs.le hC0 hX hX hY hW bX bX bY bW
  have hnX:=((zdM hY hY).mul (zdM hX hW)).sub
    ((zdM hY hX).mul (zdM hY hW))
  have hnY:=((zdM hX hX).mul (zdM hY hW)).sub
    ((zdM hX hY).mul (zdM hX hW))
  have bi:=zzY m hC0 hK0
  have blX:=bnX.mul_real hU hs.le hq0 bi hnX hGI bInv
  have blY:=bnY.mul_real hU hs.le hq0 bi hnY hGI bInv
  have hlX:=hnX.mul hGI
  have hlY:=hnY.mul hGI
  have hbl:=zEN m hC0 hK0
  have btX:=blX.zsY hU hs hbl hC0 hlX hX bX
  have btY:=blY.zsY hU hs hbl hC0 hlY hY bY
  have hout:=(bW.sub hU hs.le hW (hlX.smul hX) btX).sub hU hs.le
    (hW.sub (hlX.smul hX)) (hlY.smul hY) btY
  have hout':=hout.mono_const (show C+2^m*zmT m C K*C+2^m*zmT m C K*C≤
      zfK m C K from by unfold zfK; ring_nf; rfl)
  apply hout'.congr
  intro x hx
  change zaQ (X x) (Y x) (W x)=
    W x-(((Y x ⬝ᵥ Y x)*(X x ⬝ᵥ W x)-(Y x ⬝ᵥ X x)*(Y x ⬝ᵥ W x))*
      (NF.gramDet (X x) (Y x))⁻¹) • X x-
      (((X x ⬝ᵥ X x)*(Y x ⬝ᵥ W x)-(X x ⬝ᵥ Y x)*(X x ⬝ᵥ W x))*
        (NF.gramDet (X x) (Y x))⁻¹) • Y x
  simp only [zaQ,div_eq_mul_inv,dotProduct_comm]
end SR.RM
end
section
open Set
open scoped ContDiff Matrix
namespace SR.RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zrM (m:ℕ) (C:ℝ):=2*(2^m*C*C)
public def zAm (m:ℕ) (C:ℝ):=2^m*C*zrM m C
public def zj5 (m:ℕ) (C:ℝ):=3*zAm m C
lemma ZbL (m:ℕ) {C:ℝ} (hC:0≤ C):0≤ zj5 m C:=by
  unfold zj5 zAm zrM
  positivity
lemma zHM {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C)
    {X Y B:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hB:ContDiffOn ℝ ∞ B U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bB:WB U s m C B) (i j k:Fin 4):
    WB U s m (zj5 m C) (fun x=>NF.minor3 (X x) (Y x) (B x) i j k):=by
  have hy (a:Fin 4):=contDiffOn_pi.mp hY a
  have hb (a:Fin 4):=contDiffOn_pi.mp hB a
  have hx (a:Fin 4):=contDiffOn_pi.mp hX a
  have hcross (a b:Fin 4):=((hy a).mul (hb b)).sub ((hy b).mul (hb a))
  have bcross (a b:Fin 4):WB U s m (zrM m C)
      (fun x=>Y x a*B x b-Y x b*B x a):=by
    have h₁:=(bY.component hU hs.le hC hY a).mul_real hU hs.le hC hC (hy a) (hb b)
      (bB.component hU hs.le hC hB b)
    have h₂:=(bY.component hU hs.le hC hY b).mul_real hU hs.le hC hC (hy b) (hb a)
      (bB.component hU hs.le hC hB a)
    exact ((h₁.sub hU hs.le ((hy a).mul (hb b)) ((hy b).mul (hb a)) h₂).congr (fun _ _=>rfl)).mono_const (by unfold zrM; linarith)
  have hcb:0≤ zrM m C:=by unfold zrM; positivity
  have hterm (a b c:Fin 4):=(hx a).mul (hcross b c)
  have bterm (a b c:Fin 4):WB U s m (zAm m C)
      (fun x=>X x a*(Y x b*B x c-Y x c*B x b)):=
    (bX.component hU hs.le hC hX a).mul_real hU hs.le hC hcb (hx a) (hcross b c) (bcross b c)
  have ht:=((bterm i j k).sub hU hs.le (hterm i j k) (hterm j i k) (bterm j i k)).add
    hU hs.le ((hterm i j k).sub (hterm j i k)) (hterm k i j) (bterm k i j)
  convert ht using 1 <;> first | rfl | (unfold zj5; ring)
lemma ZqW {U:Set E} {X Y B:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hB:ContDiffOn ℝ ∞ B U):
    ContDiffOn ℝ ∞ (fun x=>NF.zf9 (X x) (Y x) (B x)) U:=by
  have hm (i j k:Fin 4):ContDiffOn ℝ ∞
      (fun x=>NF.minor3 (X x) (Y x) (B x) i j k) U:=by
    unfold NF.minor3
    fun_prop
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (hm 1 2 3).neg
  · exact hm 0 2 3
  · exact (hm 0 1 3).neg
  · exact hm 0 1 2
lemma ZXP {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C)
    {X Y B:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hB:ContDiffOn ℝ ∞ B U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bB:WB U s m C B):
    WB U s m (zj5 m C) (fun x=>NF.zf9 (X x) (Y x) (B x)):=by
  have hminor (i j k:Fin 4):ContDiffOn ℝ ∞
      (fun x=>NF.minor3 (X x) (Y x) (B x) i j k) U:=by
    unfold NF.minor3
    fun_prop
  apply WB.pi hU hs (ZbL m hC)
  · intro i
    fin_cases i
    · exact (hminor 1 2 3).neg
    · exact hminor 0 2 3
    · exact (hminor 0 1 3).neg
    · exact hminor 0 1 2
  · intro i
    fin_cases i
    · exact (zHM hU hs hC hX hY hB bX bY bB 1 2 3).neg hU (hminor 1 2 3)
    · exact zHM hU hs hC hX hY hB bX bY bB 0 2 3
    · exact (zHM hU hs hC hX hY hB bX bY bB 0 1 3).neg hU (hminor 0 1 3)
    · exact zHM hU hs hC hX hY hB bX bY bB 0 1 2
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZX7 (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ {U:Set E},UniqueDiffOn ℝ U→
    ∀ {s C K:ℝ} {X Y B:E→ RVec 4},0 < s→ 0≤ C→ 1≤ K→
      ContDiffOn ℝ ∞ X U→ ContDiffOn ℝ ∞ Y U→ ContDiffOn ℝ ∞ B U→
      WB U s m C X→ WB U s m C Y→ WB U s m C B→
      (∀ x∈ U,0 < NF.zf9 (X x) (Y x) (B x) ⬝ᵥ
        NF.zf9 (X x) (Y x) (B x))→
      (∀ x∈ U,(NF.zf9 (X x) (Y x) (B x) ⬝ᵥ
        NF.zf9 (X x) (Y x) (B x))⁻¹≤ K)→
      WB U s m
        (2^m*((m.factorial:ℝ)*D*K^(m+1)*(1+zfl m (zj5 m C))^m)*zj5 m C)
        (fun x=>NF.zkh (X x) (Y x) (B x)):=by
  obtain ⟨D,hD,hroot⟩:=Zi0 (E:=E) m
  refine ⟨D,hD,?_⟩
  intro U hU s C K X Y B hs hC hK hX hY hB bX bY bB hpos hi
  let P:E→ RVec 4:=fun x=>NF.zf9 (X x) (Y x) (B x)
  have hP:ContDiffOn ℝ ∞ P U:=ZqW hX hY hB
  have bP:WB U s m (zj5 m C) P:=
    ZXP hU hs hC hX hY hB bX bY bB
  have hPn:=ZbL m hC
  have hS:=zdM hP hP
  have bS:WB U s m (1+zfl m (zj5 m C)) (fun x=>P x ⬝ᵥ P x):=
    (bP.znS hU hs.le hPn hPn hP hP bP).mono_const (by
      change zfl m (zj5 m C)≤ 1+zfl m (zj5 m C)
      linarith)
  have hS1:1≤ 1+zfl m (zj5 m C):=by
    have hh:=zrT m hPn
    linarith
  have br:=hroot hU hs hS1 hK hS hpos hi bS
  have hrootSmooth:=(hS.sqrt (fun x hx=>(hpos x hx).ne')).inv
    (fun x hx=>(Real.sqrt_pos.mpr (hpos x hx)).ne')
  exact br.zsY hU hs (by positivity) hPn hrootSmooth hP bP
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM WE
public def zt6 (m:ℕ) (C K:ℝ):ℝ:=1+C+zfK m C K
public def zzL (m:ℕ) (D C K:ℝ):ℝ:=
  let A:=zt6 m C K
  2^m*((m.factorial:ℝ)*D*(K^2)^(m+1)*(1+zfl m (zj5 m A))^m)*zj5 m A
lemma ZaS (m:ℕ) {C K:ℝ} (hC:0≤ C) (hK:0≤ K):
    0≤ zfK m C K:=by
  have hh:=zEN m hC hK
  unfold zfK
  positivity
lemma ZJ7 (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ {U:Set Base} {F:RField 4},ContDiff ℝ ∞ F→
      zb6 F U→ ∀ {s C K:ℝ},0 < s→ 1≤ C→ 1≤ K→
      WB U s m C (zbY F)→
      (∀ x∈ U,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ K)→
      (∀ x∈ U,(zgw F x ⬝ᵥ zgw F x)⁻¹≤ K)→
      WB U s m (zzL m D C K) (zdb F):=by
  obtain ⟨D,hD,hunit⟩:=ZX7 (E:=Base) m
  refine ⟨D,hD,?_⟩
  intro U F hF hU s C K hs hC hK hb hG hN
  have hC0:=zero_le_one.trans hC
  have hK0:=zero_le_one.trans hK
  have hj:ContDiffOn ℝ ∞ (zbY F) U:=(zrG hF).contDiffOn
  have hX:ContDiffOn ℝ ∞ (zaa dx F) U:=(zbK hF dx).contDiffOn
  have hY:ContDiffOn ℝ ∞ (zaa dy F) U:=(zbK hF dy).contDiffOn
  have hW:ContDiffOn ℝ ∞ (zaa dy (zaa dy F)) U:=
    (zbK (zbK hF dy) dy).contDiffOn
  have bX:WB U s m C (zaa dx F):=hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 0
  have bY:WB U s m C (zaa dy F):=hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 1
  have bW:WB U s m C (zaa dy (zaa dy F)):=
    hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 4
  have bN:WB U s m (zfK m C K) (zgw F):=
    Zja hU.isOpen.uniqueDiffOn hs hC hK hX hY hW bX bY bW hU.determinant hG
  have hNs:=zTU hF hU
  let A:=zt6 m C K
  have hnn:=ZaS m hC0 hK0
  have hA:0≤ A:=by dsimp [A,zt6]; linarith
  have hCA:C≤ A:=by dsimp [A,zt6]; linarith
  have hNA:zfK m C K≤ A:=by dsimp [A,zt6]; linarith
  have hK2:1≤ K^2:=by nlinarith
  apply hunit hU.isOpen.uniqueDiffOn hs hA hK2 hX hY hNs
    (bX.mono_const hCA) (bY.mono_const hCA) (bN.mono_const hNA)
  · intro x hx
    exact NF.zM5 (hU.determinant x hx) (hU.good x hx)
      (zgb _ _ _ (hU.determinant x hx)).1
      (zgb _ _ _ (hU.determinant x hx)).2
  · intro x hx
    have hn:=zgb (zaa dx F x) (zaa dy F x)
      (zaa dy (zaa dy F) x) (hU.determinant x hx)
    change zaa dx F x ⬝ᵥ zgw F x=0∧
      zaa dy F x ⬝ᵥ zgw F x=0 at hn
    have hgpos:=NF.zLz (hU.determinant x hx)
    have he:NF.zf9 (zaa dx F x) (zaa dy F x) (zgw F x) ⬝ᵥ
        NF.zf9 (zaa dx F x) (zaa dy F x) (zgw F x)=
        NF.gramDet (zaa dx F x) (zaa dy F x)*
          (zgw F x ⬝ᵥ zgw F x):=by
      rw [NF.perp_sq,hn.1,hn.2]
      ring
    rw [he,mul_inv_rev]
    have hgb:(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹≤ K:=
      (le_abs_self _).trans (hG x hx)
    simpa only [pow_two] using mul_le_mul (hN x hx) hgb
      (inv_nonneg.mpr hgpos.le) hK0
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuW (X Y W:RVec 4):ℝ:=
  ((Y ⬝ᵥ Y)*(X ⬝ᵥ W)-(X ⬝ᵥ Y)*(Y ⬝ᵥ W))/NF.gramDet X Y
public def zxt (X Y W:RVec 4):ℝ:=
  ((X ⬝ᵥ X)*(Y ⬝ᵥ W)-(X ⬝ᵥ Y)*(X ⬝ᵥ W))/NF.gramDet X Y
lemma ZiZ {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    {X Y:E→ RVec 4} (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (hne: ∀ x∈ U,NF.gramDet (X x) (Y x)≠ 0)
    (hInv: ∀ x∈ U,‖(NF.gramDet (X x) (Y x))⁻¹‖ ≤ K):
    WB U s m (zo2 m C K)
      (fun x=>(NF.gramDet (X x) (Y x))⁻¹):=by
  have hG:ContDiffOn ℝ ∞ (fun x=>NF.gramDet (X x) (Y x)) U:=
    ((zdM hX hX).mul (zdM hY hY)).sub
      ((zdM hX hY).pow 2)
  have bG:WB U s m (zoh m C)
      (fun x=>NF.gramDet (X x) (Y x)):=by
    convert zyk hU hs.le (zero_le_one.trans hC) hX hX hY hY bX bX bY bY using 1
    funext x
    unfold NF.gramDet
    ring
  exact bG.zwN hU hs (zA3 m (zero_le_one.trans hC)) hK hG hne hInv
lemma ZXT {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    {X Y W:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hW:ContDiffOn ℝ ∞ W U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bW:WB U s m C W)
    (hne: ∀ x∈ U,NF.gramDet (X x) (Y x)≠ 0)
    (hInv: ∀ x∈ U,‖(NF.gramDet (X x) (Y x))⁻¹‖ ≤ K):
    WB U s m (zmT m C K) (fun x=>zuW (X x) (Y x) (W x))∧
    WB U s m (zmT m C K) (fun x=>zxt (X x) (Y x) (W x)):=by
  have hC0:=zero_le_one.trans hC
  have hK0:=zero_le_one.trans hK
  have hq:=zero_le_one.trans (zA3 m hC0)
  have hi:=zzY m hC0 hK0
  have hG:ContDiffOn ℝ ∞ (fun x=>NF.gramDet (X x) (Y x)) U:=
    ((zdM hX hX).mul (zdM hY hY)).sub
      ((zdM hX hY).pow 2)
  have hGI:=hG.inv hne
  have bInv:=ZiZ hU hs hC hK hX hY bX bY hne hInv
  have hnX:=((zdM hY hY).mul (zdM hX hW)).sub
    ((zdM hY hX).mul (zdM hY hW))
  have hnY:=((zdM hX hX).mul (zdM hY hW)).sub
    ((zdM hX hY).mul (zdM hX hW))
  have bnx:=zyk hU hs.le hC0 hY hY hX hW bY bY bX bW
  have bny:=zyk hU hs.le hC0 hX hX hY hW bX bX bY bW
  constructor
  · apply (bnx.mul_real hU hs.le hq hi hnX hGI bInv).congr
    intro x hx
    change zuW (X x) (Y x) (W x)=_
    simp only [zuW,div_eq_mul_inv,dotProduct_comm]
    rfl
  · apply (bny.mul_real hU hs.le hq hi hnY hGI bInv).congr
    intro x hx
    change zxt (X x) (Y x) (W x)=_
    rfl
end SR.RM
end
section
open scoped Matrix
namespace SR.RM
open SM
public def zGk (X Y:RVec 4):RVec 4:=
  ((Y ⬝ᵥ Y)/NF.gramDet X Y) • X+(-(X ⬝ᵥ Y)/NF.gramDet X Y) • Y
public def zGl (X Y:RVec 4):RVec 4:=
  (-(X ⬝ᵥ Y)/NF.gramDet X Y) • X+((X ⬝ᵥ X)/NF.gramDet X Y) • Y
public def zfe (J:zeL) (i:Fin 5):=zaQ (J 0) (J 1) (J i)
public def zxx (J:zeL):Fin 8→ ℝ:=
  ![zuW (J 0) (J 1) (J 2),zxt (J 0) (J 1) (J 2),
    zuW (J 0) (J 1) (J 3),zxt (J 0) (J 1) (J 3),
    zuW (J 0) (J 1) (J 4),zxt (J 0) (J 1) (J 4),
    (zfe J 2 ⬝ᵥ zfe J 4)/(zfe J 4 ⬝ᵥ zfe J 4),
    (zfe J 3 ⬝ᵥ zfe J 4)/(zfe J 4 ⬝ᵥ zfe J 4)]
public def zxy (J:zeL):Fin 5→ RVec 4:=
  ![zfe J 2,zfe J 3,zGk (J 0) (J 1),
    zGl (J 0) (J 1),
    (zfe J 4 ⬝ᵥ zfe J 4)⁻¹ • zfe J 4]
lemma Ze9 (J:zeL) (i:Fin 8):
    LowJet.zsR (zjo J) i=(zxx J i:ℂ):=by
  change LowJet.zsR (fun k=>complexify (J k)) i=_
  fin_cases i <;>
    simp [LowJet.zsR,zxx,zuW,
      zxt,liftX,liftY,znG,zrA,
      ← ztB,zfe]
lemma ZiD (J:zeL) (i:Fin 5) (a:Fin 4):
    LowJet.zrc (zjo J) i a=(zxy J i a:ℂ):=by
  change LowJet.zrc (fun k=>complexify (J k)) i a=_
  fin_cases i <;>
    simp [LowJet.zrc,zxy,
      zGk,zGl,zgT,liftX,liftY,znG,zrA,
      ← ztB,zfe]
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zon (m:ℕ) (C K:ℝ):=
  2*(2^m*(2^m*zfl m C*zo2 m C K)*C)
public def zw3 (m:ℕ) (C K:ℝ):=
  2^m*((m.factorial:ℝ)^2*K^(m+1)*(1+zfl m C)^m)*C
lemma ZXX {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    {X Y:E→ RVec 4} (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (hne: ∀ x∈ U,NF.gramDet (X x) (Y x)≠ 0)
    (hInv: ∀ x∈ U,‖(NF.gramDet (X x) (Y x))⁻¹‖ ≤ K):
    WB U s m (zon m C K) (fun x=>zGk (X x) (Y x))∧
    WB U s m (zon m C K) (fun x=>zGl (X x) (Y x)):=by
  have hC0:=zero_le_one.trans hC
  have hK0:=zero_le_one.trans hK
  have hdb:=zrT m hC0
  have hib:=zzY m hC0 hK0
  have hG:ContDiffOn ℝ ∞ (fun x=>NF.gramDet (X x) (Y x)) U:=
    ((zdM hX hX).mul (zdM hY hY)).sub
      ((zdM hX hY).pow 2)
  have hGI:=hG.inv hne
  have bi:=ZiZ hU hs hC hK hX hY bX bY hne hInv
  have bxx:WB U s m (zfl m C) (fun x=>X x ⬝ᵥ X x):=
    bX.znS hU hs.le hC0 hC0 hX hX bX
  have bxy:WB U s m (zfl m C) (fun x=>X x ⬝ᵥ Y x):=
    bX.znS hU hs.le hC0 hC0 hX hY bY
  have byy:WB U s m (zfl m C) (fun x=>Y x ⬝ᵥ Y x):=
    bY.znS hU hs.le hC0 hC0 hY hY bY
  have hxx:=(zdM hX hX).mul hGI
  have hxy:=(zdM hX hY).mul hGI
  have hyy:=(zdM hY hY).mul hGI
  have cxx:=bxx.mul_real hU hs.le hdb hib (zdM hX hX) hGI bi
  have cxy:=bxy.mul_real hU hs.le hdb hib (zdM hX hY) hGI bi
  have cyy:=byy.mul_real hU hs.le hdb hib (zdM hY hY) hGI bi
  have hc:0≤ 2^m*zfl m C*zo2 m C K:=by positivity
  have vxx:=cxx.zsY hU hs hc hC0 hxx hY bY
  have vyx:=cyy.zsY hU hs hc hC0 hyy hX bX
  have vxy:=cxy.zsY hU hs hc hC0 hxy hX bX
  have vyy:=cxy.zsY hU hs hc hC0 hxy hY bY
  constructor
  · have hh:=vyx.sub hU hs.le (hyy.smul hX) (hxy.smul hY) vyy
    have hh':WB U s m (zon m C K)
        (fun x=>((Y x ⬝ᵥ Y x)*(NF.gramDet (X x) (Y x))⁻¹) • X x-
          ((X x ⬝ᵥ Y x)*(NF.gramDet (X x) (Y x))⁻¹) • Y x):=by
      exact (hh.congr (fun _ _=>rfl)).mono_const (by unfold zon; linarith)
    apply hh'.congr
    intro x hx
    simp [zGk,div_eq_mul_inv,sub_eq_add_neg]
  · have hh:=vxx.sub hU hs.le (hxx.smul hY) (hxy.smul hX) vxy
    have hh':WB U s m (zon m C K)
        (fun x=>((X x ⬝ᵥ X x)*(NF.gramDet (X x) (Y x))⁻¹) • Y x-
          ((X x ⬝ᵥ Y x)*(NF.gramDet (X x) (Y x))⁻¹) • X x):=by
      exact (hh.congr (fun _ _=>rfl)).mono_const (by unfold zon; linarith)
    apply hh'.congr
    intro x hx
    simp [zGl,div_eq_mul_inv,sub_eq_add_neg,add_comm]
lemma ZX8 {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C) (hK:1≤ K)
    {V:E→ RVec 4} (hV:ContDiffOn ℝ ∞ V U) (bV:WB U s m C V)
    (hpos: ∀ x∈ U,0 < V x ⬝ᵥ V x) (hi: ∀ x∈ U,(V x ⬝ᵥ V x)⁻¹≤ K):
    WB U s m (zw3 m C K) (fun x=>(V x ⬝ᵥ V x)⁻¹ • V x):=by
  have hdot:=zdM hV hV
  have hd:=zrT m hC
  have bdot:WB U s m (1+zfl m C) (fun x=>V x ⬝ᵥ V x):=
    (bV.znS hU hs.le hC hC hV hV bV).mono_const (by change zfl m C≤ _; linarith)
  have hinv: ∀ x∈ U,‖(V x ⬝ᵥ V x)⁻¹‖ ≤ K:=by
    intro x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hpos x hx).le)] using hi x hx
  have bi:=bdot.zwN hU hs (by linarith:1≤ 1+zfl m C) hK hdot
    (fun x hx=>(hpos x hx).ne') hinv
  exact bi.zsY hU hs (by positivity) hC (hdot.inv (fun x hx=>(hpos x hx).ne')) hV bV
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zw4 (m:ℕ) (C K:ℝ):=
  2^m*zfl m C*((m.factorial:ℝ)^2*K^(m+1)*(1+zfl m C)^m)
public def zlu (m:ℕ) (C K:ℝ):=
  1+zmT m C K+zfK m C K+zon m C K+
    zw3 m (zfK m C K) K+zw4 m (zfK m C K) K
lemma Zek (m:ℕ) {C K:ℝ} (hC:0≤ C) (hK:0≤ K):
    1≤ zlu m C K∧
    zmT m C K≤ zlu m C K∧
    zfK m C K≤ zlu m C K∧
    zon m C K≤ zlu m C K∧
    zw3 m (zfK m C K) K≤ zlu m C K∧
    zw4 m (zfK m C K) K≤ zlu m C K:=by
  have hl:=zEN m hC hK
  have hn:0≤ zfK m C K:=by unfold zfK; positivity
  have hi:=zzY m hC hK
  have hd:=zrT m hC
  have hdn:=zrT m hn
  have ht:0≤ zon m C K:=by unfold zon; positivity
  have hnd:0≤ zw3 m (zfK m C K) K:=by unfold zw3; positivity
  have hnr:0≤ zw4 m (zfK m C K) K:=by unfold zw4; positivity
  unfold zlu
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
lemma ZXU {U:Set E} (hU:UniqueDiffOn ℝ U)
    {J:E→ zeL} (hJ:ContDiff ℝ ∞ J) {s C K:ℝ} {m:ℕ}
    (hs:0 < s) (hC:1≤ C) (hK:1≤ K) (bJ:WB U s m C J)
    (hD: ∀ x∈ U,NF.gramDet (J x 0) (J x 1)≠ 0)
    (hN: ∀ x∈ U,zfe (J x) 4≠ 0)
    (hGD: ∀ x∈ U,‖(NF.gramDet (J x 0) (J x 1))⁻¹‖ ≤ K)
    (hGN: ∀ x∈ U,‖(zfe (J x) 4 ⬝ᵥ zfe (J x) 4)⁻¹‖ ≤ K):
    (∀ i,WB U s m (zlu m C K) (fun x=>zxx (J x) i))∧
    (∀ i,WB U s m (zlu m C K) (fun x=>zxy (J x) i)):=by
  have hC0:=zero_le_one.trans hC
  have hK0:=zero_le_one.trans hK
  have hJs (i:Fin 5):ContDiff ℝ ∞ (fun x=>J x i):=contDiff_pi.mp hJ i
  have bj (i:Fin 5):=bJ.component hU hs.le hC0 hJ.contDiffOn i
  have bc (i:Fin 5):=ZXT hU hs hC hK
    (hJs 0).contDiffOn (hJs 1).contDiffOn (hJs i).contDiffOn (bj 0) (bj 1) (bj i) hD hGD
  have bN (i:Fin 5):WB U s m (zfK m C K) (fun x=>zfe (J x) i):=
    Zja hU hs hC hK (hJs 0).contDiffOn (hJs 1).contDiffOn
      (hJs i).contDiffOn (bj 0) (bj 1) (bj i) hD hGD
  have hNs (i:Fin 5):ContDiffOn ℝ ∞ (fun x=>zfe (J x) i) U:=by
    intro x hx
    exact (zgI (hJs 0).contDiffAt (hJs 1).contDiffAt
      (hJs i).contDiffAt (hD x hx)).contDiffWithinAt
  have hn0:0≤ zfK m C K:=by
    have hh:=zEN m hC0 hK0
    unfold zfK
    positivity
  have hd0:=zrT m hn0
  have hpos: ∀ x∈ U,0 < zfe (J x) 4 ⬝ᵥ zfe (J x) 4:=by
    intro x hx
    have hh:0≤ zfe (J x) 4 ⬝ᵥ zfe (J x) 4:=
      Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
    exact hh.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr (hN x hx))
  have hplain: ∀ x∈ U,(zfe (J x) 4 ⬝ᵥ zfe (J x) 4)⁻¹≤ K:=
    fun x hx=>(le_abs_self _).trans (hGN x hx)
  have hsq:=zdM (hNs 4) (hNs 4)
  have bsq:WB U s m (1+zfl m (zfK m C K))
      (fun x=>zfe (J x) 4 ⬝ᵥ zfe (J x) 4):=
    ((bN 4).znS hU hs.le hn0 hn0 (hNs 4) (hNs 4) (bN 4)).mono_const (by
      change zfl m (zfK m C K)≤ _
      linarith)
  have binv:=bsq.zwN hU hs (by linarith:1≤ 1+zfl m (zfK m C K))
    hK hsq (fun x hx=>(hpos x hx).ne') hGN
  have hsqi:=hsq.inv (fun x hx=>(hpos x hx).ne')
  have hbi:0≤ (m.factorial:ℝ)^2*K^(m+1)*(1+zfl m (zfK m C K))^m:=by positivity
  have bratio (i:Fin 5):WB U s m (zw4 m (zfK m C K) K)
      (fun x=>(zfe (J x) i ⬝ᵥ zfe (J x) 4)/
        (zfe (J x) 4 ⬝ᵥ zfe (J x) 4)):=by
    have hh:=((bN i).znS hU hs.le hn0 hn0 (hNs i) (hNs 4) (bN 4)).mul_real
      hU hs.le hd0 hbi (zdM (hNs i) (hNs 4)) hsqi binv
    exact hh.congr (fun x hx=>div_eq_mul_inv _ _)
  have bduals:=ZXX hU hs hC hK (hJs 0).contDiffOn (hJs 1).contDiffOn
    (bj 0) (bj 1) hD hGD
  have bnormal:=ZX8 hU hs hn0 hK (hNs 4) (bN 4) hpos hplain
  obtain ⟨_,hbl,hbn,hbt,hbnd,hbnr⟩:=Zek m hC0 hK0
  constructor
  · intro i
    fin_cases i
    · exact (bc 2).1.mono_const hbl
    · exact (bc 2).2.mono_const hbl
    · exact (bc 3).1.mono_const hbl
    · exact (bc 3).2.mono_const hbl
    · exact (bc 4).1.mono_const hbl
    · exact (bc 4).2.mono_const hbl
    · exact (bratio 2).mono_const hbnr
    · exact (bratio 3).mono_const hbnr
  · intro i
    fin_cases i
    · exact (bN 2).mono_const hbn
    · exact (bN 3).mono_const hbn
    · exact bduals.1.mono_const hbt
    · exact bduals.2.mono_const hbt
    · exact bnormal.mono_const hbnd
end SR.RM
end
section
namespace SR.RM
public def zar (f:ℝ→ ℝ):Prop:=
  ∃ d:ℕ,∃ C:ℝ,1≤ C∧ ∀ x:ℝ,1≤ x→ 0≤ f x∧f x≤ C*x^d
lemma za4 {c:ℝ} (hc:0≤ c):zar (fun _=>c):=by
  exact ⟨0,max 1 c,le_max_left _ _,fun x _=>⟨hc,by
    simp only [pow_zero,mul_one]
    exact le_max_right (1:ℝ) c⟩⟩
lemma zga:zar (fun x=>x):=by
  exact ⟨1,1,le_rfl,fun x hx=>⟨zero_le_one.trans hx,by simp⟩⟩
lemma zar.add {f g:ℝ→ ℝ} (hf:zar f)
    (hg:zar g):zar (fun x=>f x+g x):=by
  obtain ⟨d,C,hC,hf⟩:=hf
  obtain ⟨e,D,hD,hg⟩:=hg
  refine ⟨d+e,C+D,by linarith,?_⟩
  intro x hx
  have hf':=hf x hx
  have hg':=hg x hx
  refine ⟨add_nonneg hf'.1 hg'.1,?_⟩
  calc
    f x+g x≤ C*x^d+D*x^e:=add_le_add hf'.2 hg'.2
    _≤ C*x^(d+e)+D*x^(d+e):=add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_right d e)) (zero_le_one.trans hC))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_left e d)) (zero_le_one.trans hD))
    _=(C+D)*x^(d+e):=by ring
lemma zar.mul {f g:ℝ→ ℝ} (hf:zar f)
    (hg:zar g):zar (fun x=>f x*g x):=by
  obtain ⟨d,C,hC,hf⟩:=hf
  obtain ⟨e,D,hD,hg⟩:=hg
  refine ⟨d+e,C*D,by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)],?_⟩
  intro x hx
  have hf':=hf x hx
  have hg':=hg x hx
  refine ⟨mul_nonneg hf'.1 hg'.1,?_⟩
  calc
    f x*g x≤ (C*x^d)*(D*x^e):=mul_le_mul hf'.2 hg'.2 hg'.1
      (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hx) _))
    _=(C*D)*x^(d+e):=by rw [pow_add]; ring
lemma zar.pow {f:ℝ→ ℝ} (hf:zar f) (n:ℕ):
    zar (fun x=>(f x)^n):=by
  obtain ⟨d,C,hC,hf⟩:=hf
  refine ⟨d*n,C^n,one_le_pow₀ hC,?_⟩
  intro x hx
  have hh:=hf x hx
  refine ⟨pow_nonneg hh.1 _,?_⟩
  calc
    (f x)^n≤ (C*x^d)^n:=pow_le_pow_left₀ hh.1 hh.2 _
    _=C^n*x^(d*n):=by rw [mul_pow,pow_mul]
lemma XtV (m:ℕ):zar (fun x=>zfK m x x):=by
  unfold zfK zmT zo2 zoh zfl
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma Zzr (m:ℕ) {D:ℝ} (hD:0≤ D):
    zar (fun x=>zzL m D x x):=by
  unfold zzL zt6 zj5 zAm zrM
    zfK zmT zo2 zoh zfl
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma ZN0 (m:ℕ):
    zar (fun x=>zlu m x x):=by
  unfold zlu zw4 zw3 zon
    zfK zmT zo2 zoh zfl
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
end SR.RM
end
section
namespace SR.RM
lemma zar.of_le {f g:ℝ→ ℝ} (hg:zar g)
    (h0: ∀ x,1≤ x→ 0≤ f x) (hle: ∀ x,1≤ x→ f x≤ g x):
    zar f:=by
  obtain ⟨d,C,hC,hg⟩:=hg
  exact ⟨d,C,hC,fun x hx=>⟨h0 x hx,(hle x hx).trans (hg x hx).2⟩⟩
lemma zar.max {f g:ℝ→ ℝ} (hf:zar f)
    (hg:zar g):zar (fun x=>max (f x) (g x)):=by
  have hfn: ∀ x,1≤ x→ 0≤ f x:=by
    obtain ⟨_,_,_,h⟩:=hf
    exact fun x hx=>(h x hx).1
  have hgn: ∀ x,1≤ x→ 0≤ g x:=by
    obtain ⟨_,_,_,h⟩:=hg
    exact fun x hx=>(h x hx).1
  exact (hf.add hg).of_le (fun x hx=>(hfn x hx).trans (le_max_left _ _))
    (fun x hx=>max_le (le_add_of_nonneg_right (hgn x hx)) (le_add_of_nonneg_left (hfn x hx)))
lemma zar.sum {ι:Type*} (s:Finset ι) (f:ι→ ℝ→ ℝ)
    (hf: ∀ i∈ s,zar (f i)):
    zar (fun x=> ∑ i∈ s,f i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using za4 (show (0:ℝ)≤ 0 by rfl)
  | @insert i s hi ih=>
    have h:=(hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi] using h
lemma zar.comp {f g:ℝ→ ℝ} (hf:zar f)
    (hg:zar g) (hge: ∀ x,1≤ x→ 1≤ g x):
    zar (fun x=>f (g x)):=by
  obtain ⟨d,C,hC,hf⟩:=hf
  obtain ⟨e,D,hD,hg⟩:=hg
  refine ⟨e*d,C*D^d,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD),?_⟩
  intro x hx
  refine ⟨(hf (g x) (hge x hx)).1,?_⟩
  calc
    f (g x)≤ C*(g x)^d:=(hf (g x) (hge x hx)).2
    _≤ C*(D*x^e)^d:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hg x hx).1 (hg x hx).2 _) (zero_le_one.trans hC)
    _=(C*D^d)*x^(e*d):=by rw [mul_pow,pow_mul]; ring
lemma zar.ZkK {f:ℝ→ ℝ} (hf:zar f)
    (p:ℕ): ∃ d:ℕ,∀ D:ℝ,1≤ D→ ∃ C:ℝ,1≤ C∧
      ∀ z:ℝ,0 < z→ z≤ 1→ 0≤ f (D/z^p)∧f (D/z^p)≤ C/z^d:=by
  obtain ⟨d,A,hA,hf⟩:=hf
  refine ⟨p*d,fun D hD=>⟨A*D^d,one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD),?_⟩⟩
  intro z hz hz1
  have hzD:1≤ D/z^p:=by
    apply (le_div_iff₀ (pow_pos hz p)).mpr
    simpa only [one_mul] using (pow_le_one₀ hz.le hz1).trans hD
  refine ⟨(hf _ hzD).1,?_⟩
  calc
    f (D/z^p)≤ A*(D/z^p)^d:=(hf _ hzD).2
    _=(A*D^d)/z^(p*d):=by rw [div_pow,pow_mul]; ring
end SR.RM
end
section
namespace SR.zbr
public def zlq (n:ℕ) (c b:ℝ):ℝ:=(min 1 (b/(c+1)))^n
lemma zFO {n:ℕ} (hn:0 < n) {c b p:ℝ}
    (hc:0≤ c) (hb:0 < b) (hp:(n:ℝ)⁻¹≤ p):
    0 < zlq n c b∧zlq n c b≤ 1∧
    ∀ t:ℝ,0 < t→ t < zlq n c b→ c*t^p < b:=by
  let q:=min 1 (b/(c+1))
  have hq:0 < q:=lt_min zero_lt_one (div_pos hb (by linarith))
  have hq1:q≤ 1:=min_le_left _ _
  have hn':0 < (n:ℝ):=by exact_mod_cast hn
  refine ⟨pow_pos hq n,pow_le_one₀ hq.le hq1,?_⟩
  intro t ht hsmall
  have ht1:t≤ 1:=hsmall.le.trans (pow_le_one₀ hq.le hq1)
  have hroot:t^((n:ℝ)⁻¹) < q:=by
    have h:=Real.rpow_lt_rpow ht.le hsmall (inv_pos.mpr hn')
    change t^((n:ℝ)⁻¹) < (q^n)^((n:ℝ)⁻¹) at h
    rwa [← Real.rpow_natCast,Real.rpow_rpow_inv hq.le hn'.ne'] at h
  have htp:t^p < q:=
    (Real.rpow_le_rpow_of_exponent_ge ht ht1 hp).trans_lt hroot
  have hqb:(c+1)*q≤ b:=by
    have h:=(le_div_iff₀ (show 0 < c+1 by linarith)).mp
      (show q≤ b/(c+1) from min_le_right _ _)
    nlinarith
  calc
    c*t^p≤ (c+1)*t^p:=mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)
    _ < (c+1)*q:=mul_lt_mul_of_pos_left htp (by linarith)
    _≤ b:=hqb
lemma ZKX {n:ℕ} {c b C B:ℝ}
    (hc:0≤ c) (hb:0 < b) (hC:c≤ C) (hB:b⁻¹≤ B):
    (zlq n c b)⁻¹≤ (1+(C+1)*B)^n:=by
  have hC0:0≤ C:=hc.trans hC
  have hB0:0≤ B:=(inv_pos.mpr hb).le.trans hB
  have hq:0 < min 1 (b/(c+1)):=lt_min zero_lt_one (div_pos hb (by linarith))
  have hi:(min 1 (b/(c+1)))⁻¹≤ 1+(C+1)*B:=by
    have hh:(c+1)/b≤ (C+1)*B:=by
      rw [div_eq_mul_inv]
      exact mul_le_mul (by linarith) hB (inv_nonneg.mpr hb.le) (by linarith)
    by_cases hle:b/(c+1)≤ 1
    · rw [min_eq_right hle,inv_div]
      linarith
    · rw [min_eq_left (le_of_not_ge hle),inv_one]
      nlinarith
  rw [zlq,← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hi n
end SR.zbr
end
section
namespace SR.zbr
public def zwj (A B a N L:ℝ):ℝ:=
  min (zlq 5 |N*(1+B)| (B-A))
    (zlq 5 |L*(1+2*B)| (a/8))
lemma zUL {A B a N L:ℝ} (hAB:A < B) (ha:0 < a):
    0 < zwj A B a N L∧
    zwj A B a N L≤ 1∧
    ∀ t:ℝ,0 < t→ t < zwj A B a N L→
      A+N*t^(1/5:ℝ)*(1+B)≤ B∧L*(1+2*B)*t^(1/5:ℝ)≤ a/8:=by
  have h₁:=zFO (n:=5) (by decide) (abs_nonneg (N*(1+B)))
    (sub_pos.mpr hAB) (show ((5:ℕ):ℝ)⁻¹≤ (1/5:ℝ) by norm_num)
  have h₂:=zFO (n:=5) (by decide) (abs_nonneg (L*(1+2*B)))
    (show 0 < a/8 by positivity) (show ((5:ℕ):ℝ)⁻¹≤ (1/5:ℝ) by norm_num)
  refine ⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2.1,?_⟩
  intro t ht hsmall
  have h₁t:=(h₁.2.2 t ht (hsmall.trans_le (min_le_left _ _))).le
  have h₂t:=(h₂.2.2 t ht (hsmall.trans_le (min_le_right _ _))).le
  have hpow:0≤ t^(1/5:ℝ):=Real.rpow_nonneg ht.le _
  have hn:=mul_le_mul_of_nonneg_right (le_abs_self (N*(1+B))) hpow
  have hl:=mul_le_mul_of_nonneg_right (le_abs_self (L*(1+2*B))) hpow
  constructor
  · nlinarith
  · exact hl.trans h₂t
end SR.zbr
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle
open JP (Base)
local instance XfR:NormedAddCommGroup TF:=inferInstance
local instance XfS:NormedSpace ℝ TF:=inferInstance
local instance XfQ:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zcZ (t:ℝ) (m:ℕ) (C:ℝ) (G:M→ Space)
    (H: ∀ p:M,CT p):Prop:=
  A.za1 2 m t C G∧A.TW t m C H
lemma zUQ (r m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (G:M→ Space) (H: ∀ p:M,CT p)
      (s t τ B C:ℝ),
      0 < τ→ τ≤ s→ s≤ t→ t≤ 1→ 0≤ B→ 0≤ C→
      ContMDiff pM sM ∞ G→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (H p))→
      A.zcZ t r B G H→ A.zcZ t m C G H→
      A.zcZ τ m
        (D * ze3 r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (G - A.smooth r s G) (fun p=>H p - A.zdD r s H p):=by
  obtain ⟨DG,hDG,hG⟩:=A.ZSb (V:=Space) r 2 m
  obtain ⟨DH,hDH,hH⟩:=A.ZUP r m
  refine ⟨DG + DH,add_nonneg hDG hDH,?_⟩
  intro G H s t τ B C hτ hτs hst ht1 hB hC hGs hHs hbr hcm
  have hs:0 < s:=hτ.trans_le hτs
  have ht:0 < t:=hs.trans_le hst
  have hsize:0≤ B * (s / t) ^ r + C * (τ / t) ^ r:=by positivity
  have hg:=hG G s t τ B C hτ hτs hst ht1 hB hC hGs hbr.1 hcm.1
  have hh:=hH H s t τ B C hτ hτs hst ht1 hB hC hHs hbr.2 hcm.2
  constructor
  · intro i j hj x
    exact (hg i j hj x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDH) (ziz r)) hsize)
  · intro i
    exact (hh i).mono_const (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDG) (ziz r)) hsize)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open WE
local instance Xpz:NormedAddCommGroup TF:=inferInstance
local instance XpA:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xpx: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xpy: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XpB (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XpC (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zLG {t C D:ℝ} {m:ℕ} {G:M→ Space}
    {H: ∀ p:M,CT p} (hb:A.zcZ t m C G H)
    (hCD:C≤ D):A.zcZ t m D G H:=by
  constructor
  · intro i j hj x
    exact (hb.1 i j hj x).trans hCD
  · intro i
    exact (hb.2 i).mono_const hCD
omit [CompactSpace M] in
lemma zLH {t C:ℝ} {m r:ℕ} {G:M→ Space}
    {H: ∀ p:M,CT p} (hb:A.zcZ t m C G H)
    (hr:r≤ m):A.zcZ t r C G H:=by
  constructor
  · intro i j hj x
    exact hb.1 i j (hj.trans (Nat.add_le_add_left hr 2)) x
  · intro i
    exact (hb.2 i).zaH hr
public def zue (t:ℝ) (m:ℕ) (G:M→ Space)
    (H: ∀ p:M,CT p):ℝ:=
  sInf {C:ℝ | 0≤ C∧A.zcZ t m C G H}
omit [CompactSpace M] in
lemma zED {t:ℝ} {m:ℕ} {G:M→ Space}
    {H: ∀ p:M,CT p}
    (hex: ∃ C:ℝ,0≤ C∧A.zcZ t m C G H):
    0≤ A.zue t m G H:=by
  apply le_csInf hex
  intro C hC
  exact hC.1
omit [CompactSpace M] in
lemma zLI {t C:ℝ} {m:ℕ} {G:M→ Space}
    {H: ∀ p:M,CT p}
    (hC:0≤ C) (hb:A.zcZ t m C G H):
    A.zue t m G H≤ C:=by
  exact csInf_le ⟨0,fun _ h=>h.1⟩ ⟨hC,hb⟩
omit [CompactSpace M] in
lemma zEC {t:ℝ} {m:ℕ} {G:M→ Space}
    {H: ∀ p:M,CT p}
    (hex: ∃ C:ℝ,0≤ C∧A.zcZ t m C G H):
    A.zcZ t m (A.zue t m G H) G H:=by
  constructor
  · intro i j hj x
    exact le_csInf hex (fun C hC=>hC.2.1 i j hj x)
  · intro i j hj x hx
    exact le_csInf hex (fun C hC=>hC.2.2 i j hj x hx)
omit [CompactSpace M] in
lemma XpD {t C:ℝ} {m:ℕ} {G:M→ Space}
    {H: ∀ p:M,CT p}
    (hex: ∃ D:ℝ,0≤ D∧A.zcZ t m D G H) (hC:0≤ C):
    A.zue t m G H≤ C↔A.zcZ t m C G H:=by
  exact ⟨fun h=>A.zLG (A.zEC hex) h,
    A.zLI hC⟩
omit [CompactSpace M] in
lemma XpE {t:ℝ} {m r:ℕ} {G:M→ Space}
    {H: ∀ p:M,CT p}
    (hex: ∃ C:ℝ,0≤ C∧A.zcZ t m C G H) (hr:r≤ m):
    A.zue t r G H≤ A.zue t m G H:=
  A.zLI (A.zED hex)
    (A.zLH (A.zEC hex) hr)
lemma Zwv {t:ℝ} (ht:0≤ t) (ht1:t≤ 1) (m:ℕ)
    {G:M→ Space} {H: ∀ p:M,CT p}
    (hG:ContMDiff pM sM ∞ G)
    (hH:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (H p))):
    ∃ C:ℝ,0≤ C∧A.zcZ t m C G H:=by
  obtain ⟨CG,hCG,hGb⟩:=A.zp7 2 m hG
  obtain ⟨CH,hCH,hHb⟩:=A.zlW A.zap A.zb1 m hH
  refine ⟨CG+CH,add_nonneg hCG hCH,?_,?_⟩
  · intro i j hj x
    have hh:=hGb i j hj x
    simp only [one_pow,one_mul] at hh
    calc
      _≤ 1*‖iteratedFDeriv ℝ j (localize (i:M) (A.weight i) G) x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht1) (norm_nonneg _)
      _≤ CG+CH:=by simpa only [one_mul] using hh.trans (le_add_of_nonneg_right hCH)
  · intro i
    exact ((hHb i).zdg ht ht1).mono_const (le_add_of_nonneg_left hCG)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZQW {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    ∃ P:ℝ,0≤ P∧ ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      ∀ b:ℝ,A.WB 1 2 b (G-F)→
      ∀ t:ℝ,A.za1 2 0 t (P+b) G:=by
  obtain ⟨P,hP,hbase⟩:=A.zp7 2 0 hF
  have hbase':A.WB 1 2 P F:=by
    intro i j hj x _
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hbase i j (by omega) x
  refine ⟨P,hP,?_⟩
  intro G hG b hnear t
  have hsum:=A.zhE (hG.sub hF) hF zero_le_one hnear hbase'
  change A.WB 1 2 (b+P) ((G-F)+F) at hsum
  have he:(G-F)+F=G:=by abel
  rw [he] at hsum
  intro i j hj x
  have hj2:j≤ 2:=by omega
  have hh:=hsum i j hj2 x (mem_univ x)
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,
    Nat.sub_eq_zero_of_le hj2,pow_zero,add_comm] using hh
end SmoothingAtlas
end SR.FS
end
section
namespace SR.zbr
lemma ZvQ {t P P₀ Pm B C L B₀:ℝ} {k:ℕ}
    (ht:0 < t) (ht1:t≤ 1) (hk:10≤ k)
    (hPm:0≤ Pm) (hB:0≤ B) (hC:0≤ C) (hL:0≤ L) (hB₀:0≤ B₀):
    P+P₀+t^(6/5:ℝ)*Pm+(t^(6/5:ℝ)/t)*C+
      (B*(t^(k:ℝ)*t^(6/5:ℝ)))/(t^(6/5:ℝ))^2+
      L*(1+B₀+C)*t^(1/5:ℝ)≤
    P+P₀+(Pm+B+L*(1+B₀)+1+L)*t^(1/5:ℝ)*(1+C):=by
  have hk':(10:ℝ)≤ k:=by exact_mod_cast hk
  have hτ:t^(6/5:ℝ)≤ t^(1/5:ℝ):=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have hratio:t^(6/5:ℝ)/t=t^(1/5:ℝ):=by
    conv_lhs=>rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_sub ht]
    norm_num
  have hquotient:(t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^2=
      t^((k:ℝ)-(6/5:ℝ)):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,zGx ht]
    congr 1
    ring
  have hquotient_le:(t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^2≤ t^(1/5:ℝ):=by
    rw [hquotient]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hterm:(B*(t^(k:ℝ)*t^(6/5:ℝ)))/(t^(6/5:ℝ))^2≤ B*t^(1/5:ℝ):=by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hquotient_le hB
  calc
    _≤ P+P₀+t^(1/5:ℝ)*Pm+t^(1/5:ℝ)*C+B*t^(1/5:ℝ)+
        L*(1+B₀+C)*t^(1/5:ℝ):=by
      rw [hratio]
      gcongr
    _=P+P₀+(Pm+C+B+L*(1+B₀+C))*t^(1/5:ℝ):=by ring
    _≤ _:=by
      apply add_le_add le_rfl
      rw [mul_assoc _ _ (1+C),mul_comm (t^(1/5:ℝ)) (1+C),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
      nlinarith [mul_nonneg hPm hC,mul_nonneg hB hC,
        mul_nonneg (mul_nonneg hL hB₀) hC]
end SR.zbr
end
section
namespace SR.zbr
lemma zWo {t:ℝ} (ht:0 < t) (k:ℕ):
    0 < t^((6/5:ℝ)*((k:ℝ)+1))∧0 < t^(k:ℝ)∧
      0 < t^(6/5:ℝ)∧0 < t^(11/10:ℝ):=
  ⟨Real.rpow_pos_of_pos ht _,Real.rpow_pos_of_pos ht _,
    Real.rpow_pos_of_pos ht _,Real.rpow_pos_of_pos ht _⟩
lemma zKQ {t:ℝ} (ht:0 < t) (ht1:t≤ 1) {k:ℕ} (hk:10≤ k):
    t^((6/5:ℝ)*((k:ℝ)+1))≤ t^(k:ℝ)∧
      t^(k:ℝ)≤ t^(6/5:ℝ)∧t^(6/5:ℝ)≤ t^(11/10:ℝ)∧
      t^(11/10:ℝ)≤ t:=by
  have hk':(10:ℝ)≤ k:=by exact_mod_cast hk
  refine ⟨Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith),
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith),
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num),?_⟩
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (show (1:ℝ)≤ 11/10 by norm_num)
lemma XtB {t:ℝ} (ht:0 < t) (k:ℕ):
    t^((6/5:ℝ)*((k:ℝ)+1))=(t^(6/5:ℝ))^(k+1):=by
  rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
  simp only [Nat.cast_add,Nat.cast_one]
lemma ZZT (t:ℝ) (k:ℕ):t^(k:ℝ)=t^k:=
  Real.rpow_natCast t k
end SR.zbr
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM WE zae
lemma ZXV {n:ℕ} {U:Set Base}
    (hU:IsOpen U) {X Y:RField n} {s C D:ℝ} {m:ℕ}
    (hs:0 < s) (hC:0≤ C) (hD:0≤ D)
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hbX: ∀ v:Base,‖v‖ ≤ 1→ WB U s m C (zaa v X))
    (hbY: ∀ v:Base,‖v‖ ≤ 1→ WB U s m D (zaa v Y)):
    WB U s m (2*(n:ℝ)*(2^m*C*D)) (zbA X Y):=by
  have hdot (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):=
    (hbX v hv).znS hU.uniqueDiffOn hs.le hC hD
      (zeN hU hX v) (zeN hU hY w) (hbY w hw)
  apply WB.pi hU.uniqueDiffOn hs (by positivity)
  · exact contDiffOn_pi.mp (zgJ hU hX hY)
  · intro i
    have hh:=(hdot _ _ (zsr i) (zss i)).add hU.uniqueDiffOn hs.le
      (ztG (zeN hU hX _) (zeN hU hY _))
      (ztG (zeN hU hX _) (zeN hU hY _))
      (hdot _ _ (zss i) (zsr i))
    simp only [Fintype.card_fin] at hh
    have he:(n:ℝ)*(2^m*C*D)+(n:ℝ)*(2^m*C*D)=2*(n:ℝ)*(2^m*C*D):=by ring
    rw [he] at hh
    simpa only [zme,zgR] using hh
end SR.RM
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae WE
local instance XD1:NormedAddCommGroup TF:=inferInstance
local instance XD2:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XDZ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XD0: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XD3 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XD4 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zz8 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (τ a b:ℝ),0 < τ→ τ≤ 1→ 0≤ a→ 0≤ b→
      ∀ (U V:M→ Space),ContMDiff pM sM ∞ U→
      ContMDiff pM sM ∞ V→
      A.za1 1 m τ a U→ A.WB τ (m+1) b V→
      A.TW τ m (D*(a*b/τ)) (zbN U V):=by
  classical
  choose E hE he using fun i:A.centers=>A.zpx (V:=Space) i 1 m
  choose E' hE' he' using fun i:A.centers=>A.ziW (V:=Space) i (m+1)
  choose Q hQ hq using fun i:A.centers=>A.zAU i m
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  let C:=fun i:A.centers=>L*E i
  let C':=fun i:A.centers=>L*E' i
  let B:=fun i:A.centers=>8*2^m*C i*C' i
  let K:=fun i:A.centers=>2^m*Q i*B i
  have hC (i):0≤ C i:=mul_nonneg (norm_nonneg _) (hE i)
  have hC' (i):0≤ C' i:=mul_nonneg (norm_nonneg _) (hE' i)
  have hB (i):0≤ B i:=by
    have hc:=hC i
    have hc':=hC' i
    dsimp [B]
    positivity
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
      WE.WB univ τ (m+1) (C' i*c) (sC ∘ A.zab i X):=by
    have hh:=(he' i X τ c hτ hτ1 hc hX hx).linear uniqueDiffOn_univ hτ.le
      (A.zbl i hX).contDiffOn sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C',L]
    all_goals ring
  have hreadU (i:A.centers) (v:SM.Base) (hv:‖v‖ ≤ 1):
      WE.WB univ τ m (C i*a)
        (SM.zaa v (sC ∘ A.zab i U)):=by
    apply zFP
      (sC.contDiff.comp (A.zbl i hU)) hτ (mul_nonneg (hC i) ha)
      (v:=v) (hv:=hv)
    intro j hj
    have hh:=(he i U τ a hτ hτ1 ha hU hbU j (by omega)).linear
      uniqueDiffOn_univ (by norm_num:(0:ℝ)≤ 1)
      (A.zbl i hU).contDiffOn sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T:=fun i=>RM.zbA
    (sC ∘ A.zab i U) (sC ∘ A.zab i V)
  have hT (i):ContDiff ℝ ∞ (T i):=contDiffOn_univ.mp
    (RM.zgJ isOpen_univ
      (sC.contDiff.comp (A.zbl i hU)).contDiffOn
      (sC.contDiff.comp (A.zbl i hV)).contDiffOn)
  have hbT (i):WE.WB univ τ m (B i*(a*b/τ)) (T i):=by
    have hc':=hC' i
    have hreadV (v:SM.Base) (hv:‖v‖ ≤ 1):
        WE.WB univ τ m (C' i*b/τ)
          (SM.zaa v (sC ∘ A.zab i V)):=by
      exact ((hread V hV b hb hbV i).directional isOpen_univ hτ
        (sC.contDiff.comp (A.zbl i hV)).contDiffOn v).mono_const
        (mul_le_of_le_one_left (by positivity) hv)
    have hh:=RM.ZXV isOpen_univ hτ
      (mul_nonneg (hC i) ha) (by positivity:0≤ C' i*b/τ)
      (sC.contDiff.comp (A.zbl i hU)).contDiffOn
      (sC.contDiff.comp (A.zbl i hV)).contDiffOn
      (hreadU i) hreadV
    have heq:2*((4:ℕ):ℝ)*(2^m*(C i*a)*(C' i*b/τ))=B i*(a*b/τ):=by
      dsimp [B]
      field_simp
      ring
    rw [heq] at hh
    exact hh
  have hprod (i):WE.WB univ τ m
      ((∑ j,K j)*(a*b/τ)) (fun x=>(A.zaY i x)^2 • T i x):=by
    have hh:=(hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (hB i) (by positivity))
      ((A.zjy i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*(a*b/τ))=K i*(a*b/τ):=by dsimp [K]; ring
      _≤ (∑ j,K j)*(a*b/τ):=mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i)) (by positivity)
  have hout:=hd (fun i x=>(A.zaY i x)^2 • T i x) τ
    ((∑ i,K i)*(a*b/τ)) hτ hτ1 (by positivity)
    (fun i=>((A.zjy i).pow 2).smul (hT i)) hprod
  have heq:A.zba (fun i x=>(A.zaY i x)^2 • T i x)=zbN U V:=
    A.zz9 hU hV
  rw [heq] at hout
  convert hout using 1
  ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
local instance XEB:NormedAddCommGroup TF:=inferInstance
local instance XEC:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zO3 (r m:ℕ):
    ∃ D E:ℝ,0≤ D∧0≤ E∧
    ∀ (target: ∀ p:M,CT p),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (target p))→
    ∀ (F U:M→ Space),ContMDiff pM sM ∞ F→
      ContMDiff pM sM ∞ U→
    ∀ (δ δ' τ s t B C K R:ℝ),δ≠ 0→ δ'≠ 0→
      0 < τ→ τ≤ s→ s≤ t→ t≤ 1→ 0≤ B→ 0≤ C→ 0≤ K→
      A.zcZ t r B F (zbZ target δ F)→
      A.zcZ t m C F (zbZ target δ F)→
      A.WB τ (m+1) K U→
      A.TW τ m R
        (zlt target
          (A.zdD r s (zbZ target δ F)) δ δ' (A.smooth r s F) U)→
      A.TW τ m
        ((δ'^2)⁻¹ *
          ((δ^2 + E*K/τ) * (D*ze3 r*(B*(s/t)^r+C*(τ/t)^r)) + R))
        (zbZ target δ' (F+U)-target):=by
  obtain ⟨D,hD,hd⟩:=A.zUQ r m
  obtain ⟨E,hE,he⟩:=A.Zz8 m
  refine ⟨D,E,hD,hE,?_⟩
  intro target ht F U hF hU δ δ' τ s t B C K R hδ hδ' hτ hτs hst ht1 hB hC hK hb hc hu hr
  have hs:0 < s:=hτ.trans_le hτs
  have htpos:0 < t:=hs.trans_le hst
  have hτ1:τ≤ 1:=hτs.trans (hst.trans ht1)
  have hH:=A.zo9 ht δ hF
  have hG:=A.zol r hs hF
  have hHs:=A.zBO r hs hH
  let T:=D*ze3 r*(B*(s/t)^r+C*(τ/t)^r)
  have hT:0≤ T:=by
    dsimp [T]
    exact mul_nonneg (mul_nonneg hD (ziz r)) (by positivity)
  have htail:=hd F (zbZ target δ F) s t τ B C
    hτ hτs hst ht1 hB hC hF hH hb hc
  have hcross:=he τ T K hτ hτ1 hT hK (F-A.smooth r s F) U
    (hF.sub hG) hU (A.ZQO htail.1 hτ.le hτ1 (by omega) (by omega)) hu
  have hout:=A.Zz4 ht hHs hδ hδ' hτ.le m
    hF hG hU htail.2 hr hcross
  convert hout using 1
  dsimp [T]
  ring
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma za1.ZQX {q m:ℕ} {t τ A C:ℝ} {f:Base→ V}
    (hb:za1 q 0 t A f) (hc:za1 q m t C f)
    (ht:0 < t) (hτ:0≤ τ) (hτt:τ≤ t) (hA:0≤ A) (hC:0≤ C):
    za1 q m τ (A + (τ / t) * C) f:=by
  intro j hj x
  by_cases hjq:j≤ q
  · have h:=hb j (by omega) x
    simp only [Nat.sub_eq_zero_of_le hjq,pow_zero,one_mul] at h ⊢
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hτ ht.le) hC))
  · have hp:(τ / t) ^ (j - q)≤ τ / t:=by
      simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hτ ht.le)
        ((div_le_one ht).mpr hτt) (show 1≤ j - q by omega)
    calc
      _≤ τ ^ (j - q) * (C / t ^ (j - q)):=
        mul_le_mul_of_nonneg_left (hc.zgn ht hj x) (pow_nonneg hτ _)
      _=(τ / t) ^ (j - q) * C:=by rw [div_pow]; ring
      _≤ (τ / t) * C:=mul_le_mul_of_nonneg_right hp hC
      _≤ _:=le_add_of_nonneg_left hA
lemma za1.add {q m:ℕ} {s A B:ℝ} {f g:Base→ V}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (hs:0≤ s)
    (hb:za1 q m s A f) (hc:za1 q m s B g):
    za1 q m s (A + B) (f + g):=by
  intro j hj x
  rw [iteratedFDeriv_add_apply (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  calc
    _≤ s ^ (j - q) * (‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hs _)
    _=s ^ (j - q) * ‖iteratedFDeriv ℝ j f x‖ +
        s ^ (j - q) * ‖iteratedFDeriv ℝ j g x‖ :=by ring
    _≤ _:=add_le_add (hb j hj x) (hc j hj x)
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
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZfF {q m:ℕ} {t τ P C:ℝ} {f:M→ V}
    (hb:A.za1 q 0 t P f) (hc:A.za1 q m t C f)
    (ht:0 < t) (hτ:0≤ τ) (hτt:τ≤ t) (hP:0≤ P) (hC:0≤ C):
    A.za1 q m τ (P + (τ / t) * C) f:=
  fun i=>(hb i).ZQX (hc i) ht hτ hτt hP hC
lemma zxK {q m:ℕ} {t τ P C D:ℝ} {f u:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f)
    (hu:ContMDiff pM 𝓘(ℝ,V) ∞ u)
    (hb:A.za1 q 0 t P f) (hc:A.za1 q m t C f)
    (hd:A.za1 q m τ D u)
    (ht:0 < t) (hτ:0≤ τ) (hτt:τ≤ t) (hP:0≤ P) (hC:0≤ C):
    A.za1 q m τ (P + (τ / t) * C + D) (f + u):=by
  have hsh:=A.ZfF hb hc ht hτ hτt hP hC
  intro i
  rw [zwS]
  exact (hsh i).add
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hu) hτ (hd i)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open WE JP
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ZQP {f:Base→ V} {s C:ℝ} {q m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb:WE.WB univ s (q+m) C f):
    za1 q m s (C/s^q) f:=by
  intro j hj x
  have hh:=hb.zgn hs hj (mem_univ x)
  rw [iteratedFDerivWithin_univ] at hh
  by_cases hq:q≤ j
  · have he:s^j=s^(j-q)*s^q:=by rw [← pow_add,Nat.sub_add_cancel hq]
    calc
      _≤ s^(j-q)*(C/s^j):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _=_:=by rw [he]; field_simp
  · have hjq:j≤ q:=by omega
    simp only [Nat.sub_eq_zero_of_le hjq,pow_zero,one_mul]
    exact hh.trans (div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 hjq))
lemma ZX2 {E W:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f:E→ W} {s P C:ℝ} {m:ℕ} (hs:0≤ s) (hs1:s≤ 1) (hC:0≤ C)
    (hp:WE.WB univ 1 0 P f)
    (hc:WE.WB univ 1 m C f):
    WE.WB univ s m (P+s*C) f:=by
  intro j hj x hx
  by_cases hz:j=0
  · subst j
    have h:=hp 0 le_rfl x hx
    simp only [pow_zero,one_mul] at h ⊢
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hs hC))
  · have h:=hc j hj x hx
    simp only [one_pow,one_mul] at h
    calc
      _≤ s^j*C:=mul_le_mul_of_nonneg_left h (pow_nonneg hs _)
      _≤ s*C:=mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using pow_le_pow_of_le_one hs hs1 (show 1≤ j by omega)) hC
      _≤ P+s*C:=le_add_of_nonneg_left (by
        exact le_trans (norm_nonneg (f x)) (hp.norm_le (mem_univ x)))
local instance Xpv:NormedAddCommGroup TF:=inferInstance
local instance Xpw:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zym {F:M→ V} {s C:ℝ} {q m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb:A.WB s (q+m) C F):A.za1 q m s (C/s^q) F:=
  fun i=>ZQP hs hs1 hC (hb i)
omit [CompactSpace M] in
lemma ZhH {T: ∀ p:M,CT p} {s P C:ℝ} {m:ℕ}
    (hs:0≤ s) (hs1:s≤ 1) (hC:0≤ C)
    (hp:A.TW 1 0 P T) (hc:A.TW 1 m C T):
    A.TW s m (P+s*C) T:=
  fun i=>ZX2 hs hs1 hC (hp i) (hc i)
lemma ZFz {target: ∀ p:M,CT p}
    (htarget:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    {F U:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hU:ContMDiff pM sM ∞ U)
    {t τ P P₀ Pm C K B δ':ℝ} {m:ℕ}
    (ht:0 < t) (hτ:0 < τ) (hτt:τ≤ t) (hτ1:τ≤ 1)
    (hP:0≤ P) (hP₀:0≤ P₀) (hPm:0≤ Pm)
    (hC:0≤ C) (hK:0≤ K) (hB:0≤ B)
    (hp:A.za1 2 0 t P F) (hc:A.za1 2 m t C F)
    (hu:A.WB τ (2+m) K U)
    (ht₀:A.TW 1 0 P₀ target)
    (htm:A.TW 1 m Pm target)
    (hb:A.TW τ m B (zbZ target δ' (F+U)-target)):
    A.zcZ τ m (P+P₀+τ*Pm+(τ/t)*C+K/τ^2+B)
      (F+U) (zbZ target δ' (F+U)):=by
  have hmap:=A.zxK hF hU hp hc
    (A.zym hτ hτ1 hK hu) ht hτ.le hτt hP hC
  have htargetBound:=A.ZhH hτ.le hτ1 hPm ht₀ htm
  have hdiff:=(A.zo9 htarget δ' (hF.add hU)).sub_section htarget
  have htensor:=A.zia htarget hdiff hτ.le htargetBound hb
  have he:target+(zbZ target δ' (F+U)-target)=
      zbZ target δ' (F+U):=by abel
  rw [he] at htensor
  constructor
  · intro i j hj x
    exact (hmap i j hj x).trans (by
      have hq:0≤ τ*Pm:=mul_nonneg hτ.le hPm
      linarith)
  · intro i
    exact (htensor i).mono_const (by
      have hq:0≤ (τ/t)*C:=mul_nonneg (div_nonneg hτ.le ht.le) hC
      have hk:0≤ K/τ^2:=div_nonneg hK (sq_nonneg τ)
      linarith)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
local instance Xh4:NormedAddCommGroup TF:=inferInstance
local instance Xh5:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zWn {g:SmoothMetric M} {G U:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (hU:ContMDiff pM sM ∞ U)
    {t P P₀ Pm B C L B₀ δ':ℝ} {k m:ℕ}
    (ht:0 < t) (ht1:t≤ 1) (hk:10≤ k)
    (hP:0≤ P) (hP₀:0≤ P₀) (hPm:0≤ Pm)
    (hB:0≤ B) (hC:0≤ C) (hL:0≤ L) (hB₀:0≤ B₀)
    (hp:A.za1 2 0 t P G)
    (hc:A.za1 2 m t C G)
    (hu:A.WB (t^(6/5:ℝ)) (2+m) (B*(t^(k:ℝ)*t^(6/5:ℝ))) U)
    (ht₀:A.TW 1 0 P₀ g.inner)
    (htm:A.TW 1 m Pm g.inner)
    (he:A.TW (t^(6/5:ℝ)) m (L*(1+B₀+C)*t^(1/5:ℝ))
      (zbZ g.inner δ' (G+U)-g.inner)):
    A.zcZ (t^(6/5:ℝ)) m
      (P+P₀+(Pm+B+L*(1+B₀)+1+L)*t^(1/5:ℝ)*(1+C))
      (G+U) (zbZ g.inner δ' (G+U)):=by
  have hτ:0 < t^(6/5:ℝ):=Real.rpow_pos_of_pos ht _
  obtain ⟨_,_,hτs,hst⟩:=zbr.zKQ ht ht1 hk
  have hτt:=hτs.trans hst
  have hh:=A.ZFz g.contMDiff hG hU ht hτ hτt (hτt.trans ht1)
    hP hP₀ hPm hC (mul_nonneg hB (mul_nonneg (Real.rpow_nonneg ht.le _) hτ.le))
    (mul_nonneg (mul_nonneg hL (by linarith)) (Real.rpow_nonneg ht.le _))
    hp hc hu ht₀ htm he
  have hsize:=zbr.ZvQ ht ht1 hk hPm hB hC hL hB₀
    (P:=P) (P₀:=P₀)
  constructor
  · intro i j hj x
    exact (hh.1 i j hj x).trans hsize
  · intro i
    exact (hh.2 i).mono_const hsize
end SmoothingAtlas
end SR.FS
end
section
namespace SR.zbr
lemma ZGF {t k B C P Q R:ℝ}
    (ht:0 < t) (ht1:t≤ 1) (hk:10≤ k)
    (hB:0≤ B) (hC:0≤ C) (hP:0≤ P) (hQ:0≤ Q) (hR:0≤ R):
    P * (B * t ^ ((18 * k + 8) / 5) + C * t ^ ((38 * k + 28) / 5)) +
      Q * (t ^ ((13 * k + 8) / 5) + t ^ ((3 * k - 18) / 5)) +
      R * (B * t ^ ((13 * k + 8) / 5) + C * t ^ ((33 * k + 28) / 5))≤
      (P + 2 * Q + R) * (1 + B + C) * t ^ (1 / 5:ℝ):=by
  obtain ⟨h1,h2,h3,h4,_,h6⟩:=Zvc hk
  have b1:=Real.rpow_le_rpow_of_exponent_ge ht ht1 h1
  have b2:=Real.rpow_le_rpow_of_exponent_ge ht ht1 h2
  have b3:=Real.rpow_le_rpow_of_exponent_ge ht ht1 h3
  have b4:=Real.rpow_le_rpow_of_exponent_ge ht ht1 h4
  have b6:=Real.rpow_le_rpow_of_exponent_ge ht ht1 h6
  calc
    _≤ P * (B * t ^ (1 / 5:ℝ) + C * t ^ (1 / 5:ℝ)) +
        Q * (t ^ (1 / 5:ℝ) + t ^ (1 / 5:ℝ)) +
        R * (B * t ^ (1 / 5:ℝ) + C * t ^ (1 / 5:ℝ)):=by gcongr
    _=(P * (B + C) + 2 * Q + R * (B + C)) * t ^ (1 / 5:ℝ):=by ring
    _≤ _:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
      nlinarith [mul_nonneg hQ hB,mul_nonneg hQ hC]
end SR.zbr
end
section
namespace SR.zbr
lemma ZGL {t k B C D E U T:ℝ}
    (ht:0 < t) (ht1:t≤ 1) (hk:10≤ k)
    (hB:0≤ B) (hC:0≤ C) (hD:0≤ D)
    (hE:0≤ E) (hU:0≤ U) (hT:0≤ T):
    ((t ^ ((6/5:ℝ)*(k+1))) ^ (2:ℕ))⁻¹ *
      (((t^k)^(2:ℕ) + E*U*t^k) * D *
        (B*(t^(11/10:ℝ)/t)^(40*(k+1)) + C*(t^(6/5:ℝ)/t)^(40*(k+1))) +
        T*(t^k*(t^(6/5:ℝ)/t^(11/10:ℝ))^(40*(k+1)) + (t^k)^(3:ℕ)/t^(6/5:ℝ)))≤
      (D+E*U*D+2*T)*(1+B+C)*t^(1/5:ℝ):=by
  have he:((t ^ ((6/5:ℝ)*(k+1))) ^ (2:ℕ))⁻¹ *
      (((t^k)^(2:ℕ) + E*U*t^k) * D *
        (B*(t^(11/10:ℝ)/t)^(40*(k+1)) + C*(t^(6/5:ℝ)/t)^(40*(k+1))) +
        T*(t^k*(t^(6/5:ℝ)/t^(11/10:ℝ))^(40*(k+1)) + (t^k)^(3:ℕ)/t^(6/5:ℝ)))=
      D * (B * (((t^k)^(2:ℕ)*(t^(11/10:ℝ)/t)^(40*(k+1))) /
          (t^((6/5:ℝ)*(k+1)))^(2:ℕ)) +
        C * (((t^k)^(2:ℕ)*(t^(6/5:ℝ)/t)^(40*(k+1))) /
          (t^((6/5:ℝ)*(k+1)))^(2:ℕ))) +
      T * ((t^k*(t^(6/5:ℝ)/t^(11/10:ℝ))^(40*(k+1))) /
          (t^((6/5:ℝ)*(k+1)))^(2:ℕ) +
        ((t^k)^(3:ℕ)/t^(6/5:ℝ)) /(t^((6/5:ℝ)*(k+1)))^(2:ℕ)) +
      (E*U*D) * (B * ((t^k*(t^(11/10:ℝ)/t)^(40*(k+1))) /
          (t^((6/5:ℝ)*(k+1)))^(2:ℕ)) +
        C * ((t^k*(t^(6/5:ℝ)/t)^(40*(k+1))) /
          (t^((6/5:ℝ)*(k+1)))^(2:ℕ))):=by ring
  rw [he,(Za8 ht k).1,(Za8 ht k).2,
    ZGG ht k,ZGC ht k,
    (Za7 ht k).1,(Za7 ht k).2]
  calc
    _≤ (D+2*T+E*U*D)*(1+B+C)*t^(1/5:ℝ):=
      ZGF ht ht1 hk hB hC hD hT (mul_nonneg (mul_nonneg hE hU) hD)
    _=_:=by ring
lemma ZGM {t B C D E U T:ℝ} {k:ℕ}
    (ht:0 < t) (ht1:t≤ 1) (hk:10≤ k)
    (hB:0≤ B) (hC:0≤ C) (hD:0≤ D)
    (hE:0≤ E) (hU:0≤ U) (hT:0≤ T):
    ((t ^ ((6/5:ℝ)*((k:ℝ)+1))) ^ (2:ℕ))⁻¹ *
      (((t^(k:ℝ))^(2:ℕ) + E*U*t^(k:ℝ)) * D *
        (B*(t^(11/10:ℝ)/t)^(40*(k+1)) + C*(t^(6/5:ℝ)/t)^(40*(k+1))) +
        T*(t^(k:ℝ)*(t^(6/5:ℝ)/t^(11/10:ℝ))^(40*(k+1)) +
          (t^(k:ℝ))^(3:ℕ)/t^(6/5:ℝ)))≤
      (D+E*U*D+2*T)*(1+B+C)*t^(1/5:ℝ):=by
  have hk':(10:ℝ)≤ k:=by exact_mod_cast hk
  have h:=ZGL ht ht1 hk' hB hC hD hE hU hT
  simpa only [← Real.rpow_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using h
lemma Zbb {t B C D E U T:ℝ} {k:ℕ}
    (ht:0 < t) (ht1:t≤ 1) (hk:10≤ k)
    (hB:0≤ B) (hC:0≤ C) (hD:0≤ D)
    (hE:0≤ E) (hU:0≤ U) (hT:0≤ T):
    ((t ^ ((6/5:ℝ)*((k:ℝ)+1))) ^ (2:ℕ))⁻¹ *
      (((t^(k:ℝ))^(2:ℕ) + E*U*t^(k:ℝ)) * D *
        (B*(t^(11/10:ℝ)/t)^(40*(k+1)) + C*(t^(6/5:ℝ)/t)^(40*(k+1))) +
        T*(t^(k:ℝ)*(t^(6/5:ℝ)/t^(11/10:ℝ))^(40*(k+1)+1) +
          (t^(k:ℝ))^(3:ℕ)/t^(6/5:ℝ)))≤
      (D+E*U*D+2*T)*(1+B+C)*t^(1/5:ℝ):=by
  have hs:0 < t^(11/10:ℝ):=Real.rpow_pos_of_pos ht _
  have hratio:0≤ t^(6/5:ℝ)/t^(11/10:ℝ):=
    div_nonneg (Real.rpow_nonneg ht.le _) hs.le
  have hratio1:t^(6/5:ℝ)/t^(11/10:ℝ)≤ 1:=by
    apply (div_le_one hs).mpr
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have hp:=pow_le_pow_of_le_one hratio hratio1 (Nat.le_succ (40*(k+1)))
  calc
    _≤ ((t ^ ((6/5:ℝ)*((k:ℝ)+1))) ^ (2:ℕ))⁻¹ *
        (((t^(k:ℝ))^(2:ℕ) + E*U*t^(k:ℝ)) * D *
          (B*(t^(11/10:ℝ)/t)^(40*(k+1)) + C*(t^(6/5:ℝ)/t)^(40*(k+1))) +
          T*(t^(k:ℝ)*(t^(6/5:ℝ)/t^(11/10:ℝ))^(40*(k+1)) +
            (t^(k:ℝ))^(3:ℕ)/t^(6/5:ℝ))):=by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hT
      exact add_le_add (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg ht.le _)) le_rfl
    _≤ _:=ZGM ht ht1 hk hB hC hD hE hU hT
end SR.zbr
end
section
namespace SR.zbr
open RM
lemma zNC (n:ℕ) (c b C B:ℝ→ ℝ)
    (hC:zar C) (hB:zar B)
    (hc: ∀ x,1≤ x→ 0≤ c x) (hb: ∀ x,1≤ x→ 0 < b x)
    (hcC: ∀ x,1≤ x→ c x≤ C x)
    (hbB: ∀ x,1≤ x→ (b x)⁻¹≤ B x):
    zar (fun x=>(zlq n (c x) (b x))⁻¹):=by
  apply zar.of_le
    (((za4 zero_le_one).add
      ((hC.add (za4 zero_le_one)).mul hB)).pow n)
  · intro x hx
    apply inv_nonneg.mpr
    unfold zlq
    exact pow_nonneg (le_min zero_le_one (div_nonneg (hb x hx).le (by linarith [hc x hx]))) _
  · intro x hx
    exact ZKX (hc x hx) (hb x hx) (hcC x hx) (hbB x hx)
end SR.zbr
end
section
open scoped BigOperators
namespace SR.zbr
public def znX (k:ℕ) (D B K:ℝ) (C:ℕ→ ℝ):ℝ:=
  2+D*B+K+∑ m∈ Finset.range (k/2+1),|C m|
public def zwz (k:ℕ) (ρ a η D B K:ℝ) (C:ℕ→ ℝ):ℝ:=
  zlq 10 (znX k D B K C) (min η (min (ρ/4) (a/8)))
lemma zXq (k:ℕ) (hk:10≤ k)
    (ρ a η D B K:ℝ) (hρ:0 < ρ) (ha:0 < a) (hη:0 < η)
    (hD:0≤ D) (hB:0≤ B) (hK:0≤ K) (C:ℕ→ ℝ):
    0 < zwz k ρ a η D B K C∧
    zwz k ρ a η D B K C≤ 1∧
    ∀ t:ℝ,0 < t→ t < zwz k ρ a η D B K C→
    ∀ j:ℕ,k≤ j→ j≤ k+1→
      t^(6/5:ℝ)/t^(11/10:ℝ)≤ η∧
      D*B*(t^(11/10:ℝ)/t)^(40*(k+1))≤ min (ρ/4) (a/8)∧
      (t^((6/5:ℝ)*(j:ℝ))/t^(k:ℝ))^(2:ℕ)*K≤ a/8∧
      (∀ m≤ k/2,C m*(t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^m≤ ρ*t)∧
      t^((6/5:ℝ)*(j:ℝ))≤ t^(k:ℝ)∧
      t^((6/5:ℝ)*((k:ℝ)+1))≤ t^((6/5:ℝ)*(j:ℝ)):=by
  let M:=1+∑ m∈ Finset.range (k/2+1),|C m|
  let S:=znX k D B K C
  let b:=min η (min (ρ/4) (a/8))
  have hsum:0≤ ∑ m∈ Finset.range (k/2+1),|C m| :=
    Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hDB:=mul_nonneg hD hB
  have hS:0≤ S:=by dsimp [S,znX]; linarith
  have hS1:1≤ S:=by dsimp [S,znX]; linarith
  have hSDB:D*B≤ S:=by dsimp [S,znX]; linarith
  have hSK:K≤ S:=by dsimp [S,znX]; linarith
  have hSM:M≤ S:=by dsimp [S,znX,M]; linarith
  have hb:0 < b:=lt_min hη (lt_min (by positivity) (by positivity))
  have hε:=zFO (n:=10) (by decide) hS hb
    (show ((10:ℕ):ℝ)⁻¹≤ (1/10:ℝ) by norm_num)
  refine ⟨hε.1,hε.2.1,?_⟩
  intro t ht htε j hkj hjk
  have ht1:t≤ 1:=htε.le.trans hε.2.1
  have hk':(10:ℝ)≤ k:=by exact_mod_cast hk
  have hkj':(k:ℝ)≤ j:=by exact_mod_cast hkj
  have hjk':(j:ℝ)≤ (k:ℝ)+1:=by exact_mod_cast hjk
  have hbound (c p:ℝ) (hc:c≤ S) (hp:(1/10:ℝ)≤ p):c*t^p≤ b:=by
    have hh:=(zFO (n:=10) (by decide) hS hb
      (show ((10:ℕ):ℝ)⁻¹≤ p by norm_num; exact hp)).2.2 t ht htε
    exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)).trans hh.le
  have hr:t^(6/5:ℝ)/t^(11/10:ℝ)=t^(1/10:ℝ):=by
    rw [← Real.rpow_sub ht]
    norm_num
  have hs:t^(11/10:ℝ)/t=t^(1/10:ℝ):=by
    conv_lhs=>rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_sub ht]
    norm_num
  have hpow:(t^(11/10:ℝ)/t)^(40*(k+1))=t^(4*((k:ℝ)+1)):=by
    rw [hs,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  have hδ:(t^((6/5:ℝ)*(j:ℝ))/t^(k:ℝ))^(2:ℕ)=
      t^((12/5:ℝ)*(j:ℝ)-2*(k:ℝ)):=by
    rw [← Real.rpow_sub ht,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hr]
    have hh:=hbound 1 (1/10) hS1 le_rfl
    simpa only [one_mul] using hh.trans (min_le_left _ _)
  · rw [hpow]
    exact (hbound (D*B) _ hSDB (by linarith)).trans (min_le_right _ _)
  · rw [hδ,mul_comm]
    exact (hbound K _ hSK (by linarith)).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  · intro m hm
    have hCM:C m≤ M:=by
      have hh:=Finset.single_le_sum (fun j (_:j∈ Finset.range (k/2+1))=>abs_nonneg (C j))
        (Finset.mem_range.mpr (by omega:m < k/2+1))
      have hc:=le_abs_self (C m)
      dsimp [M]
      linarith
    let e:ℝ:=(k:ℝ)+(1/5:ℝ)-(6/5:ℝ)*(m:ℝ)
    have hmk:2*m≤ k:=by omega
    have hmk':(2:ℝ)*(m:ℝ)≤ (k:ℝ):=by exact_mod_cast hmk
    have he:(1/10:ℝ)≤ e:=by dsimp [e]; linarith
    have heρ:C m*t^e≤ ρ:=(hbound (C m) e (hCM.trans hSM) he).trans (by
      have hbρ:b≤ ρ/4:=(min_le_right _ _).trans (min_le_left _ _)
      linarith)
    have hratio:(t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^m=t^e*t:=by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,zGx ht]
      conv_rhs=>rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]
      congr 1
      dsimp [e]
      ring
    calc
      _=C m*((t^(k:ℝ)*t^(6/5:ℝ))/(t^(6/5:ℝ))^m):=by ring
      _=(C m*t^e)*t:=by rw [hratio]; ring
      _≤ ρ*t:=mul_le_mul_of_nonneg_right heρ ht.le
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
end SR.zbr
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open WE
local instance XoR:NormedAddCommGroup TF:=inferInstance
local instance XoS:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XoP: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XoQ: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XoT (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XoU (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZSa (r:ℕ):
    ∃ D:ℝ,0≤ D∧
      ∀ (G:M→ Space) (H: ∀ x:M,CT x) (B t s:ℝ),
        0≤ B→ 0 < s→ s≤ t→ t≤ 1→
        ContMDiff pM sM ∞ G→
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (H x))→
        A.zcZ t r B G H→
        A.WB 1 2 (D*B*(s/t)^r) (G - A.smooth r s G)∧
        ∀ x,‖A.zaC H x - A.zaC (A.zdD r s H) x‖ ≤ D*B*(s/t)^r:=by
  obtain ⟨D,hD,htail⟩:=A.zUQ r 0
  refine ⟨2*D*ze3 r,mul_nonneg (mul_nonneg (by norm_num) hD) (ziz r),?_⟩
  intro G H B t s hB hs hst ht1 hG hH hinput
  have ht:0 < t:=hs.trans_le hst
  have hzero:A.zcZ t 0 B G H:=by
    constructor
    · intro i j hj x
      exact hinput.1 i j (by omega) x
    · exact fun i=>(hinput.2 i).zaH (Nat.zero_le r)
  have hb:=htail G H s t s B B hs le_rfl hst ht1 hB hB hG hH hinput hzero
  have he:D * ze3 r * (B * (s/t)^r + B * (s/t)^r)=
      (2*D*ze3 r)*B*(s/t)^r:=by ring
  rw [he] at hb
  have hC:0≤ (2*D*ze3 r)*B*(s/t)^r:=
    mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hD) (ziz r)) hB)
      (pow_nonneg (div_nonneg hs.le ht.le) r)
  constructor
  · intro i j hj x _hx
    have hh:=hb.1 i j (by omega) x
    simpa only [Nat.sub_eq_zero_of_le hj,pow_zero,one_pow,one_mul,
      iteratedFDerivWithin_univ] using hh
  · have hdiff:=hH.sub_section (A.zBO r hs hH)
    have henc:=A.zk1 hdiff hs hC hb.2
    intro x
    have hh:=henc.norm_le (mem_univ x)
    simpa only [A.zq4,Pi.sub_apply] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open WE
local instance ZZf:NormedAddCommGroup TF:=inferInstance
local instance ZZg:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZZd: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZe: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZZh (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZZi (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zO2 (r:ℕ):
    ∃ D:ℝ,0≤ D∧
      ∀ (g:SmoothMetric M) (F G:M→ Space) (H: ∀ x:M,CT x)
        (ρ a b B t s α K:ℝ),
        0 < ρ→ 0 < a→ 0≤ B→ 0 < s→ s≤ t→ t≤ 1→
        ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (H x))→
        A.zcZ t r B G H→ A.WB 1 2 b (G-F)→ b≤ ρ/4→
        (∀ x,‖A.zaC H x - A.zaC g.inner x‖ ≤ a/8)→
        D*B*(s/t)^r≤ min (ρ/4) (a/8)→
        0≤ α→ (∀ x,‖A.zaC g.inner x‖ ≤ K)→ α*K≤ a/8→
        A.WB 1 2 (ρ/2) (A.smooth r s G-F)∧
        ∀ x,‖A.zaC (A.zdD r s H - α • g.inner) x -
          A.zaC g.inner x‖ ≤ a/2:=by
  obtain ⟨D,hD,htail⟩:=A.ZSa r
  refine ⟨D,hD,?_⟩
  intro g F G H ρ a b B t s α K _hρ ha hB hs hst ht1 hF hG hH hinput
    hnear hb hHnear hsmall hα hK hαK
  obtain ⟨hmap,htensor⟩:=htail G H B t s hB hs hst ht1 hG hH hinput
  have hsmooth:=A.zol r hs hG
  have hmapneg:A.WB 1 2 (D*B*(s/t)^r) (A.smooth r s G-G):=by
    have he:A.smooth r s G-G=(-1:ℝ) • (G-A.smooth r s G):=by
      funext p
      simp only [Pi.sub_apply,Pi.smul_apply,neg_one_smul]
      abel
    rw [he]
    intro i
    rw [zuk]
    rw [neg_one_smul]
    have hnegative:=(hmap i).neg uniqueDiffOn_univ
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i)
        (hG.sub hsmooth)).contDiffOn
    exact hnegative.congr (fun _ _=>rfl)
  have hsum:=A.zhE (hsmooth.sub hG) (hG.sub hF)
    (show (0:ℝ)≤ 1 by norm_num) hmapneg hnear
  change A.WB 1 2 (D*B*(s/t)^r+b)
    ((A.smooth r s G-G)+(G-F)) at hsum
  have he:(A.smooth r s G-G) + (G-F)=A.smooth r s G-F:=by abel
  rw [he] at hsum
  refine ⟨fun i=>(hsum i).mono_const (by
    have hsmall':=hsmall.trans (min_le_left _ _)
    linarith),?_⟩
  intro x
  have htail':‖A.zaC (A.zdD r s H) x - A.zaC H x‖ ≤ a/8:=by
    rw [norm_sub_rev]
    exact (htensor x).trans (hsmall.trans (min_le_right _ _))
  have hscalar:‖α • A.zaC g.inner x‖ ≤ a/8:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left (hK x) hα).trans hαK
  rw [A.zq4,A.zHc]
  change ‖(A.zaC (A.zdD r s H) x - α • A.zaC g.inner x) -
    A.zaC g.inner x‖ ≤ _
  calc
    _=‖(A.zaC (A.zdD r s H) x - A.zaC H x) +
        (A.zaC H x - A.zaC g.inner x) - α • A.zaC g.inner x‖ :=by
      congr 1
      abel
    _≤ (‖A.zaC (A.zdD r s H) x - A.zaC H x‖ +
        ‖A.zaC H x - A.zaC g.inner x‖) + ‖α • A.zaC g.inner x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤ (a/8+a/8)+a/8:=add_le_add (add_le_add htail' (hHnear x)) hscalar
    _≤ a/2:=by linarith
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle MeasureTheory
open scoped ContDiff Manifold Topology
namespace SR.FS
open WE
local instance XER:NormedAddCommGroup TF:=inferInstance
local instance XES:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XEP: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XEQ: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XET (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XEU (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zih (r:ℕ) (B:ℝ) (hB:0≤ B):
    ∃ P C:ℕ→ ℝ,(∀ m,0≤ P m)∧(∀ m,1≤ C m)∧
      ∀ (G:M→ Space) (H: ∀ x:M,CT x) (t s:ℝ),
        0 < t→ t≤ 1→ 0 < s→ s≤ 1→
        ContMDiff pM sM ∞ G→
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (H x))→
        A.zcZ t r B G H→
        (∀ m,A.za1 2 m s (P m) (A.smooth r s G))∧
        (∀ m,A.TW s m (C m) (A.zdD r s H)):=by
  classical
  choose DG hDG hg using fun m=>A.Zgo (V:=Space) r 2 m
  choose DH hDH hh using fun m=>A.ZhJ r m
  let P:ℕ→ ℝ:=fun m=>
    DG m * ((1 + (1 + ∫ y,‖kernel 0 y‖) ^ r) + ziX r m) * B
  let C:ℕ→ ℝ:=fun m=>1 + DH m * ziX r m * B
  have hker:0≤ ∫ y,‖kernel 0 y‖ :=integral_nonneg (fun _=>norm_nonneg _)
  have hP (m:ℕ):0≤ P m:=by
    have:=hDG m
    have:=ztj r m
    dsimp [P]
    positivity
  have hC (m:ℕ):1≤ C m:=by
    have ht:=mul_nonneg (mul_nonneg (hDH m) (ztj r m)) hB
    dsimp [C]
    linarith
  refine ⟨P,C,hP,hC,?_⟩
  intro G H t s _ht _ht1 hs hs1 hG hH hinput
  have hprefix:A.za1 2 0 1 B G:=by
    intro i j hj x
    have hj2:j≤ 2:=by omega
    have hjr:j≤ 2 + r:=by omega
    have hb:=hinput.1 i j hjr x
    simpa only [Nat.sub_eq_zero_of_le hj2,pow_zero,one_mul] using hb
  refine ⟨fun m=>hg m G s B hs hs1 hB hG hprefix,?_⟩
  intro m i
  have hzero:A.TW t 0 B H:=
    fun k=>(hinput.2 k).zaH (Nat.zero_le r)
  exact ((hh m).2 H s t B hs hs1 hB hH hzero i).mono_const (by
    change DH m * ziX r m * B≤ 1 + DH m * ziX r m * B
    linarith)
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped Topology
namespace SR.zae
open SM (Base)
lemma Zoy {K Ω:Set Base} (hK:IsCompact K)
    (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω) {reference:Base→ Tensor}
    (href:ContinuousOn reference Ω) (Q:Tensor→L[ℝ] ℝ)
    (hpos: ∀ x∈ K,0 < Q (reference x)):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧IsCompact (closure U)∧closure U ⊆ Ω∧
      ∃ r ρ R:ℝ,0 < r∧0 < ρ∧0 < R∧
        ∀ x∈ closure U,ρ + ‖Q‖*r≤ Q (reference x)∧
          Q (reference x)≤ R - ‖Q‖*r:=by
  have hf:ContinuousOn (fun x=>Q (reference x)) Ω:=Q.continuous.comp_continuousOn href
  obtain ⟨a,ha,hab⟩:=hK.exists_forall_le' (hf.mono hKΩ) hpos
  let O:=Ω ∩ (fun x=>Q (reference x)) ⁻¹' Ioi (a/2)
  have hO:IsOpen O:=hf.isOpen_inter_preimage hΩ isOpen_Ioi
  have hKO:K ⊆ O:=by
    intro x hx
    exact ⟨hKΩ hx,lt_of_lt_of_le (by linarith) (hab x hx)⟩
  obtain ⟨U,hU,hKU,hUc,hUO⟩:=zax.zjM hK hO hKO
  have hUΩ:closure U ⊆ Ω:=fun x hx=>(hUO hx).1
  obtain ⟨C,hC⟩:=hUc.exists_bound_of_continuousOn (hf.mono hUΩ)
  let r:=(a/8)/(‖Q‖+1)
  have hr:0 < r:=div_pos (by linarith) (by positivity)
  have heq:(‖Q‖+1)*r=a/8:=by
    dsimp [r]
    field_simp
  have hnr:‖Q‖*r≤ a/8:=by nlinarith [norm_nonneg Q]
  refine ⟨U,hU,hKU,hUc,hUΩ,r,a/8,|C|+‖Q‖*r+1,hr,by linarith,by positivity,?_⟩
  intro x hx
  have hl:a/2 < Q (reference x):=(hUO hx).2
  have hu:Q (reference x)≤ |C| :=
    (le_abs_self _).trans ((hC x hx).trans (le_abs_self C))
  constructor <;> linarith
end SR.zae
end
section
open Set Filter TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace SR.zai
open SM RM zae
lemma ZoY {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (K:Compacts Base) (hImm: ∀ x∈ (K:Set Base),Function.Injective (fderiv ℝ F x))
    (ξ:Base) (hgood: ∀ x∈ (K:Set Base),Good (zak F x) ξ):
    ∃ Ω:Set Base,IsOpen Ω∧(K:Set Base) ⊆ Ω∧
      ∀ x∈ Ω,Function.Injective (fderiv ℝ F x)∧Good (zak F x) ξ:=by
  let Ω:Set Base:={x | NF.gramDet (zaa dx F x) (zaa dy F x)≠ 0∧
    Good (zak F x) ξ}
  have hΩ:IsOpen Ω:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hd:=(zy7 hF).continuousAt.eventually_ne hx.1
    have hg:=zua (zv4 hF x hx.1).continuousAt
      continuousAt_const hx.2
    exact hd.and hg
  refine ⟨Ω,hΩ,?_,?_⟩
  · intro x hx
    exact ⟨zfX _ (hImm x hx),hgood x hx⟩
  · intro x hx
    exact ⟨zmP _ hx.1,hx.2⟩
lemma Zpq {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (K:Compacts Base) (hImm: ∀ x∈ (K:Set Base),Function.Injective (fderiv ℝ F x))
    (ξ:Fin 3→ Base)
    (hgood: ∀ j x,x∈ (K:Set Base)→ Good (zak F x) (ξ j))
    (Q:Fin 3→ zae.Tensor→L[ℝ] ℝ) (H:Base→ zae.Tensor) (hH:Continuous H)
    (hpos: ∀ j x,x∈ (K:Set Base)→ 0 < Q j (H x)):
    ∃ r ρ R:ℝ,0 < r∧0 < ρ∧0 < R∧
      ∃ U K₁ Ω:Fin 3→ Set Base,
        (∀ j,IsOpen (U j))∧(∀ j,IsCompact (K₁ j))∧(∀ j,IsOpen (Ω j))∧
        (∀ j,(K:Set Base) ⊆ U j)∧(∀ j,U j ⊆ K₁ j)∧(∀ j,K₁ j ⊆ Ω j)∧
        (∀ j x,x∈ Ω j→ Function.Injective (fderiv ℝ F x)∧
          Good (zak F x) (ξ j))∧
        (∀ j x,x∈ K₁ j→ ρ + ‖Q j‖*r≤ Q j (H x)∧
          Q j (H x)≤ R - ‖Q j‖*r):=by
  classical
  choose Ω hΩ hKΩ hgeom using fun j=>
    ZoY hF K hImm (ξ j) (hgood j)
  choose U hU hKU hUc hUΩ a b c ha hb hc hmargin using fun j=>
    Zoy K.isCompact (hΩ j) (hKΩ j) hH.continuousOn (Q j) (hpos j)
  let r:=min (a 0) (min (a 1) (a 2))
  let ρ:=min (b 0) (min (b 1) (b 2))
  let R:= ∑ j:Fin 3,c j
  have hr:0 < r:=lt_min (ha 0) (lt_min (ha 1) (ha 2))
  have hρ:0 < ρ:=lt_min (hb 0) (lt_min (hb 1) (hb 2))
  have hra (j:Fin 3):r≤ a j:=by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hρb (j:Fin 3):ρ≤ b j:=by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hcR (j:Fin 3):c j≤ R:=
    Finset.single_le_sum (fun k _=>(hc k).le) (Finset.mem_univ j)
  have hR:0 < R:=(hc 0).trans_le (hcR 0)
  refine ⟨r,ρ,R,hr,hρ,hR,U,(fun j=>closure (U j)),Ω,
    hU,hUc,hΩ,hKU,(fun _=>subset_closure),hUΩ,hgeom,?_⟩
  intro j x hx
  have hm:=hmargin j x hx
  have hn:‖Q j‖*r≤ ‖Q j‖*a j:=
    mul_le_mul_of_nonneg_left (hra j) (norm_nonneg _)
  have hl:=hρb j
  have hu:=hcR j
  constructor <;> linarith
lemma Xeg (K:Compacts Base):
    ∃ (U₀:Set JP.Base) (K₀:Compacts JP.Base),
      IsOpen U₀∧U₀ ⊆ K₀∧
      (JP.Perturbation.zmS K:Set JP.Base) ⊆ U₀:=by
  obtain ⟨U,hU,hKU,hUc,_⟩:=zax.zjM
    (JP.Perturbation.zmS K).isCompact isOpen_univ (subset_univ _)
  exact ⟨U,⟨closure U,hUc⟩,hU,subset_closure,hKU⟩
end SR.zai
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae zai WE RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public structure Zjx (F:M→ Space) (Q:A.centers→ zaT)
    (reference:A.centers→ SM.Base→ Tensor) where
  r:ℝ
  ρ:ℝ
  R:ℝ
  r_pos:0 < r
  ρ_pos:0 < ρ
  R_pos:0 < R
  Ω:A.centers→ Fin 3→ Set SM.Base
  U:A.centers→ Fin 3→ Set SM.Base
  K:A.centers→ Fin 3→ Set SM.Base
  openΩ: ∀ i j,IsOpen (Ω i j)
  openU: ∀ i j,IsOpen (U i j)
  compactK: ∀ i j,IsCompact (K i j)
  UK: ∀ i j,U i j ⊆ K i j
  KΩ: ∀ i j,K i j ⊆ Ω i j
  support: ∀ i j,(zad (A.zan i):Set SM.Base) ⊆ U i j
  immersion: ∀ i j x,x∈ Ω i j→
    Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)
  good: ∀ i j x,x∈ Ω i j→
    Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j)
  U₀:A.centers→ Set JP.Base
  K₀:A.centers→ Compacts JP.Base
  openU₀: ∀ i,IsOpen (U₀ i)
  U₀K₀: ∀ i,U₀ i ⊆ K₀ i
  supportU₀: ∀ i,(A.zan i:Set JP.Base) ⊆ U₀ i
  margin: ∀ i j x,x∈ U i j→
    ρ + ‖(Q i).Q j‖*r≤ (Q i).Q j (reference i x)∧
      (Q i).Q j (reference i x)≤ R - ‖(Q i).Q j‖*r
lemma zKV (F:M→ Space)
    (hF:ContMDiff pM sM ∞ F) (Q:A.centers→ zaT)
    (hImm: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (reference:A.centers→ SM.Base→ Tensor)
    (href: ∀ i,Continuous (reference i))
    (hpos: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      0 < (Q i).Q j (reference i x)):Nonempty (A.Zjx F Q reference):=by
  classical
  choose r ρ R hr hρ hR U K Ω hU hK hΩ hs hUK hKΩ hg hm using fun i:A.centers=>
    Zpq
      (sC.contDiff.comp (A.zbl i hF))
      (zad (A.zan i)) (hImm i) (Q i).ξ (hgood i)
      (Q i).Q (reference i) (href i) (hpos i)
  obtain ⟨r₀,hr₀,_,hrr⟩:=zgo r hr
  obtain ⟨ρ₀,hρ₀,_,hρρ⟩:=zgo ρ hρ
  let R₀:ℝ:=1 + ∑ i:A.centers,R i
  have hR₀:0 < R₀:=by
    have hsum:0≤ ∑ i:A.centers,R i:=Finset.sum_nonneg (fun i _=>(hR i).le)
    exact add_pos_of_pos_of_nonneg zero_lt_one hsum
  have hRR (i:A.centers):R i≤ R₀:=by
    have hh:=Finset.single_le_sum (fun j _=>(hR j).le) (Finset.mem_univ i)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  choose U₀ hU₀ hKU₀ hUc₀ _ using fun i:A.centers=>
    zax.zjM (A.zan i).isCompact
      isOpen_univ (subset_univ _)
  refine ⟨{
    r:=r₀,ρ:=ρ₀,R:=R₀,r_pos:=hr₀,ρ_pos:=hρ₀,R_pos:=hR₀
    Ω:=Ω,U:=U,K:=K,openΩ:=hΩ,openU:=hU,compactK:=hK
    UK:=hUK,KΩ:=hKΩ,support:=hs
    immersion:=fun i j x hx=>(hg i j x hx).1
    good:=fun i j x hx=>(hg i j x hx).2
    U₀:=U₀,K₀:=fun i=>⟨closure (U₀ i),hUc₀ i⟩
    openU₀:=hU₀,U₀K₀:=fun _=>subset_closure,supportU₀:=hKU₀
    margin:= ?_
  }⟩
  intro i j x hx
  have hh:=hm i j x (hUK i j hx)
  have hn:=mul_le_mul_of_nonneg_left (hrr i) (norm_nonneg ((Q i).Q j))
  have hl:=hρρ i
  have hu:=hRR i
  constructor <;> linarith
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XdG:NormedAddCommGroup TF:=inferInstance
local instance XdH:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XdE: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XdF: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XdI (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XdJ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZoW
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hImm: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (hpos: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      0 < (Q i).Q j (A.zaw i reference x))
    (hgoodQ: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 (A.zej Q w) k l)) x))
    (P:ℕ→ ℝ) (hP: ∀ m,0≤ P m)
    (hPF: ∀ m,A.za1 2 m 1 (P m) F) (q:ℕ):
    ∃ r:ℝ,0 < r∧ ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (ρ₀ η₀:ℝ) (B T:ℕ→ ℝ),0 < ρ₀∧0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ τ δ:ℝ,0 < τ→ τ≤ s→ τ/s≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+X) - zaA G - δ^2 • H)):=by
  obtain ⟨d⟩:=A.zKV F hF Q hImm hgood
    (fun i=>A.zaw i reference)
    (fun i=>(A.zkg i href).continuous) hpos
  apply A.ZVZ F hF Q w hw d.Ω d.U d.K
    d.openΩ d.openU d.compactK d.UK d.KΩ d.immersion d.good d.support
    d.U₀ d.openU₀ d.K₀ d.U₀K₀ d.supportU₀ d.r_pos d.ρ_pos reference href d.margin
    ?_ hgoodQ P hP hPF q
  intro k l x hx
  apply hImm k x
  exact Set.image_mono (A.zph
    (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
    (fun a=>isClosed_tsupport (A.weight a.1)) k l) hx
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XsN:NormedAddCommGroup TF:=inferInstance
local instance XsO:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XsL: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XsM: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XsP (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XsQ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZRq (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F)
    (P:ℕ→ ℝ) (hP: ∀ m,0≤ P m)
    (hPF: ∀ m,d.A.za1 2 m 1 (P m) F) (q:ℕ):
    ∃ r:ℝ,0 < r∧ ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (ρ₀ η₀:ℝ) (B T:ℕ→ ℝ),0 < ρ₀∧0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ d.A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,d.A.za1 2 m s (P m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖d.A.zaC H x - d.A.zaC g.inner x‖ ≤ r/2)→
      (∀ m,d.A.TW s m (C m) H)→
      ∀ τ δ:ℝ,0 < τ→ τ≤ s→ τ/s≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,d.A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+X) - zaA G - δ^2 • H)):=by
  exact d.A.ZoW F hF d.Q d.w
    (fun i j=>(d.weight_pos i j).ne') d.immersion d.pure_good g.inner
    g.contMDiff d.metric_positive d.quadratic_good P hP hPF q
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XEL:NormedAddCommGroup TF:=inferInstance
local instance XEM:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XEJ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XEK: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XEN (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XEO (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZR8 (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (r q:ℕ) {B₀:ℝ} (hB₀:0≤ B₀):
    ∃ a ρ η:ℝ,0 < a∧0 < ρ∧0 < η∧η≤ 1∧
    ∃ B T:ℕ→ ℝ,(∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
    ∀ (G:M→ Space) (H: ∀ p:M,CT p),
      ContMDiff pM sM ∞ G→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (H p))→
      (∀ p v w,H p v w=H p w v)→
    ∀ t s:ℝ,0 < t→ t≤ 1→ 0 < s→ s≤ 1→
      d.A.zcZ t r B₀ G H→
    ∀ b:ℝ,0≤ b→ b < ρ→ d.A.WB 1 2 b (d.A.smooth r s G-F)→
    ∀ δ δ' τ:ℝ,0 < δ→ 0≤ δ'→ δ'≤ δ→
      0 < τ→ τ≤ s→ τ/s≤ η→ δ≤ τ→
      (∀ x,‖d.A.zaC (d.A.zdD r s H - (δ'/δ)^2 • g.inner) x -
        d.A.zaC g.inner x‖ ≤ a/2)→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) U)∧
        (∀ m,d.A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zlt g.inner (d.A.zdD r s H) δ δ' (d.A.smooth r s G) U)):=by
  classical
  obtain ⟨PG,CH,hPG,hCH,hprofiles⟩:=d.A.Zih r B₀ hB₀
  choose PF hPF hbase using fun m=>d.A.zp7 2 m hF
  choose CG hCG hgBound using fun m=>d.A.zlW
    d.A.zap d.A.zb1 m g.contMDiff
  let P:=fun m=>PG m + PF m
  have hP (m:ℕ):0≤ P m:=add_nonneg (hPG m) (hPF m)
  have hPF' (m:ℕ):d.A.za1 2 m 1 (P m) F:=by
    intro i j hj x
    exact (hbase m i j hj x).trans (le_add_of_nonneg_left (hPG m))
  let C:=fun m=>CH m + CG m
  have hC (m:ℕ):1≤ C m:=(hCH m).trans (le_add_of_nonneg_right (hCG m))
  obtain ⟨a,ha,hstep⟩:=d.ZRq hF P hP hPF' q
  obtain ⟨ρ,η,B,T,hρ,hη,hη1,hB,hT,hbuild⟩:=hstep C hC
  refine ⟨a,ρ,η,ha,hρ,hη,hη1,B,T,hB,hT,?_⟩
  intro G H hG hH hsym t s ht ht1 hs hs1 hinput b hb hbρ hnear δ δ' τ
    hδ hδ' hδ'δ hτ hτs hτη hδτ hTensorNear
  obtain ⟨hPG',hCH'⟩:=hprofiles G H t s ht ht1 hs hs1 hG hH hinput
  let α:=(δ'/δ)^2
  have hα:0≤ α:=sq_nonneg _
  have hα1:α≤ 1:=by
    have hdiv:0≤ δ'/δ:=div_nonneg hδ' hδ.le
    have hdiv1:δ'/δ≤ 1:=(div_le_one hδ).mpr hδ'δ
    dsimp [α]
    nlinarith
  have hHs:=d.A.zBO r hs hH
  have htarget:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p ((d.A.zdD r s H - α • g.inner) p)):=
    hHs.sub_section g.contMDiff.const_smul_section
  have htargetBound (m:ℕ):d.A.TW s m (C m)
      (d.A.zdD r s H - α • g.inner):=by
    have hgb:d.A.TW s m (CG m) g.inner:=
      fun i=>(hgBound m i).zdg hs.le hs1
    have hαg:=d.A.ziV g.contMDiff hgb α
    have hαg':d.A.TW s m (CG m) (α • g.inner):=by
      intro i
      apply (hαg i).mono_const
      rw [abs_of_nonneg hα]
      exact mul_le_of_le_one_left (hCG m) hα1
    exact d.A.zx3 hHs g.contMDiff.const_smul_section hs.le (hCH' m) hαg'
  have hmapBound (m:ℕ):d.A.za1 2 m s (P m) (d.A.smooth r s G):=by
    intro i j hj x
    exact (hPG' m i j hj x).trans (le_add_of_nonneg_right (hPF m))
  have htargetSym: ∀ p v w,
      (d.A.zdD r s H - α • g.inner) p v w=
      (d.A.zdD r s H - α • g.inner) p w v:=by
    intro p v w
    simp only [Pi.sub_apply,Pi.smul_apply,sub_apply,
      smul_apply,smul_eq_mul]
    rw [d.A.zPS r hs hH hsym p v w,g.symm p v w]
  obtain ⟨U,hU,hUB,hUT⟩:=hbuild (d.A.smooth r s G) (d.A.zol r hs hG)
    b hb hbρ hnear ⟨s,hs.le⟩ hs hs1 hmapBound
    (d.A.zdD r s H - α • g.inner) htarget htargetSym hTensorNear htargetBound
    τ δ hτ hτs hτη hδ hδτ
  refine ⟨U,hU,hUB,?_⟩
  have hαδ:δ^2*α=δ'^2:=by dsimp [α]; field_simp [hδ.ne']
  have he:δ^2 • (d.A.zdD r s H - α • g.inner)=
      δ^2 • d.A.zdD r s H - δ'^2 • g.inner:=by
    rw [smul_sub,smul_smul,hαδ]
  intro m
  convert hUT m using 1 <;> first | rfl | simp only [zlt,he]
lemma ZR9 (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (r q:ℕ) {B₀:ℝ} (hB₀:0≤ B₀):
    ∃ a ρ η D K:ℝ,0 < a∧0 < ρ∧0 < η∧η≤ 1∧0≤ D∧0≤ K∧
    ∃ B T:ℕ→ ℝ,(∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
    ∀ (G:M→ Space) (H: ∀ p:M,CT p),
      ContMDiff pM sM ∞ G→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (H p))→
      (∀ p v w,H p v w=H p w v)→
    ∀ t s:ℝ,0 < t→ t≤ 1→ 0 < s→ s≤ t→
      d.A.zcZ t r B₀ G H→
      d.A.WB 1 2 (ρ/4) (G-F)→
      (∀ x,‖d.A.zaC H x - d.A.zaC g.inner x‖ ≤ a/8)→
      D*B₀*(s/t)^r≤ min (ρ/4) (a/8)→
    ∀ δ δ' τ:ℝ,0 < δ→ 0≤ δ'→ δ'≤ δ→
      0 < τ→ τ≤ s→ τ/s≤ η→ δ≤ τ→ (δ'/δ)^2*K≤ a/8→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) U)∧
        (∀ m,d.A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zlt g.inner (d.A.zdD r s H) δ δ' (d.A.smooth r s G) U)):=by
  obtain ⟨a,ρ,η,ha,hρ,hη,hη1,B,T,hB,hT,hstep⟩:=d.ZR8 hF r q hB₀
  obtain ⟨D,hD,hadmissible⟩:=d.A.zO2 r
  obtain ⟨K,hK,hKb⟩:=d.A.zlW d.A.zap d.A.zb1 0 g.contMDiff
  have hgBound (x:JP.Base):‖d.A.zaC g.inner x‖ ≤ K:=
    (d.A.zk1 g.contMDiff zero_lt_one hK hKb).norm_le (mem_univ x)
  refine ⟨a,ρ,η,D,K,ha,hρ,hη,hη1,hD,hK,B,T,hB,hT,?_⟩
  intro G H hG hH hsym t s ht ht1 hs hst hinput hnear hHnear htail δ δ' τ
    hδ hδ' hδ'δ hτ hτs hτη hδτ hratio
  have had:=hadmissible g F G H ρ a (ρ/4) B₀ t s ((δ'/δ)^2) K
    hρ ha hB₀ hs hst ht1 hF hG hH hinput hnear le_rfl hHnear htail
    (sq_nonneg _) hgBound hratio
  exact hstep G H hG hH hsym t s ht ht1 hs (hst.trans ht1) hinput
    (ρ/2) (by positivity) (by linarith) had.1
    δ δ' τ hδ hδ' hδ'δ hτ hτs hτη hδτ had.2
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance ZYS:NormedAddCommGroup TF:=inferInstance
local instance ZYT:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZYQ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZYR: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZYU (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZYV (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
public def zuB (r q:ℕ) (B₀ D E V W C δ δ' τ s t:ℝ):ℝ:=
  (δ'^2)⁻¹ * ((δ^2 + E*(V*(δ*τ))/τ) *
    (D*ze3 r*(B₀*(s/t)^r+C*(τ/t)^r)) +
      W*(δ*(τ/s)^(q+1)+δ^3/τ))
lemma ZY5 (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (r q:ℕ) {B₀:ℝ} (hB₀:0≤ B₀):
    ∃ a ρ η D K:ℝ,0 < a∧0 < ρ∧0 < η∧η≤ 1∧0≤ D∧0≤ K∧
    ∃ B T Dm Em:ℕ→ ℝ,
      (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧(∀ m,0≤ Dm m)∧(∀ m,0≤ Em m)∧
    ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
    ∀ δ δ' t s τ:ℝ,0 < δ→ 0 < δ'→ δ'≤ δ→
      0 < t→ t≤ 1→ 0 < s→ s≤ t→ 0 < τ→ τ≤ s→ τ/s≤ η→ δ≤ τ→
      d.A.zcZ t r B₀ G (zbZ g.inner δ G)→
      d.A.WB 1 2 (ρ/4) (G-F)→
      (∀ x,‖d.A.zaC (zbZ g.inner δ G) x -
        d.A.zaC g.inner x‖ ≤ a/8)→
      D*B₀*(s/t)^r≤ min (ρ/4) (a/8)→ (δ'/δ)^2*K≤ a/8→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) U)∧
        ∀ m C,0≤ C→ d.A.zcZ t m C G (zbZ g.inner δ G)→
          d.A.TW τ m
            (zuB r q B₀ (Dm m) (Em m) (B (m+1)) (T m) C δ δ' τ s t)
            (zbZ g.inner δ' (G+U)-g.inner):=by
  classical
  obtain ⟨a,ρ,η,D,K,ha,hρ,hη,hη1,hD,hK,B,T,hB,hT,hbuild⟩:=
    d.ZR9 hF r q hB₀
  choose Dm Em hDm hEm hmetric using fun m=>d.A.zO3 r m
  refine ⟨a,ρ,η,D,K,ha,hρ,hη,hη1,hD,hK,B,T,Dm,Em,hB,hT,hDm,hEm,?_⟩
  intro G hG δ δ' t s τ hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hτη hδτ
    hinput hnear hHnear htail hratio
  let H:=zbZ g.inner δ G
  have hH:=d.A.zo9 g.contMDiff δ hG
  have hsym: ∀ p v w,H p v w=H p w v:=by
    intro p v w
    change (δ^2)⁻¹ * (g.inner p v w - zaA G p v w)=
      (δ^2)⁻¹ * (g.inner p w v - zaA G p w v)
    rw [g.symm p v w,zzT G p v w]
  obtain ⟨U,hU,hUB,hUE⟩:=hbuild G H hG hH hsym t s ht ht1 hs hst hinput
    hnear hHnear htail δ δ' τ hδ hδ'.le hδ'δ hτ hτs hτη hδτ hratio
  refine ⟨U,hU,hUB,?_⟩
  intro m C hC hCm
  exact hmetric m g.inner g.contMDiff G U hG hU δ δ' τ s t B₀ C
    (B (m+1)*(δ*τ)) (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
    hδ.ne' hδ'.ne' hτ hτs hst ht1 hB₀ hC
    (mul_nonneg (hB _) (mul_nonneg hδ.le hτ.le)) hinput hCm (hUB (m+1)) (hUE m)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open zae zai WE zbx
open JP (Base)
open JP.Perturbation
local instance XjX:NormedAddCommGroup TF:=inferInstance
local instance XjY:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XjV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XjW: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XjZ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xj0 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLV
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i))
    {r₁ ρ R:ℝ} (hr₁:0 < r₁) (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0) (q:ℕ):
    let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    let r:=A.zvn r₁
    let D₀:=A.zeR
    0 < r∧1≤ D₀∧D₀*r≤ r₁∧
      ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→ ∀ steps:ℕ,
      ∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ (ε τ:ℝ),0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→ τ/s + ε/τ^loss≤ η₀→
      ∀ d: ∀ i,zcs (P i) ε τ s (D₀*r) ρ R (A.zaw i reference),
        (∀ i,(d i).Fits (p i))→
        (∀ i j,zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j))→
        (∀ i j x,x∈ ((d i).solver j).e.source→
          ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)→
        (∀ i j x,x∈ ((d i).solver j).e.source→
          ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)→
        (∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source)→
      ∀ δ:ℝ,0 < δ→ ∀ j≤ steps,∃ u: ∀ x:M,CT x,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (u x))∧
        (∀ x v v',u x v v'=u x v' v)∧
        zaW univ (A.zaC reference) r (A.zaC u)∧
        (∀ i,zaW univ (A.zaw i reference) (D₀*r) (A.zaw i u))∧
        (∀ m,A.TW s m (zdy L C β j m) u)∧
        (∀ m,A.TW s m
          (δ^2 * (zdR L C β κ j m * (τ/s + ε/τ^loss)^(j+1)))
          (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H)):=by
  let D₀:=A.zeR
  let r:=A.zvn r₁
  have hD₀:1≤ D₀:=A.zw8
  have hr:0 < r:=A.ZhG hr₁
  have hDr:D₀*r=r₁/2:=A.ZhE r₁
  have hall:=A.Zh0 (R:=R) p hρ reference href q
  obtain ⟨hball,β,κ,hm⟩:=hall r hr.le
  refine ⟨hr,hD₀,?_,β,κ,?_⟩
  · rw [hDr]
    linarith
  · intro C hC steps
    obtain ⟨η₀,hη₀,hη₁,htall⟩:=A.zPV
      (by linarith:r/2 < r) hC steps (B:=β) (K:=κ)
    refine ⟨η₀,hη₀,hη₁,?_⟩
    intro s hs hs1 H hH hsym hH0 hHC ε τ hτ hτs hε hε1 hsmall d hfit hphase hcut hform hsup δ hδ j hj
    have hη:0 < τ/s + ε/τ^(Finset.univ.sup (fun i:A.centers=>zaK (P i))):=
      add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
    obtain ⟨hu,hb,hsize,herror⟩:=htall s hs reference H hH hH0 hHC _ hη hsmall _
      (hm d hfit hτ hs hτs hs1 hε hε1 (hsmall.trans hη₁) δ hδ) j hj
    have hsymu:=A.zPK H (A.zgj (fun i=>(d i).mean hρ δ q)) hsym
      (fun u _=>A.zH7 _ u) j
    have hlocal (i:A.centers):=hball _ (A.zop hu) hb i
    simp only [A.zlC] at hlocal
    refine ⟨_,hu,hsymu,hb,hlocal,hsize,?_⟩
    intro m
    exact A.zR7 d hρ Q w hw hphase hcut hform hsup
      _ H hu hH hsymu hlocal hδ.ne' hτ.ne' q (herror m)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XHN:NormedAddCommGroup TF:=inferInstance
local instance XHO:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHL: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHM: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHP (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHQ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZWd
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (Ω U K:A.centers→ Fin 3→ Set SM.Base)
    (hΩ: ∀ i j,IsOpen (Ω i j)) (hU: ∀ i j,IsOpen (U i j))
    (hK: ∀ i j,IsCompact (K i j))
    (hUK: ∀ i j,U i j ⊆ K i j) (hKΩ: ∀ i j,K i j ⊆ Ω i j)
    (hImm: ∀ i j x,x∈ Ω i j→ Function.Injective
      (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ Ω i j→
      Good (RM.zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (hsupport: ∀ i j,(zad (A.zan i):Set SM.Base) ⊆ U i j)
    (U₀:A.centers→ Set JP.Base) (hU₀: ∀ i,IsOpen (U₀ i))
    (K₀:A.centers→ TopologicalSpace.Compacts JP.Base)
    (hU₀K: ∀ i,U₀ i ⊆ K₀ i)
    (hSU₀: ∀ i,(A.zan i:Set JP.Base) ⊆ U₀ i)
    {r₁ ρ R:ℝ} (hr₁:0 < r₁) (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (hmargin: ∀ i j x,x∈ U i j→
      ρ + ‖(Q i).Q j‖*r₁≤ (Q i).Q j (A.zaw i reference x)∧
      (Q i).Q j (A.zaw i reference x)≤ R - ‖(Q i).Q j‖*r₁)
    (hImmQ: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgoodQ: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 (A.zej Q w) k l)) x))
    : ∃ r ρ₀:ℝ,0 < r∧0 < ρ₀∧
      ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→ ∀ q:ℕ,
      ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (η₀:ℝ) (B T:ℕ→ ℝ),0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ τ δ:ℝ,0 < τ→ τ≤ s→ τ/s≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+X) - zaA G - δ^2 • H)):=by
  classical
  obtain ⟨ρd,hρd,halldata⟩:=A.Zh1 F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀
    (fun i=>A.zaw i reference) hmargin
  obtain ⟨ρs,hρs,hallsmall⟩:=A.zYV F hF
    (A.zej Q w) (A.zz8 Q w) hImmQ hgoodQ
  let r:=A.zvn r₁
  let D₀:=A.zeR
  have hr:0 < r:=A.ZhG hr₁
  have hDr:D₀*r≤ r₁:=A.ZUJ hr₁.le
  refine ⟨r,min ρd ρs,hr,lt_min hρd hρs,?_⟩
  intro P hP q C hC
  obtain ⟨p,hdata⟩:=halldata P hP
  obtain ⟨_,_,_,β,κ,hmean⟩:=A.ZLV
    p hr₁ hρ reference href Q w hw q
  let L:=Finset.univ.sup (fun _:A.centers=>
    zat za8+1+(q+1)*(zat za8+1))
  let Cu:=fun m=>max 1 (zdy L C β q m)
  let E:=fun m=>max 1 (zdR L C β κ q m)
  have hCu (m:ℕ):0≤ Cu m:=zero_le_one.trans (le_max_left _ _)
  have hE (m:ℕ):0≤ E m:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨B,T,hB,hT,hsmall⟩:=hallsmall p hρ (fun _=>D₀*r)
    (fun i=>A.zaw i reference) P hP Cu E hCu hE q
  obtain ⟨η₀,hη₀,hη₁,hmeanUniform⟩:=hmean C hC q
  refine ⟨η₀,B,T,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbρ hclose s hs hs1 hp H hH hsym hnear hbC τ δ hτ hτs hη hδ hδτ
  obtain ⟨d,hfit,hmap,hphase,hsupport',hlinear,hcut,hform,hsup⟩:=
    hdata G hG b hb (hbρ.trans_le (min_le_left _ _)) hclose s hs hs1 hp τ (D₀*r) hDr
  have hphaseGlobal (a:A.centers × Fin 3):
      A.zdX d a.1 a.2=A.zej Q w a:=by
    unfold zdX zej
    rw [hphase a.1]
  have hK' (i j):(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base):=by
    rw [hsupport' i]
  obtain ⟨u,hu,_,_,hball,hsize,herror⟩:=hmeanUniform s hs hs1 H hH hsym hnear hbC
    0 τ hτ hτs (le_refl 0) (by norm_num)
    (by simpa only [zero_div,add_zero] using hη) d hfit hlinear hcut hform hsup δ hδ q le_rfl
  have hbu (m):A.TW s m (Cu m) u:=
    fun i=>(hsize m i).mono_const (le_max_right _ _)
  have hmu (m):A.TW τ m (E m*δ^2*(τ/s)^(q+1))
      (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H):=by
    intro i
    have hh:=(herror m i).zdg hτ.le hτs
    simp only [zero_div,add_zero] at hh
    apply hh.mono_const
    calc
      δ^2*(zdR L C β κ q m*(τ/s)^(q+1))≤
          δ^2*(E m*(τ/s)^(q+1)):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg (div_nonneg hτ.le hs.le) _)) (sq_nonneg δ)
      _=_:=by ring
  exact hsmall G hG b hb (hbρ.trans_le (min_le_right _ _)) hclose d hfit hphaseGlobal
    hmap hτ hs hτs hs1 hp hK' δ hδ.le hδτ u H hu hH hball hbu hmu
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XdS:NormedAddCommGroup TF:=inferInstance
local instance XdT:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XdQ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XdR: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XdU (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XdV (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zpz
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hImm: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (hpos: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      0 < (Q i).Q j (A.zaw i reference x))
    (hgoodQ: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 (A.zej Q w) k l)) x))
    : ∃ r ρ₀:ℝ,0 < r∧0 < ρ₀∧
      ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→ ∀ q:ℕ,
      ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (η₀:ℝ) (B T:ℕ→ ℝ),0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ τ δ:ℝ,0 < τ→ τ≤ s→ τ/s≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+X) - zaA G - δ^2 • H)):=by
  obtain ⟨d⟩:=A.zKV F hF Q hImm hgood
    (fun i=>A.zaw i reference)
    (fun i=>(A.zkg i href).continuous) hpos
  apply A.ZWd F hF Q w hw d.Ω d.U d.K
    d.openΩ d.openU d.compactK d.UK d.KΩ d.immersion d.good d.support
    d.U₀ d.openU₀ d.K₀ d.U₀K₀ d.supportU₀ d.r_pos d.ρ_pos reference href d.margin
    ?_ hgoodQ
  intro k l x hx
  apply hImm k x
  exact Set.image_mono (A.zph
    (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
    (fun a=>isClosed_tsupport (A.weight a.1)) k l) hx
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance Xsd:NormedAddCommGroup TF:=inferInstance
local instance Xse:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xsb: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xsc: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xsf (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xsg (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZWg (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F):
    ∃ r ρ₀:ℝ,0 < r∧0 < ρ₀∧
      ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→ ∀ q:ℕ,
      ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (η₀:ℝ) (B T:ℕ→ ℝ),0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ d.A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,d.A.za1 2 m s (P m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖d.A.zaC H x - d.A.zaC g.inner x‖ ≤ r/2)→
      (∀ m,d.A.TW s m (C m) H)→
      ∀ τ δ:ℝ,0 < τ→ τ≤ s→ τ/s≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,d.A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+X) - zaA G - δ^2 • H)):=by
  exact d.A.Zpz F hF d.Q d.w
    (fun i j=>(d.weight_pos i j).ne') d.immersion d.pure_good g.inner
    g.contMDiff d.metric_positive d.quadratic_good
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XHZ:NormedAddCommGroup TF:=inferInstance
local instance XH0:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHX: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHY: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XH1 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XH2 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZWh (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F):
    ∃ a ρ:ℝ,0 < a∧0 < ρ∧
    ∀ (r q:ℕ) (B₀:ℝ),0≤ B₀→
    ∃ (η:ℝ) (B T:ℕ→ ℝ),0 < η∧η≤ 1∧
      (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
    ∀ (G:M→ Space) (H: ∀ p:M,CT p),
      ContMDiff pM sM ∞ G→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (H p))→
      (∀ p v w,H p v w=H p w v)→
    ∀ t s:ℝ,0 < t→ t≤ 1→ 0 < s→ s≤ 1→
      d.A.zcZ t r B₀ G H→
    ∀ b:ℝ,0≤ b→ b < ρ→ d.A.WB 1 2 b (d.A.smooth r s G-F)→
    ∀ δ δ' τ:ℝ,0 < δ→ 0≤ δ'→ δ'≤ δ→
      0 < τ→ τ≤ s→ τ/s≤ η→ δ≤ τ→
      (∀ x,‖d.A.zaC (d.A.zdD r s H - (δ'/δ)^2 • g.inner) x -
        d.A.zaC g.inner x‖ ≤ a/2)→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) U)∧
        (∀ m,d.A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zlt g.inner (d.A.zdD r s H) δ δ' (d.A.smooth r s G) U)):=by
  classical
  obtain ⟨a,ρ,ha,hρ,hsmall⟩:=d.ZWg hF
  refine ⟨a,ρ,ha,hρ,?_⟩
  intro r q B₀ hB₀
  obtain ⟨PG,CH,hPG,hCH,hprofiles⟩:=d.A.Zih r B₀ hB₀
  choose CG hCG hgBound using fun m=>d.A.zlW
    d.A.zap d.A.zb1 m g.contMDiff
  let C:=fun m=>CH m + CG m
  have hC (m:ℕ):1≤ C m:=(hCH m).trans (le_add_of_nonneg_right (hCG m))
  obtain ⟨η,B,T,hη,hη1,hB,hT,hbuild⟩:=hsmall PG hPG q C hC
  refine ⟨η,B,T,hη,hη1,hB,hT,?_⟩
  intro G H hG hH hsym t s ht ht1 hs hs1 hinput b hb hbρ hnear δ δ' τ
    hδ hδ' hδ'δ hτ hτs hτη hδτ hTensorNear
  obtain ⟨hPG',hCH'⟩:=hprofiles G H t s ht ht1 hs hs1 hG hH hinput
  let α:=(δ'/δ)^2
  have hα:0≤ α:=sq_nonneg _
  have hα1:α≤ 1:=by
    have hdiv:0≤ δ'/δ:=div_nonneg hδ' hδ.le
    have hdiv1:δ'/δ≤ 1:=(div_le_one hδ).mpr hδ'δ
    dsimp [α]
    nlinarith
  have hHs:=d.A.zBO r hs hH
  have htarget:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p ((d.A.zdD r s H - α • g.inner) p)):=
    hHs.sub_section g.contMDiff.const_smul_section
  have htargetBound (m:ℕ):d.A.TW s m (C m)
      (d.A.zdD r s H - α • g.inner):=by
    have hgb:d.A.TW s m (CG m) g.inner:=
      fun i=>(hgBound m i).zdg hs.le hs1
    have hαg:=d.A.ziV g.contMDiff hgb α
    have hαg':d.A.TW s m (CG m) (α • g.inner):=by
      intro i
      apply (hαg i).mono_const
      rw [abs_of_nonneg hα]
      exact mul_le_of_le_one_left (hCG m) hα1
    exact d.A.zx3 hHs g.contMDiff.const_smul_section hs.le (hCH' m) hαg'
  have htargetSym: ∀ p v w,
      (d.A.zdD r s H - α • g.inner) p v w=
      (d.A.zdD r s H - α • g.inner) p w v:=by
    intro p v w
    simp only [Pi.sub_apply,Pi.smul_apply,sub_apply,
      smul_apply,smul_eq_mul]
    rw [d.A.zPS r hs hH hsym p v w,g.symm p v w]
  obtain ⟨U,hU,hUB,hUT⟩:=hbuild (d.A.smooth r s G) (d.A.zol r hs hG)
    b hb hbρ hnear ⟨s,hs.le⟩ hs hs1 hPG'
    (d.A.zdD r s H - α • g.inner) htarget htargetSym hTensorNear htargetBound
    τ δ hτ hτs hτη hδ hδτ
  refine ⟨U,hU,hUB,?_⟩
  have hαδ:δ^2*α=δ'^2:=by dsimp [α]; field_simp [hδ.ne']
  have he:δ^2 • (d.A.zdD r s H - α • g.inner)=
      δ^2 • d.A.zdD r s H - δ'^2 • g.inner:=by
    rw [smul_sub,smul_smul,hαδ]
  intro m
  convert hUT m using 1 <;> first | rfl | simp only [zlt,he]
lemma ZWi (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F):
    ∃ a ρ K:ℝ,0 < a∧0 < ρ∧0≤ K∧
    ∀ r:ℕ,∃ D:ℝ,0≤ D∧
    ∀ (q:ℕ) (B₀:ℝ),0≤ B₀→
    ∃ (η:ℝ) (B T:ℕ→ ℝ),0 < η∧η≤ 1∧
      (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
    ∀ (G:M→ Space) (H: ∀ p:M,CT p),
      ContMDiff pM sM ∞ G→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (H p))→
      (∀ p v w,H p v w=H p w v)→
    ∀ t s:ℝ,0 < t→ t≤ 1→ 0 < s→ s≤ t→
      d.A.zcZ t r B₀ G H→
      d.A.WB 1 2 (ρ/4) (G-F)→
      (∀ x,‖d.A.zaC H x - d.A.zaC g.inner x‖ ≤ a/8)→
      D*B₀*(s/t)^r≤ min (ρ/4) (a/8)→
    ∀ δ δ' τ:ℝ,0 < δ→ 0≤ δ'→ δ'≤ δ→
      0 < τ→ τ≤ s→ τ/s≤ η→ δ≤ τ→ (δ'/δ)^2*K≤ a/8→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) U)∧
        (∀ m,d.A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zlt g.inner (d.A.zdD r s H) δ δ' (d.A.smooth r s G) U)):=by
  obtain ⟨a,ρ,ha,hρ,hsmoothed⟩:=d.ZWh hF
  obtain ⟨K,hK,hKb⟩:=d.A.zlW d.A.zap d.A.zb1 0 g.contMDiff
  have hgBound (x:JP.Base):‖d.A.zaC g.inner x‖ ≤ K:=
    (d.A.zk1 g.contMDiff zero_lt_one hK hKb).norm_le (mem_univ x)
  refine ⟨a,ρ,K,ha,hρ,hK,?_⟩
  intro r
  obtain ⟨D,hD,hadmissible⟩:=d.A.zO2 r
  refine ⟨D,hD,?_⟩
  intro q B₀ hB₀
  obtain ⟨η,B,T,hη,hη1,hB,hT,hstep⟩:=hsmoothed r q B₀ hB₀
  refine ⟨η,B,T,hη,hη1,hB,hT,?_⟩
  intro G H hG hH hsym t s ht ht1 hs hst hinput hnear hHnear htail δ δ' τ
    hδ hδ' hδ'δ hτ hτs hτη hδτ hratio
  have had:=hadmissible g F G H ρ a (ρ/4) B₀ t s ((δ'/δ)^2) K
    hρ ha hB₀ hs hst ht1 hF hG hH hinput hnear le_rfl hHnear htail
    (sq_nonneg _) hgBound hratio
  exact hstep G H hG hH hsym t s ht ht1 hs (hst.trans ht1) hinput
    (ρ/2) (by positivity) (by linarith) had.1
    δ δ' τ hδ hδ' hδ'δ hτ hτs hτη hδτ had.2
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XHH:NormedAddCommGroup TF:=inferInstance
local instance XHI:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHF: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHG: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHJ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHK (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZWc (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F):
    ∃ a ρ K:ℝ,0 < a∧0 < ρ∧0≤ K∧
    ∀ r:ℕ,∃ D:ℝ,0≤ D∧
    ∀ (q:ℕ) (B₀:ℝ),0≤ B₀→
    ∃ (η:ℝ) (B T Dm Em:ℕ→ ℝ),0 < η∧η≤ 1∧
      (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧(∀ m,0≤ Dm m)∧(∀ m,0≤ Em m)∧
    ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
    ∀ δ δ' t s τ:ℝ,0 < δ→ 0 < δ'→ δ'≤ δ→
      0 < t→ t≤ 1→ 0 < s→ s≤ t→ 0 < τ→ τ≤ s→ τ/s≤ η→ δ≤ τ→
      d.A.zcZ t r B₀ G (zbZ g.inner δ G)→
      d.A.WB 1 2 (ρ/4) (G-F)→
      (∀ x,‖d.A.zaC (zbZ g.inner δ G) x -
        d.A.zaC g.inner x‖ ≤ a/8)→
      D*B₀*(s/t)^r≤ min (ρ/4) (a/8)→ (δ'/δ)^2*K≤ a/8→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) U)∧
        ∀ m C,0≤ C→ d.A.zcZ t m C G (zbZ g.inner δ G)→
          d.A.TW τ m
            (zuB r q B₀ (Dm m) (Em m) (B (m+1)) (T m) C δ δ' τ s t)
            (zbZ g.inner δ' (G+U)-g.inner):=by
  classical
  obtain ⟨a,ρ,K,ha,hρ,hK,hall⟩:=d.ZWi hF
  refine ⟨a,ρ,K,ha,hρ,hK,?_⟩
  intro r
  obtain ⟨D,hD,hr⟩:=hall r
  refine ⟨D,hD,?_⟩
  intro q B₀ hB₀
  obtain ⟨η,B,T,hη,hη1,hB,hT,hbuild⟩:=hr q B₀ hB₀
  choose Dm Em hDm hEm hmetric using fun m=>d.A.zO3 r m
  refine ⟨η,B,T,Dm,Em,hη,hη1,hB,hT,hDm,hEm,?_⟩
  intro G hG δ δ' t s τ hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hτη hδτ
    hinput hnear hHnear htail hratio
  let H:=zbZ g.inner δ G
  have hH:=d.A.zo9 g.contMDiff δ hG
  have hsym: ∀ p v w,H p v w=H p w v:=by
    intro p v w
    change (δ^2)⁻¹ * (g.inner p v w - zaA G p v w)=
      (δ^2)⁻¹ * (g.inner p w v - zaA G p w v)
    rw [g.symm p v w,zzT G p v w]
  obtain ⟨U,hU,hUB,hUE⟩:=hbuild G H hG hH hsym t s ht ht1 hs hst hinput
    hnear hHnear htail δ δ' τ hδ hδ'.le hδ'δ hτ hτs hτη hδτ hratio
  refine ⟨U,hU,hUB,?_⟩
  intro m C hC hCm
  exact hmetric m g.inner g.contMDiff G U hG hU δ δ' τ s t B₀ C
    (B (m+1)*(δ*τ)) (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
    hδ.ne' hδ'.ne' hτ hτs hst ht1 hB₀ hC
    (mul_nonneg (hB _) (mul_nonneg hδ.le hτ.le)) hinput hCm (hUB (m+1)) (hUE m)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XHT:NormedAddCommGroup TF:=inferInstance
local instance XHU:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHR: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHS: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHV (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHW (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZWe (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F):
    ∃ a ρ:ℝ,0 < a∧0 < ρ∧
    ∀ k:ℕ,10≤ k→ ∀ B₀:ℝ,0≤ B₀→
    ∃ (ε:ℝ) (B L:ℕ→ ℝ),0 < ε∧ε≤ 1∧
      (∀ m,0≤ B m)∧(∀ m,0≤ L m)∧
    ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
    ∀ t:ℝ,0 < t→ t < ε→ ∀ j:ℕ,k≤ j→ j≤ k+1→
      d.A.zcZ t (40*(k+1)) B₀ G
        (zbZ g.inner (t^(k:ℝ)) G)→
      d.A.WB 1 2 (ρ/4) (G-F)→
      (∀ x,‖d.A.zaC (zbZ g.inner (t^(k:ℝ)) G) x -
        d.A.zaC g.inner x‖ ≤ a/8)→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,d.A.WB (t^(6/5:ℝ)) m
          (B m*(t^(k:ℝ)*t^(6/5:ℝ))) U)∧
        (∀ m≤ k/2,d.A.WB 1 m (ρ*t) U)∧
        ∀ m C,0≤ C→ d.A.zcZ t m C G
          (zbZ g.inner (t^(k:ℝ)) G)→
          d.A.TW (t^(6/5:ℝ)) m
            (L m*(1+B₀+C)*t^(1/5:ℝ))
            (zbZ g.inner (t^((6/5:ℝ)*(j:ℝ))) (G+U)-g.inner):=by
  classical
  obtain ⟨a,ρ,K,ha,hρ,hK,hall⟩:=d.ZWc hF
  refine ⟨a,ρ,ha,hρ,?_⟩
  intro k hk B₀ hB₀
  let r:=40*(k+1)
  obtain ⟨D,hD,hr⟩:=hall r
  obtain ⟨η,B,T,Dm,Em,hη,_,hB,hT,hDm,hEm,hstep⟩:=hr r B₀ hB₀
  let ε:=zbr.zwz k ρ a η D B₀ K B
  obtain ⟨hε,hε1,hthreshold⟩:=
    zbr.zXq k hk ρ a η D B₀ K hρ ha hη hD hB₀ hK B
  let L:=fun m=>Dm m*ze3 r + Em m*B (m+1)*(Dm m*ze3 r) + 2*T m
  have hL (m:ℕ):0≤ L m:=by
    dsimp [L]
    exact add_nonneg (add_nonneg
      (mul_nonneg (hDm m) (ziz r))
      (mul_nonneg (mul_nonneg (hEm m) (hB (m+1)))
        (mul_nonneg (hDm m) (ziz r))))
      (mul_nonneg (by norm_num) (hT m))
  refine ⟨ε,B,L,hε,hε1,hB,hL,?_⟩
  intro G hG t ht htε j hkj hjk hinput hnear hmetric
  have ht1:t≤ 1:=htε.le.trans hε1
  obtain ⟨hτη,htail,hratio,hlow,hδ'δ,hmin⟩:=hthreshold t ht htε j hkj hjk
  obtain ⟨hminpos,hδ,hτ,hs⟩:=zbr.zWo ht k
  have hδ':0 < t^((6/5:ℝ)*(j:ℝ)):=Real.rpow_pos_of_pos ht _
  obtain ⟨_,hδτ,hτs,hst⟩:=zbr.zKQ ht ht1 hk
  obtain ⟨U,hU,hUB,herror⟩:=hstep G hG (t^(k:ℝ))
    (t^((6/5:ℝ)*(j:ℝ))) t (t^(11/10:ℝ)) (t^(6/5:ℝ))
    hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hτη hδτ hinput hnear hmetric htail hratio
  refine ⟨U,hU,hUB,?_,?_⟩
  · intro m hm i j hj x hx
    have hb:=(hUB j i).zgn hτ (le_refl j) hx
    have hh:=hb.trans (hlow j (hj.trans hm))
    simpa only [one_pow,one_mul] using hh
  · intro m C hC hCm i
    apply (herror m C hC hCm i).mono_const
    have he:zuB r r B₀ (Dm m) (Em m) (B (m+1)) (T m) C
        (t^(k:ℝ)) (t^((6/5:ℝ)*(j:ℝ)))
        (t^(6/5:ℝ)) (t^(11/10:ℝ)) t=
      ((t^((6/5:ℝ)*(j:ℝ)))^2)⁻¹ *
        (((t^(k:ℝ))^2 + Em m*B (m+1)*t^(k:ℝ)) * (Dm m*ze3 r) *
          (B₀*(t^(11/10:ℝ)/t)^r+C*(t^(6/5:ℝ)/t)^r) +
          T m*(t^(k:ℝ)*(t^(6/5:ℝ)/t^(11/10:ℝ))^(r+1)+
            (t^(k:ℝ))^3/t^(6/5:ℝ))):=by
      unfold zuB
      field_simp [hτ.ne']
    rw [he]
    have hden:((t^((6/5:ℝ)*(j:ℝ)))^2)⁻¹≤
        ((t^((6/5:ℝ)*((k:ℝ)+1)))^2)⁻¹:=by
      apply (inv_le_inv₀ (sq_pos_of_pos hδ') (sq_pos_of_pos hminpos)).mpr
      nlinarith
    have hdm:=hDm m
    have hem:=hEm m
    have hbm:=hB (m+1)
    have htm:=hT m
    have htc:=ziz r
    have hnum:0≤
        (((t^(k:ℝ))^2 + Em m*B (m+1)*t^(k:ℝ)) * (Dm m*ze3 r) *
          (B₀*(t^(11/10:ℝ)/t)^r+C*(t^(6/5:ℝ)/t)^r) +
          T m*(t^(k:ℝ)*(t^(6/5:ℝ)/t^(11/10:ℝ))^(r+1)+
            (t^(k:ℝ))^3/t^(6/5:ℝ))):=by positivity
    exact (mul_le_mul_of_nonneg_right hden hnum).trans
      (zbr.Zbb ht ht1 hk hB₀ hC
        (mul_nonneg (hDm m) (ziz r)) (hEm m) (hB (m+1)) (hT m))
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XHd:NormedAddCommGroup TF:=inferInstance
local instance XHe:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHb: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHc: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHf (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHg (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZWf (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F):
    ∃ a ρ A₀:ℝ,0 < a∧0 < ρ∧0≤ A₀∧
    ∀ k:ℕ,10≤ k→ ∀ B₀:ℝ,0≤ B₀→
    ∃ (ε:ℝ) (B L N:ℕ→ ℝ),0 < ε∧ε≤ 1∧
      (∀ m,0≤ B m)∧(∀ m,0≤ L m)∧(∀ m,0≤ N m)∧
    ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
    ∀ t:ℝ,0 < t→ t < ε→ ∀ j:ℕ,k≤ j→ j≤ k+1→
      d.A.zcZ t (40*(k+1)) B₀ G
        (zbZ g.inner (t^(k:ℝ)) G)→
      d.A.WB 1 2 (ρ/4) (G-F)→
      (∀ x,‖d.A.zaC (zbZ g.inner (t^(k:ℝ)) G) x -
        d.A.zaC g.inner x‖ ≤ a/8)→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,d.A.WB (t^(6/5:ℝ)) m
          (B m*(t^(k:ℝ)*t^(6/5:ℝ))) U)∧
        (∀ m≤ k/2,d.A.WB 1 m (ρ*t) U)∧
        (∀ m C,0≤ C→ d.A.zcZ t m C G
          (zbZ g.inner (t^(k:ℝ)) G)→
          d.A.TW (t^(6/5:ℝ)) m
            (L m*(1+B₀+C)*t^(1/5:ℝ))
            (zbZ g.inner (t^((6/5:ℝ)*(j:ℝ))) (G+U)-g.inner))∧
        ∀ m C,0≤ C→ d.A.zcZ t m C G
          (zbZ g.inner (t^(k:ℝ)) G)→
          d.A.zcZ (t^(6/5:ℝ)) m
            (A₀+N m*t^(1/5:ℝ)*(1+C)) (G+U)
            (zbZ g.inner (t^((6/5:ℝ)*(j:ℝ))) (G+U)):=by
  classical
  obtain ⟨a,ρ,ha,hρ,hall⟩:=d.ZWe hF
  obtain ⟨P,hP,hbaseline⟩:=d.A.ZQW hF
  choose Pg hPg hgb using fun m=>d.A.zlW
    d.A.zap d.A.zb1 m g.contMDiff
  refine ⟨a,ρ,P+ρ/4+Pg 0,ha,hρ,add_nonneg (add_nonneg hP (by positivity)) (hPg 0),?_⟩
  intro k hk B₀ hB₀
  obtain ⟨ε,B,L,hε,hε1,hB,hL,hstep⟩:=hall k hk B₀ hB₀
  let N:=fun m=>Pg m+B (m+2)+L m*(1+B₀)+1+L m
  have hN (m:ℕ):0≤ N m:=by
    dsimp [N]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hPg m) (hB (m+2)))
      (mul_nonneg (hL m) (by linarith))) zero_le_one) (hL m)
  refine ⟨ε,B,L,N,hε,hε1,hB,hL,hN,?_⟩
  intro G hG t ht htε j hkj hjk hinput hnear hmetric
  obtain ⟨U,hU,hUB,hsmall,herror⟩:=hstep G hG t ht htε j hkj hjk hinput hnear hmetric
  refine ⟨U,hU,hUB,hsmall,herror,?_⟩
  intro m C hC hCm
  have hb:=hbaseline G hG (ρ/4) hnear t
  have hUB':d.A.WB (t^(6/5:ℝ)) (2+m)
      (B (m+2)*(t^(k:ℝ)*t^(6/5:ℝ))) U:=by
    simpa only [Nat.add_comm] using hUB (m+2)
  exact d.A.zWn hG hU ht (htε.le.trans hε1) hk
    (by positivity) (hPg 0) (hPg m) (hB (m+2)) hC (hL m) hB₀
    hb hCm.1 hUB' (hgb 0) (hgb m) (herror m C hC hCm)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
local instance Xy7:NormedAddCommGroup TF:=inferInstance
local instance Xy8:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xy5: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xy6: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xy9 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xza (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public def ze4 (k:ℕ):ℕ:=k+10
public def zi2 (k:ℕ):ℕ:=40*(ze4 k+1)
variable {g:SmoothMetric M} {F:M→ Space}
public structure zgB (d:znv g F) where
  a:ℝ
  ρ:ℝ
  baseline:ℝ
  budget:ℝ
  a_pos:0 < a
  ρ_pos:0 < ρ
  baseline_nonneg:0≤ baseline
  budget_pos:0 < budget
  baseline_lt:baseline < budget/4
  ε:ℕ→ ℝ
  L:ℕ→ ℝ
  N:ℕ→ ℕ→ ℝ
  ε_pos: ∀ k,0 < ε k
  ε_le_one: ∀ k,ε k≤ 1
  L_nonneg: ∀ k,0≤ L k
  N_nonneg: ∀ k m,0≤ N k m
  preserve: ∀ k t,0 < t→ t < ε k→
    baseline+N k (zi2 k)*t^(1/5:ℝ)*(1+budget)≤ budget∧
    L k*(1+2*budget)*t^(1/5:ℝ)≤ a/8
  step: ∀ k (G:M→ Space),ContMDiff pM sM ∞ G→
    ∀ t:ℝ,0 < t→ t < ε k→ ∀ j:ℕ,
    ze4 k≤ j→ j≤ ze4 k+1→
    d.A.zcZ t (zi2 k) budget G
      (zbZ g.inner (t^(ze4 k:ℝ)) G)→
    d.A.WB 1 2 (ρ/4) (G-F)→
    (∀ x,‖d.A.zaC (zbZ g.inner
      (t^(ze4 k:ℝ)) G) x-d.A.zaC g.inner x‖ ≤ a/8)→
    ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
      (∀ m≤ ze4 k/2,d.A.WB 1 m (ρ*t) U)∧
      d.A.TW (t^(6/5:ℝ)) 0
        (L k*(1+2*budget)*t^(1/5:ℝ))
        (zbZ g.inner (t^((6/5:ℝ)*(j:ℝ))) (G+U)-g.inner)∧
      ∀ m C,0≤ C→ d.A.zcZ t m C G
        (zbZ g.inner (t^(ze4 k:ℝ)) G)→
        d.A.zcZ (t^(6/5:ℝ)) m
          (baseline+N k m*t^(1/5:ℝ)*(1+C)) (G+U)
          (zbZ g.inner (t^((6/5:ℝ)*(j:ℝ))) (G+U))
namespace zaI
lemma ZLa (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (R:ℝ):
    ∃ c:zgB d.toznv,R < c.budget/4:=by
  classical
  obtain ⟨a,ρ,A₀,ha,hρ,hA,hall⟩:=d.ZWf hF
  let B₀:ℝ:=4*(A₀+max R 0+1)
  have hR0:=le_max_right R 0
  have hRR:=le_max_left R 0
  have hB₀:0 < B₀:=by dsimp [B₀]; linarith
  have hAB:A₀ < B₀/4:=by dsimp [B₀]; linarith
  have hAB':A₀ < B₀:=by linarith
  have hk (k:ℕ):10≤ ze4 k:=by unfold ze4; omega
  choose ε B L N hε hε1 hB hL hN hstep using fun k=>hall (ze4 k) (hk k) B₀ hB₀.le
  let η:=fun k=>zbr.zwj A₀ B₀ a
    (N k (zi2 k)) (L k 0)
  have hbudget (k:ℕ):=zbr.zUL
    (N:=N k (zi2 k)) (L:=L k 0) hAB' ha
  have hη (k:ℕ):0 < η k:=(hbudget k).1
  have hpres (k:ℕ):=(hbudget k).2.2
  refine ⟨⟨a,ρ,A₀,B₀,ha,hρ,hA,hB₀,hAB,
    (fun k=>min (ε k) (η k)),(fun k=>L k 0),N,
    (fun k=>lt_min (hε k) (hη k)),
    (fun k=>(min_le_left _ _).trans (hε1 k)),
    (fun k=>hL k 0),hN,
    (fun k t ht htε=>hpres k t ht (htε.trans_le (min_le_right _ _))),?_⟩,?_⟩
  · intro k G hG t ht htε j hj hj' hin hnear hmetric
    obtain ⟨U,hU,_,hsmall,herror,hnext⟩:=hstep k G hG t ht
      (htε.trans_le (min_le_left _ _)) j hj hj' hin hnear hmetric
    refine ⟨U,hU,hsmall,?_,hnext⟩
    have hi0:=d.A.zLH hin (show 0≤ zi2 k from Nat.zero_le _)
    simpa only [zaI.toznv,show 1+B₀+B₀=1+2*B₀ by ring] using herror 0 B₀ hB₀.le hi0
  · change R < B₀/4
    dsimp [B₀]
    linarith
lemma ZLb (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F):Nonempty (zgB d.toznv):=by
  obtain ⟨c,_⟩:=d.ZLa hF 0
  exact ⟨c⟩
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open WE
local instance Xov:NormedAddCommGroup TF:=inferInstance
local instance Xow:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xot: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xou: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xox (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xoy (p:M):NormedSpace ℝ (CT p):=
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
lemma ZfC {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {s C a:ℝ} {q m:ℕ}
    (_hs:0≤ s) (hC:0≤ C) (ha: |a| ≤ 1)
    (hb:A.za1 q m s C F):A.za1 q m s C (a • F):=by
  intro i j hj x
  have hf:=zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF
  change s^(j-q)*‖iteratedFDeriv ℝ j (localize (i:M) (A.weight i) (a • F)) x‖ ≤ C
  rw [zuk,iteratedFDeriv_const_smul_apply (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    norm_smul,Real.norm_eq_abs]
  calc
    _= |a| * (s^(j-q)*‖iteratedFDeriv ℝ j (localize (i:M) (A.weight i) F) x‖):=by ring
    _≤ |a| * C:=mul_le_mul_of_nonneg_left (hb i j hj x) (abs_nonneg a)
    _≤ C:=by nlinarith
omit [CompactSpace M] in
lemma zOP {F:M→ Space} {P:ℝ} {q:ℕ}
    (hb:A.za1 q 0 1 P F):A.WB 1 q P F:=by
  intro i j hj x _
  have hh:=hb i j (by omega) x
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hh
lemma zT7
    {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    {g:SmoothMetric M} {δ s σ P Q C D e B:ℝ} {m:ℕ}
    (hδ:δ≠ 0) (hδ1:δ^2≤ 1) (hs:0≤ s) (hs1:s≤ 1) (hσ:0 < σ) (hsσ:s≤ σ)
    (hP:0≤ P) (hC:0≤ C) (hD:0≤ D) (he:0≤ e)
    (hmap0:A.za1 2 0 σ P F) (hmap:A.za1 2 m σ C F)
    (hmetric0:A.TW 1 0 Q g.inner)
    (hmetric:A.TW 1 m D g.inner)
    (herror:A.TW s m (δ^2*e) (zaA F-g.inner))
    (hMB:P+(s/σ)*C≤ B) (hHB:Q+s*D+e≤ B):
    A.zcZ s m B (Real.sqrt (1-δ^2) • F)
      (zbZ g.inner δ (Real.sqrt (1-δ^2) • F)):=by
  have hsqrt: |Real.sqrt (1-δ^2)| ≤ 1:=by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hδ1),Real.sqrt_nonneg (1-δ^2),sq_nonneg δ]
  have hbF:=A.ZfC hF hs
    (add_nonneg hP (mul_nonneg (div_nonneg hs hσ.le) hC)) hsqrt
    (A.ZfF hmap0 hmap hσ hs hsσ hP hC)
  have hbH:=A.Za9 hF g.contMDiff hδ hδ1 he herror
  have hh:=A.zia g.contMDiff
    ((A.zo9 g.contMDiff δ (zqU hF (Real.sqrt (1-δ^2)))).sub_section g.contMDiff)
    hs (A.ZhH hs hs1 hD hmetric0 hmetric) hbH
  have hid:g.inner+(zbZ g.inner δ (Real.sqrt (1-δ^2) • F)-g.inner)=
      zbZ g.inner δ (Real.sqrt (1-δ^2) • F):=by abel
  rw [hid] at hh
  exact ⟨fun i j hj x=>(hbF i j hj x).trans hMB,fun i=>(hh i).mono_const hHB⟩
lemma XeN
    {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    {g:SmoothMetric M} {δ s P Q C D e B:ℝ} {m:ℕ}
    (hδ:δ≠ 0) (hδ1:δ^2≤ 1) (hs:0≤ s) (hs1:s≤ 1)
    (hP:0≤ P) (hC:0≤ C) (hD:0≤ D) (he:0≤ e)
    (hmap0:A.za1 2 0 1 P F) (hmap:A.za1 2 m 1 C F)
    (hmetric0:A.TW 1 0 Q g.inner)
    (hmetric:A.TW 1 m D g.inner)
    (herror:A.TW s m (δ^2*e) (zaA F-g.inner))
    (hMB:P+s*C≤ B) (hHB:Q+s*D+e≤ B):
    A.zcZ s m B (Real.sqrt (1-δ^2) • F)
      (zbZ g.inner δ (Real.sqrt (1-δ^2) • F)):=by
  exact A.zT7 hF hδ hδ1 hs hs1 zero_lt_one hs1
    hP hC hD he hmap0 hmap hmetric0 hmetric herror
    (by simpa only [div_one] using hMB) hHB
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance XIy:NormedAddCommGroup TF:=inferInstance
local instance XIz:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XIw: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XIx: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XIA (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XIB (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZT7 (i:A.centers) (c:ℝ) (u: ∀ p:M,CT p):
    A.zbw i (c • u)=c • A.zbw i u:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_mem hx,zdm,Pi.smul_apply,map_smul]
    rw [smul_comm]
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_notMem hx,map_zero,Pi.smul_apply,smul_zero]
lemma ZcP {n:A.centers→ ℕ} {m:ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ)
    (i:A.centers) {Q:Fin 3→ Fin m→ Expression}
    (hQ: ∀ k l,(Q k l).zam univ)
    (x:Base)
    (hrep: ∀ (F:M→ Space),ContMDiff pM sM ∞ F→ ∀ ε:ℝ,
      zb5 Q ε (A.zaj i F) 0 (pI x)=
        A.zbw i (A.zen P ε F) x)
    {F X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hX:ContMDiff pM sM ∞ X) (ε:ℝ):
    zeY Q ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0 (pI x)=
      A.zbw i (A.zdP P ε F X) x:=by
  have hl:=zUw hQ ε 0
    (A.za3 i hF) (A.za3 i hX) x
  have hr:=A.Zhp i x
    (A.ZkW hP ε hF hX ((chart (i:M)).symm x))
  have he:(fun s:ℝ=>zb5 Q ε
      (A.zaj i F+s • A.zaj i X) 0 (pI x))=
      (fun s:ℝ=>A.zbw i (A.zen P ε (F+s • X)) x):=by
    funext s
    rw [← A.zEH]
    exact hrep (F+s • X) (hF.add (zqU hX s)) ε
  rw [he] at hl
  exact hl.unique hr
lemma ZKt {n:A.centers→ ℕ} {m:ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ)
    (i:A.centers) {Q:Fin 3→ Fin m→ Expression}
    (hQ: ∀ k l,(Q k l).zam univ)
    (x:Base)
    (hrep: ∀ (F:M→ Space),ContMDiff pM sM ∞ F→ ∀ ε:ℝ,
      zb5 Q ε (A.zaj i F) 0 (pI x)=
        A.zbw i (A.zen P ε F) x)
    {F X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hX:ContMDiff pM sM ∞ X) (ε:ℝ):
    zc5 Q ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0 (pI x)=
      A.zbw i (A.zdq P ε F X) x:=by
  have hl:=zUz hQ ε 0
    (A.za3 i hF) (A.za3 i hX) x
  have hr:=A.Zhp
    (f:=fun s=>A.zdP P ε (F+s • X) X)
    (f':=(2:ℝ) • A.zdq P ε F X) i x
    (A.ZkX hP ε hF hX ((chart (i:M)).symm x))
  have he:(fun s:ℝ=>zeY Q ε
      (A.zaj i F+s • A.zaj i X)
      (A.zaj i X ∘ pI.symm) 0 (pI x))=
      (fun s:ℝ=>A.zbw i (A.zdP P ε (F+s • X) X) x):=by
    funext s
    rw [← A.zEH]
    exact A.ZcP hP i hQ x hrep
      (hF.add (zqU hX s)) hX ε
  rw [he] at hl
  have hh:=hl.unique hr
  have hs:=congrFun (A.ZT7 i (2:ℝ)
    (A.zdq P ε F X)) x
  rw [hs] at hh
  have hc:=congrArg (fun t:Tensor=>(1/2:ℝ) • t) hh
  simpa only [Pi.smul_apply,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] using hc
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance XqI:NormedAddCommGroup TF:=inferInstance
local instance XqJ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XqG: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XqH: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XqK (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XqL (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zRw {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zb5 Q ε (A.zaj i F) 0 (pI x)=
            A.zbw i (A.zen P ε F) x:=by
  obtain ⟨Q,hQ,hrep⟩:=A.Zlg P hP i
  refine ⟨Q,hQ,?_⟩
  intro F hF x hx ε
  have hc:=isClosed_eq
    ((zwf hQ (A.za3 i hF) ε).continuous.comp
      pI.continuous)
    (A.zq3 i (A.zIa hP hF ε)).continuous
  have hd:Function.support (A.zbk i) ⊆
      {x | zb5 Q ε (A.zaj i F) 0 (pI x)=
        A.zbw i (A.zen P ε F) x}:=
    fun y hy=>hrep F hF y hy ε
  exact closure_minimal hd hc (by rwa [← A.zlN i] at hx)
lemma Zlb {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      (∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zb5 Q ε (A.zaj i F) 0 (pI x)=
            A.zbw i (A.zen P ε F) x)∧
      (∀ (F X:M→ Space),ContMDiff pM sM ∞ F→
        ContMDiff pM sM ∞ X→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zeY Q ε (A.zaj i F)
              (A.zaj i X ∘ pI.symm) 0 (pI x)=
            A.zbw i (A.zdP P ε F X) x)∧
      (∀ (F X:M→ Space),ContMDiff pM sM ∞ F→
        ContMDiff pM sM ∞ X→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zc5 Q ε (A.zaj i F)
              (A.zaj i X ∘ pI.symm) 0 (pI x)=
            A.zbw i (A.zdq P ε F X) x):=by
  obtain ⟨Q,hQ,hvalue⟩:=A.zRw P hP i
  refine ⟨Q,hQ,hvalue,?_,?_⟩
  · intro F X hF hX x hx ε
    exact A.ZcP hP i hQ x
      (fun G hG ε=>hvalue G hG x hx ε) hF hX ε
  · intro F X hF hX x hx ε
    exact A.ZKt hP i hQ x
      (fun G hG ε=>hvalue G hG x hx ε) hF hX ε
public def zk6 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression):Prop:=
  ∀ (F X:M→ Space),ContMDiff pM sM ∞ F→
    ContMDiff pM sM ∞ X→ ∀ i:A.centers,
      ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
        zc5 (Q i) ε (A.zaj i F)
            (A.zaj i X ∘ pI.symm) 0 (pI x)=
          A.zbw i (A.zdq P ε F X) x
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance ZEU:NormedAddCommGroup TF:=inferInstance
local instance XrU:AddCommGroup TF:=
  ZEU.toAddCommGroup
local instance XrV:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XrS: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XrT: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZEV (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XrW (p:M):AddCommGroup (CT p):=
  (ZEV p).toAddCommGroup
local instance XrX (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zPA (i:A.centers) (u v: ∀ p:M,CT p):
    A.zbw i (u+v)=A.zbw i u+A.zbw i v:=by
  have h:=A.zPD i ![u,v]
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using h
lemma Zam (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {x:Base}
    (hx:x∈ (A.zan i:Set Base)):
    RM.za7 (A.zaj i F ∘ pI.symm)
        (pI x)=A.zbw i (zaA F) x:=by
  obtain ⟨p,hp,rfl⟩:=hx
  have hread:=A.zpu i (zaA F) hp
  rw [A.Zag i hF hp,zzB] at hread
  exact hread.symm
lemma XbO {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zfk Q ε (A.zaj i F) (pI x)=
            A.zbw i (A.zcK P ε F) x:=by
  obtain ⟨Q,hQ,hvalue⟩:=A.zRw P hP i
  refine ⟨Q,hQ,?_⟩
  intro F hF x hx ε
  simp only [zfk,Pi.add_apply,zcK,A.zPA,
    A.Zam i hF hx,hvalue F hF x hx ε]
end SmoothingAtlas
end SR.FS
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SM Set Metric
public abbrev zjh:=RVec 4 × RVec 4
public def zg4 (p:zjh):Fin 4→ RVec 4:=
  fun i=>zaQ p.1 p.2 (Pi.single i 1)
lemma zrF:ContDiff ℝ ∞ (fun p:zjh=>NF.gramDet p.1 p.2):=by
  unfold NF.gramDet dotProduct
  fun_prop
lemma zTL {p:zjh} (hp:NF.gramDet p.1 p.2≠ 0):
    ContDiffAt ℝ ∞ zg4 p:=by
  apply contDiffAt_pi.mpr
  intro i
  unfold zg4 zaQ
  have hd:ContDiffAt ℝ ∞ (fun p:zjh=>NF.gramDet p.1 p.2) p:=
    zrF.contDiffAt
  have hX:ContDiffAt ℝ ∞ (fun p:zjh=>p.1) p:=contDiff_fst.contDiffAt
  have hY:ContDiffAt ℝ ∞ (fun p:zjh=>p.2) p:=contDiff_snd.contDiffAt
  apply (contDiffAt_const.sub ?_).sub ?_
  · apply ContDiffAt.fun_smul _ hX
    apply ContDiffAt.fun_div _ hd hp
    unfold dotProduct
    fun_prop
  · apply ContDiffAt.fun_smul _ hY
    apply ContDiffAt.fun_div _ hd hp
    unfold dotProduct
    fun_prop
lemma zOa (p:zjh) (W:RVec 4):
    zaQ p.1 p.2 W= ∑ i:Fin 4,W i • zg4 p i:=by
  have hlin:=zmh p.1 p.2
  have he:W= ∑ i:Fin 4,W i • (Pi.single i 1:RVec 4):=by
    ext j
    simp [Pi.single_apply]
  conv_lhs=>arg 3; rw [he]
  change (hlin.mk' _) (∑ i:Fin 4,W i • Pi.single i 1)=_
  simp only [map_sum,map_smul,IsLinearMap.mk'_apply,zg4]
lemma ZFO (p:zjh) (W:RVec 4):
    ‖zaQ p.1 p.2 W‖ ≤ 4 * ‖zg4 p‖ * ‖W‖ :=by
  rw [zOa]
  calc
    _≤ ∑ i:Fin 4,‖W i • zg4 p i‖ :=norm_sum_le _ _
    _≤ ∑ _i:Fin 4,‖zg4 p‖ * ‖W‖ :=by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_mul (norm_le_pi_norm W i) (norm_le_pi_norm (zg4 p) i)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _=_:=by simp; ring
lemma ZFN (p q:zjh) (W:RVec 4):
    ‖zaQ p.1 p.2 W - zaQ q.1 q.2 W‖ ≤
      4 * ‖zg4 p - zg4 q‖ * ‖W‖ :=by
  rw [zOa,zOa,← Finset.sum_sub_distrib]
  calc
    _=‖∑ i:Fin 4,W i • (zg4 p i-zg4 q i)‖ :=by simp [smul_sub]
    _≤ ∑ i:Fin 4,‖W i • (zg4 p i-zg4 q i)‖ :=norm_sum_le _ _
    _≤ ∑ _i:Fin 4,‖zg4 p-zg4 q‖ * ‖W‖ :=by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_mul (norm_le_pi_norm W i)
        (norm_le_pi_norm (zg4 p-zg4 q) i)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _=_:=by simp; ring
lemma zSW (R c:ℝ) (hc:0 < c):
    ∃ L D:ℝ,0≤ L∧0≤ D∧ ∀ (p q:zjh),
      ‖p‖ ≤ R→ c≤ NF.gramDet p.1 p.2→
      ‖q‖ ≤ R→ c≤ NF.gramDet q.1 q.2→ ∀ W Z:RVec 4,
      ‖zaQ p.1 p.2 W - zaQ q.1 q.2 Z‖ ≤
        L * ‖p-q‖ * ‖W‖ + D * ‖W-Z‖ :=by
  let K:Set zjh:=closedBall 0 R ∩ {p | c≤ NF.gramDet p.1 p.2}
  have hK:IsCompact K:=(isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const zrF.continuous)
  have hne (p:zjh) (hp:p∈ K):NF.gramDet p.1 p.2≠ 0:=
    (hc.trans_le hp.2).ne'
  have hloc:LocallyLipschitzOn K zg4:=by
    intro p hp
    obtain ⟨L,U,hU,hL⟩:=((zTL (hne p hp)).of_le
      (show (1:ℕ∞ω)≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨L,U,Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds hU) (fun _ h=>h),hL⟩
  obtain ⟨L,hL⟩:=hloc.exists_lipschitzOnWith_of_compact hK
  have hcont:ContinuousOn zg4 K:=fun p hp=>
    (zTL (hne p hp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩:=hK.exists_bound_of_continuousOn hcont
  refine ⟨4*(L:ℝ),4*max D 0,by positivity,by positivity,?_⟩
  intro p q hp hpD hq hqD W Z
  have hpK:p∈ K:=⟨by simpa only [mem_closedBall,dist_zero_right] using hp,hpD⟩
  have hqK:q∈ K:=⟨by simpa only [mem_closedBall,dist_zero_right] using hq,hqD⟩
  have hcols:‖zg4 p-zg4 q‖ ≤ (L:ℝ)*‖p-q‖ :=by
    simpa only [dist_eq_norm] using hL.dist_le_mul p hpK q hqK
  have hdecomp:zaQ p.1 p.2 W-zaQ q.1 q.2 Z=
      (zaQ p.1 p.2 W-zaQ q.1 q.2 W) +
        zaQ q.1 q.2 (W-Z):=by
    rw [(zmh q.1 q.2).map_sub]
    abel
  rw [hdecomp]
  calc
    _≤ ‖zaQ p.1 p.2 W-zaQ q.1 q.2 W‖ +
        ‖zaQ q.1 q.2 (W-Z)‖ :=norm_add_le _ _
    _≤ 4*‖zg4 p-zg4 q‖*‖W‖ + 4*‖zg4 q‖*‖W-Z‖ :=
      add_le_add (ZFN p q W) (ZFO q (W-Z))
    _≤ (4*(L:ℝ))*‖p-q‖*‖W‖ + (4*max D 0)*‖W-Z‖ :=by
      have hcq:=(hD q hqK).trans (le_max_left D 0)
      nlinarith [mul_le_mul_of_nonneg_right hcols (show 0≤ 4*‖W‖ by positivity),
        mul_le_mul_of_nonneg_right hcq (show 0≤ 4*‖W-Z‖ by positivity)]
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SM Set Metric
lemma zHy (R c:ℝ) (hc:0 < c):
    ∃ η:ℝ,0 < η∧η≤ 1∧ ∀ p q:zjh,
      ‖p‖ ≤ R→ c≤ NF.gramDet p.1 p.2→ ‖p-q‖ ≤ η→
      ‖q‖ ≤ R+1∧c/2≤ NF.gramDet q.1 q.2:=by
  obtain ⟨L,hL⟩:=zrF.contDiffOn.exists_lipschitzOnWith
    (show (∞ :ℕ∞ω)≠ 0 by simp) (convex_closedBall (0:zjh) (R+1))
    (isCompact_closedBall _ _)
  let η:ℝ:=min 1 (c/(2*((L:ℝ)+1)))
  have hη:0 < η:=lt_min zero_lt_one (div_pos hc (by positivity))
  refine ⟨η,hη,min_le_left _ _,fun p q hp hpD hpq=> ?_⟩
  have hq:‖q‖ ≤ R+1:=by
    calc ‖q‖ ≤ ‖p‖+‖q-p‖ :=norm_le_insert' q p
         _=‖p‖+‖p-q‖ :=by rw [norm_sub_rev q p]
         _≤ R+1:=add_le_add hp (hpq.trans (min_le_left _ _))
  have hpK:p∈ closedBall 0 (R+1):=by
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hqK:q∈ closedBall 0 (R+1):=by simpa only [mem_closedBall,dist_zero_right] using hq
  have hl: |NF.gramDet p.1 p.2-NF.gramDet q.1 q.2| ≤ (L:ℝ)*‖p-q‖ :=by
    simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs] using hL.dist_le_mul p hpK q hqK
  have hηc:(L:ℝ)*η≤ c/2:=by
    have hmin:η≤ c/(2*((L:ℝ)+1)):=min_le_right _ _
    have hmul:=(le_div_iff₀ (show 0 < 2*((L:ℝ)+1) by positivity)).mp hmin
    nlinarith [hη.le]
  refine ⟨hq,?_⟩
  have hdiff:=(le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hpq L.coe_nonneg))
  linarith
lemma ZV0 (R c:ℝ) (hc:0 < c):
    ∃ η L D:ℝ,0 < η∧η≤ 1∧0≤ L∧0≤ D∧
      ∀ p q:zjh,‖p‖ ≤ R→ c≤ NF.gramDet p.1 p.2→
        ‖p-q‖ ≤ η→ ∀ W Z:RVec 4,
        ‖zaQ p.1 p.2 W-zaQ q.1 q.2 Z‖ ≤
          L*‖p-q‖*‖W‖+D*‖W-Z‖ :=by
  obtain ⟨η,hη,hη1,hηb⟩:=zHy R c hc
  obtain ⟨L,D,hL,hD,hb⟩:=zSW (R+1) (c/2) (half_pos hc)
  refine ⟨η,L,D,hη,hη1,hL,hD,fun p q hp hpD hpq W Z=> ?_⟩
  obtain ⟨hq,hqD⟩:=hηb p q hp hpD hpq
  exact hb p q (by linarith) (by linarith) hq hqD W Z
lemma ZGl (R c:ℝ) (hc:0 < c) (A:ℝ) (hA:0≤ A):
    ∃ η C:ℝ,0 < η∧0≤ C∧ ∀ (z:ℝ),0 < z→ z≤ 1→ z^4≤ η→
      ∀ (p q:zjh) (W Z:RVec 4),‖p‖ ≤ R→
        c≤ NF.gramDet p.1 p.2→ ‖p-q‖ ≤ z^4→
        ‖W‖ ≤ A/z^2→ ‖W-Z‖ ≤ z^4→
        ‖zaQ p.1 p.2 W-zaQ q.1 q.2 Z‖ ≤ C*z^2:=by
  obtain ⟨η,L,D,hη,_,hL,hD,hb⟩:=ZV0 R c hc
  refine ⟨η,L*A+D,hη,by positivity,fun z hz hz1 hzη p q W Z hp hpD hpq hW hWZ=> ?_⟩
  have hh:=hb p q hp hpD (hpq.trans hzη) W Z
  have hz42:z^4≤ z^2:=pow_le_pow_of_le_one hz.le hz1 (by norm_num:2≤ 4)
  calc
    _≤ L*‖p-q‖*‖W‖+D*‖W-Z‖ :=hh
    _≤ L*z^4*(A/z^2)+D*z^4:=by gcongr
    _≤ L*z^4*(A/z^2)+D*z^2:=by gcongr
    _=(L*A+D)*z^2:=by field_simp [hz.ne']
end SR.RM
namespace SR.RM
open SM zai Set
public def zaX (F:RField 4) (p:Base):zjh:=
  (zaa dx F p,zaa dy F p)
public def zd0 (F:RField 4) (p:Base):Fin 3→ RVec 4:=
  ![zaa dx (zaa dx F) p,
    zaa dx (zaa dy F) p,
    zaa dy (zaa dy F) p]
lemma Zec (F:RField 4) (p:Base) (i:Fin 3):
    zak F p i=
      zaQ (zaX F p).1 (zaX F p).2 (zd0 F p i):=by
  fin_cases i <;> rfl
lemma Zfq (R c A:ℝ) (hc:0 < c) (hA:0≤ A):
    ∃ η C:ℝ,0 < η∧0≤ C∧ ∀ (z:ℝ),0 < z→ z≤ 1→ z^4≤ η→
      ∀ (F G:RField 4) (p:Base),‖zaX F p‖ ≤ R→
      c≤ NF.gramDet (zaX F p).1 (zaX F p).2→
      ‖zaX F p-zaX G p‖ ≤ z^4→
      ‖zd0 F p‖ ≤ A/z^2→
      ‖zd0 F p-zd0 G p‖ ≤ z^4→
      ‖zak F p-zak G p‖ ≤ C*z^2:=by
  obtain ⟨η,C,hη,hC,hb⟩:=ZGl R c hc A hA
  refine ⟨η,C,hη,hC,fun z hz hz1 hzη F G p hp hpD hpq hH hHG=> ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,Zec]
  exact hb z hz hz1 hzη _ _ _ _ hp hpD hpq
    ((norm_le_pi_norm _ i).trans hH) ((norm_le_pi_norm _ i).trans hHG)
end SR.RM
end
section
open Set
open scoped Topology BigOperators Matrix
namespace SR.RM
open SM
lemma ZaO (X:RVec 4):‖X‖ ≤ 1+X ⬝ᵥ X:=by
  have hsum:0≤ X ⬝ᵥ X:=Finset.sum_nonneg (fun j _=>mul_self_nonneg (X j))
  apply (pi_norm_le_iff_of_nonneg (by linarith:0≤ 1+X ⬝ᵥ X)).mpr
  intro i
  have hi:X i*X i≤ X ⬝ᵥ X:=
    Finset.single_le_sum (fun j _=>mul_self_nonneg (X j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|X i|-1/2),sq_abs (X i)]
lemma ZyM (F:RField 4) (p:Base):
    ‖zaX F p‖ ≤ 1+‖za7 F p‖ :=by
  apply (max_le_iff).mpr
  constructor
  · have h:=(le_abs_self (za7 F p 0)).trans
      (norm_le_pi_norm (za7 F p) (0:Fin 3))
    exact (ZaO _).trans (by
      change 1+za7 F p 0≤ _
      linarith)
  · have h:=(le_abs_self (za7 F p 2)).trans
      (norm_le_pi_norm (za7 F p) (2:Fin 3))
    exact (ZaO _).trans (by
      change 1+za7 F p 2≤ _
      linarith)
lemma ZAf (F:RField 4) (p:Base):
    NF.gramDet (zaX F p).1 (zaX F p).2=
      za7 F p 0*za7 F p 2-(za7 F p 1)^2:=rfl
lemma Zpb {T:Set zae.Tensor} (hT:IsCompact T)
    (hpos: ∀ H∈ T,0 < H 0*H 2-(H 1)^2):
    ∃ ε R c:ℝ,0 < ε∧0 < R∧0 < c∧
      ∀ (F:RField 4) (p:Base) (H:zae.Tensor),H∈ T→
      ‖za7 F p-H‖ < ε→
      ‖zaX F p‖ ≤ R∧c≤ NF.gramDet
        (zaX F p).1 (zaX F p).2:=by
  let det:zae.Tensor→ ℝ:=fun H=>H 0*H 2-(H 1)^2
  have hd:Continuous det:=by unfold det; fun_prop
  by_cases hne:T.Nonempty
  · obtain ⟨H₀,hH₀,hmin⟩:=hT.exists_isMinOn hne hd.continuousOn
    let c:=det H₀/2
    have hc:0 < c:=half_pos (hpos H₀ hH₀)
    have hs:T ⊆ {H | c < det H}:=by
      intro H hH
      exact (half_lt_self (hpos H₀ hH₀)).trans_le (hmin hH)
    obtain ⟨ε,hε,hthick⟩:=hT.exists_thickening_subset_open
      (isOpen_lt continuous_const hd) hs
    obtain ⟨B,hB⟩:=hT.exists_bound_of_continuousOn continuousOn_id
    let R:= |B|+2
    have hR:0 < R:=by dsimp [R]; positivity
    refine ⟨min ε 1,R,c,lt_min hε zero_lt_one,hR,hc,?_⟩
    intro F p H hH hclose
    have hclose1:‖za7 F p-H‖ ≤ 1:=
      (hclose.trans_le (min_le_right _ _)).le
    have hmetric:‖za7 F p‖ ≤ |B|+1:=by
      calc
        ‖za7 F p‖ =‖(za7 F p-H)+H‖ :=by congr 1; abel
        _≤ ‖za7 F p-H‖+‖H‖ :=norm_add_le _ _
        _≤ 1+B:=add_le_add hclose1 (hB H hH)
        _≤ |B|+1:=by linarith [le_abs_self B]
    refine ⟨(ZyM F p).trans (by dsimp [R]; linarith),?_⟩
    rw [ZAf]
    exact (hthick (Metric.mem_thickening_iff.mpr
      ⟨H,hH,by simpa only [dist_eq_norm] using hclose.trans_le (min_le_left _ _)⟩)).le
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,?_⟩
    intro F p H hH _
    exact False.elim (hne ⟨H,hH⟩)
end SR.RM
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open SM RM zai JP JP.Perturbation
local instance XrI:NormedAddCommGroup TF:=inferInstance
local instance XrJ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XrG: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XrH: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XrK (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XrL (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zav (i:A.centers):
    (zad (A.zan i):Set SM.Base) ⊆ zeA (i:M):=by
  rintro x ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hs:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support i hp
  rw [← zjr]
  exact (ccV (i:M)).map_source hs
lemma ZE6 {V:M→ Space}
    (hV:ContMDiff pM sM ∞ V) (i:A.centers) {x:SM.Base}
    (hx:x∈ (zad (A.zan i):Set SM.Base)):
    za7 (sC ∘ A.zab i V) x=
      A.zaw i (zaA V) x:=by
  obtain ⟨y,hy,rfl⟩:=hx
  rw [← A.zei]
  simpa only [zaw,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using
    A.Zam i hV hy
lemma Zaj (g:SmoothMetric M):
    ∃ ε R c:ℝ,0 < ε∧0 < R∧0 < c∧
      ∀ V:M→ Space,ContMDiff pM sM ∞ V→
      ∀ b:ℝ,0≤ b→ b < ε→
      A.TW 1 0 b (zaA V-g.inner)→
      ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      ‖zaX (sC ∘ A.zab i V) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i V) x).1
          (zaX (sC ∘ A.zab i V) x).2:=by
  let T:Set zae.Tensor:= ⋃ i:A.centers,
    A.zaw i g.inner '' (zad (A.zan i):Set SM.Base)
  have hT:IsCompact T:=isCompact_iUnion (fun i=>
    (zad (A.zan i)).isCompact.image (A.zkg i g.contMDiff).continuous)
  have hpos: ∀ H∈ T,0 < H 0*H 2-(H 1)^2:=by
    intro H hH
    obtain ⟨i,hi⟩:=mem_iUnion.mp hH
    obtain ⟨x,hx,rfl⟩:=hi
    rw [A.zxZ g i hx]
    exact (zzi g (i:M) (A.Zav i hx)).2
  obtain ⟨ε,R,c,hε,hR,hc,hmargin⟩:=Zpb hT hpos
  choose D hD hread using fun i:A.centers=>A.zq6 i 0
  have heps (i:A.centers):0 < ε/(1+D i):=div_pos hε (by linarith [hD i])
  obtain ⟨ρ,hρ,_,hρall⟩:=zgo (fun i=>ε/(1+D i)) heps
  refine ⟨ρ,R,c,hρ,hR,hc,?_⟩
  intro V hV b hb hbρ hclose i x hx
  apply hmargin (sC ∘ A.zab i V) x (A.zaw i g.inner x)
    (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩)
  have hlocal:=hread i (zaA V-g.inner) 1 b zero_lt_one le_rfl hb
    ((A.zgL hV).sub_section g.contMDiff) hclose
  have hh:=hlocal.norm_le (mem_univ x)
  rw [A.ZhA] at hh
  rw [A.ZE6 hV i hx]
  have hb':=(lt_div_iff₀ (by linarith [hD i]:0 < 1+D i)).mp
    (hbρ.trans_le (hρall i))
  exact hh.trans_lt (by nlinarith)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.JP
open RM
lemma Zah {F:Base→ Space} {T:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hT:ContDiff ℝ ∞ T) (x:Base):
    za7 ((F ∘ T) ∘ pI.symm) (pI x)=
      zhD T x
        (za7 (F ∘ pI.symm) (pI (T x))):=by
  let τ:SM.Base→ SM.Base:=
    pI ∘ T ∘ pI.symm
  have hτ:ContDiff ℝ ∞ τ:=pI.contDiff.comp
    (hT.comp pI.symm.contDiff)
  have he:(F ∘ pI.symm) ∘ τ=
      (F ∘ T) ∘ pI.symm:=by
    funext p
    simp [τ]
  rw [← he,ZNx
    ((hF.comp pI.symm.contDiff).differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  have hd:fderiv ℝ τ (pI x)=zpv T x:=by
    dsimp [τ]
    rw [fderiv_comp _ (pI.differentiableAt)
      ((hT.comp pI.symm.contDiff).differentiable (by simp) _),
      fderiv_comp _ (hT.differentiable (by simp) _) pI.symm.differentiableAt]
    simp only [LinearIsometryEquiv.fderiv,LinearIsometryEquiv.symm_apply_apply]
    rfl
  simp only [zae.zcS,hd,τ,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply,zhD]
lemma Zai {F H:Base→ Space} {T:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hT:ContDiff ℝ ∞ T) {x:Base}
    (hrel:H=ᶠ[𝓝 x] F ∘ T):
    za7 (H ∘ pI.symm) (pI x)=
      zhD T x
        (za7 (F ∘ pI.symm) (pI (T x))):=by
  have hh:H ∘ pI.symm=ᶠ[𝓝 (pI x)]
      (F ∘ T) ∘ pI.symm:=
    hrel.comp_tendsto (by simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (pI.symm.continuous.tendsto (pI x)))
  rw [← Zah hF hT]
  ext i
  simp only [zmg,zaq,SM.zaa,hh.fderiv_eq]
namespace Perturbation
lemma ZrJ {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    {T S:Base→ Base} (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,T ∘ S=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x)) (z:ℝ) {x:Base} (hx:x∈ U):
    zfk (zk4 P T S) z H (pI x)=
      zhD T x (zfk P z G (pI (T x))):=by
  have hh:H=ᶠ[𝓝 x] G ∘ T:=by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hrel y hy
  simp only [zfk,Pi.add_apply,map_add]
  rw [Zai hG hT hh,
    ZhD P hT hS hU hST hTS hG hH hrel z 0 hx]
lemma Zsf {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    {T S:Base→ Base} (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,T ∘ S=ᶠ[𝓝 (T x)] id)
    {G H V W:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hV:ContDiff ℝ ∞ V)
    (hbase: ∀ x∈ U,H x=G (T x)) (hvalue: ∀ x∈ U,W x=V (T x))
    (B:Base→ zae.Tensor) (z:ℝ) {x:Base} (hx:x∈ U):
    za7 (W ∘ pI.symm) (pI x) -
        zfk (zk4 P T S) z H (pI x) -
        zhD T x (B (T x))=
      zhD T x
        (za7 (V ∘ pI.symm) (pI (T x)) -
          zfk P z G (pI (T x)) - B (T x)):=by
  have hv:W=ᶠ[𝓝 x] V ∘ T:=by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hvalue y hy
  rw [Zai hV hT hv,
    ZrJ P hT hS hU hST hTS hG hH hbase z hx,map_sub,map_sub]
end Perturbation
end SR.JP
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR.JP
open WE
public def zPG (k l:Fin 3):zae.Tensor→L[ℝ] zae.Tensor:=
  (ContinuousLinearMap.proj l).smulRight (Pi.single k 1)
lemma ZT8 (T:Base→ Base) (x:Base):
    zhD T x=
      ∑ k:Fin 3,∑ l:Fin 3,
        zs3 T k l x • zPG k l:=by
  ext A k
  simp only [sum_apply,smul_apply,
    Finset.sum_apply,Pi.smul_apply,zPG,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    Pi.single_apply]
  simp only [mul_ite,mul_one,mul_zero]
  have hi (j:Fin 3):
      (∑ l:Fin 3,if k=j then zs3 T j l x * A l else 0)=
        if k=j then ∑ l:Fin 3,zs3 T j l x * A l else 0:=by
    split_ifs <;> simp_all
  simp_rw [hi]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact (zPF T x A k).symm
lemma zBL {T:Base→ Base} (hT:ContDiff ℝ ∞ T):
    ContDiff ℝ ∞ (zhD T):=by
  have he:zhD T=fun x=>
      ∑ k:Fin 3,∑ l:Fin 3,
        zs3 T k l x • zPG k l:=
    funext (ZT8 T)
  rw [he]
  apply ContDiff.sum
  intro k _
  apply ContDiff.sum
  intro l _
  exact (Zhu hT k l).smul contDiff_const
lemma Zza {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {V W:Set Base} (hV:IsOpen V) (hVc:IsCompact (closure V))
    (hW:IsOpen W) (hVW:MapsTo T V W) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ zae.Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiffOn ℝ ∞ f W→
      WB W s m C f→
      WB V s m (D*C) (fun x=>zhD T x (f (T x))):=by
  obtain ⟨B,hB,hTb⟩:=zeX hV isOpen_univ hVc
    subset_closure (subset_univ _) hT.contDiffOn m
  obtain ⟨J,hJ,hJb⟩:=zeX hV isOpen_univ hVc
    subset_closure (subset_univ _) (zBL hT).contDiffOn m
  refine ⟨2^m*J*((m.factorial:ℝ)*B^m),by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hc:=hb.zgY hV.uniqueDiffOn hW.uniqueDiffOn hs hs1 hB hC
    hT.contDiffOn hf hVW (fun j _ hj x hx=>by
      simpa only [one_pow,one_mul] using hTb 1 zero_le_one le_rfl j hj x hx)
  have hh:=(hJb s hs.le hs1).clm_apply hV.uniqueDiffOn hs.le (zero_le_one.trans hJ)
    (by positivity) (zBL hT).contDiffOn
    (hf.comp hT.contDiffOn hVW) hc
  convert hh using 1 <;> first | rfl | ring
end SR.JP
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open RM zbh JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zbC (i:A.centers) (T:JP.Base→ JP.Base)
    (g:SmoothMetric M) (x:SM.Base):zae.Tensor:=
  zhD T (zac.symm x)
    (A.zbw i g.inner (T (zac.symm x)))
lemma zNh (i:A.centers) {T:JP.Base→ JP.Base}
    (hT:ContDiff ℝ ∞ T) (g:SmoothMetric M):ContDiff ℝ ∞ (A.zbC i T g):=
  ((zBL hT).clm_apply
    ((A.zq3 i g.contMDiff).comp hT)).comp zac.symm.contDiff
lemma Zb9 (i:A.centers) {T:JP.Base→ JP.Base}
    (hT:ContDiff ℝ ∞ T) {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:JP.Base}
    (hp:A.zbk i (T p)≠ 0):
    za7 (A.zao i T F) (zac p)=
      A.zbC i T g (zac p):=by
  have hm:g.inner=zaA F:=by
    funext q
    ext v w
    exact (hF.2 q v w).symm
  change za7 ((A.zaj i F ∘ T) ∘ pI.symm)
    (pI p)=_
  rw [Zah (A.za3 i hF.1) hT p,
    A.Zan i hF.1 hp,← hm]
  simp only [zbC,zac.symm_apply_apply]
lemma ZIG (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:SM.Base} (hp:A.zbk i (T (zac.symm p))≠ 0):
    za7 (A.zao i T F)=ᶠ[𝓝 p] A.zbC i T g:=by
  have hc:Continuous (fun x:SM.Base=>A.zbk i (T (zac.symm x))):=
    (A.zjk i).continuous.comp (hT.continuous.comp zac.symm.continuous)
  filter_upwards [((isOpen_ne:IsOpen {r:ℝ | r≠ 0}).preimage hc).mem_nhds hp] with x hx
  have hh:=A.Zb9 i hT hF (p:=zac.symm x) hx
  rw [zac.apply_symm_apply] at hh
  exact hh
lemma zsF (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:SM.Base} (hp:A.zbk i (T (zac.symm p))≠ 0):
    zco (zaq (A.zao i T F) SM.dx SM.dx)
      (zaq (A.zao i T F) SM.dx SM.dy)
      (zaq (A.zao i T F) SM.dy SM.dy) p=
    zco (fun x=>A.zbC i T g x 0)
      (fun x=>A.zbC i T g x 1) (fun x=>A.zbC i T g x 2) p:=by
  have hg:=A.ZIG i hT hF hp
  apply zJN
  · exact hg.mono (fun x hx=>congrFun hx 0)
  · exact hg.mono (fun x hx=>congrFun hx 1)
  · exact hg.mono (fun x hx=>congrFun hx 2)
end SmoothingAtlas
end SR.FS
end
section
open scoped Matrix
namespace SR.zae
open SM
lemma zWj (L:Base→L[ℝ] Base) (H:Tensor) (v w:Base):
    evaluate (pullback L H) v w=evaluate H (L v) (L w):=by
  have hL (u:Base):L u=u.1 • L dx + u.2 • L dy:=by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [dx,dy]
  change evaluate H (L dx) (L dx) * v.1 * w.1 +
    evaluate H (L dx) (L dy) * (v.1*w.2+v.2*w.1) +
    evaluate H (L dy) (L dy) * v.2 * w.2=evaluate H (L v) (L w)
  rw [hL v,hL w]
  simp only [evaluate,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
lemma ZKU (L:Base→L[ℝ] Base) (hL:Function.Injective L) {H:Tensor}
    (hH:0 < H 0∧0 < H 0*H 2-(H 1)^2):
    0 < pullback L H 0∧0 < pullback L H 0*pullback L H 2-(pullback L H 1)^2:=by
  apply (zvo _).mp
  intro v hv
  rw [zWj]
  apply (zvo H).mpr hH
  intro hz
  exact hv (hL (by simpa using hz))
end SR.zae
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open RM zbh JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zAL (i:A.centers) (g:SmoothMetric M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:JP.Base} (hp:p∈ e.target) (hactive:A.zbk i (e.symm p)≠ 0):
    0 < A.zbC i e.symm g (zac p) 0∧
      0 < A.zbC i e.symm g (zac p) 0 *
        A.zbC i e.symm g (zac p) 2 -
          (A.zbC i e.symm g (zac p) 1)^2:=by
  have hpt:e.symm p∈ (A.zan i:Set JP.Base):=by
    rw [← A.zlN i]
    exact subset_tsupport (A.zbk i) hactive
  have hmode:pI (e.symm p)∈
      (JP.Perturbation.zad (A.zan i):Set SM.Base):=
    ⟨e.symm p,hpt,rfl⟩
  have hm:=A.zxZ g i hmode
  have hpositive:=zzi g (i:M) (A.Zav i hmode)
  have hold:0 < A.zbw i g.inner (e.symm p) 0∧
      0 < A.zbw i g.inner (e.symm p) 0 * A.zbw i g.inner (e.symm p) 2 -
        (A.zbw i g.inner (e.symm p) 1)^2:=by
    rw [← hm] at hpositive
    simpa only [zaw,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hpositive
  have hinv:e ∘ e.symm=ᶠ[𝓝 p] id:=by
    filter_upwards [e.open_target.mem_nhds hp] with q hq
    exact e.right_inv hq
  have hcomp:(fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p)=
      ContinuousLinearMap.id ℝ JP.Base:=by
    rw [← fderiv_comp p (he.differentiable (by simp) _) (hi.differentiable (by simp) _),
      hinv.fderiv_eq,fderiv_id]
  have hdi:Function.Injective (fderiv ℝ e.symm p):=by
    intro u v huv
    have hh:=congrArg (fderiv ℝ e (e.symm p)) huv
    change ((fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p)) u=
      ((fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p)) v at hh
    simpa only [hcomp,ContinuousLinearMap.id_apply] using hh
  have hL:Function.Injective (zpv e.symm p):=
    pI.injective.comp (hdi.comp pI.symm.injective)
  have hh:=zae.ZKU (zpv e.symm p) hL hold
  simpa only [zbC,zac.symm_apply_apply,zhD] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open RM zbh NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zNg (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:SM.Base} (hp:A.zbk i (T (zac.symm p))≠ 0):
    gramDet (SM.zaa SM.dx (A.zao i T F) p)
      (SM.zaa SM.dy (A.zao i T F) p)=
    A.zbC i T g p 0 * A.zbC i T g p 2 -
      (A.zbC i T g p 1)^2:=by
  have hm:=A.Zb9 i hT hF (p:=zac.symm p) hp
  rw [zac.apply_symm_apply] at hm
  have hh:=congrArg (fun H:zae.Tensor=>H 0*H 2-(H 1)^2) hm
  exact hh
end SmoothingAtlas
end SR.FS
namespace SR.RM
open SM NF
lemma zzh (F:RField 4) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
      zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p *
        gramDet (zaa dx F p) (zaa dy F p):=by
  change _=(_ / gramDet (zaa dx F p) (zaa dy F p)) * _
  exact (div_mul_cancel₀ _ hD).symm
end SR.RM
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.RM
open SM NF
lemma ZNH {F:RField 4} {v w:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hv:ContDiff ℝ ∞ v) (hw:ContDiff ℝ ∞ w)
    {p:Base} (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>zaf F (v q) (w q) q) p:=by
  have hDF:=hF.fderiv_right (m:= ∞) (by simp)
  have hDDF:=hDF.fderiv_right (m:= ∞) (by simp)
  have heq:(fun q=>zaf F (v q) (w q) q)=
      fun q=>zaQ (zaa dx F q) (zaa dy F q)
        (fderiv ℝ (fderiv ℝ F) q (v q) (w q)):=by
    funext q
    unfold zaf
    rw [zu0 ((hDF.differentiable (by simp)) q)]
  rw [heq]
  exact zgI (zbK hF dx).contDiffAt
    (zbK hF dy).contDiffAt
    ((hDDF.clm_apply hv).clm_apply hw).contDiffAt hD
end SR.RM
namespace SR.FS
open RM SM NF zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zAQ (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:SM.Base} (hp:zac.symm p∈ e.target)
    (ha:A.zbk i (e.symm (zac.symm p))≠ 0):
    gramDet (zaa dx (A.zao i e.symm F) p)
      (zaa dy (A.zao i e.symm F) p)≠ 0:=by
  rw [A.zNg i hi hF ha]
  have hh:=(A.zAL i g e he hi hp ha).2.ne'
  simpa only [zac.apply_symm_apply] using hh
lemma ZI7 (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm)
    {K:Set SM.Base} (hK:IsCompact K)
    (hKt: ∀ p∈ K,zac.symm p∈ e.target)
    (hKa: ∀ p∈ K,A.zbk i (e.symm (zac.symm p))≠ 0):
    ∃ β:SM.Base→ ℝ,ContDiff ℝ ∞ β∧HasCompactSupport β∧
      (∀ p∈ K,β p=1)∧ ∀ p∈ tsupport β,
        zac.symm p∈ e.target∧A.zbk i (e.symm (zac.symm p))≠ 0:=by
  let U:Set SM.Base:=zac.symm ⁻¹' e.target ∩
    {p | A.zbk i (e.symm (zac.symm p))≠ 0}
  have hU:IsOpen U:=(e.open_target.preimage zac.symm.continuous).inter
    (isOpen_ne.preimage ((A.zjk i).continuous.comp
      (hi.continuous.comp zac.symm.continuous)))
  obtain ⟨β,hβ,hβc,_,hβs,hβone⟩:=zax.zky hK hU
    (fun p hp=>⟨hKt p hp,hKa p hp⟩)
  exact ⟨β,hβ,hβc,hβone,fun p hp=>hβs hp⟩
public def zxg (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (β:SM.Base→ ℝ) (F:M→ Space) (v w:SM.Base→ SM.Base):M→ Space:=
  restore (i:M) (A.outer i) (fun x=>sC.symm
    (β (zac (e x)) • zaf (A.zao i e.symm F)
      (v (zac (e x))) (w (zac (e x))) (zac (e x))))
lemma ZIv (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {β:SM.Base→ ℝ} (hβ:ContDiff ℝ ∞ β)
    (hs: ∀ p∈ tsupport β,zac.symm p∈ e.target∧
      A.zbk i (e.symm (zac.symm p))≠ 0)
    {v w:SM.Base→ SM.Base} (hv:ContDiff ℝ ∞ v) (hw:ContDiff ℝ ∞ w):
    ContMDiff pM sM ∞ (A.zxg i e β F v w):=by
  have hB:ContDiff ℝ ∞ (fun p=>β p •
      zaf (A.zao i e.symm F) (v p) (w p) p):=by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp:p∈ tsupport β
    · exact hβ.contDiffAt.smul (ZNH
        (A.zfM i hi hF.1) hv hw (A.zAQ i e he hi hF
          (hs p hp).1 (hs p hp).2))
    · apply (contDiffAt_const (c:=(0:Vec))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
      simp only [Pi.zero_apply] at hq
      simp only [hq,zero_smul]
  exact ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (sC.symm.contDiff.comp (hB.comp (zac.contDiff.comp he)))
omit [CompactSpace M] in
lemma Zb3 (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (β:SM.Base→ ℝ) (F:M→ Space) (v w:SM.Base→ SM.Base)
    {p:M} (hp:p∈ (chart (i:M)).source) (ho:A.outer i p=1)
    (hβ:β (zac (e (chart (i:M) p)))=1):
    sC (A.zxg i e β F v w p)=
      zaf (A.zao i e.symm F)
        (v (zac (e (chart (i:M) p)))) (w (zac (e (chart (i:M) p))))
        (zac (e (chart (i:M) p))):=by
  simp only [zxg,restore,indicator_of_mem hp,ho,hβ,one_smul,
    sC.apply_symm_apply]
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Matrix
namespace SR.VF
open SM RM NF
lemma ZuQ (W n:Vec) (hn:n ⬝ᵥ n=1):
    (W ⬝ᵥ n)^2≤ W ⬝ᵥ W:=by
  have h:0≤ (W-(W ⬝ᵥ n) • n) ⬝ᵥ (W-(W ⬝ᵥ n) • n):=
    Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hn,dotProduct_comm n W] at h
  nlinarith
lemma Zfn {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base):
    zaf F v v p ⬝ᵥ zaf F w w p -
      zaf F v w p ⬝ᵥ zaf F v w p=
    (v.1*w.2-v.2*w.1)^2 *
      (zaf F dx dx p ⬝ᵥ zaf F dy dy p -
        zaf F dx dy p ⬝ᵥ zaf F dx dy p):=by
  conv_lhs=>
    simp only [zoi hF v v,zoi hF w w,
      zoi hF v w]
  simp only [zak,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (zaf F dy dy p) (zaf F dx dx p),
    dotProduct_comm (zaf F dx dy p) (zaf F dx dx p),
    dotProduct_comm (zaf F dy dy p) (zaf F dx dy p)]
  ring
lemma ZHo {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base) (kappa:ℝ)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hA:zaf F v v p≠ 0)
    (hk:zco (zaq F dx dx) (zaq F dx dy)
      (zaq F dy dy) p=kappa*gramDet (zaa dx F p) (zaa dy F p)):
    zbs F v w p kappa≤
      zaf F v v p ⬝ᵥ zaf F w w p:=by
  have hg:=Zfn hF p v w
  rw [zwE hF p hD,hk] at hg
  have hgram:gramDet (zaa v F p) (zaa w F p)=
      (v.1*w.2-v.2*w.1)^2*gramDet (zaa dx F p) (zaa dy F p):=by
    rw [zh1 F v,zh1 F w,zuc]
  have hp:=ZuQ (zaf F v w p)
    (normalize (zaf F v v p)) (zo8 hA)
  unfold zbs
  rw [hgram]
  nlinarith
lemma ZHp {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base) (kappa:ℝ)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hA:zaf F v v p≠ 0)
    (hk:zco (zaq F dx dx) (zaq F dx dy)
      (zaq F dy dy) p=kappa*gramDet (zaa dx F p) (zaa dy F p))
    (hQ:0 < zbs F v w p kappa):
    0 < zaf F w w p ⬝ᵥ normalize (zaf F v v p):=by
  have hp:=hQ.trans_le (ZHo hF p v w kappa hD hA hk)
  rw [normalize,dotProduct_smul,dotProduct_comm (zaf F w w p)]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (zhu hA))) hp
end SR.VF
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.VF
open SM RM NF zai
lemma zAx {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base) (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    zbs F v w p
        (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p)=
      (zaf F v w p ⬝ᵥ normalize (zaf F v v p))^2 +
        zaf F v v p ⬝ᵥ zaf F w w p -
          zaf F v w p ⬝ᵥ zaf F v w p:=by
  have hgram:gramDet (zaa v F p) (zaa w F p)=
      (v.1*w.2-v.2*w.1)^2*gramDet (zaa dx F p) (zaa dy F p):=by
    rw [zh1 F v,zh1 F w,zuc]
  have hg:=Zfn hF p v w
  rw [zwE hF p hD,zzh F p hD] at hg
  unfold zbs
  rw [hgram]
  nlinarith only [hg]
lemma Xuq {F:RField 4} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U)
    {p:Base} (hp:p∈ U) (v w:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    zbs F v w p
        (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p)=
      (zaf F v w p ⬝ᵥ normalize (zaf F v v p))^2 +
        zaf F v v p ⬝ᵥ zaf F w w p -
          zaf F v w p ⬝ᵥ zaf F v w p:=by
  obtain ⟨G,hG,_,_,he⟩:=znl hU hF.contMDiffOn hp
  have hd:gramDet (zaa dx G p) (zaa dy G p)≠ 0:=by
    simpa only [(zfI he dx).eq_of_nhds,
      (zfI he dy).eq_of_nhds] using hD
  have hh:=zAx hG.contDiff p v w hd
  unfold zbs at hh ⊢
  simpa only [(zjC he v w).eq_of_nhds,
    (zjC he v v).eq_of_nhds,
    (zjC he w w).eq_of_nhds,
    (zfI he v).eq_of_nhds,(zfI he w).eq_of_nhds,
    zLE he] using hh
lemma ZHl {F:RField 4} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (p v w:Base)
    (hD:gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0):
    zbs (F ∘ φ) v w p
      (zcu (zaq (F ∘ φ) dx dx)
        (zaq (F ∘ φ) dx dy) (zaq (F ∘ φ) dy dy) p)=
    zbs F (fderiv ℝ φ p v) (fderiv ℝ φ p w) (φ p)
      (zcu (zaq F dx dx)
        (zaq F dx dy) (zaq F dy dy) (φ p)):=by
  have hd:gramDet (zaa dx (F ∘ φ) p) (zaa dy (F ∘ φ) p)≠ 0:=by
    rw [zX6 hF hφ]
    exact mul_ne_zero (pow_ne_zero 2 hdet) hD
  rw [zAx (hF.comp hφ) p v w hd,
    zAx hF (φ p) _ _ hD,
    zsO hF hφ v w p hD hdet,
    zsO hF hφ v v p hD hdet,
    zsO hF hφ w w p hD hdet]
lemma zFj {F G:RField 4} {p:Base}
    (h:F=ᶠ[𝓝 p] G) (v w:Base):
    zbs F v w p
        (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p)=
      zbs G v w p
        (zcu (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p):=by
  unfold zbs
  simp only [(zjC h v w).eq_of_nhds,
    (zjC h v v).eq_of_nhds,
    (zfI h v).eq_of_nhds,(zfI h w).eq_of_nhds,
    zLE h]
lemma Xup {F:RField 4} {φ:Base→ Base}
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    (hF:ContDiffOn ℝ ∞ F V) (hφ:ContDiffOn ℝ ∞ φ U)
    {p:Base} (hp:p∈ U) (hφp:φ p∈ V) (v w:Base)
    (hD:gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0):
    zbs (F ∘ φ) v w p
      (zcu (zaq (F ∘ φ) dx dx)
        (zaq (F ∘ φ) dx dy) (zaq (F ∘ φ) dy dy) p)=
    zbs F (fderiv ℝ φ p v) (fderiv ℝ φ p w) (φ p)
      (zcu (zaq F dx dx)
        (zaq F dx dy) (zaq F dy dy) (φ p)):=by
  obtain ⟨G,hG,_,_,heG⟩:=znl hV hF.contMDiffOn hφp
  obtain ⟨Φ,hΦ,_,_,heΦ⟩:=znl hU hφ.contMDiffOn hp
  have ep:=heΦ.eq_of_nhds
  have eD:=heΦ.fderiv_eq (𝕜:=ℝ)
  have hc:ContinuousAt φ p:=(hφ p hp).contDiffAt (hU.mem_nhds hp) |>.continuousAt
  have hecomp:G ∘ Φ=ᶠ[𝓝 p] F ∘ φ:=by
    filter_upwards [heΦ,heG.comp_tendsto hc] with q hqΦ hqG
    simpa only [Function.comp_apply,hqΦ] using hqG
  have hDG:gramDet (zaa dx G (Φ p)) (zaa dy G (Φ p))≠ 0:=by
    rw [ep,(zfI heG dx).eq_of_nhds,
      (zfI heG dy).eq_of_nhds]
    exact hD
  have hh:=ZHl hG.contDiff hΦ.contDiff p v w hDG
    (by simpa only [eD] using hdet)
  rw [zFj hecomp v w,eD,ep,
    zFj heG _ _] at hh
  exact hh
end SR.VF
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh RM SM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
omit [CompactSpace M] in
lemma zxh (A:SmoothingAtlas M) (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:SM.Base} (hx:x∈ (zas (i:M) e).target)
    (hw:A.weight i ((zas (i:M) e).symm x)≠ 0):
    A.zao i e.symm F=ᶠ[𝓝 x] zqZ (i:M) e F:=by
  have ho:=(A.zxa i hw).comp_tendsto
    ((zas (i:M) e).continuousAt_symm hx)
  filter_upwards [(zas (i:M) e).open_target.mem_nhds hx,ho] with y hy hoy
  have hyt:e.symm (zac.symm y)∈ (chart (i:M)).target:=hy.2
  change sC (A.zay i F (e.symm (zac.symm y)))=
    sC (F ((chart (i:M)).symm (e.symm (zac.symm y))))
  change A.outer i ((chart (i:M)).symm (e.symm (zac.symm y)))=1 at hoy
  simp only [zay,localize,indicator_of_mem hyt,hoy,one_pow,one_smul]
omit [CompactSpace M] in
lemma ZIO (A B:SmoothingAtlas M)
    (i:A.centers) (j:B.centers)
    (e f:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:SM.Base} (hx:x∈ (zbS (i:M) e (j:M) f).source)
    (hwA:A.weight i ((zas (i:M) e).symm x)≠ 0)
    (hwB:B.weight j ((zas (i:M) e).symm x)≠ 0):
    A.zao i e.symm F=ᶠ[𝓝 x]
      B.zao j f.symm F ∘ zbS (i:M) e (j:M) f:=by
  have hxA:x∈ (zas (i:M) e).target:=hx.1
  have hxB:(zas (i:M) e).symm x∈ (zas (j:M) f).source:=hx.2
  let T:=zbS (i:M) e (j:M) f
  have hy:T x∈ (zas (j:M) f).target:=
    (zas (j:M) f).map_source hxB
  have hwy:B.weight j ((zas (j:M) f).symm (T x))≠ 0:=by
    change B.weight j ((zas (j:M) f).symm
      ((zas (j:M) f) ((zas (i:M) e).symm x)))≠ 0
    rwa [(zas (j:M) f).left_inv hxB]
  exact (A.zxh i e F hxA hwA).trans
    ((ZTo (i:M) (j:M) e f F hx).trans
      (((B.zxh j f F hy hwy).comp_tendsto
        (T.continuousAt hx)).symm))
lemma zFB (A B:SmoothingAtlas M)
    (i:A.centers) (j:B.centers)
    (e f:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hf:ContDiff ℝ ∞ f) (hfi:ContDiff ℝ ∞ f.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {x:SM.Base} (hx:x∈ (zbS (i:M) e (j:M) f).source)
    (hwA:A.weight i ((zas (i:M) e).symm x)≠ 0)
    (hwB:B.weight j ((zas (i:M) e).symm x)≠ 0)
    (v w:SM.Base):
    let T:=zbS (i:M) e (j:M) f
    zaf (A.zao i e.symm F) v w x=
      zaf (B.zao j f.symm F)
        (fderiv ℝ T x v) (fderiv ℝ T x w) (T x):=by
  let T:=zbS (i:M) e (j:M) f
  have hg:=A.ZIO B i j e f F hx hwA hwB
  have hxB:(zas (i:M) e).symm x∈ (zas (j:M) f).source:=hx.2
  have hy:T x∈ (zas (j:M) f).target:=
    (zas (j:M) f).map_source hxB
  have hwy:B.zbk j (f.symm (zac.symm (T x)))≠ 0:=by
    have hyw:B.weight j ((zas (j:M) f).symm (T x))≠ 0:=by
      change B.weight j ((zas (j:M) f).symm
        ((zas (j:M) f) ((zas (i:M) e).symm x)))≠ 0
      rwa [(zas (j:M) f).left_inv hxB]
    have hyt:f.symm (zac.symm (T x))∈ (chart (j:M)).target:=hy.2
    rw [zbk,indicator_of_mem hyt]
    simpa only [Zg7] using hyw
  rw [(zjC hg v w).eq_of_nhds]
  exact Zd9 T.open_source isOpen_univ
    (B.zfM j hfi hF.1).contDiffOn
    (zq0 (i:M) e hi (j:M) f hf) hx (mem_univ _) v w
    (B.zAQ j f hf hfi hF hy.1 hwy)
    (ZTq (i:M) e he hi (j:M) f hf hfi hx)
lemma Zcw (A B:SmoothingAtlas M)
    (i:A.centers) (j:B.centers)
    (e f:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hf:ContDiff ℝ ∞ f) (hfi:ContDiff ℝ ∞ f.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {x:SM.Base} (hx:x∈ (zbS (i:M) e (j:M) f).source)
    (hwA:A.weight i ((zas (i:M) e).symm x)≠ 0)
    (hwB:B.weight j ((zas (i:M) e).symm x)≠ 0)
    (v w:SM.Base):
    let T:=zbS (i:M) e (j:M) f
    let H:=A.zao i e.symm F
    let G:=B.zao j f.symm F
    zbs H v w x
      (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) x)=
    zbs G (fderiv ℝ T x v) (fderiv ℝ T x w) (T x)
      (zcu (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) (T x)):=by
  let T:=zbS (i:M) e (j:M) f
  have hxA:x∈ (zas (i:M) e).target:=hx.1
  have htA:e.symm (zac.symm x)∈ (chart (i:M)).target:=hxA.2
  have ha:A.zbk i (e.symm (zac.symm x))≠ 0:=by
    rw [zbk,indicator_of_mem htA]
    exact hwA
  have hxB:(zas (i:M) e).symm x∈ (zas (j:M) f).source:=hx.2
  have hy:T x∈ (zas (j:M) f).target:=
    (zas (j:M) f).map_source hxB
  have htB:f.symm (zac.symm (T x))∈ (chart (j:M)).target:=hy.2
  have hb:B.zbk j (f.symm (zac.symm (T x)))≠ 0:=by
    rw [zbk,indicator_of_mem htB]
    change B.weight j ((zas (j:M) f).symm
      ((zas (j:M) f) ((zas (i:M) e).symm x)))≠ 0
    rwa [(zas (j:M) f).left_inv hxB]
  dsimp only
  rw [zAx (A.zfM i hi hF.1) x v w
      (A.zAQ i e he hi hF hxA.1 ha),
    zAx (B.zfM j hfi hF.1) (T x) _ _
      (B.zAQ j f hf hfi hF hy.1 hb),
    A.zFB B i j e f he hi hf hfi hF hx hwA hwB v w,
    A.zFB B i j e f he hi hf hfi hF hx hwA hwB v v,
    A.zFB B i j e f he hi hf hfi hF hx hwA hwB w w]
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM RM
lemma Zxs
    (e:OpenPartialHomeomorph Base Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {x:Base} (hx:x∈ e.source):Function.Injective (fderiv ℝ e x):=by
  have hd:=((he x hx).contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hdi:=((hi (e x) (e.map_source hx)).contDiffAt
    (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have heq:e.symm ∘ e=ᶠ[𝓝 x] id:=by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hc:(fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)=ContinuousLinearMap.id ℝ Base:=by
    rw [← fderiv_comp x hdi hd,heq.fderiv_eq,fderiv_id]
  intro v w h
  have hh:=congrArg (fderiv ℝ e.symm (e x)) h
  change ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) v=
    ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) w at hh
  simpa only [hc,ContinuousLinearMap.id_apply] using hh
lemma Zp2
    (e:OpenPartialHomeomorph Base Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {K:Set Base} (hK:IsCompact K) (hKe:K ⊆ e.target):
    ∃ v:Base→ Base,ContDiff ℝ ∞ v∧
      ∀ x∈ K,v x=fderiv ℝ e (e.symm x) dy∧v x≠ 0:=by
  have hD:ContDiffOn ℝ ∞ (fderiv ℝ e) e.source:=
    he.fderiv_of_isOpen e.open_source (by simp)
  have hvec:ContDiffOn ℝ ∞ (fun x=>fderiv ℝ e (e.symm x) dy) e.target:=
    (hD.clm_apply contDiffOn_const).comp hi e.symm.mapsTo
  obtain ⟨U,_,hKU,_,v,hv,hveq⟩:=zax.zfT hK e.open_target hKe hvec
  refine ⟨v,hv,?_⟩
  intro x hx
  have hh:=hveq (hKU hx)
  refine ⟨hh,?_⟩
  rw [hh]
  have hinj:=Zxs e he hi (e.map_target (hKe hx))
  intro hz
  have hdy:=hinj (hz.trans (map_zero (fderiv ℝ e (e.symm x))).symm)
  exact (show (dy:Base)≠ 0 from by simp [dy]) hdy
end SR.zai
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM RM zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
lemma ZtC (A B:SmoothingAtlas M)
    (i:A.centers) (j:B.centers)
    (e f:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hf:ContDiff ℝ ∞ f) (hfi:ContDiff ℝ ∞ f.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (β:SM.Base→ ℝ)
    {x:SM.Base} (hx:x∈ (zbS (j:M) f (i:M) e).source)
    (hwB:B.weight j ((zas (j:M) f).symm x)≠ 0)
    (hwA:A.weight i ((zas (j:M) f).symm x)≠ 0)
    (hβ:β x=1):
    let T:=zbS (j:M) f (i:M) e
    sC (B.zxg j f β F (fun _=>dy) (fun _=>dy)
      ((zas (j:M) f).symm x))=
      zaf (A.zao i e.symm F)
        (fderiv ℝ T x dy) (fderiv ℝ T x dy) (T x):=by
  have hxj:x∈ (zas (j:M) f).target:=hx.1
  have hp:=(zas (j:M) f).map_target hxj
  have hread:=B.Zb3 j f β F (fun _=>dy) (fun _=>dy)
    hp.1 (B.outer_one j _ (subset_tsupport (B.weight j) hwB)) (by
      change β ((zas (j:M) f) ((zas (j:M) f).symm x))=1
      rwa [(zas (j:M) f).right_inv hxj])
  have hr:zac (f (chart (j:M) ((zas (j:M) f).symm x)))=x:=
    (zas (j:M) f).right_inv hxj
  simp only [hr] at hread
  rw [hread]
  exact B.zFB A j i f e hf hfi he hi hF hx hwB hwA dy dy
end SmoothingAtlas
end SR.FS
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open Set zai SM RM zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
  {ι:Type*} [Fintype ι]
public abbrev ztl:=ι × Fin (Fintype.card zbj.Label)
public def zyA (a:ι × (Index × Fin 3)):Fin (Fintype.card (ztl (ι:=ι))):=
  Fintype.equivFin (ztl (ι:=ι)) (a.1,zkS a.2)
lemma XbR:Fintype.card (ztl (ι:=ι))=Fintype.card ι * 108:=by
  simp [ztl,zbj.Label]
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma Zk0 (p:ι→ M) (ψ:ι→ M→ ℝ)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (s:ι→ Finset Index) {h:ℝ} (hh:0 < h)
    {a b:ι × (Index × Fin 3)} (hab:a≠ b) {q:M}
    (ha:q∈ tsupport (zds (p a.1) (ψ a.1) (s a.1) h a.2.1))
    (hb:q∈ tsupport (zds (p b.1) (ψ b.1) (s b.1) h b.2.1)):
    zyA a≠ zyA b:=by
  intro he
  have hl:=(Fintype.equivFin (ztl (ι:=ι))).injective he
  have hi:a.1=b.1:=congrArg (fun x:ztl (ι:=ι)=>x.1) hl
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  simp only at hi
  subst j
  have hab':a≠ b:=fun he=>hab (congrArg (fun x=>(i,x)) he)
  have hca:=zl4 (s i) h a.1
    (zqL (p i) (hsource i) (s i) h a.1 ha)
  have hcb:=zl4 (s i) h b.1
    (zqL (p i) (hsource i) (s i) h b.1 hb)
  exact zKv hh hab' hca hcb (congrArg (fun x:ztl (ι:=ι)=>x.2) hl)
end SR
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] {ι:Type*} [Fintype ι]
lemma zW2 (p:ι→ M) (ψ:ι→ M→ ℝ)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact: ∀ i,HasCompactSupport (ψ i)):
    ∃ d L:ℝ,0 < d∧0 < L∧ ∀ i j:ι,
      ∀ x∈ ccV (p i) '' (tsupport (ψ i) ∩ tsupport (ψ j)),
        d≤ |zbJ (fderiv ℝ (zbL (p j) (p i)) x)| ∧
        ‖fderiv ℝ (zbL (p j) (p i)) x‖ ≤ L:=by
  classical
  have hs (i:ι):tsupport (ψ i) ⊆ (ccV (p i)).source:=by
    rw [zcD]
    exact hsource i
  have hb (a:ι × ι): ∃ d L:ℝ,0 < d∧0 < L∧
      ∀ x∈ ccV (p a.1) '' (tsupport (ψ a.1) ∩ tsupport (ψ a.2)),
        d≤ |zbJ (fderiv ℝ (zbL (p a.2) (p a.1)) x)| ∧
        ‖fderiv ℝ (zbL (p a.2) (p a.1)) x‖ ≤ L:=by
    have hK:=(hcompact a.1).inter_right (isClosed_tsupport (ψ a.2))
    exact zDv (p a.2) (p a.1)
      (zJI hK (p a.1) (fun x hx=>hs a.1 hx.1))
      (zDo (p a.2) (p a.1)
        (fun x hx=>hs a.1 hx.1) (fun x hx=>hs a.2 hx.2))
  choose d L hd hL hbound using hb
  obtain ⟨d₀,hd₀,_,hle⟩:=zgo d hd
  refine ⟨d₀,1+∑ a,L a,hd₀,?_,?_⟩
  · have hn:0≤ ∑ a,L a:=Finset.sum_nonneg (fun a _=>le_of_lt (hL a))
    linarith
  · intro i j x hx
    refine ⟨(hle (i,j)).trans ((hbound (i,j) x hx).1),?_⟩
    have hsL:L (i,j)≤ ∑ a,L a:=
      Finset.single_le_sum (fun a _=>le_of_lt (hL a)) (Finset.mem_univ (i,j))
    exact ((hbound (i,j) x hx).2).trans (by linarith)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
  {ι:Type*} [Fintype ι]
public abbrev zcQ:=ι × (Index × Fin 3)
public def zcc (F:M→ Space) (p a:M):Fin 3→ RVec 4:=
  zak (zaG F p) (ccV p a)
public def zk9 (F:M→ Space) (p a:M):ℝ:=
  NF.gramDet (zaa dx (zaG F p) (ccV p a))
    (zaa dy (zaG F p) (ccV p a))
public def zhb (p:ι→ M) (ψ:ι→ M→ ℝ) (s:ι→ Finset Index)
    (h:ℝ) (a:zcQ (ι:=ι)) (q:M):Prop:=
  a.2.1∈ s a.1∧q∈ tsupport (zds (p a.1) (ψ a.1) (s a.1) h a.2.1)
omit [T2Space M] [CompactSpace M] in
lemma zIc (p:ι→ M) (ψ:ι→ M→ ℝ)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    {ε C:ℝ} (hε:0 < ε) (σ:Type*):
    ∃ stock:Finset ℝ,∃ W κ:ℝ,0 < W∧0 < κ∧
      ∀ h:ℝ,0 < h→ ∀ s:ι→ Finset Index,
      ∀ ξ:zcQ (ι:=ι)→ SM.Base,
      (∀ a,‖ξ a‖ ≤ C)→
      ∀ (G:σ→ M→ Space),
      (∀ t,ContMDiff pM sM ∞ (G t))→
      (∀ t a q,zhb p ψ s h a q→
        zk9 (G t) (p a.1) q≠ 0∧zcc (G t) (p a.1) q≠ 0∧
        ε*‖zcc (G t) (p a.1) q‖ ≤
          ‖zaF (zcc (G t) (p a.1) q) (-(ξ a).2,(ξ a).1)‖)→
      ∃ w:zcQ (ι:=ι)→ ℝ,(∀ a,w a∈ stock)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        ∀ (t:σ) (a b:zcQ (ι:=ι)) (j:ι) (q:M),
          a≠ b→ zhb p ψ s h a q→ zhb p ψ s h b q→ q∈ tsupport (ψ j)→
          κ*‖zcc (G t) (p j) q‖ ≤
            ‖zaF (zcc (G t) (p j) q)
              (-(w a • zcE (p a.1) (p j) (ξ a) q +
                w b • zcE (p b.1) (p j) (ξ b) q).2,
               (w a • zcE (p a.1) (p j) (ξ a) q +
                w b • zcE (p b.1) (p j) (ξ b) q).1)‖ ∧
          κ*‖zcc (G t) (p j) q‖ ≤
            ‖zaF (zcc (G t) (p j) q)
              (-(w a • zcE (p a.1) (p j) (ξ a) q -
                w b • zcE (p b.1) (p j) (ξ b) q).2,
               (w a • zcE (p a.1) (p j) (ξ a) q -
                w b • zcE (p b.1) (p j) (ξ b) q).1)‖ ∧
          Good (zcc (G t) (p j) q)
            (w a • zcE (p a.1) (p j) (ξ a) q +
             w b • zcE (p b.1) (p j) (ξ b) q)∧
          Good (zcc (G t) (p j) q)
            (w a • zcE (p a.1) (p j) (ξ a) q -
             w b • zcE (p b.1) (p j) (ξ b) q):=by
  obtain ⟨d,L,hd,hL,hbound⟩:=zW2 p ψ hsource hcompact
  let e:=d^2*ε/(4*L^2)
  have he:0 < e:=div_pos (mul_pos (sq_pos_of_pos hd) hε)
    (mul_pos (by norm_num) (sq_pos_of_pos hL))
  obtain ⟨stock,W,κ,hW,hκ,hweights⟩:=ZdO
    (ι:=zcQ (ι:=ι)) (X:=σ × (ι × M)) (n:=4)
    (C:=2*L*C) (zyA (ι:=ι)) he
  refine ⟨stock,W,κ,hW,hκ,?_⟩
  intro h hh s ξ hξ G hG hlocal
  let B:σ × (ι × M)→ Fin 3→ RVec 4:=fun x=>
    zcc (G x.1) (p x.2.1) x.2.2
  let Ξ:zcQ (ι:=ι)→ σ × (ι × M)→ SM.Base:=fun a x=>
    zcE (p a.1) (p x.2.1) (ξ a) x.2.2
  let active:zcQ (ι:=ι)→ σ × (ι × M)→ Prop:=fun a x=>
    zhb p ψ s h a x.2.2∧x.2.2∈ tsupport (ψ x.2.1)
  have hlabels: ∀ a b x,a≠ b→ active a x→ active b x→
      zyA a≠ zyA b:=by
    intro a b x hab ha hb
    exact Zk0 p ψ hsource s hh hab ha.1.2 hb.1.2
  have hdata: ∀ a x,active a x→ B x≠ 0∧‖Ξ a x‖ ≤ 2*L*C∧
      e*‖B x‖ ≤ ‖zaF (B x) (-(Ξ a x).2,(Ξ a x).1)‖ :=by
    intro a x hx
    have hqa:x.2.2∈ tsupport (ψ a.1):=
      zj8 (p a.1) (ψ a.1) (s a.1) h a.2.1 hx.1.2
    have hap:x.2.2∈ (ccV (p a.1)).source:=by
      rw [zcD]; exact hsource a.1 hqa
    have hjp:x.2.2∈ (ccV (p x.2.1)).source:=by
      rw [zcD]; exact hsource x.2.1 hx.2
    have hc:=hbound x.2.1 a.1 (ccV (p x.2.1) x.2.2)
      ⟨x.2.2,⟨hx.2,hqa⟩,rfl⟩
    have hl:=hlocal x.1 a x.2.2 hx.1
    have hm:=zQ1 (hG x.1) (p a.1) (p x.2.1)
      hjp hap (ξ a) hd hL hε hl.1 hc.1 hc.2 hl.2.1 hl.2.2
    refine ⟨hm.2.2.2,?_,hm.2.1⟩
    exact hm.1.trans (mul_le_mul_of_nonneg_left (hξ a) (by positivity))
  obtain ⟨w,hstock,hw,hcross⟩:=hweights B Ξ active hlabels hdata
  refine ⟨w,hstock,hw,?_⟩
  intro t a b j q hab ha hb hqj
  exact hcross a b (t,j,q) hab ⟨ha,hqj⟩ ⟨hb,hqj⟩
omit [T2Space M] [CompactSpace M] in
lemma XbS (p:ι→ M) (ψ:ι→ M→ ℝ)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    {ε C:ℝ} (hε:0 < ε) (σ:Type*):
    ∃ W κ:ℝ,0 < W∧0 < κ∧
      ∀ h:ℝ,0 < h→ ∀ s:ι→ Finset Index,
      ∀ ξ:zcQ (ι:=ι)→ SM.Base,
      (∀ a,‖ξ a‖ ≤ C)→
      ∀ (G:σ→ M→ Space),
      (∀ t,ContMDiff pM sM ∞ (G t))→
      (∀ t a q,zhb p ψ s h a q→
        zk9 (G t) (p a.1) q≠ 0∧zcc (G t) (p a.1) q≠ 0∧
        ε*‖zcc (G t) (p a.1) q‖ ≤
          ‖zaF (zcc (G t) (p a.1) q) (-(ξ a).2,(ξ a).1)‖)→
      ∃ w:zcQ (ι:=ι)→ ℝ,(∀ a,1≤ w a∧w a≤ W)∧
        ∀ (t:σ) (a b:zcQ (ι:=ι)) (j:ι) (q:M),
          a≠ b→ zhb p ψ s h a q→ zhb p ψ s h b q→ q∈ tsupport (ψ j)→
          κ*‖zcc (G t) (p j) q‖ ≤
            ‖zaF (zcc (G t) (p j) q)
              (-(w a • zcE (p a.1) (p j) (ξ a) q +
                w b • zcE (p b.1) (p j) (ξ b) q).2,
               (w a • zcE (p a.1) (p j) (ξ a) q +
                w b • zcE (p b.1) (p j) (ξ b) q).1)‖ ∧
          κ*‖zcc (G t) (p j) q‖ ≤
            ‖zaF (zcc (G t) (p j) q)
              (-(w a • zcE (p a.1) (p j) (ξ a) q -
                w b • zcE (p b.1) (p j) (ξ b) q).2,
               (w a • zcE (p a.1) (p j) (ξ a) q -
                w b • zcE (p b.1) (p j) (ξ b) q).1)‖ ∧
          Good (zcc (G t) (p j) q)
            (w a • zcE (p a.1) (p j) (ξ a) q +
             w b • zcE (p b.1) (p j) (ξ b) q)∧
          Good (zcc (G t) (p j) q)
            (w a • zcE (p a.1) (p j) (ξ a) q -
             w b • zcE (p b.1) (p j) (ξ b) q):=by
  obtain ⟨stock,W,κ,hW,hκ,hselect⟩:=zIc
    p ψ hsource hcompact hε σ
  refine ⟨W,κ,hW,hκ,?_⟩
  intro h hh s ξ hξ G hG hlocal
  obtain ⟨w,_,hw,hm⟩:=hselect h hh s ξ hξ G hG hlocal
  exact ⟨w,hw,hm⟩
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SM RM
lemma ZQq {n:ℕ} (B C:Fin 3→ RVec n) (v:Base):
    zaF (B-C) v=zaF B v-zaF C v:=by
  simp only [zaF,Pi.sub_apply,smul_sub]
  abel
lemma ZaR {n:ℕ} (B:Fin 3→ RVec n) (v:Base):
    ‖zaF B v‖ ≤ 4*‖B‖*‖v‖^2:=by
  have h1: |v.1| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have h2: |v.2| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have hq1: |v.1^2| ≤ ‖v‖^2:=by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hq2: |v.2^2| ≤ ‖v‖^2:=by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hm: |2*v.1*v.2| ≤ 2*‖v‖^2:=by
    simp only [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
    nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg v)]
  unfold zaF
  calc
    _≤ (‖v.1^2 • B 0‖+‖(2*v.1*v.2) • B 1‖)+‖v.2^2 • B 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤ (‖v‖^2*‖B‖+(2*‖v‖^2)*‖B‖)+‖v‖^2*‖B‖ :=by
      simp only [norm_smul,Real.norm_eq_abs]
      gcongr
      · exact norm_le_pi_norm B 0
      · exact norm_le_pi_norm B 1
      · exact norm_le_pi_norm B 2
    _=_:=by ring
lemma ZaQ (ξ:Base):‖(-ξ.2,ξ.1)‖ =‖ξ‖ :=by
  simp only [Prod.norm_def,norm_neg]
  exact max_comm _ _
lemma ZQw {n:ℕ} (B C:Fin 3→ RVec n) (ξ:Base)
    {κ:ℝ} (hκ:0 < κ) (hB:κ≤ ‖zaF B (-ξ.2,ξ.1)‖)
    (hBC:4*‖B-C‖*‖ξ‖^2≤ κ/2):
    κ/2≤ ‖zaF C (-ξ.2,ξ.1)‖ ∧Good C ξ:=by
  have he:‖zaF B (-ξ.2,ξ.1)-zaF C (-ξ.2,ξ.1)‖ ≤ κ/2:=by
    rw [← ZQq]
    exact (ZaR _ _).trans (by simpa only [ZaQ] using hBC)
  have hb':κ/2≤ ‖zaF C (-ξ.2,ξ.1)‖ :=by
    have hh:=norm_sub_norm_le (zaF B (-ξ.2,ξ.1)) (zaF C (-ξ.2,ξ.1))
    linarith
  have hn:=norm_pos_iff.mp ((half_pos hκ).trans_le hb')
  refine ⟨hb',?_,hn⟩
  intro hz
  apply hn
  simp [hz,zaF]
end SR.zai
namespace SR.WE
open Set
lemma WB.zUe {E G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U:Set E} (hU:IsOpen U)
    (hconv:Convex ℝ U) {s A:ℝ} {f:E→ G} (hs:0 < s)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s 1 A f)
    {x y:E} (hx:x∈ U) (hy:y∈ U):
    ‖f x-f y‖ ≤ (A/s)*‖x-y‖ :=by
  apply Convex.norm_image_sub_le_of_norm_fderivWithin_le
    (hf.differentiableOn (by simp)) _ hconv hy hx
  intro p hp
  have hh:=hb.zgn hs (show 1≤ 1 by rfl) hp
  simpa only [norm_iteratedFDerivWithin_one (𝕜:=ℝ) f (hU.uniqueDiffOn p hp),pow_one] using hh
end SR.WE
namespace SR.RM
open SM WE Set
lemma ZXt {F:RField 4} {U:Set Base} (hU:IsOpen U)
    (hF:ContDiffOn ℝ ∞ F U) {z A:ℝ} (hz:0 < z)
    (hb:WB U z 3 A F) {v w:Base} (hv:‖v‖ =1) (hw:‖w‖ =1):
    WB U z 1 (A/z^2) (zaa v (zaa w F)):=by
  have h1:WB U z 2 (A/z) (zaa w F):=by
    have hh:=hb.directional hU hz hF w
    simp only [hw,one_mul] at hh
    exact hh.congr (fun p hp=>rfl)
  have h2:=h1.directional hU hz (zeN hU hF w) v
  simp only [hv,one_mul,div_div,← pow_two] at h2
  exact h2.congr (fun p hp=>rfl)
lemma zDw {F:RField 4} {U:Set Base} (hU:IsOpen U)
    (hconv:Convex ℝ U) (hF:ContDiffOn ℝ ∞ F U) {z A:ℝ} (hz:0 < z)
    (hA:0≤ A) (hb:WB U z 3 A F) {x y:Base} (hx:x∈ U) (hy:y∈ U):
    ‖zaX F x-zaX F y‖ ≤ (A/z^2)*‖x-y‖ ∧
    ‖zd0 F x‖ ≤ A/z^2∧
    ‖zd0 F x-zd0 F y‖ ≤ (A/z^3)*‖x-y‖ :=by
  have hdx:‖dx‖ =1:=by simp [dx,Prod.norm_def]
  have hdy:‖dy‖ =1:=by simp [dy,Prod.norm_def]
  have h1 (v:Base) (hv:‖v‖ =1):
      ‖zaa v F x-zaa v F y‖ ≤ (A/z^2)*‖x-y‖ :=by
    have hh:WB U z 1 (A/z) (zaa v F):=by
      have hh:=(hb.zaH (by omega:2≤ 3)).directional hU hz hF v
      simp only [hv,one_mul] at hh
      exact hh.congr (fun p hp=>rfl)
    simpa only [div_div,pow_two] using hh.zUe hU hconv hz
      (zeN hU hF v) hx hy
  have h2 (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      ‖zaa v (zaa w F) x‖ ≤ A/z^2∧
      ‖zaa v (zaa w F) x-zaa v (zaa w F) y‖ ≤ (A/z^3)*‖x-y‖ :=by
    have hh:=ZXt hU hF hz hb hv hw
    refine ⟨hh.norm_le hx,?_⟩
    have hvw:=hh.zUe hU hconv hz
      (zeN hU (zeN hU hF w) v) hx hy
    simpa only [div_div,← pow_succ] using hvw
  refine ⟨?_,?_,?_⟩
  · change max ‖zaa dx F x-zaa dx F y‖ ‖zaa dy F x-zaa dy F y‖ ≤ _
    exact max_le (h1 dx hdx) (h1 dy hdy)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact (h2 dx dx hdx hdx).1
    · exact (h2 dx dy hdx hdy).1
    · exact (h2 dy dy hdy hdy).1
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact (h2 dx dx hdx hdx).2
    · exact (h2 dx dy hdx hdy).2
    · exact (h2 dy dy hdy hdy).2
lemma ZQv (R c A:ℝ) (hc:0 < c) (hA:0≤ A):
    ∃ C:ℝ,0≤ C∧ ∀ (z:ℝ),0 < z→ z≤ 1→
      ∀ (F:RField 4) (U:Set Base),IsOpen U→ Convex ℝ U→ ContDiffOn ℝ ∞ F U→
      WB U z 3 A F→
      (∀ p∈ U,‖zaX F p‖ ≤ R∧c≤ NF.gramDet (zaX F p).1 (zaX F p).2)→
      ∀ x∈ U,∀ y∈ U,‖zak F x-zak F y‖ ≤ (C/z^4)*‖x-y‖ :=by
  obtain ⟨L,D,hL,hD,hb⟩:=zSW R c hc
  refine ⟨L*A^2+D*A,by positivity,fun z hz hz1 F U hU hconv hF hFbound hmetric x hx y hy=> ?_⟩
  obtain ⟨h1,h2,h3⟩:=zDw hU hconv hF hz hA hFbound hx hy
  have hp4:z^4≤ z^3:=pow_le_pow_of_le_one hz.le hz1 (by omega:3≤ 4)
  have h43:A/z^3≤ A/z^4:=div_le_div_of_nonneg_left hA (pow_pos hz 4) hp4
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,Zec]
  have hh:=hb (zaX F x) (zaX F y)
    (hmetric x hx).1 (hmetric x hx).2 (hmetric y hy).1 (hmetric y hy).2
    (zd0 F x i) (zd0 F y i)
  calc
    _≤ L*‖zaX F x-zaX F y‖*‖zd0 F x i‖+
        D*‖zd0 F x i-zd0 F y i‖ :=hh
    _≤ L*((A/z^2)*‖x-y‖)*(A/z^2)+D*((A/z^3)*‖x-y‖):=by
      gcongr
      · exact (norm_le_pi_norm _ i).trans h2
      · exact (norm_le_pi_norm _ i).trans h3
    _≤ L*((A/z^2)*‖x-y‖)*(A/z^2)+D*((A/z^4)*‖x-y‖):=by gcongr
    _=_:=by field_simp [hz.ne']
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SM RM zae Set
lemma Zyq (s:Finset zaT):
    ∃ C:ℝ,1≤ C∧ ∀ P∈ s,∀ i,‖P.ξ i‖ ≤ C∧‖P.Q i‖ ≤ C:=by
  classical
  let d (P:zaT):= ∑ i:Fin 3,(‖P.ξ i‖+‖P.Q i‖)
  have hd (P:zaT):0≤ d P:=Finset.sum_nonneg (fun i _=>by positivity)
  refine ⟨1+∑ P∈ s,d P,by linarith [Finset.sum_nonneg (fun P (_:P∈ s)=>hd P)],?_⟩
  intro P hP i
  have hi:‖P.ξ i‖+‖P.Q i‖ ≤ d P:=
    Finset.single_le_sum (f:=fun j=>‖P.ξ j‖+‖P.Q j‖) (fun j (_:j∈ Finset.univ)=>by positivity) (Finset.mem_univ i)
  have hp:d P≤ ∑ P∈ s,d P:=Finset.single_le_sum (fun P (_:P∈ s)=>hd P) hP
  constructor <;> linarith [norm_nonneg (P.ξ i),norm_nonneg (P.Q i)]
lemma Zys {n:ℕ} {T:Set zae.Tensor}
    (hT:IsCompact T) (hT0: ∀ H∈ T,0 < H 0)
    (hTd: ∀ H∈ T,0 < H 0*H 2-(H 1)^2):
    ∃ (s:Finset zaT) (ε C δ:ℝ),0 < ε∧1≤ C∧0 < δ∧δ≤ 1∧
      (∀ P∈ s,∀ i,‖P.ξ i‖ ≤ C∧‖P.Q i‖ ≤ C)∧
      ∀ (B:Fin 3→ RVec n) (H:zae.Tensor),B≠ 0→ H∈ T→
      ∃ P∈ s,∀ (B':Fin 3→ RVec n) (H':zae.Tensor),
        ‖B'-B‖ ≤ δ*‖B‖ → ‖H'-H‖ ≤ δ→
        ∀ i,ε/2≤ P.Q i H'∧
          (ε/4)*‖B'‖ ≤ ‖zaF B' (-(P.ξ i).2,(P.ξ i).1)‖ ∧Good B' (P.ξ i):=by
  obtain ⟨s,ε,hε,hs⟩:=ZGJ (n:=n) hT hT0 hTd
  obtain ⟨C,hC,hbounds⟩:=Zyq s
  let δ:=min 1 (min (ε/(8*C ^ 2+2)) (ε/(2*(C+1))))
  have hδ:0 < δ:=by dsimp [δ]; positivity
  have hδ1:δ≤ 1:=min_le_left _ _
  have hδε:δ*(8*C ^ 2+2)≤ ε:=by
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδQ:δ*(2*(C+1))≤ ε:=by
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨s,ε,C,δ,hε,hC,hδ,hδ1,hbounds,fun B H hB hH=> ?_⟩
  obtain ⟨P,hP,hpm⟩:=hs B H hB hH
  refine ⟨P,hP,fun B' H' hb hh i=> ?_⟩
  have hn:0 < ‖B‖ :=norm_pos_iff.mpr hB
  have hQ: |P.Q i H'-P.Q i H| ≤ C*δ:=by
    rw [← map_sub]
    exact ((P.Q i).le_opNorm _).trans (mul_le_mul (hbounds P hP i).2 hh (norm_nonneg _) (by linarith))
  have hq:ε/2≤ P.Q i H':=by
    have hlow:=neg_abs_le (P.Q i H'-P.Q i H)
    have hbase:=(hpm i).1
    have hcd:C*δ≤ ε/2:=by nlinarith [hδ.le]
    linarith
  have hbc:4*‖B-B'‖*‖P.ξ i‖^2≤ (ε*‖B‖)/2:=by
    rw [norm_sub_rev B B']
    calc
      _≤ 4*(δ*‖B‖)*C ^ 2:=by gcongr; exact (hbounds P hP i).1
      _≤ _:=by nlinarith [mul_le_mul_of_nonneg_right hδε hn.le]
  obtain ⟨hl,hgood⟩:=ZQw B B' (P.ξ i)
    (mul_pos hε hn) (hpm i).2.le hbc
  have hBn:‖B'‖ ≤ 2*‖B‖ :=by
    have hh:=norm_le_insert' B' B
    have hsmall:‖B'-B‖ ≤ ‖B‖ :=hb.trans (mul_le_of_le_one_left hn.le hδ1)
    linarith
  refine ⟨hq,?_,hgood⟩
  have hh:=mul_le_mul_of_nonneg_left hBn (by positivity:0≤ ε/4)
  linarith
end SR.zai
namespace SR.zai
open SM RM WE Set
lemma zQ2 {T:Set zae.Tensor}
    (hT:IsCompact T) (hT0: ∀ H∈ T,0 < H 0)
    (hTd: ∀ H∈ T,0 < H 0*H 2-(H 1)^2)
    (R c A b K Q:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b)
    (hK:0≤ K) (hQ:0≤ Q):
    ∃ (stock:Finset zaT) (ε C δ z₀:ℝ),
      0 < ε∧1≤ C∧0 < δ∧0 < z₀∧z₀≤ 1∧
      (∀ P∈ stock,∀ i,‖P.ξ i‖ ≤ C∧‖P.Q i‖ ≤ C)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→
      ∀ (F:RField 4) (U:Set Base),IsOpen U→ Convex ℝ U→ ContDiffOn ℝ ∞ F U→
        WB U z 3 A F→
        (∀ p∈ U,‖zaX F p‖ ≤ R∧
          c≤ NF.gramDet (zaX F p).1 (zaX F p).2)→
      ∀ (H:Base→ zae.Tensor) (x:Base),x∈ U→ H x∈ T→ b≤ ‖zak F x‖ →
        (∀ y∈ U,‖H y-H x‖ ≤ K*‖y-x‖)→
      ∃ P∈ stock,∀ (y:Base) (G:RField 4) (H':zae.Tensor),
        y∈ U→ ‖y-x‖ ≤ Q*z^6→
        ‖zaX F y-zaX G y‖ ≤ z^4→
        ‖zd0 F y-zd0 G y‖ ≤ z^4→ ‖H'-H y‖ ≤ δ→
        c/2≤ NF.gramDet (zaX G y).1 (zaX G y).2∧
        b/2≤ ‖zak G y‖ ∧ ∀ i,ε/2≤ P.Q i H'∧
          (ε/4)*‖zak G y‖ ≤ ‖zaF (zak G y) (-(P.ξ i).2,(P.ξ i).1)‖ ∧
          ε*b/8≤ ‖zaF (zak G y) (-(P.ξ i).2,(P.ξ i).1)‖ ∧
          Good (zak G y) (P.ξ i):=by
  obtain ⟨stock,ε,C,d,hε,hC,hd,hd1,hbounds,hstock⟩:=
    Zys (n:=4) hT hT0 hTd
  obtain ⟨L,hL,hvariation⟩:=ZQv R c A hc hA
  obtain ⟨η,D,hη,hD,hperturb⟩:=Zfq R c A hc hA
  obtain ⟨ηg,hηg,_,hgram⟩:=zHy R c hc
  let E:=D+L*Q
  have hE:0≤ E:=by dsimp [E]; positivity
  let z₀:=min 1 (min η (min ηg (min (d*b/(2*(E+1))) (d/(2*(K*Q+1))))))
  have hz₀:0 < z₀:=by dsimp [z₀]; positivity
  have hz₀1:z₀≤ 1:=min_le_left _ _
  refine ⟨stock,ε,C,d/2,z₀,hε,hC,half_pos hd,hz₀,hz₀1,hbounds,?_⟩
  intro z hz hz0 F U hU hconv hF hFbound hmetric H x hx hHx hBx hH
  have hz1:=hz0.trans hz₀1
  have hzη:z≤ η:=hz0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzηg:z≤ ηg:=hz0.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hze:z≤ d*b/(2*(E+1)):=hz0.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hzh:z≤ d/(2*(K*Q+1)):=hz0.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hz41:z^4≤ z:=by
    simpa only [pow_one] using (pow_le_pow_of_le_one hz.le hz1 (by omega:1≤ 4))
  have hz61:z^6≤ z:=by
    simpa only [pow_one] using (pow_le_pow_of_le_one hz.le hz1 (by omega:1≤ 6))
  have hz21:z^2≤ z:=by
    simpa only [pow_one] using (pow_le_pow_of_le_one hz.le hz1 (by omega:1≤ 2))
  have hEz:E*z^2≤ d*b/2:=by
    have hh:=(le_div_iff₀ (by positivity:0 < 2*(E+1))).mp hze
    nlinarith [mul_le_mul_of_nonneg_left hz21 hE]
  have hHz:K*Q*z^6≤ d/2:=by
    have hh:=(le_div_iff₀ (by positivity:0 < 2*(K*Q+1))).mp hzh
    nlinarith [mul_le_mul_of_nonneg_left hz61 (mul_nonneg hK hQ)]
  have hBn:zak F x≠ 0:=norm_ne_zero_iff.mp (ne_of_gt (hb.trans_le hBx))
  obtain ⟨P,hP,hPb⟩:=hstock (zak F x) (H x) hBn hHx
  refine ⟨P,hP,?_⟩
  intro y G H' hy hxy hFG1 hFG2 hH'
  have hnormjet:=(zDw hU hconv hF hz hA hFbound hy hy).2.1
  have hdiff:‖zak G y-zak F x‖ ≤ E*z^2:=by
    have hp:=hperturb z hz hz1 (hz41.trans hzη) F G y
      (hmetric y hy).1 (hmetric y hy).2 hFG1 hnormjet hFG2
    have hv:=hvariation z hz hz1 F U hU hconv hF hFbound hmetric y hy x hx
    calc
      _≤ ‖zak G y-zak F y‖+
          ‖zak F y-zak F x‖ :=by
            simpa only [dist_eq_norm] using dist_triangle (zak G y) (zak F y) (zak F x)
      _=‖zak F y-zak G y‖+
          ‖zak F y-zak F x‖ :=by rw [norm_sub_rev (zak G y)]
      _≤ D*z^2+(L/z^4)*‖y-x‖ :=add_le_add hp hv
      _≤ D*z^2+(L/z^4)*(Q*z^6):=by gcongr
      _=E*z^2:=by dsimp [E]; field_simp [hz.ne']
  have hsmall:‖zak G y-zak F x‖ ≤ d*‖zak F x‖ :=by
    apply hdiff.trans (hEz.trans _)
    nlinarith [mul_le_mul_of_nonneg_left hBx hd.le]
  have hnearH:‖H'-H x‖ ≤ d:=by
    calc
      _≤ ‖H'-H y‖+‖H y-H x‖ :=by
        simpa only [dist_eq_norm] using dist_triangle H' (H y) (H x)
      _≤ d/2+K*‖y-x‖ :=add_le_add hH' (hH y hy)
      _≤ d/2+K*(Q*z^6):=by gcongr
      _≤ d:=by nlinarith [hHz]
  have hhalf:b/2≤ ‖zak G y‖ :=by
    have hn:=norm_le_insert' (zak F x) (zak G y)
    rw [norm_sub_rev (zak F x)] at hn
    have he:d*b/2≤ b/2:=by nlinarith
    linarith [hdiff.trans (hEz.trans he)]
  refine ⟨(hgram _ _ (hmetric y hy).1 (hmetric y hy).2
    (hFG1.trans (hz41.trans hzηg))).2,hhalf,?_⟩
  intro i
  obtain ⟨hq,hl,hgood⟩:=hPb _ H' hsmall hnearH i
  refine ⟨hq,hl,?_,hgood⟩
  have hh:=mul_le_mul_of_nonneg_left hhalf (by positivity:0≤ ε/4)
  linarith
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SM RM WE Set
public def zaT.weighted (P:zaT) (w:Fin 3→ ℝ) (hw: ∀ i,w i≠ 0):zaT where
  ξ i:=w i • P.ξ i
  Q i:=(w i)^(-2:ℤ) • P.Q i
  decomposition H:=by
    calc
      _= ∑ i:Fin 3,P.Q i H • zdC (P.ξ i):=by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [smul_apply,smul_smul,zDC,
          smul_eq_mul,zpow_neg,zpow_ofNat]
        congr 1
        field_simp [hw i]
      _=H:=P.decomposition H
  nonzero i:=smul_ne_zero (hw i) (P.nonzero i)
lemma zVr {h:ℝ} (hh:0 < h) (a:zbj.Index) {p:Base}
    (hp:p∈ tsupport (zbj.cutoff h a)):‖p-h • zbj.center a‖ ≤ 3*h:=by
  obtain ⟨hp1,hp2⟩:=zbj.zDP hh a hp
  change max |p.1-h*a.1| |p.2-h*a.2| ≤ 3*h
  exact max_le hp1.le hp2.le
lemma zQ3 {T:Set zae.Tensor}
    (hT:IsCompact T) (hT0: ∀ H∈ T,0 < H 0)
    (hTd: ∀ H∈ T,0 < H 0*H 2-(H 1)^2)
    (R c A b K:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b) (hK:0≤ K):
    ∃ stock:Finset zaT,∃ ε C δ z₀ W κ:ℝ,
      0 < ε∧1≤ C∧0 < δ∧0 < z₀∧z₀≤ 1∧0 < W∧0 < κ∧
      ∀ z:ℝ,0 < z→ z≤ z₀→
      ∀ (F:RField 4) (U:Set Base),IsOpen U→ Convex ℝ U→ ContDiffOn ℝ ∞ F U→
        WB U z 3 A F→
        (∀ p∈ U,‖zaX F p‖ ≤ R∧
          c≤ NF.gramDet (zaX F p).1 (zaX F p).2∧b≤ ‖zak F p‖)→
      ∀ (H:Base→ zae.Tensor),(∀ p∈ U,H p∈ T)→
        (∀ x∈ U,∀ y∈ U,‖H y-H x‖ ≤ K*‖y-x‖)→
      ∀ s:Finset zbj.Index,
        (∀ a∈ s,z^6 • zbj.center a∈ U∧tsupport (zbj.cutoff (z^6) a) ⊆ U)→
      ∃ (P:{a // a∈ s}→ zaT) (w:{a // a∈ s} × Fin 3→ ℝ),
        (∀ a,P a∈ stock)∧
        (∀ a i,‖(P a).ξ i‖ ≤ C∧‖(P a).Q i‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ a y G H',y∈ tsupport (zbj.cutoff (z^6) a.val)→
          ‖zaX F y-zaX G y‖ ≤ z^4→
          ‖zd0 F y-zd0 G y‖ ≤ z^4→ ‖H'-H y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX G y).1 (zaX G y).2∧
          b/2≤ ‖zak G y‖ ∧ ∀ i,ε/2≤ (P a).Q i H'∧
            (ε/4)*‖zak G y‖ ≤ ‖zaF (zak G y) (-((P a).ξ i).2,((P a).ξ i).1)‖ ∧
            Good (zak G y) ((P a).ξ i))∧
        (∀ a d y G,a≠ d→ y∈ tsupport (zbj.cutoff (z^6) a.1.val)→
          y∈ tsupport (zbj.cutoff (z^6) d.1.val)→
          ‖zaX F y-zaX G y‖ ≤ z^4→
          ‖zd0 F y-zd0 G y‖ ≤ z^4→
          κ*‖zak G y‖ ≤ ‖zaF (zak G y)
            (-(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).1)‖ ∧
          κ*‖zak G y‖ ≤ ‖zaF (zak G y)
            (-(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).1)‖ ∧
          Good (zak G y) (w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2)∧
          Good (zak G y) (w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2)):=by
  classical
  obtain ⟨stock,ε,C,δ,z₀,hε,hC,hδ,hz₀,hz₀1,hstock,hcell⟩:=
    zQ2 hT hT0 hTd R c A b K 3 hc hA hb hK (by norm_num)
  obtain ⟨d,k,hd,hk,hm⟩:=zQi (n:=4) (C:=C) (by positivity:0 < ε/4)
  let aa:ℝ:=1+1/d
  let WW:ℝ:=aa^(Fintype.card zbj.Label)
  have haa:1≤ aa:=by dsimp [aa]; linarith [one_div_pos.mpr hd]
  have haa0:0 < aa:=zero_lt_one.trans_le haa
  have had:1 < d*aa:=by dsimp [aa]; rw [mul_add,mul_one,mul_one_div_cancel hd.ne']; linarith
  refine ⟨stock,ε,C,δ,z₀,WW,k,hε,hC,hδ,hz₀,hz₀1,pow_pos haa0 _,hk,?_⟩
  intro z hz hzsmall F U hU hconv hF hFbound hmetric H hHrange hHLip s hsub
  let I:={a // a∈ s}
  have hselection (a:I):=hcell z hz hzsmall F U hU hconv hF hFbound
    (fun p hp=>⟨(hmetric p hp).1,(hmetric p hp).2.1⟩) H (z^6 • zbj.center a.val)
    (hsub a.val a.property).1 (hHrange _ (hsub a.val a.property).1)
    (hmetric _ (hsub a.val a.property).1).2.2 (hHLip _ (hsub a.val a.property).1)
  choose P hPs hP using hselection
  let w (a:I × Fin 3):ℝ:=aa^(zbj.zkS (a.1.val,a.2)).val
  have hw (a:I × Fin 3):1≤ w a∧w a≤ WW:=
    ⟨one_le_pow₀ haa,pow_le_pow_right₀ haa (zbj.zkS (a.1.val,a.2)).isLt.le⟩
  have hpoint (a:I) (y:Base) (G:RField 4) (H':zae.Tensor)
      (hy:y∈ tsupport (zbj.cutoff (z^6) a.val))
      (h1:‖zaX F y-zaX G y‖ ≤ z^4)
      (h2:‖zd0 F y-zd0 G y‖ ≤ z^4) (hh:‖H'-H y‖ ≤ δ):=
    hP a y G H' ((hsub a.val a.property).2 hy)
      (zVr (pow_pos hz _) a.val hy) h1 h2 hh
  refine ⟨P,w,hPs,fun a i=>hstock (P a) (hPs a) i,hw,?_,?_⟩
  · intro a y G H' hy h1 h2 hh
    obtain ⟨hg,hB,hi⟩:=hpoint a y G H' hy h1 h2 hh
    exact ⟨hg,hB,fun i=>⟨(hi i).1,(hi i).2.1,(hi i).2.2.2⟩⟩
  · intro a e y G hae hay hey h1 h2
    have haB:=hpoint a.1 y G (H y) hay h1 h2 (by simpa using hδ.le)
    have heB:=hpoint e.1 y G (H y) hey h1 h2 (by simpa using hδ.le)
    have hBn:zak G y≠ 0:=norm_ne_zero_iff.mp (ne_of_gt ((half_pos hb).trans_le haB.2.1))
    have ordered (a e:I × Fin 3)
        (ha:y∈ tsupport (zbj.cutoff (z^6) a.1.val))
        (he:y∈ tsupport (zbj.cutoff (z^6) e.1.val))
        (hlt:(zbj.zkS (a.1.val,a.2)).val < (zbj.zkS (e.1.val,e.2)).val):
        k*‖zak G y‖ ≤ ‖zaF (zak G y)
          (-(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).1)‖ ∧
        k*‖zak G y‖ ≤ ‖zaF (zak G y)
          (-(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).1)‖ :=by
      have hmargin:=((hpoint e.1 y G (H y) he h1 h2 (by simpa using hδ.le)).2.2 e.2).2.1
      exact zND _ _ _ haa had
        (fun t ht=>hm _ _ _ hBn (hstock (P e.1) (hPs e.1) e.2).1
          (hstock (P a.1) (hPs a.1) a.2).1 hmargin t ht.le) hlt
    have hne:(a.1.val,a.2)≠ (e.1.val,e.2):=by
      intro heq
      have hfirst:a.1.val=e.1.val:=congrArg (fun p:zbj.Index × Fin 3=>p.1) heq
      have hsecond:a.2=e.2:=congrArg (fun p:zbj.Index × Fin 3=>p.2) heq
      exact hae (Prod.ext (Subtype.ext hfirst) hsecond)
    have hlab:=zbj.zKv (pow_pos hz _) hne hay hey
    have hnv:(zbj.zkS (a.1.val,a.2)).val≠ (zbj.zkS (e.1.val,e.2)).val:=
      fun heq=>hlab (Fin.ext heq)
    have hlen:
        k*‖zak G y‖ ≤ ‖zaF (zak G y)
          (-(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).1)‖ ∧
        k*‖zak G y‖ ≤ ‖zaF (zak G y)
          (-(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).1)‖ :=by
      rcases lt_or_gt_of_ne hnv with hlt | hgt
      · exact ordered a e hay hey hlt
      · obtain ⟨hp,hm⟩:=ordered e a hey hay hgt
        refine ⟨by simpa only [add_comm] using hp,?_⟩
        have heq:w e • (P e.1).ξ e.2-w a • (P a.1).ξ a.2= -(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2):=by abel
        simpa only [heq,zE5] using hm
    have hpos:0 < k*‖zak G y‖ :=mul_pos hk (norm_pos_iff.mpr hBn)
    exact ⟨hlen.1,hlen.2,zr7 _ _ (hpos.trans_le hlen.1),
      zr7 _ _ (hpos.trans_le hlen.2)⟩
lemma ZjP {T:Set zae.Tensor}
    (hT:IsCompact T) (hT0: ∀ H∈ T,0 < H 0)
    (hTd: ∀ H∈ T,0 < H 0*H 2-(H 1)^2)
    (R c A b K:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b) (hK:0≤ K):
    ∃ ε C δ z₀ W κ:ℝ,
      0 < ε∧1≤ C∧0 < δ∧0 < z₀∧z₀≤ 1∧0 < W∧0 < κ∧
      ∀ z:ℝ,0 < z→ z≤ z₀→
      ∀ (F:RField 4) (U:Set Base),IsOpen U→ Convex ℝ U→ ContDiffOn ℝ ∞ F U→
        WB U z 3 A F→
        (∀ p∈ U,‖zaX F p‖ ≤ R∧
          c≤ NF.gramDet (zaX F p).1 (zaX F p).2∧b≤ ‖zak F p‖)→
      ∀ (H:Base→ zae.Tensor),(∀ p∈ U,H p∈ T)→
        (∀ x∈ U,∀ y∈ U,‖H y-H x‖ ≤ K*‖y-x‖)→
      ∀ s:Finset zbj.Index,
        (∀ a∈ s,z^6 • zbj.center a∈ U∧tsupport (zbj.cutoff (z^6) a) ⊆ U)→
      ∃ (P:{a // a∈ s}→ zaT) (w:{a // a∈ s} × Fin 3→ ℝ),
        (∀ a i,‖(P a).ξ i‖ ≤ C∧‖(P a).Q i‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ a y G H',y∈ tsupport (zbj.cutoff (z^6) a.val)→
          ‖zaX F y-zaX G y‖ ≤ z^4→
          ‖zd0 F y-zd0 G y‖ ≤ z^4→ ‖H'-H y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX G y).1 (zaX G y).2∧
          b/2≤ ‖zak G y‖ ∧ ∀ i,ε/2≤ (P a).Q i H'∧
            (ε/4)*‖zak G y‖ ≤ ‖zaF (zak G y) (-((P a).ξ i).2,((P a).ξ i).1)‖ ∧
            Good (zak G y) ((P a).ξ i))∧
        (∀ a d y G,a≠ d→ y∈ tsupport (zbj.cutoff (z^6) a.1.val)→
          y∈ tsupport (zbj.cutoff (z^6) d.1.val)→
          ‖zaX F y-zaX G y‖ ≤ z^4→
          ‖zd0 F y-zd0 G y‖ ≤ z^4→
          κ*‖zak G y‖ ≤ ‖zaF (zak G y)
            (-(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).1)‖ ∧
          κ*‖zak G y‖ ≤ ‖zaF (zak G y)
            (-(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).1)‖ ∧
          Good (zak G y) (w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2)∧
          Good (zak G y) (w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2)):=by
  obtain ⟨stock,ε,C,δ,z₀,W,κ,hε,hC,hδ,hz₀,hz₀1,hW,hκ,h⟩:=
    zQ3 hT hT0 hTd R c A b K hc hA hb hK
  refine ⟨ε,C,δ,z₀,W,κ,hε,hC,hδ,hz₀,hz₀1,hW,hκ,?_⟩
  intro z hz hzsmall F U hU hconv hF hFb hmetric H hH hHLip s hsub
  obtain ⟨P,w,_,hPB,hw,hpoint,hpair⟩:=
    h z hz hzsmall F U hU hconv hF hFb hmetric H hH hHLip s hsub
  exact ⟨P,w,hPB,hw,hpoint,hpair⟩
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set zbj WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {ι:Type*} [Fintype ι]
public def zjf (p:ι→ M) (r:ι→ ℝ) (z:ℝ) (F G:M→ Space):Prop:=
  ContMDiff pM sM ∞ G∧ ∀ i y,
    y∈ Metric.ball (zbd (p i)) (r i)→
    ‖zaX (zaG F (p i)) y-zaX (zaG G (p i)) y‖ ≤ z^4∧
    ‖zd0 (zaG F (p i)) y-zd0 (zaG G (p i)) y‖ ≤ z^4
public def zk5 (p:ι→ M) (ψ:ι→ M→ ℝ) (s:ι→ Finset Index)
    (h κ:ℝ) (ξ:zcQ (ι:=ι)→ SM.Base) (w:zcQ (ι:=ι)→ ℝ)
    (G:M→ Space):Prop:=
  ∀ a b j q,a≠ b→ zhb p ψ s h a q→ zhb p ψ s h b q→
    q∈ tsupport (ψ j)→
    κ*‖zcc G (p j) q‖ ≤ ‖zaF (zcc G (p j) q)
      (-(w a • zcE (p a.1) (p j) (ξ a) q +
         w b • zcE (p b.1) (p j) (ξ b) q).2,
        (w a • zcE (p a.1) (p j) (ξ a) q +
         w b • zcE (p b.1) (p j) (ξ b) q).1)‖ ∧
    κ*‖zcc G (p j) q‖ ≤ ‖zaF (zcc G (p j) q)
      (-(w a • zcE (p a.1) (p j) (ξ a) q -
         w b • zcE (p b.1) (p j) (ξ b) q).2,
        (w a • zcE (p a.1) (p j) (ξ a) q -
         w b • zcE (p b.1) (p j) (ξ b) q).1)‖ ∧
    Good (zcc G (p j) q)
      (w a • zcE (p a.1) (p j) (ξ a) q + w b • zcE (p b.1) (p j) (ξ b) q)∧
    Good (zcc G (p j) q)
      (w a • zcE (p a.1) (p j) (ξ a) q - w b • zcE (p b.1) (p j) (ξ b) q)
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma zXr (g:SmoothMetric M)
    (p:ι→ M) (r:ι→ ℝ) (ψ:ι→ M→ ℝ)
    (hball: ∀ i,Metric.closedBall (zbd (p i)) (r i) ⊆ zeA (p i))
    (hψ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK: ∀ i,IsCompact (zbv (p i) (ψ i)))
    (hKU: ∀ i,zbv (p i) (ψ i) ⊆ Metric.ball (zbd (p i)) (r i))
    (hsquare: ∀ q,∑ i,(ψ i q)^2=1)
    (R c A b:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b):
    ∃ phaseStock:Finset zaT,∃ weightStock:Finset ℝ,
    ∃ z₀ D C ε δ W κ:ℝ,0 < z₀∧z₀≤ 1∧0 < D∧1≤ C∧
      0 < ε∧0 < δ∧0 < W∧0 < κ∧
      ∃ J:ℕ→ ℝ,(∀ j,1≤ J j)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WB (Metric.ball (zbd (p i)) (r i)) z 3 A (zaG F (p i)))→
      (∀ i y,y∈ Metric.ball (zbd (p i)) (r i)→
        ‖zaX (zaG F (p i)) y‖ ≤ R∧
        c≤ NF.gramDet (zaX (zaG F (p i)) y).1
          (zaX (zaG F (p i)) y).2∧b≤ ‖zak (zaG F (p i)) y‖)→
      ∃ (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
        (ξ:zcQ (ι:=ι)→ SM.Base) (w:zcQ (ι:=ι)→ ℝ),
        (∀ i a,P i a∈ phaseStock)∧(∀ a,w a∈ weightStock)∧
        (∑ i,((s i).card:ℝ))≤ D/z^12∧
        (∀ i,zbv (p i) (ψ i) ⊆ zcN (s i) (z^6))∧
        (∀ i a j y,y∈ zcN (s i) (z^6)→
          ‖iteratedFDeriv ℝ j (zd4 (s i) (z^6) a) y‖ ≤ J j/z^(6*j))∧
        (∀ i a,ContMDiff pM 𝓘(ℝ) ∞ (zds (p i) (ψ i) (s i) (z^6) a))∧
        (∀ q,∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) (z^6) a q)^2=1)∧
        (∀ i (a:{a // a∈ s i}) j,ξ (i,a.val,j)=(P i a).ξ j∧
          ‖(P i a).ξ j‖ ≤ C∧‖(P i a).Q j‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ G,zjf p r z F G→ ∀ i (a:{a // a∈ s i}) y H',
          y∈ tsupport (cutoff (z^6) a.val)→ ‖H'-zbP g (p i) y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX (zaG G (p i)) y).1
            (zaX (zaG G (p i)) y).2∧
          b/2≤ ‖zak (zaG G (p i)) y‖ ∧ ∀ j,
            ε/2≤ (P i a).Q j H'∧
            (ε/4)*‖zak (zaG G (p i)) y‖ ≤
              ‖zaF (zak (zaG G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (zak (zaG G (p i)) y) ((P i a).ξ j))∧
        (∀ G,zjf p r z F G→ zk5 p ψ s (z^6) κ ξ w G):=by
  classical
  obtain ⟨T,L,hT,hT0,hTd,hL,hTrange,hLip⟩:=ZxW g p r hball
  obtain ⟨phaseStock,ε,C,δ,z₁,W₁,κ₁,hε,hC,hδ,hz₁,hz₁1,hW₁,hκ₁,hphase⟩:=
    zQ3 hT hT0 hTd R c A b L hc hA hb hL
  obtain ⟨weightStock,W,κ,hW,hκ,hweight⟩:=zIc p ψ hsource hcompact
    (C:=C) (div_pos hε (by norm_num:(0:ℝ) < 4)) (M→ Space)
  have hpart (i:ι):=zJe (hK i) Metric.isOpen_ball (hKU i)
  choose zi Di Ji hzi hzi1 hDi hJi hgrid using hpart
  obtain ⟨z₂,hz₂,hz₂1,hz₂i⟩:=zgo zi hzi
  let D:ℝ:=1 + ∑ i,Di i
  have hD:0 < D:=by
    have hh:0≤ ∑ i,Di i:=Finset.sum_nonneg (fun i _=>(hDi i).le)
    dsimp [D]; linarith
  let J:ℕ→ ℝ:=fun j=>1 + ∑ i,Ji i j
  have hJ (j:ℕ):1≤ J j:=by
    have hh:0≤ ∑ i,Ji i j:=Finset.sum_nonneg (fun i _=>(by linarith [hJi i j]))
    dsimp [J]; linarith
  refine ⟨phaseStock,weightStock,min z₁ z₂,D,C,ε,δ,W,κ,lt_min hz₁ hz₂,(min_le_left _ _).trans hz₁1,
    hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  have hgr (i:ι):=hgrid i z hz ((hzsmall.trans (min_le_right _ _)).trans (hz₂i i))
  choose s hcard hopen hinner houter hsub hsmooth hderiv hsquares hsupp using hgr
  have hchoose (i:ι):=hphase z hz (hzsmall.trans (min_le_left _ _))
    (zaG F (p i)) (Metric.ball (zbd (p i)) (r i)) Metric.isOpen_ball
    (convex_ball _ _) ((zpX hF (p i)).mono
      (Metric.ball_subset_closedBall.trans (hball i))) (hFb i) (hFm i)
    (zbP g (p i)) (hTrange i) (hLip i) (s i) (hsub i)
  choose P wlocal hPstock hPB hwlocal hpoint hpairlocal using hchoose
  let ξ:zcQ (ι:=ι)→ SM.Base:=fun a=>
    if ha:a.2.1∈ s a.1 then (P a.1 ⟨a.2.1,ha⟩).ξ a.2.2 else dx
  have hξ (a:zcQ (ι:=ι)):‖ξ a‖ ≤ C:=by
    dsimp [ξ]
    split_ifs with ha
    · exact (hPB a.1 ⟨a.2.1,ha⟩ a.2.2).1
    · simpa [dx,Prod.norm_def] using hC
  have hfball:zjf p r z F F:=by
    refine ⟨hF,fun i y hy=> ?_⟩
    simp only [sub_self,norm_zero]
    exact ⟨by positivity,by positivity⟩
  let family:(M→ Space)→ M→ Space:=fun G=>if zjf p r z F G then G else F
  have hfamily (G:M→ Space):zjf p r z F (family G):=by
    dsimp [family]
    split_ifs with h
    · exact h
    · exact hfball
  have hmarg (G:M→ Space) (a:zcQ (ι:=ι)) (q:M)
      (ha:zhb p ψ s (z^6) a q):
      zk9 (family G) (p a.1) q≠ 0∧zcc (family G) (p a.1) q≠ 0∧
      (ε/4)*‖zcc (family G) (p a.1) q‖ ≤
        ‖zaF (zcc (family G) (p a.1) q) (-(ξ a).2,(ξ a).1)‖ :=by
    have hcoord:ccV (p a.1) q∈ tsupport (cutoff (z^6) a.2.1):=
      zl4 (s a.1) (z^6) a.2.1
        (zqL (p a.1) (hsource a.1) (s a.1) (z^6) a.2.1 ha.2)
    have hd:=(hfamily G).2 a.1 _ ((hsub a.1 a.2.1 ha.1).2 hcoord)
    have hp:=hpoint a.1 ⟨a.2.1,ha.1⟩ (ccV (p a.1) q)
      (zaG (family G) (p a.1)) (zbP g (p a.1) (ccV (p a.1) q))
      hcoord hd.1 hd.2 (by simpa using hδ.le)
    refine ⟨ne_of_gt ((half_pos hc).trans_le hp.1),?_,?_⟩
    · exact norm_pos_iff.mp ((half_pos hb).trans_le hp.2.1)
    · simpa only [zcc,ξ,dif_pos ha.1] using (hp.2.2 a.2.2).2.1
  obtain ⟨w,hwStock,hw,hpairs⟩:=hweight (z^6) (pow_pos hz _) s ξ hξ family (fun G=>(hfamily G).1) hmarg
  obtain ⟨hsm,hcomp,hsp,hsq⟩:=zXX p ψ hψ hsource hcompact hsquare s
    (z^6) (pow_pos hz _) hinner
  refine ⟨s,P,ξ,w,hPstock,hwStock,?_,hinner,?_,hsm,hsq,?_,hw,?_,?_⟩
  · calc
      (∑ i,((s i).card:ℝ))≤ ∑ i,Di i/z^12:=Finset.sum_le_sum (fun i _=>hcard i)
      _=(∑ i,Di i)/z^12:=(Finset.sum_div _ _ _).symm
      _≤ D/z^12:=div_le_div_of_nonneg_right (by dsimp [D]; linarith) (pow_pos hz _).le
  · intro i a j y hy
    apply (hderiv i a j y hy).trans
    apply div_le_div_of_nonneg_right _ (pow_pos hz _).le
    have hh:=Finset.single_le_sum (s:=Finset.univ)
      (fun k _=>(show (0:ℝ)≤ Ji k j from (by linarith [hJi k j]))) (Finset.mem_univ i)
    dsimp [J]; linarith
  · intro i a j
    exact ⟨by simp only [ξ,dif_pos a.property],hPB i a j⟩
  · intro G hG i a y H' hy hH'
    have hd:=hG.2 i y ((hsub i a.val a.property).2 hy)
    exact hpoint i a y (zaG G (p i)) H' hy hd.1 hd.2 hH'
  · intro G hG
    have he:family G=G:=if_pos hG
    intro a b j q hab ha hb hq
    simpa only [he] using hpairs G a b j q hab ha hb hq
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma Xj2 (g:SmoothMetric M)
    (p:ι→ M) (r:ι→ ℝ) (ψ:ι→ M→ ℝ)
    (hball: ∀ i,Metric.closedBall (zbd (p i)) (r i) ⊆ zeA (p i))
    (hψ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK: ∀ i,IsCompact (zbv (p i) (ψ i)))
    (hKU: ∀ i,zbv (p i) (ψ i) ⊆ Metric.ball (zbd (p i)) (r i))
    (hsquare: ∀ q,∑ i,(ψ i q)^2=1)
    (R c A b:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b):
    ∃ z₀ D C ε δ W κ:ℝ,0 < z₀∧z₀≤ 1∧0 < D∧1≤ C∧
      0 < ε∧0 < δ∧0 < W∧0 < κ∧
      ∃ J:ℕ→ ℝ,(∀ j,1≤ J j)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WB (Metric.ball (zbd (p i)) (r i)) z 3 A (zaG F (p i)))→
      (∀ i y,y∈ Metric.ball (zbd (p i)) (r i)→
        ‖zaX (zaG F (p i)) y‖ ≤ R∧
        c≤ NF.gramDet (zaX (zaG F (p i)) y).1
          (zaX (zaG F (p i)) y).2∧b≤ ‖zak (zaG F (p i)) y‖)→
      ∃ (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
        (ξ:zcQ (ι:=ι)→ SM.Base) (w:zcQ (ι:=ι)→ ℝ),
        (∑ i,((s i).card:ℝ))≤ D/z^12∧
        (∀ i,zbv (p i) (ψ i) ⊆ zcN (s i) (z^6))∧
        (∀ i a j y,y∈ zcN (s i) (z^6)→
          ‖iteratedFDeriv ℝ j (zd4 (s i) (z^6) a) y‖ ≤ J j/z^(6*j))∧
        (∀ i a,ContMDiff pM 𝓘(ℝ) ∞ (zds (p i) (ψ i) (s i) (z^6) a))∧
        (∀ q,∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) (z^6) a q)^2=1)∧
        (∀ i (a:{a // a∈ s i}) j,ξ (i,a.val,j)=(P i a).ξ j∧
          ‖(P i a).ξ j‖ ≤ C∧‖(P i a).Q j‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ G,zjf p r z F G→ ∀ i (a:{a // a∈ s i}) y H',
          y∈ tsupport (cutoff (z^6) a.val)→ ‖H'-zbP g (p i) y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX (zaG G (p i)) y).1
            (zaX (zaG G (p i)) y).2∧
          b/2≤ ‖zak (zaG G (p i)) y‖ ∧ ∀ j,
            ε/2≤ (P i a).Q j H'∧
            (ε/4)*‖zak (zaG G (p i)) y‖ ≤
              ‖zaF (zak (zaG G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (zak (zaG G (p i)) y) ((P i a).ξ j))∧
        (∀ G,zjf p r z F G→ zk5 p ψ s (z^6) κ ξ w G):=by
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩:=
    zXr g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,_,_,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair⟩:=
    hselect z hz hzsmall F hF hFb hFm
  exact ⟨s,P,ξ,w,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair⟩
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zl3 (g:SmoothMetric M) (p:M)
    (Q:zae.Tensor→L[ℝ] ℝ) (χ:M→ ℝ) (w:ℝ):M→ ℝ:=
  fun q=>χ q * (Real.sqrt (Q (zbP g p (ccV p q))) / w)
lemma zMm (g:SmoothMetric M) (p:M)
    (Q:zae.Tensor→L[ℝ] ℝ) (χ:M→ ℝ) (w:ℝ):
    tsupport (zl3 g p Q χ w) ⊆ tsupport χ:=tsupport_mul_subset_left
lemma ZE3 (g:SmoothMetric M) (p:M)
    (Q:zae.Tensor→L[ℝ] ℝ) (χ:M→ ℝ) (w:ℝ)
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (hsource:tsupport χ ⊆ (ccV p).source)
    (hpos: ∀ q∈ tsupport χ,0 < Q (zbP g p (ccV p q))):
    ContMDiff pM 𝓘(ℝ) ∞ (zl3 g p Q χ w):=by
  apply contMDiff_of_tsupport
  intro q hq
  have hqχ:=zMm g p Q χ w hq
  have hqs:=hsource hqχ
  have hqx:ccV p q∈ zeA p:=by
    rw [← zjr]
    exact (ccV p).map_source hqs
  have hc:=((zoO p) q hqs).contMDiffAt
    ((ccV p).open_source.mem_nhds hqs)
  have hm:=((zJS g p) _ hqx).contDiffAt
    ((zhJ p).mem_nhds hqx)
  have hQ:=Q.contDiff.contMDiff.contMDiffAt.comp q (hm.contMDiffAt.comp q hc)
  have hs:=(Real.contDiffAt_sqrt (ne_of_gt (hpos q hqχ))).contMDiffAt.comp q hQ
  exact (hχ q).mul (hs.div_const w)
lemma ZE2 (g:SmoothMetric M) (p:M)
    (Q:zae.Tensor→L[ℝ] ℝ) (χ:M→ ℝ) (w:ℝ)
    (hχ:HasCompactSupport χ):HasCompactSupport (zl3 g p Q χ w):=
  hχ.of_isClosed_subset (isClosed_tsupport _) (zMm g p Q χ w)
lemma ZE1 (g:SmoothMetric M) (p:M)
    (P:zaT) (χ:M→ ℝ) (w:Fin 3→ ℝ)
    (hw: ∀ j,w j≠ 0)
    (hpos: ∀ q∈ tsupport χ,∀ j,0≤ P.Q j (zbP g p (ccV p q)))
    (q:M):
    ∑ j,(zl3 g p (P.Q j) χ (w j) q)^2 • zdC (w j • P.ξ j)=
      (χ q)^2 • zbP g p (ccV p q):=by
  by_cases hχ:χ q=0
  · simp [zl3,hχ]
  have hq:q∈ tsupport χ:=subset_tsupport χ hχ
  calc
    _= ∑ j,((χ q)^2*(P.Q j (zbP g p (ccV p q)))) • zdC (P.ξ j):=by
      apply Finset.sum_congr rfl
      intro j _
      rw [zDC,smul_smul]
      congr 1
      dsimp [zl3]
      rw [mul_pow,div_pow,Real.sq_sqrt (hpos q hq j)]
      field_simp [hw j]
    _=(χ q)^2 • (∑ j,(P.Q j (zbP g p (ccV p q))) • zdC (P.ξ j)):=by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul]
    _=_:=by rw [P.decomposition]
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zqP (f:M→ ℝ) (q:M):TangentSpace pM q→L[ℝ] ℝ:=
  mfderiv pM 𝓘(ℝ) f q
public def Zhw (v w:SM.Base):zae.Tensor→ₗ[ℝ] ℝ where
  toFun H:=zae.evaluate H v w
  map_add' H K:=by simp [zae.evaluate]; ring
  map_smul' c H:=by simp [zae.evaluate,smul_eq_mul]; ring
lemma ZUm (H:zae.Tensor) (v w:SM.Base):
    Zhw v w H=zae.evaluate H v w:=rfl
lemma ZE4 (g:SmoothMetric M) (p:M)
    (P:zaT) (χ:M→ ℝ) (w:Fin 3→ ℝ)
    (hsource:tsupport χ ⊆ (ccV p).source)
    (hw: ∀ j,w j≠ 0)
    (hpos: ∀ q∈ tsupport χ,∀ j,0≤ P.Q j (zbP g p (ccV p q)))
    (q:M) (v u:TangentSpace pM q):
    ∑ j,(zl3 g p (P.Q j) χ (w j) q)^2 *
      (zqP (zdH p (w j • P.ξ j)) q v:ℝ) *
      (zqP (zdH p (w j • P.ξ j)) q u:ℝ)=
      (χ q)^2 * g.inner q v u:=by
  by_cases hqs:q∈ (ccV p).source
  · let D:TangentSpace pM q→L[ℝ] SM.Base:=
      mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q
    have he:=congrArg (Zhw (D v) (D u))
      (ZE1 g p P χ w hw hpos q)
    simp only [map_sum,map_smul,smul_eq_mul,ZUm,zzn] at he
    have hmetric:zae.evaluate (zbP g p (ccV p q))
        (D v) (D u)=g.inner q v u:=zDr g p hqs v u
    rw [hmetric] at he
    have hphase (ξ:SM.Base) (z:TangentSpace pM q):
        zqP (zdH p ξ) q z=za5 ξ (D z):=
      congrArg (fun L:TangentSpace pM q→L[ℝ] ℝ=>L z)
        (Zap p ξ hqs)
    simp only [hphase,mul_assoc]
    exact he
  · have hχq:χ q=0:=by
      by_contra H
      exact hqs (hsource (subset_tsupport χ H))
    simp [zl3,hχq]
lemma zXY {ι:Type*} [Fintype ι]
    (g:SmoothMetric M) (p:ι→ M) (P:ι→ zaT)
    (χ:ι→ M→ ℝ) (w:ι→ Fin 3→ ℝ)
    (hχ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (χ i))
    (hcompact: ∀ i,HasCompactSupport (χ i))
    (hsource: ∀ i,tsupport (χ i) ⊆ (ccV (p i)).source)
    (hsquare: ∀ q,∑ i,(χ i q)^2=1)
    (hw: ∀ i j,w i j≠ 0)
    (hpos: ∀ i q,q∈ tsupport (χ i)→ ∀ j,
      0 < (P i).Q j (zbP g (p i) (ccV (p i) q))):
    (∀ i j,ContMDiff pM 𝓘(ℝ) ∞ (zl3 g (p i) ((P i).Q j) (χ i) (w i j)))∧
    (∀ i j,HasCompactSupport (zl3 g (p i) ((P i).Q j) (χ i) (w i j)))∧
    ∀ (q:M) (v u:TangentSpace pM q),
      ∑ i,∑ j,(zl3 g (p i) ((P i).Q j) (χ i) (w i j) q)^2 *
        (zqP (zdH (p i) (w i j • (P i).ξ j)) q v:ℝ) *
        (zqP (zdH (p i) (w i j • (P i).ξ j)) q u:ℝ)=g.inner q v u:=by
  refine ⟨fun i j=>ZE3 g (p i) ((P i).Q j) (χ i) (w i j)
    (hχ i) (hsource i) (fun q hq=>hpos i q hq j),
    fun i j=>ZE2 g (p i) ((P i).Q j) (χ i) (w i j) (hcompact i),?_⟩
  intro q v u
  calc
    _= ∑ i,(χ i q)^2 * g.inner q v u:=by
      apply Finset.sum_congr rfl
      intro i _
      exact ZE4 g (p i) (P i) (χ i) (w i)
        (hsource i) (hw i) (fun q hq j=>(hpos i q hq j).le) q v u
    _=(∑ i,(χ i q)^2) * g.inner q v u:=(Finset.sum_mul _ _ _).symm
    _=_:=by rw [hsquare,one_mul]
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] {ι:Type*}
omit [T2Space M] [CompactSpace M] in
lemma XbQ
    (p:ι→ M) (ψ:ι→ M→ ℝ) (s:ι→ Finset Index)
    (h κ:ℝ) (ξ:zcQ (ι:=ι)→ SM.Base)
    (w:zcQ (ι:=ι)→ ℝ) (G:M→ Space)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hm:zk5 p ψ s h κ ξ w G)
    (a b:zcQ (ι:=ι)) (j:ι) (q:M)
    (hab:a≠ b) (ha:zhb p ψ s h a q)
    (hb:zhb p ψ s h b q) (hq:q∈ tsupport (ψ j)):
    let u:=zaz
      (((w a • zdH (p a.1) (ξ a)) + (w b • zdH (p b.1) (ξ b))) ∘
        (ccV (p j)).symm) (ccV (p j) q)
    let v:=zaz
      (((w a • zdH (p a.1) (ξ a)) - (w b • zdH (p b.1) (ξ b))) ∘
        (ccV (p j)).symm) (ccV (p j) q)
    κ*‖zcc G (p j) q‖ ≤
      ‖zaF (zcc G (p j) q) (-u.2,u.1)‖ ∧
    κ*‖zcc G (p j) q‖ ≤
      ‖zaF (zcc G (p j) q) (-v.2,v.1)‖ ∧
    Good (zcc G (p j) q) u∧Good (zcc G (p j) q) v:=by
  have hqa:q∈ (ccV (p a.1)).source:=by
    rw [zcD]
    exact hsource a.1 (zj8 (p a.1) (ψ a.1) (s a.1) h a.2.1 ha.2)
  have hqb:q∈ (ccV (p b.1)).source:=by
    rw [zcD]
    exact hsource b.1 (zj8 (p b.1) (ψ b.1) (s b.1) h b.2.1 hb.2)
  have hqj:q∈ (ccV (p j)).source:=by
    rw [zcD]
    exact hsource j hq
  dsimp only
  rw [ZkP _ _ _ _ _ _ _ hqj hqa hqb,
    ZkQ _ _ _ _ _ _ _ hqj hqa hqb]
  exact hm a b j q hab ha hb hq
end SR
namespace SR
open SM RM zai Set zbj WE Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {ι:Type*} [Fintype ι]
public def zOO (g:SmoothMetric M) (p:ι→ M) (ψ:ι→ M→ ℝ)
    (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
    (z:ℝ) (w:zcQ (ι:=ι)→ ℝ)
    (k:Σ i,{a // a∈ s i}) (j:Fin 3):M→ ℝ:=
  zl3 g (p k.1) ((P k.1 k.2).Q j)
    (zds (p k.1) (ψ k.1) (s k.1) (z^6) k.2.val) (w (k.1,k.2.val,j))
public def zyp (g:SmoothMetric M) (p:ι→ M) (ψ:ι→ M→ ℝ)
    (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
    (z:ℝ) (w:zcQ (ι:=ι)→ ℝ):Prop:=
  (∀ k j,ContMDiff pM 𝓘(ℝ) ∞ (zOO g p ψ s P z w k j))∧
  (∀ k j,HasCompactSupport (zOO g p ψ s P z w k j))∧
  ∀ (q:M) (v u:TangentSpace pM q),
    ∑ (k:Σ i,{a // a∈ s i}),∑ j,
      (zOO g p ψ s P z w k j q)^2 *
        zqP (zdH (p k.1) (w (k.1,k.2.val,j) • (P k.1 k.2).ξ j)) q v *
        zqP (zdH (p k.1) (w (k.1,k.2.val,j) • (P k.1 k.2).ξ j)) q u=
      g.inner q v u
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma ZkI (g:SmoothMetric M) (p:ι→ M) (ψ:ι→ M→ ℝ)
    (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
    (z:ℝ) (w:zcQ (ι:=ι)→ ℝ)
    (hsm: ∀ i a,ContMDiff pM 𝓘(ℝ) ∞ (zds (p i) (ψ i) (s i) (z^6) a))
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hsquare: ∀ q,∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) (z^6) a q)^2=1)
    (hw: ∀ a,1≤ w a)
    (hpos: ∀ i (a:{a // a∈ s i}) q,
      q∈ tsupport (zds (p i) (ψ i) (s i) (z^6) a.val)→ ∀ j,
      0 < (P i a).Q j (zbP g (p i) (ccV (p i) q))):
    zyp g p ψ s P z w:=by
  classical
  apply zXY g
    (fun k:Σ i,{a // a∈ s i}=>p k.1) (fun k=>P k.1 k.2)
    (fun k=>zds (p k.1) (ψ k.1) (s k.1) (z^6) k.2.val)
    (fun k j=>w (k.1,k.2.val,j))
  · exact fun k=>hsm k.1 k.2.val
  · exact fun k=>Zeo _ _ _ _ _ (hcompact k.1)
  · intro k q hq
    rw [zcD]
    exact hsource k.1 (zj8 _ _ _ _ _ hq)
  · intro q
    rw [Fintype.sum_sigma]
    calc
      _= ∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) (z^6) a q)^2:=by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_coe_sort (s i) (fun a=>(zds (p i) (ψ i) (s i) (z^6) a q)^2)
      _=1:=hsquare q
  · intro k j
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hw _))
  · exact fun k q hq j=>hpos k.1 k.2 q hq j
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma zXs (g:SmoothMetric M)
    (p:ι→ M) (r:ι→ ℝ) (ψ:ι→ M→ ℝ)
    (hball: ∀ i,Metric.closedBall (zbd (p i)) (r i) ⊆ zeA (p i))
    (hψ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK: ∀ i,IsCompact (zbv (p i) (ψ i)))
    (hKU: ∀ i,zbv (p i) (ψ i) ⊆ Metric.ball (zbd (p i)) (r i))
    (hsquare: ∀ q,∑ i,(ψ i q)^2=1)
    (R c A b:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b):
    ∃ phaseStock:Finset zaT,∃ weightStock:Finset ℝ,
    ∃ z₀ D C ε δ W κ:ℝ,0 < z₀∧z₀≤ 1∧0 < D∧1≤ C∧
      0 < ε∧0 < δ∧0 < W∧0 < κ∧
      ∃ J:ℕ→ ℝ,(∀ j,1≤ J j)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WB (Metric.ball (zbd (p i)) (r i)) z 3 A (zaG F (p i)))→
      (∀ i y,y∈ Metric.ball (zbd (p i)) (r i)→
        ‖zaX (zaG F (p i)) y‖ ≤ R∧
        c≤ NF.gramDet (zaX (zaG F (p i)) y).1
          (zaX (zaG F (p i)) y).2∧b≤ ‖zak (zaG F (p i)) y‖)→
      ∃ (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
        (ξ:zcQ (ι:=ι)→ SM.Base) (w:zcQ (ι:=ι)→ ℝ),
        (∀ i a,P i a∈ phaseStock)∧(∀ a,w a∈ weightStock)∧
        (∑ i,((s i).card:ℝ))≤ D/z^12∧
        (∀ i,zbv (p i) (ψ i) ⊆ zcN (s i) (z^6))∧
        (∀ i a j y,y∈ zcN (s i) (z^6)→
          ‖iteratedFDeriv ℝ j (zd4 (s i) (z^6) a) y‖ ≤ J j/z^(6*j))∧
        (∀ i a,ContMDiff pM 𝓘(ℝ) ∞ (zds (p i) (ψ i) (s i) (z^6) a))∧
        (∀ q,∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) (z^6) a q)^2=1)∧
        (∀ i (a:{a // a∈ s i}) j,ξ (i,a.val,j)=(P i a).ξ j∧
          ‖(P i a).ξ j‖ ≤ C∧‖(P i a).Q j‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ G,zjf p r z F G→ ∀ i (a:{a // a∈ s i}) y H',
          y∈ tsupport (cutoff (z^6) a.val)→ ‖H'-zbP g (p i) y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX (zaG G (p i)) y).1
            (zaX (zaG G (p i)) y).2∧
          b/2≤ ‖zak (zaG G (p i)) y‖ ∧ ∀ j,
            ε/2≤ (P i a).Q j H'∧
            (ε/4)*‖zak (zaG G (p i)) y‖ ≤
              ‖zaF (zak (zaG G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (zak (zaG G (p i)) y) ((P i a).ξ j))∧
        (∀ G,zjf p r z F G→ zk5 p ψ s (z^6) κ ξ w G)∧
        zyp g p ψ s P z w:=by
  classical
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩:=
    zXr g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,hPstock,hwStock,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair⟩:=
    hselect z hz hzsmall F hF hFb hFm
  refine ⟨s,P,ξ,w,hPstock,hwStock,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,?_⟩
  apply ZkI g p ψ s P z w hsm hcompact hsource hsq (fun a=>(hw a).1)
  intro i a q hq j
  have hfball:zjf p r z F F:=by
    refine ⟨hF,fun i y hy=> ?_⟩
    simp only [sub_self,norm_zero]
    exact ⟨by positivity,by positivity⟩
  have hcoord:ccV (p i) q∈ tsupport (cutoff (z^6) a.val):=
    zl4 (s i) (z^6) a.val
      (zqL (p i) (hsource i) (s i) (z^6) a.val hq)
  have hp:=hpoint F hfball i a (ccV (p i) q)
    (zbP g (p i) (ccV (p i) q)) hcoord (by simpa using hδ.le)
  exact (half_pos hε).trans_le (hp.2.2 j).1
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma Xj3 (g:SmoothMetric M)
    (p:ι→ M) (r:ι→ ℝ) (ψ:ι→ M→ ℝ)
    (hball: ∀ i,Metric.closedBall (zbd (p i)) (r i) ⊆ zeA (p i))
    (hψ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK: ∀ i,IsCompact (zbv (p i) (ψ i)))
    (hKU: ∀ i,zbv (p i) (ψ i) ⊆ Metric.ball (zbd (p i)) (r i))
    (hsquare: ∀ q,∑ i,(ψ i q)^2=1)
    (R c A b:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b):
    ∃ z₀ D C ε δ W κ:ℝ,0 < z₀∧z₀≤ 1∧0 < D∧1≤ C∧
      0 < ε∧0 < δ∧0 < W∧0 < κ∧
      ∃ J:ℕ→ ℝ,(∀ j,1≤ J j)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WB (Metric.ball (zbd (p i)) (r i)) z 3 A (zaG F (p i)))→
      (∀ i y,y∈ Metric.ball (zbd (p i)) (r i)→
        ‖zaX (zaG F (p i)) y‖ ≤ R∧
        c≤ NF.gramDet (zaX (zaG F (p i)) y).1
          (zaX (zaG F (p i)) y).2∧b≤ ‖zak (zaG F (p i)) y‖)→
      ∃ (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
        (ξ:zcQ (ι:=ι)→ SM.Base) (w:zcQ (ι:=ι)→ ℝ),
        (∑ i,((s i).card:ℝ))≤ D/z^12∧
        (∀ i,zbv (p i) (ψ i) ⊆ zcN (s i) (z^6))∧
        (∀ i a j y,y∈ zcN (s i) (z^6)→
          ‖iteratedFDeriv ℝ j (zd4 (s i) (z^6) a) y‖ ≤ J j/z^(6*j))∧
        (∀ i a,ContMDiff pM 𝓘(ℝ) ∞ (zds (p i) (ψ i) (s i) (z^6) a))∧
        (∀ q,∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) (z^6) a q)^2=1)∧
        (∀ i (a:{a // a∈ s i}) j,ξ (i,a.val,j)=(P i a).ξ j∧
          ‖(P i a).ξ j‖ ≤ C∧‖(P i a).Q j‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ G,zjf p r z F G→ ∀ i (a:{a // a∈ s i}) y H',
          y∈ tsupport (cutoff (z^6) a.val)→ ‖H'-zbP g (p i) y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX (zaG G (p i)) y).1
            (zaX (zaG G (p i)) y).2∧
          b/2≤ ‖zak (zaG G (p i)) y‖ ∧ ∀ j,
            ε/2≤ (P i a).Q j H'∧
            (ε/4)*‖zak (zaG G (p i)) y‖ ≤
              ‖zaF (zak (zaG G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (zak (zaG G (p i)) y) ((P i a).ξ j))∧
        (∀ G,zjf p r z F G→ zk5 p ψ s (z^6) κ ξ w G)∧
        zyp g p ψ s P z w:=by
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩:=
    zXs g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,_,_,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec⟩:=
    hselect z hz hzsmall F hF hFb hFm
  exact ⟨s,P,ξ,w,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec⟩
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SM RM
lemma Zew {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base)
    {ε:ℝ} (hB:B≠ 0)
    (hmargin:ε*‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖):
    ε≤ 4*‖ξ‖^2:=by
  have hlen:=ZaR B (-ξ.2,ξ.1)
  rw [ZaQ] at hlen
  have hh:ε*‖B‖ ≤ (4*‖ξ‖^2)*‖B‖ :=hmargin.trans (by nlinarith [hlen])
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hB)).mp hh
lemma ZsJ (ξ:Base):‖ξ‖^2≤ ξ.1^2 + ξ.2^2:=by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |ξ.1| |ξ.2| with h | h
  · rw [max_eq_right h,sq_abs]
    linarith [sq_nonneg ξ.1]
  · rw [max_eq_left h,sq_abs]
    linarith [sq_nonneg ξ.2]
lemma Zej {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base)
    {ε b:ℝ} (hε:0 < ε) (hb:0 < b) (hB:b≤ ‖B‖)
    (hmargin:ε*‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖):
    ‖zaF B (-ξ.2,ξ.1)‖⁻¹≤ (ε*b)⁻¹:=by
  have hp:=(mul_pos hε hb).trans_le ((mul_le_mul_of_nonneg_left hB hε.le).trans hmargin)
  simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hε hb)
    ((mul_le_mul_of_nonneg_left hB hε.le).trans hmargin)
lemma ZJb {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base)
    {ε C:ℝ} (hε:0 < ε) (hB:B≠ 0) (hC:‖ξ‖ ≤ C)
    (hmargin:ε*‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖):
    ∃ hξ:ξ≠ 0,‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ 8*C/ε:=by
  have hsq:=Zew B ξ hB hmargin
  have hn:ξ≠ 0:=by
    intro h
    simp only [h,norm_zero,zero_pow (by norm_num:2≠ 0),mul_zero] at hsq
    linarith
  refine ⟨hn,?_⟩
  have hC0:0≤ C:=(norm_nonneg ξ).trans hC
  have hd:ε/4≤ ξ.1^2+ξ.2^2:=by
    have hh:=ZsJ ξ
    linarith
  have hd0:=ztP hn
  have h1: |ξ.1| ≤ C:=by
    exact (show |ξ.1| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_fst_le ξ).trans hC
  have h2: |ξ.2| ≤ C:=by
    exact (show |ξ.2| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_snd_le ξ).trans hC
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(zbf ξ hn).symm v‖ ≤ (8*C/ε)*‖v‖
  rw [zNc,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have hv1: |v.1| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hv2: |v.2| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have hnum1: |ξ.1*v.1-ξ.2*v.2| ≤ 2*C*‖v‖ :=by
    calc
      _≤ |ξ.1*v.1|+|ξ.2*v.2| :=abs_sub _ _
      _≤ C*‖v‖+C*‖v‖ :=by rw [abs_mul,abs_mul]; gcongr
      _=_:=by ring
  have hnum2: |ξ.2*v.1+ξ.1*v.2| ≤ 2*C*‖v‖ :=by
    calc
      _≤ |ξ.2*v.1|+|ξ.1*v.2| :=abs_add_le _ _
      _≤ C*‖v‖+C*‖v‖ :=by rw [abs_mul,abs_mul]; gcongr
      _=_:=by ring
  have hbnd:2*C*‖v‖/(ξ.1^2+ξ.2^2)≤ (8*C/ε)*‖v‖ :=by
    calc
      _≤ 2*C*‖v‖/(ε/4):=div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _=_:=by field_simp; ring
  constructor
  · rw [abs_div,abs_of_pos hd0]
    exact (div_le_div_of_nonneg_right hnum1 hd0.le).trans hbnd
  · rw [abs_div,abs_of_pos hd0]
    exact (div_le_div_of_nonneg_right hnum2 hd0.le).trans hbnd
lemma Zjg {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base)
    {ε b C W w:ℝ} (hε:0 < ε) (hb:0 < b) (hC:0≤ C)
    (hB:b/2≤ ‖B‖) (hξ:‖ξ‖ ≤ C) (hw:1≤ w) (hwW:w≤ W)
    (hm:(ε/4)*‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖):
    ‖zaF B (-(w • ξ).2,(w • ξ).1)‖⁻¹≤ 8/(ε*b)∧
    ∃ hn:w • ξ≠ 0,
      ‖(zbf (w • ξ) hn).symm.toContinuousLinearMap‖ ≤ 32*W*C/ε:=by
  have hw0:0≤ w:=by linarith
  have hw2:1≤ w^2:=by nlinarith
  have hm':(ε/4)*‖B‖ ≤ ‖zaF B (-(w • ξ).2,(w • ξ).1)‖ :=by
    rw [zAq]
    exact hm.trans (by nlinarith [norm_nonneg (zaF B (-ξ.2,ξ.1))])
  have hB0:B≠ 0:=norm_pos_iff.mp ((half_pos hb).trans_le hB)
  have hξ':‖w • ξ‖ ≤ W*C:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_left hξ hw0).trans (mul_le_mul_of_nonneg_right hwW hC)
  constructor
  · convert Zej B (w • ξ)
      (div_pos hε (by norm_num:(0:ℝ)<4)) (half_pos hb) hB hm' using 1
    field_simp
    ring
  · obtain ⟨hn,hbound⟩:=ZJb B (w • ξ)
      (div_pos hε (by norm_num:(0:ℝ)<4)) hB0 hξ' hm'
    refine ⟨hn,hbound.trans_eq ?_⟩
    field_simp
    ring
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set zbj WE Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {ι:Type*} [Fintype ι]
public def zQN (p:ι→ M) (r:ι→ ℝ) (ψ:ι→ M→ ℝ)
    (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
    (z:ℝ) (F:M→ Space) (w:zcQ (ι:=ι)→ ℝ)
    (ε b C W:ℝ):Prop:=
  ∀ G,zjf p r z F G→ ∀ i (a:{a // a∈ s i}) j q,
    q∈ tsupport (zds (p i) (ψ i) (s i) (z^6) a.val)→
    ‖zaF (zcc G (p i) q)
      (-(w (i,a.val,j) • (P i a).ξ j).2,(w (i,a.val,j) • (P i a).ξ j).1)‖⁻¹≤ 8/(ε*b)∧
    ∃ hn:w (i,a.val,j) • (P i a).ξ j≠ 0,
      ‖(zbf (w (i,a.val,j) • (P i a).ξ j) hn).symm.toContinuousLinearMap‖ ≤ 32*W*C/ε
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma Zy4 (g:SmoothMetric M)
    (p:ι→ M) (r:ι→ ℝ) (ψ:ι→ M→ ℝ)
    (hball: ∀ i,Metric.closedBall (zbd (p i)) (r i) ⊆ zeA (p i))
    (hψ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK: ∀ i,IsCompact (zbv (p i) (ψ i)))
    (hKU: ∀ i,zbv (p i) (ψ i) ⊆ Metric.ball (zbd (p i)) (r i))
    (hsquare: ∀ q,∑ i,(ψ i q)^2=1)
    (R c A b:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b):
    ∃ phaseStock:Finset zaT,∃ weightStock:Finset ℝ,
    ∃ z₀ D C ε δ W κ:ℝ,0 < z₀∧z₀≤ 1∧0 < D∧1≤ C∧
      0 < ε∧0 < δ∧0 < W∧0 < κ∧
      ∃ J:ℕ→ ℝ,(∀ j,1≤ J j)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WB (Metric.ball (zbd (p i)) (r i)) z 3 A (zaG F (p i)))→
      (∀ i y,y∈ Metric.ball (zbd (p i)) (r i)→
        ‖zaX (zaG F (p i)) y‖ ≤ R∧
        c≤ NF.gramDet (zaX (zaG F (p i)) y).1
          (zaX (zaG F (p i)) y).2∧b≤ ‖zak (zaG F (p i)) y‖)→
      ∃ (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
        (ξ:zcQ (ι:=ι)→ SM.Base) (w:zcQ (ι:=ι)→ ℝ),
        (∀ i a,P i a∈ phaseStock)∧(∀ a,w a∈ weightStock)∧
        (∑ i,((s i).card:ℝ))≤ D/z^12∧
        (∀ i,zbv (p i) (ψ i) ⊆ zcN (s i) (z^6))∧
        (∀ i a j y,y∈ zcN (s i) (z^6)→
          ‖iteratedFDeriv ℝ j (zd4 (s i) (z^6) a) y‖ ≤ J j/z^(6*j))∧
        (∀ i a,ContMDiff pM 𝓘(ℝ) ∞ (zds (p i) (ψ i) (s i) (z^6) a))∧
        (∀ q,∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) (z^6) a q)^2=1)∧
        (∀ i (a:{a // a∈ s i}) j,ξ (i,a.val,j)=(P i a).ξ j∧
          ‖(P i a).ξ j‖ ≤ C∧‖(P i a).Q j‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ G,zjf p r z F G→ ∀ i (a:{a // a∈ s i}) y H',
          y∈ tsupport (cutoff (z^6) a.val)→ ‖H'-zbP g (p i) y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX (zaG G (p i)) y).1
            (zaX (zaG G (p i)) y).2∧
          b/2≤ ‖zak (zaG G (p i)) y‖ ∧ ∀ j,
            ε/2≤ (P i a).Q j H'∧
            (ε/4)*‖zak (zaG G (p i)) y‖ ≤
              ‖zaF (zak (zaG G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (zak (zaG G (p i)) y) ((P i a).ξ j))∧
        (∀ G,zjf p r z F G→ zk5 p ψ s (z^6) κ ξ w G)∧
        zyp g p ψ s P z w∧
        zQN p r ψ s P z F w ε b C W:=by
  classical
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩:=
    zXs g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,hPstock,hwStock,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec⟩:=
    hselect z hz hzsmall F hF hFb hFm
  refine ⟨s,P,ξ,w,hPstock,hwStock,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec,?_⟩
  intro G hG i a j q hq
  have hcoord:ccV (p i) q∈ tsupport (cutoff (z^6) a.val):=
    zl4 (s i) (z^6) a.val
      (zqL (p i) (hsource i) (s i) (z^6) a.val hq)
  have hp:=hpoint G hG i a (ccV (p i) q)
    (zbP g (p i) (ccV (p i) q)) hcoord (by simpa using hδ.le)
  exact Zjg (zcc G (p i) q) ((P i a).ξ j)
    hε hb (zero_le_one.trans hC) hp.2.1 (hPB i a j).2.1
    (hw (i,a.val,j)).1 (hw (i,a.val,j)).2 (hp.2.2 j).2.1
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma Xj1 (g:SmoothMetric M)
    (p:ι→ M) (r:ι→ ℝ) (ψ:ι→ M→ ℝ)
    (hball: ∀ i,Metric.closedBall (zbd (p i)) (r i) ⊆ zeA (p i))
    (hψ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK: ∀ i,IsCompact (zbv (p i) (ψ i)))
    (hKU: ∀ i,zbv (p i) (ψ i) ⊆ Metric.ball (zbd (p i)) (r i))
    (hsquare: ∀ q,∑ i,(ψ i q)^2=1)
    (R c A b:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b):
    ∃ z₀ D C ε δ W κ:ℝ,0 < z₀∧z₀≤ 1∧0 < D∧1≤ C∧
      0 < ε∧0 < δ∧0 < W∧0 < κ∧
      ∃ J:ℕ→ ℝ,(∀ j,1≤ J j)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WB (Metric.ball (zbd (p i)) (r i)) z 3 A (zaG F (p i)))→
      (∀ i y,y∈ Metric.ball (zbd (p i)) (r i)→
        ‖zaX (zaG F (p i)) y‖ ≤ R∧
        c≤ NF.gramDet (zaX (zaG F (p i)) y).1
          (zaX (zaG F (p i)) y).2∧b≤ ‖zak (zaG F (p i)) y‖)→
      ∃ (s:ι→ Finset Index) (P: ∀ i,{a // a∈ s i}→ zaT)
        (ξ:zcQ (ι:=ι)→ SM.Base) (w:zcQ (ι:=ι)→ ℝ),
        (∑ i,((s i).card:ℝ))≤ D/z^12∧
        (∀ i,zbv (p i) (ψ i) ⊆ zcN (s i) (z^6))∧
        (∀ i a j y,y∈ zcN (s i) (z^6)→
          ‖iteratedFDeriv ℝ j (zd4 (s i) (z^6) a) y‖ ≤ J j/z^(6*j))∧
        (∀ i a,ContMDiff pM 𝓘(ℝ) ∞ (zds (p i) (ψ i) (s i) (z^6) a))∧
        (∀ q,∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) (z^6) a q)^2=1)∧
        (∀ i (a:{a // a∈ s i}) j,ξ (i,a.val,j)=(P i a).ξ j∧
          ‖(P i a).ξ j‖ ≤ C∧‖(P i a).Q j‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ G,zjf p r z F G→ ∀ i (a:{a // a∈ s i}) y H',
          y∈ tsupport (cutoff (z^6) a.val)→ ‖H'-zbP g (p i) y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX (zaG G (p i)) y).1
            (zaX (zaG G (p i)) y).2∧
          b/2≤ ‖zak (zaG G (p i)) y‖ ∧ ∀ j,
            ε/2≤ (P i a).Q j H'∧
            (ε/4)*‖zak (zaG G (p i)) y‖ ≤
              ‖zaF (zak (zaG G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (zak (zaG G (p i)) y) ((P i a).ξ j))∧
        (∀ G,zjf p r z F G→ zk5 p ψ s (z^6) κ ξ w G)∧
        zyp g p ψ s P z w∧
        zQN p r ψ s P z F w ε b C W:=by
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩:=
    Zy4 g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,_,_,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec,hden⟩:=
    hselect z hz hzsmall F hF hFb hFm
  exact ⟨s,P,ξ,w,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec,hden⟩
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SM RM WE Set
lemma Xv0 {ι:Type*} [Fintype ι]
    (P:ι→ zaT) (χ:ι→ ℝ) (hχ: ∑ a,(χ a)^2=1)
    (H:zae.Tensor):
    ∑ a,∑ i:Fin 3,((χ a)^2 * (P a).Q i H) • zdC ((P a).ξ i)=H:=by
  calc
    _= ∑ a,(χ a)^2 • H:=by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _=(χ a)^2 • ∑ i:Fin 3,(P a).Q i H • zdC ((P a).ξ i):=by
          rw [Finset.smul_sum]
          simp only [mul_smul]
        _=(χ a)^2 • H:=by rw [(P a).decomposition H]
    _=(∑ a,(χ a)^2) • H:=Finset.sum_smul.symm
    _=H:=by rw [hχ,one_smul]
lemma XIM (P:zaT) (w:Fin 3→ ℝ)
    {W ε:ℝ} (hε:0 < ε) (hW:0 < W)
    (hw: ∀ i,1≤ w i∧w i≤ W) (H:zae.Tensor) (i:Fin 3)
    (hQ:ε/2≤ P.Q i H):
    (ε/2)/W^2≤ (P.weighted w (fun j=>ne_of_gt (zero_lt_one.trans_le (hw j).1))).Q i H:=by
  have hwi:0 < w i:=zero_lt_one.trans_le (hw i).1
  have hwsq:(w i)^2≤ W^2:=pow_le_pow_left₀ hwi.le (hw i).2 2
  change (ε/2)/W^2≤ (w i)^(-2:ℤ) * P.Q i H
  rw [zpow_neg,zpow_ofNat]
  calc
    (ε/2)/W^2≤ (ε/2)/(w i)^2:=
      (div_le_div_iff₀ (sq_pos_of_pos hW) (sq_pos_of_pos hwi)).mpr
        (mul_le_mul_of_nonneg_left hwsq (half_pos hε).le)
    _≤ P.Q i H/(w i)^2:=div_le_div_of_nonneg_right hQ (sq_nonneg _)
    _=((w i)^2)⁻¹ * P.Q i H:=by rw [div_eq_mul_inv,mul_comm]
lemma Xd1 {T:Set zae.Tensor}
    (hT:IsCompact T) (hT0: ∀ H∈ T,0 < H 0)
    (hTd: ∀ H∈ T,0 < H 0*H 2-(H 1)^2)
    {K U:Set Base} (hKc:IsCompact K) (hU:IsOpen U) (hKU:K ⊆ U)
    (hconv:Convex ℝ U) (R c A b L:ℝ)
    (hc:0 < c) (hA:0≤ A) (hb:0 < b) (hL:0≤ L):
    ∃ z₀ D C W ε δ κ:ℝ,∃ J:ℕ→ ℝ,
      0 < z₀∧z₀≤ 1∧0 < D∧1≤ C∧0 < W∧0 < ε∧0 < δ∧0 < κ∧(∀ j,1≤ J j)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→
      ∀ F:RField 4,ContDiffOn ℝ ∞ F U→ WB U z 3 A F→
        (∀ p∈ U,‖zaX F p‖ ≤ R∧
          c≤ NF.gramDet (zaX F p).1 (zaX F p).2∧b≤ ‖zak F p‖)→
      ∀ H:Base→ zae.Tensor,(∀ p∈ U,H p∈ T)→
        (∀ x∈ U,∀ y∈ U,‖H y-H x‖ ≤ L*‖y-x‖)→
      ∃ (s:Finset zbj.Index) (P:{a // a∈ s}→ zaT)
        (w:{a // a∈ s} × Fin 3→ ℝ),
        (s.card:ℝ)≤ D/z^12∧IsOpen (zbj.zcN s (z^6))∧
        K ⊆ zbj.zcN s (z^6)∧zbj.zcN s (z^6) ⊆ U∧
        (∀ a i,‖(P a).ξ i‖ ≤ C∧‖(P a).Q i‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ a,ContDiffOn ℝ ∞ (zbj.zd4 s (z^6) a) (zbj.zcN s (z^6)))∧
        (∀ a j x,x∈ zbj.zcN s (z^6)→
          ‖iteratedFDeriv ℝ j (zbj.zd4 s (z^6) a) x‖ ≤ J j / z^(6*j))∧
        (∀ x∈ zbj.zcN s (z^6),∑ a∈ s,(zbj.zd4 s (z^6) a x)^2=1)∧
        (∀ a∈ s,tsupport (zbj.zd4 s (z^6) a) ⊆ U)∧
        (∀ a y G H',y∈ tsupport (zbj.zd4 s (z^6) a.val)→
          ‖zaX F y-zaX G y‖ ≤ z^4→
          ‖zd0 F y-zd0 G y‖ ≤ z^4→ ‖H'-H y‖ ≤ δ→
          c/2≤ NF.gramDet (zaX G y).1 (zaX G y).2∧
          b/2≤ ‖zak G y‖ ∧ ∀ i,ε/2≤ (P a).Q i H'∧
            (ε/4)*‖zak G y‖ ≤ ‖zaF (zak G y) (-((P a).ξ i).2,((P a).ξ i).1)‖ ∧
            Good (zak G y) ((P a).ξ i))∧
        (∀ a d y G,a≠ d→ y∈ tsupport (zbj.zd4 s (z^6) a.1.val)→
          y∈ tsupport (zbj.zd4 s (z^6) d.1.val)→
          ‖zaX F y-zaX G y‖ ≤ z^4→
          ‖zd0 F y-zd0 G y‖ ≤ z^4→
          κ*‖zak G y‖ ≤ ‖zaF (zak G y)
            (-(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).1)‖ ∧
          κ*‖zak G y‖ ≤ ‖zaF (zak G y)
            (-(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).1)‖ ∧
          Good (zak G y) (w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2)∧
          Good (zak G y) (w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2)):=by
  obtain ⟨ε,C,δ,z₁,W,κ,hε,hC,hδ,hz₁,hz₁1,hW,hκ,hphases⟩:=
    ZjP hT hT0 hTd R c A b L hc hA hb hL
  obtain ⟨z₂,D,J,hz₂,hz₂1,hD,hJ,hpart⟩:=
    zbj.zJe hKc hU hKU
  refine ⟨min z₁ z₂,D,C,W,ε,δ,κ,J,lt_min hz₁ hz₂,
    (min_le_left _ _).trans hz₁1,hD,hC,hW,hε,hδ,hκ,hJ,?_⟩
  intro z hz hzsmall F hF hFb hmetric H hH hHLip
  obtain ⟨s,hcard,hopen,hinner,houter,hsub,hsmooth,hderiv,hsquares,hsupp⟩:=
    hpart z hz (hzsmall.trans (min_le_right _ _))
  obtain ⟨P,w,hPB,hw,hpoint,hpair⟩:=hphases z hz (hzsmall.trans (min_le_left _ _))
    F U hU hconv hF hFb hmetric H hH hHLip s hsub
  refine ⟨s,P,w,hcard,hopen,hinner,houter,hPB,hw,hsmooth,hderiv,hsquares,hsupp,?_,?_⟩
  · intro a y G H' hy h1 h2 hH'
    exact hpoint a y G H' (zbj.zl4 s (z^6) a.val hy) h1 h2 hH'
  · intro a d y G had hay hdy h1 h2
    exact hpair a d y G had (zbj.zl4 s (z^6) a.1.val hay)
      (zbj.zl4 s (z^6) d.1.val hdy) h1 h2
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open Set
open SR.zav (zew displacement)
lemma ZqI {ι:Type*} [Fintype ι] [DecidableEq ι]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {φ ψ u:ι→ Base→ ℝ} {S:ι→ Set Base}
    (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    (d: ∀ l:zb4 ι,zgg F (zgv φ l) (zpi S l))
    {τ s P:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hP:0≤ P) (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (q r m:ℕ)
    (b: ∀ i,zcJ (c i) (u i) τ s q (m + r + 1 + 1))
    (g: ∀ l,zd8 (d l) τ s r m)
    (hpφ: ∀ i v,‖v‖ ≤ 1→ SR.WE.WB univ s (m + r + 1) P (zaa v (φ i))):
    let Q:ℝ:=4 * 2 ^ (m + r + 1) * ((1 + 2 ^ (m + r + 1) * P) * ∑ i,(b i).zka) ^ 2
    let B:=(∑ l,(g l).zfO) * Q
    let R:=(∑ l,(g l).zhg) * Q
    0≤ B∧0≤ R∧ ∀ δ:ℝ,0≤ δ→
      let Z:=fun i=>(c i).amplitude (u i) δ τ q
      let V:=fun p=> ∑ l,(d l).solve τ (zeD τ φ Z l) r p
      ContDiff ℝ ∞ V∧tsupport V ⊆ ⋃ i,S i∧
      SR.WE.WB univ τ m (B * δ ^ 2) V∧
      SR.WE.WB univ τ m (R * (τ / s) ^ (r + 1) * δ ^ 2)
        (fun p=>zbA F V p + zgO τ φ Z p):=by
  classical
  let Q:ℝ:=4 * 2 ^ (m + r + 1) * ((1 + 2 ^ (m + r + 1) * P) * ∑ i,(b i).zka) ^ 2
  have hQ:0≤ Q:=by dsimp [Q]; positivity
  refine ⟨mul_nonneg (Finset.sum_nonneg fun l _=>(g l).zsV) hQ,
    mul_nonneg (Finset.sum_nonneg fun l _=>(g l).zzt) hQ,?_⟩
  intro δ hδ
  dsimp only
  let Z:=fun i=>(c i).amplitude (u i) δ τ q
  have hZ (i):=(c i).zgh (b i).smoothAmplitude δ τ q
  have hbA:=ZiU c hδ hτ hs hτs hs1 hP hφ b hpφ
  have hA:=zqH hφ (fun i=>(hZ i).1) τ
  let budget:=fun l=>(g l).toznw hs hs1 (mul_nonneg hQ (sq_nonneg δ)) (hA l) (hbA l)
  obtain ⟨hsm,hsp,hsize,hres⟩:=zXg hF hφ
    (fun i=>(hZ i).1) (fun i=>(hZ i).2) d hτ hs hτs hs1 r m budget
  refine ⟨hsm,hsp,?_,?_⟩
  · have he:(∑ l,(budget l).size)=((∑ l,(g l).zfO) * Q) * δ ^ 2:=by
      simp only [budget,zd8.ZhS,← Finset.sum_mul]
      ring
    rwa [he] at hsize
  · have he:(∑ l,(budget l).residual)=
        ((∑ l,(g l).zhg) * Q) * (τ / s) ^ (r + 1) * δ ^ 2:=by
      simp only [budget,zd8.ZhR,← Finset.sum_mul]
      ring
    rwa [he] at hres
lemma zTF {ι:Type*} [Fintype ι] [DecidableEq ι]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {φ ψ u:ι→ Base→ ℝ} {S:ι→ Set Base}
    (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    (d: ∀ l:zb4 ι,zgg F (zgv φ l) (zpi S l))
    {τ s P:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hP:0≤ P) (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (q m:ℕ)
    (b: ∀ i,zcJ (c i) (u i) τ s q (m + 1 + q + 1 + 1))
    (g: ∀ l,zd8 (d l) τ s q (m + 1))
    (hpφ: ∀ i v,‖v‖ ≤ 1→ SR.WE.WB univ s (m + 1 + q + 1) P (zaa v (φ i))):
    let low:=fun i=>(b i).zaH (r:=m + 1) (by omega)
    let A:ℝ:= ∑ i,(low i).size
    let L:ℝ:= ∑ i,(low i).zhg
    let Q:ℝ:=4 * 2 ^ (m + 1 + q + 1) * ((1 + 2 ^ (m + 1 + q + 1) * P) * ∑ i,(b i).zka) ^ 2
    let B:=(∑ l,(g l).zfO) * Q
    let R:=(∑ l,(g l).zhg) * Q
    let C:=A + B
    let E:=L + R
    let T:=4 * 2 ^ m * (2 * A * B + B ^ 2)
    0≤ C∧0≤ E∧0≤ T∧ ∀ δ:ℝ,0≤ δ→ δ≤ τ→
      let Z:=fun i=>(c i).amplitude (u i) δ τ q
      let X:=zew τ φ Z
      let V:=fun p=> ∑ l,(d l).solve τ (zeD τ φ Z l) q p
      let U:=fun p=>X p + V p
      ContDiff ℝ ∞ U∧tsupport U ⊆ ⋃ i,S i∧
      SR.WE.WB univ τ m (C * (δ * τ)) U∧
      SR.WE.WB univ τ m (E * δ * (τ / s) ^ (q + 1) + T * (δ ^ 3 / τ))
        (fun p=>za7 (fun x=>F x + U x) p - za7 F p - zfC τ φ Z p):=by
  classical
  let low:=fun i=>(b i).zaH (r:=m + 1) (by omega)
  let A:ℝ:= ∑ i,(low i).size
  let L:ℝ:= ∑ i,(low i).zhg
  have hA:0≤ A:=Finset.sum_nonneg fun i _=>(low i).zxN
  have hL:0≤ L:=Finset.sum_nonneg fun i _=>(low i).zzt
  let Q:ℝ:=4 * 2 ^ (m + 1 + q + 1) * ((1 + 2 ^ (m + 1 + q + 1) * P) * ∑ i,(b i).zka) ^ 2
  let B:=(∑ l,(g l).zfO) * Q
  let R:=(∑ l,(g l).zhg) * Q
  have hh:=ZqI hF c d hτ hs hτs hs1
    hP hφ q q (m + 1) b g hpφ
  obtain ⟨hB,hR,hv⟩:=hh
  refine ⟨add_nonneg hA hB,
    add_nonneg hL hR,by positivity,?_⟩
  intro δ hδ hδτ
  dsimp only
  let Z:=fun i=>(c i).amplitude (u i) δ τ q
  let X:=zew τ φ Z
  let V:=fun p=> ∑ l,(d l).solve τ (zeD τ φ Z l) q p
  obtain ⟨hZ,hX,hXsp,hXb,hXr⟩:=zXb hF c hδ hτ hs hτs hs1 q (m + 1) low
  obtain ⟨hV,hVsp,hVb,hVr⟩:=hv δ hδ
  have hXS:ContDiffOn ℝ ∞ X univ:=hX.contDiffOn
  have hVS:ContDiffOn ℝ ∞ V univ:=hV.contDiffOn
  have hXb':SR.WE.WB univ τ (m + 1) (A * δ * τ) X:=by
    convert hXb using 1
    first | rfl | ring
  have hc:=zB9 isOpen_univ hτ hδ hδτ hA hB hXS hVS hXb' hVb
  have hXS0:=zgJ isOpen_univ hF.contDiffOn hXS
  have hVS0:=(zgJ isOpen_univ hF.contDiffOn hVS).add
    (zJE hφ (fun i=>(hZ i).1) τ).contDiffOn
  have hCS0:=(zgJ isOpen_univ hXS hVS).add
    (zlg isOpen_univ hVS)
  have hη:0≤ (τ / s) ^ (q + 1):=by positivity
  have hτ1:=hτs.trans hs1
  have hδ1:=hδτ.trans hτ1
  have hXR:SR.WE.WB univ τ m (L * δ * (τ / s) ^ (q + 1)) (zbA F X):=by
    apply (hXr.zaH (Nat.le_succ m)).mono_const
    have he:(∑ i,(low i).residual) * (δ * τ)=L * δ * (τ / s) ^ (q + 1) * τ:=by
      simp only [zcJ.ZeE,← Finset.sum_mul,L]
      ring
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hτ1
  have hVR:SR.WE.WB univ τ m (R * δ * (τ / s) ^ (q + 1))
      (fun p=>zbA F V p + zgO τ φ Z p):=by
    apply (hVr.zaH (Nat.le_succ m)).mono_const
    have hd2:δ ^ 2≤ δ:=by nlinarith
    calc
      R * (τ / s) ^ (q + 1) * δ ^ 2≤ R * (τ / s) ^ (q + 1) * δ:=
        mul_le_mul_of_nonneg_left hd2 (mul_nonneg hR hη)
      _=_:=by ring
  refine ⟨hX.add hV,?_,?_,?_⟩
  · intro p hp
    by_contra hn
    have hx:p ∉ tsupport X:=fun hh=>hn (hXsp hh)
    have hy:p ∉ tsupport V:=fun hh=>hn (hVsp hh)
    have he:(fun p=>X p + V p)=ᶠ[nhds p] fun _=>0:=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx,
        notMem_tsupport_iff_eventuallyEq.mp hy] with x hx hy
      simp [hx,hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hp
  · have hb:=(hXb.zaH (Nat.le_succ m)).add isOpen_univ.uniqueDiffOn hτ.le hXS hVS
      (hVb.zaH (Nat.le_succ m))
    apply hb.mono_const
    change A * (δ * τ) + B * δ ^ 2≤ (A + B) * (δ * τ)
    nlinarith [mul_le_mul_of_nonneg_left hδτ (mul_nonneg hB hδ)]
  · have hb:=((hXR.add isOpen_univ.uniqueDiffOn hτ.le hXS0 hVS0 hVR).add
      isOpen_univ.uniqueDiffOn hτ.le (hXS0.add hVS0) hCS0 hc)
    have he:L * δ * (τ / s) ^ (q + 1) + R * δ * (τ / s) ^ (q + 1) +
        (4:ℝ) * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ)=
        (L + R) * δ * (τ / s) ^ (q + 1) +
        4 * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ):=by ring
    norm_num only [Nat.cast_ofNat] at hb
    rw [he] at hb
    apply hb.congr
    intro p hp
    have hh:=zXf (hF.differentiable (by simp) p)
      (hV.differentiable (by simp) p) (fun i=>(hφ i).differentiable (by simp) p)
      (fun i=>(hZ i).1.differentiable (by simp) p) τ (zfC τ φ Z)
    simpa only [Z,X,V,sub_self,add_zero] using hh
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open Set
open SR.zav (zew displacement)
public def zcJ.shrink {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ t s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m) (ht:0≤ t) (htτ:t≤ τ):
    zcJ c u t s q m:=
  { b with coordinateDerivative:=fun v hv=>(b.coordinateDerivative v hv).zdg ht htτ }
public def zd8.shrink {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {τ t s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m) (ht:0≤ t) (htτ:t≤ τ):
    zd8 c t s q m:=
  { b with coordinateDerivative:=fun v hv=>(b.coordinateDerivative v hv).zdg ht htτ }
lemma zcJ.factors_eq {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u u':Base→ ℝ} {τ τ' s s':ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m) (b':zcJ c u' τ' s' q m)
    (hK:b.K=b'.K) (hC:b.C=b'.C) (hN:b.N=b'.N)
    (hJ:b.J=b'.J) (hD:b.D=b'.D) {r:ℕ} (hr:r≤ m):
    b.zka=b'.zka∧(b.zaH hr).size=(b'.zaH hr).size∧
      (b.zaH hr).zhg=(b'.zaH hr).zhg:=by
  simp only [zcJ.zka,zcJ.zaH,zcJ.size,
    zcJ.zhg,zcJ.zkX,hK,hC,hN,hJ,hD,and_self]
lemma ZqF {ι α:Type*} [Fintype ι] [DecidableEq ι]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {φ ψ:ι→ Base→ ℝ}
    {u:α→ ι→ Base→ ℝ} {S:ι→ Set Base}
    (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    (d: ∀ l:zb4 ι,zgg F (zgv φ l) (zpi S l))
    {s P:ℝ} (hs:0 < s) (hs1:s≤ 1) (hP:0≤ P)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (q m:ℕ) (a₀:α)
    (b: ∀ a i,zcJ (c i) (u a i) s s q (m + 1 + q + 1 + 1))
    (g: ∀ l,zd8 (d l) s s q (m + 1))
    (hnum: ∀ a i,(b a i).K=(b a₀ i).K∧(b a i).C=(b a₀ i).C∧
      (b a i).N=(b a₀ i).N∧(b a i).J=(b a₀ i).J∧(b a i).D=(b a₀ i).D)
    (hpφ: ∀ i v,‖v‖ ≤ 1→ SR.WE.WB univ s (m + 1 + q + 1) P (zaa v (φ i))):
    ∃ C E T:ℝ,0≤ C∧0≤ E∧0≤ T∧
      ∀ a:α,∀ τ:ℝ,0 < τ→ τ≤ s→ ∀ δ:ℝ,0≤ δ→ δ≤ τ→
      let Z:=fun i=>(c i).amplitude (u a i) δ τ q
      let X:=zew τ φ Z
      let V:=fun p=> ∑ l,(d l).solve τ (zeD τ φ Z l) q p
      let U:=fun p=>X p + V p
      ContDiff ℝ ∞ U∧tsupport U ⊆ ⋃ i,S i∧
      SR.WE.WB univ τ m (C * (δ * τ)) U∧
      SR.WE.WB univ τ m (E * δ * (τ / s) ^ (q + 1) + T * (δ ^ 3 / τ))
        (fun p=>za7 (fun x=>F x + U x) p - za7 F p - zfC τ φ Z p):=by
  classical
  let low:=fun i=>(b a₀ i).zaH (r:=m + 1) (by omega)
  let A:ℝ:= ∑ i,(low i).size
  let L:ℝ:= ∑ i,(low i).zhg
  let Q:ℝ:=4 * 2 ^ (m + 1 + q + 1) * ((1 + 2 ^ (m + 1 + q + 1) * P) * ∑ i,(b a₀ i).zka) ^ 2
  let B:=(∑ l,(g l).zfO) * Q
  let R:=(∑ l,(g l).zhg) * Q
  have hbase:=zTF hF c d hs hs le_rfl hs1 hP hφ q m (b a₀) g hpφ
  refine ⟨A + B,L + R,4 * 2 ^ m * (2 * A * B + B ^ 2),
    hbase.1,hbase.2.1,hbase.2.2.1,?_⟩
  intro a τ hτ hτs
  let bt:=fun i=>(b a i).shrink hτ.le hτs
  let gt:=fun l=>(g l).shrink hτ.le hτs
  have he (i):=(bt i).factors_eq (b a₀ i) (hnum a i).1 (hnum a i).2.1
    (hnum a i).2.2.1 (hnum a i).2.2.2.1 (hnum a i).2.2.2.2 (r:=m + 1) (by omega)
  have hh:=zTF hF c d hτ hs hτs hs1 hP hφ q m bt gt hpφ
  dsimp only at hh
  simp only [he,zd8.zfO,
    zd8.zhg,zd8.zt5] at hh
  exact hh.2.2.2
end SR.RM
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zav (zdo zca)
open SR.zdV
open Set Filter
lemma ZIW {n:ℕ} (τ:ℝ) (Z:Field n)
    {φ ψ:Base→ ℝ} {p:Base} (he:φ=ᶠ[nhds p] ψ):
    zcz τ φ Z p=zcz τ ψ Z p:=by
  ext i
  simp only [zcz,zdo,he.fderiv_eq]
lemma ZIZ {n:ℕ} {U S:Set Base} (hU:IsOpen U)
    (hSU:S ⊆ U) {φ ψ:Base→ ℝ} (he:EqOn φ ψ U)
    {Z:Field n} (hZ:tsupport Z ⊆ S) (τ:ℝ):
    zcz τ φ Z=zcz τ ψ Z:=by
  funext p
  by_cases hp:p∈ U
  · exact ZIW τ Z
      (Filter.Eventually.mono (hU.mem_nhds hp) fun z hz=>he hz)
  · have hn:p ∉ tsupport Z:=fun hz=>hp (hSU (hZ hz))
    have hz:=notMem_tsupport_iff_eventuallyEq.mp hn
    rw [zFw τ φ hz,zFw τ ψ hz]
    change zcz τ φ (fun _=>0) p=zcz τ ψ (fun _=>0) p
    rw [zFx,zFx]
lemma zeM.ZEL {F:RField 4} {φ ψ u:Base→ ℝ} {S:Set Base}
    (c:zeM F φ ψ S) (hu:ContDiffOn ℝ ∞ (zb0 ψ u) c.V)
    (δ τ:ℝ) (q:ℕ):
    zcz τ φ (c.amplitude u δ τ q)=
      zcz τ (fun p=>(c.χ p).1) (c.amplitude u δ τ q):=by
  exact ZIZ c.openU c.supportU
    (fun p hp=>(c.phase p hp).symm) (c.zgh hu δ τ q).2 τ
end SR.RM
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
namespace OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    ∀ (F:M → Space) (D r:ℝ), ContMDiff I₂ I₄ ∞ F →
     A.WB 1 2 D F → A.WB 1 2 (|r| * D) (r • F)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    (∀ (p:M) (w:M → ℝ), ContMDiff I₂ 𝓘(ℝ) ∞ w → ∀ a b : ℝ,
     zbU p a ⊆ (ccV p).target → b^2 < a^2 →
     ContMDiff I₂ 𝓘(ℝ) ∞ (zd5 p w a b)) →
    (∀ F:M → Space, ContMDiff I₂ I₄ ∞ F →
     (∀ p v, zcy F p v v ≤ (1/2:ℝ)*g.inner p v v) →
     ∃ h:SmoothMetric M, ∀ p v w, h.inner p v w = g.inner p v w - zcy F p v w) →
    (∀ F:M → Space, ContMDiff I₂ I₄ ∞ F → ∀ r:ℝ, ContMDiff I₂ I₄ ∞ (r • F)) →
    (∀ (F:M → Space) (D r:ℝ), ContMDiff I₂ I₄ ∞ F →
     A.WB 1 2 D F → A.WB 1 2 (|r| * D) (r • F)) →
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hp h M _ _ _ _ _ _ g A p2 p3 p4 => h M g A p2 p3 p4 (hp M g A)

end OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
