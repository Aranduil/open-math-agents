import OMAReductions.R_arxiv_2603_15098_R2
/-
根据 OpenAI 的 openai/math (0364b3e06d1c3b91010358658966a9ae79491f15) 中
OAI/Analysis/CircleDomains 的证明移植，合并模块，重新组织引理并适配 v4.33.1。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section Work
open Set Function Filter MeasureTheory
open scoped Topology
namespace OMA.S_arxiv_2603_15098
section J
open Classical
open scoped OnePoint
lemma IsConformalOn.mono {f:Sphere->Sphere} {U V:Set Sphere}
  (hf:IsConformalOn f U) (hVU:V⊆U):IsConformalOn f V:=
 fun p hp=>hf p (hVU hp)
end J
namespace LengthArea
section J
open Classical Bornology
open scoped OnePoint
lemma Zp {ι:Type} {r s:ι->ℝ}
  (hr:Summable (fun j=>r j ^ 2)) (hs:Summable (fun j=> s j ^ 2)) :
  Summable (fun j=>r j*s j):=by
 apply (hr.add hs).of_norm_bounded
 intro j
 rw [Real.norm_eq_abs,abs_mul]
 nlinarith [sq_nonneg (|r j| - |s j|),sq_abs (r j),sq_abs (s j),
  sq_nonneg (r j),sq_nonneg (s j)]
end J
end LengthArea
section J
open scoped OnePoint
lemma bgc:Function.Involutive sphereInv:=by
 intro p
 cases p using OnePoint.rec with
 | infty=> simp [sphereInv]
 | coe z =>
  by_cases hz:z=0
  ·subst z
   simp [sphereInv]
  ·simp [sphereInv,hz,inv_ne_zero hz]
@[simp] lemma apk (p:Sphere):sphereInv (sphereInv p)=p:=
 bgc p
lemma PM (p:Sphere) (z:ℂ) :
  chart p (chartSymm p z)=z:=by
 by_cases hp:p = ∞
 ·simp [chart,chartSymm,hp,finiteCoord]
 ·simp [chart,chartSymm,hp,finiteCoord]
lemma WB (p:Sphere):IsConformalAt id p:=by
 refine ⟨continuousAt_id,1,one_ne_zero,?_⟩
 convert (postTransparency:=.instances) hasDerivAt_id (chart p p) using 1
 funext z
 exact PM p z
end J
end S_arxiv_2603_15098
namespace CannonMobius
section J
open Topology
open scoped OnePoint
open OMA.S_arxiv_2603_15098 (Sphere sphereInv finiteCoord)
@[simp] lemma ajm:sphereInv ∞=((0:ℂ):Sphere):=rfl
@[simp] lemma inv_zero:sphereInv ((0:ℂ):Sphere)=∞:=by simp [sphereInv]
lemma Dt {z:ℂ} (hz:z≠0):sphereInv (z:Sphere)=(z⁻¹:ℂ):=by simp [sphereInv,hz]
lemma inv_involutive:Function.Involutive sphereInv:=by
 intro p
 induction p using OnePoint.rec with
 | infty=> simp
 | coe z =>
  by_cases hz:z=0
  ·simp [hz]
  ·rw [Dt hz,Dt (inv_ne_zero hz),inv_inv]
set_option maxHeartbeats 480000 in
lemma continuous_inv:Continuous sphereInv:=by
 rw [OnePoint.continuous_iff]
 constructor
 ·have ht:Tendsto (fun z:ℂ=>((z⁻¹:ℂ):Sphere)) (coclosedCompact ℂ)
    (𝓝 ((0:ℂ):Sphere)):=by
   apply OnePoint.continuous_coe.continuousAt.tendsto.comp
   simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
    (tendsto_inv₀_cobounded:Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝 (0:ℂ)))
  apply ht.congr'
  have hn: ∀ᶠ z:ℂ in coclosedCompact ℂ,z≠0:=by
   rw [coclosedCompact_eq_cocompact]
   exact isCompact_singleton.compl_mem_cocompact
  filter_upwards [hn] with z hz
  exact (Dt hz).symm
 ·apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz:z=0
  ·subst z
   have ht:Tendsto (fun z:ℂ=>((z⁻¹:ℂ):Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞):=by
    apply OnePoint.tendsto_coe_infty.comp
    simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
     (tendsto_inv₀_nhdsNE_zero:Tendsto Inv.inv (𝓝[≠] (0:ℂ)) (Bornology.cobounded ℂ))
   have aNr:Tendsto (fun z:ℂ=> sphereInv (z:Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞):=ht.congr'
    (Filter.Eventually.mono self_mem_nhdsWithin (fun z hz=>(Dt hz).symm))
   have hw:ContinuousWithinAt (fun z:ℂ=> sphereInv (z:Sphere)) (univ \ {0}) 0:=by
    simpa only [ContinuousWithinAt,compl_eq_univ_sdiff,inv_zero] using aNr
   exact (continuousWithinAt_univ _ _).mp (continuousWithinAt_sdiff_self.mp hw)
  ·apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr_of_eventuallyEq
   filter_upwards [eventually_ne_nhds hz] with w hw
   exact Dt hw
@[simp] lemma axy (z:ℂ):finiteCoord (z:Sphere)=z:=rfl
@[simp] lemma bjW:finiteCoord ∞=0:=rfl
lemma od {p:Sphere} (hp:p ≠ ∞):(finiteCoord p:Sphere)=p:=by
 induction p using OnePoint.rec with
 | infty=>exact (hp rfl).elim
 | coe z=>rfl
@[simp] lemma axz (z:ℂ):finiteCoord (sphereInv (z:Sphere))=z⁻¹:=by
 by_cases hz:z=0
 ·simp [hz]
 ·rw [Dt hz,axy]
end J
end CannonMobius
namespace S_arxiv_2603_15098
section J
open Classical
open scoped OnePoint Classical
lemma atN (p:Sphere) :
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let gQ (p:Sphere):Sphere ≃ₜ Sphere:=
  if p=OnePoint.infty then inversion else Homeomorph.refl _
 Function.Involutive (gQ p):=by
 intro inversion gQ
 by_cases hp:p = ∞
 ·unfold gQ;rw [if_pos hp]
  change Function.Involutive OMA.S_arxiv_2603_15098.sphereInv
  exact CannonMobius.inv_involutive
 ·simp only [gQ,if_neg hp,Homeomorph.refl_apply]
  exact fun _=>rfl
lemma PN (p q:Sphere) :
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let gQ (p:Sphere):Sphere ≃ₜ Sphere:=
  if p=OnePoint.infty then inversion else Homeomorph.refl _
 chart p q=OMA.S_arxiv_2603_15098.finiteCoord (gQ p q):=by
 intro inversion gQ
 unfold chart gQ
 split_ifs <;> rfl
lemma xd (p:Sphere) (z:ℂ) :
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let gQ (p:Sphere):Sphere ≃ₜ Sphere:=
  if p=OnePoint.infty then inversion else Homeomorph.refl _
 chartSymm p z=gQ p (z:Sphere):=by
 intro inversion gQ
 unfold chartSymm gQ
 split_ifs <;> rfl
lemma Kc (p:Sphere) :
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let gQ (p:Sphere):Sphere ≃ₜ Sphere:=
  if p=OnePoint.infty then inversion else Homeomorph.refl _
 gQ p p ≠ ∞:=by
 intro inversion gQ
 by_cases hp:p = ∞
 ·subst p
  unfold gQ;rw [if_pos rfl]
  change OMA.S_arxiv_2603_15098.sphereInv ∞ ≠ ∞
  exact OnePoint.coe_ne_infty 0
 ·unfold gQ;rw [if_neg hp]
  exact hp
lemma aa2 (p q:Sphere) :
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let gQ (p:Sphere):Sphere ≃ₜ Sphere:=
  if p=OnePoint.infty then inversion else Homeomorph.refl _
 ∀ (hq:gQ p q ≠ ∞),chartSymm p (chart p q)=q:=by
 intro inversion gQ hq
 have PN: ∀ (p q:Sphere),chart p q=OMA.S_arxiv_2603_15098.finiteCoord (gQ p q):=@PN
 have xd: ∀ (p:Sphere) (z:ℂ),chartSymm p z=gQ p (z:Sphere):=@xd
 rw [xd,PN,CannonMobius.od hq]
 exact atN p q
end J
section J
open Classical
open scoped OnePoint
lemma mA (p:Sphere):chartSymm p (chart p p)=p:=
 aa2 p p (Kc p)
end J
section J
open Classical
open scoped OnePoint Classical
lemma zo (p:Sphere) :
 Continuous (chartSymm p):=by
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let gQ (p:Sphere):Sphere ≃ₜ Sphere:=
  if p=OnePoint.infty then inversion else Homeomorph.refl _
 have heq:chartSymm p=fun z:ℂ=>gQ p (z:Sphere):=
  funext (xd p)
 rw [heq]
 exact (gQ p).continuous.comp OnePoint.continuous_coe
lemma Cg (p:Sphere) :
 ∀ᶠ q in 𝓝 p,chartSymm p (chart p q)=q:=by
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let gQ (p:Sphere):Sphere ≃ₜ Sphere:=
  if p=OnePoint.infty then inversion else Homeomorph.refl _
 have hn: ∀ᶠ q in 𝓝 p,gQ p q ≠ ∞:=
  ((gQ p).continuous.continuousAt).eventually
   (isOpen_compl_singleton.mem_nhds (Kc p))
 exact hn.mono (fun q hq=>aa2 p q hq)
end J
section J
open Classical
open scoped OnePoint
lemma IsConformalAt.comp {f g:Sphere->Sphere} {p:Sphere}
  (hg:IsConformalAt g (f p)) (hf:IsConformalAt f p):IsConformalAt (g∘f) p:=by
 obtain ⟨hfc,df,hdf,aOL⟩:=hf
 obtain ⟨hgc,dg,hdg,aPl⟩:=hg
 refine ⟨hgc.comp hfc,dg*df,mul_ne_zero hdg hdf,?_⟩
 have hx:chart (f p) (f (chartSymm p (chart p p)))=chart (f p) (f p):=by
  rw [mA]
 have aPm:HasDerivAt
   (fun z=>chart (g (f p)) (g (chartSymm (f p) z))) dg
   (chart (f p) (f (chartSymm p (chart p p)))):=hx.symm ▸ aPl
 have hd:=aPm.comp (chart p p) aOL
 have dZ:Tendsto (fun z=>f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)):=by
  have Tp:ContinuousAt f (chartSymm p (chart p p)):=by
   rw [mA]
   exact hfc
  have hc:=Tp.comp (zo p).continuousAt
  simpa only [Function.comp_def,mA] using hc.tendsto
 have he:=dZ.eventually (Cg (f p))
 apply hd.congr_of_eventuallyEq
 filter_upwards [he] with z hz
 change chart (g (f p)) (g (f (chartSymm p z))) =
  chart (g (f p)) (g (chartSymm (f p) (chart (f p) (f (chartSymm p z)))))
 rw [hz]
lemma IsConformalOn.comp {f g:Sphere->Sphere} {U V:Set Sphere}
  (hg:IsConformalOn g V) (hf:IsConformalOn f U) (hUV:MapsTo f U V) :
  IsConformalOn (g∘f) U:=
 fun p hp=>(hg (f p) (hUV hp)).comp (hf p hp)
lemma IsConformalEquivalence.bijOn
  {f:Sphere->Sphere} {U V:Set Sphere} (hf:IsConformalEquivalence f U V) :
  BijOn f U V:=by
 obtain ⟨_,bn,g,_,aPu,cr,cS⟩:=hf
 refine ⟨bn,?_,?_⟩
 ·intro x hx y hy hxy
  calc
   x=g (f x):=(cr x hx).symm
   _=g (f y):=congrArg g hxy
   _=y:=cr y hy
 ·intro y hy
  exact ⟨g y,aPu hy,cS y hy⟩
end J
namespace al
lemma aMu {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u χ:E->ℝ} {P:ℝ->ℝ} {x:E} {du dχ:E →L[ℝ] ℝ} {p:ℝ} (hu:HasFDerivAt u du x) (hχ:HasFDerivAt χ dχ x) (hP:HasDerivAt P p (u x)) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 HasFDerivAt (kH u χ P)
   ((1 - χ x+χ x*p) • du+(P (u x) - u x) • dχ) x:=by
 intro kH
 have hd:=hu.add (hχ.mul ((hP.comp_hasFDerivAt x hu).sub hu))
 convert (postTransparency:=.instances) hd using 1
 ·rfl
 ·ext v
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,Pi.sub_apply,
   Function.comp_apply]
  ring
lemma ayk {X:Type} {u χ:X->ℝ} {P:ℝ->ℝ} {x:X} (hχ:χ x=0) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 kH u χ P x=u x:=by
 intro kH
 simp [kH,hχ]
lemma KJ {X:Type} {u χ:X->ℝ} {P:ℝ->ℝ} {x:X} (hχ:χ x=1) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 kH u χ P x=P (u x):=by
 intro kH
 simp [kH,hχ]
section J
open scoped Manifold ContDiff
lemma awC {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U:Set E} {f χ:E->ℝ} {n:ℕ∞} (hU:IsOpen U)
  (hf:ContDiffOn ℝ n f U) (hχ:ContDiff ℝ n χ)
  (hzero: ∀ᶠ x in 𝓝ˢ Uᶜ,χ x=0) (c:ℝ) :
  ContDiff ℝ n (fun x=>c+χ x*(f x - c)):=by
 apply contDiff_iff_contDiffAt.mpr
 intro x
 by_cases hx:x∈U
 ·exact contDiffAt_const.add
   (hχ.contDiffAt.mul ((hf.contDiffAt (hU.mem_nhds hx)).sub contDiffAt_const))
 ·have heq:(fun y=>c+χ y*(f y - c))=ᶠ[𝓝 x] (fun _=>c):=by
   filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hx)] with y hy
   simp [hy]
  exact contDiffAt_const.congr_of_eventuallyEq heq
lemma Cr {E:Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U A:Set E} (hU:IsOpen U) (hA:IsClosed A) (hAU:A⊆U)
  {f:E->ℝ} (hf:ContDiffOn ℝ ∞ f U) (c:ℝ) :
  ∃ F:E->ℝ,ContDiff ℝ ∞ F∧F=ᶠ[𝓝ˢ A] f ∧ ∀ x∉U,F x=c:=by
 have hd:Disjoint Uᶜ A:=Set.disjoint_left.mpr (fun x hx hxa=>hx (hAU hxa))
 obtain ⟨χ,hzero,bK,_⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
  (𝓘(ℝ,E)) hU.isClosed_compl hA hd (n:=(⊤: ℕ∞))
 have hχ:ContDiff ℝ ∞ (χ:E->ℝ):=contMDiff_iff_contDiff.mp χ.contMDiff
 refine ⟨fun x=>c+χ x*(f x - c),awC hU hf hχ hzero c,?_,?_⟩
 ·filter_upwards [bK] with x hx
  simp [hx]
 ·intro x hx
  change c+χ x*(f x - c)=c
  rw [hzero.self_of_nhdsSet x hx]
  ring
end J
end al
section J
open scoped Manifold ContDiff
lemma K4 {A O:Set ℂ}
  (hA:IsCompact A) (hO:IsOpen O) (hAO:A⊆O) :
  ∃ f:ℂ->ℝ,ContDiff ℝ ∞ f∧HasCompactSupport f ∧
   tsupport f⊆O∧(∀ z,f z∈Icc 0 1) ∧
   ∀ᶠ z in 𝓝ˢ A,f z=1:=by
 obtain ⟨V,hV,hAV,hVO,hVc⟩:=
  exists_open_between_and_isCompact_closure hA hO hAO
 have av:Disjoint Vᶜ A:=
  Set.disjoint_left.mpr (fun z hz hzA=>hz (hAV hzA))
 obtain ⟨f,hzero,bK,eo⟩:=
  exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ,ℂ))
   hV.isClosed_compl hA.isClosed av (n:=(⊤: ℕ∞))
 have gJ:Function.support (f:ℂ->ℝ)⊆V:=by
  intro z hz
  by_contra hzV
  exact hz (hzero.self_of_nhdsSet z hzV)
 have ahN:tsupport (f:ℂ->ℝ)⊆closure V:=closure_mono gJ
 refine ⟨f,contMDiff_iff_contDiff.mp f.contMDiff,?_,ahN.trans hVO,eo,bK⟩
 exact hVc.of_isClosed_subset isClosed_closure ahN
lemma aev :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 ∀ (aD:bt) {f:ℂ->ℝ} (hf:ContDiff ℝ ∞ f) (cH:HasCompactSupport f) {a b:ℝ} (hab:a<b),∃ t∈Ioo a b,fb f t:=by
 intro fb bt aD f hf cH a b hab
 have dK:=aD f hf cH
 have lT:0<volume (Ioo a b \ (f '' {z | fderiv ℝ f z=0})):=by
  rw [measure_sdiff_null dK,Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
 obtain ⟨t,ht,aTJ⟩:=nonempty_of_measure_ne_zero lT.ne'
 refine ⟨t,ht,?_⟩
 intro z hz qV
 exact aTJ ⟨z,qV,hz⟩
lemma abx {f:ℂ->ℝ} {t:ℝ} (ht:0<t) :
  closure {z | t<f z}⊆tsupport f:=by
 apply closure_mono
 intro z hz
 exact ne_of_gt (ht.trans hz)
lemma ajB {f:ℂ->ℝ} (hf:Continuous f)
  (cH:HasCompactSupport f) {t:ℝ} (ht:t≠0) :
  IsCompact {z | f z=t}:=by
 apply cH.of_isClosed_subset (isClosed_eq hf continuous_const)
 intro z hz
 apply subset_tsupport
 change f z≠0
 rwa [hz]
lemma aF5 :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 ∀ (aD:bt) {A O:Set ℂ} (hA:IsCompact A) (hO:IsOpen O) (hAO:A⊆O),∃ (f:ℂ->ℝ) (t:ℝ),ContDiff ℝ ∞ f∧HasCompactSupport f ∧
   tsupport f⊆O∧(∀ z,f z∈Icc 0 1)∧t∈Ioo 0 1 ∧
   IsOpen {z | t<f z}∧A⊆{z | t<f z} ∧
   IsCompact (closure {z | t<f z})∧closure {z | t<f z}⊆O ∧
   IsCompact {z | f z=t}∧fb f t ∧
   frontier {z | t<f z}⊆{z | f z=t}:=by
 intro fb bt aD A O hA hO hAO
 obtain ⟨f,hf,cH,gJ,eo,bK⟩:=K4 hA hO hAO
 obtain ⟨t,ht,iL⟩:=aev aD hf cH zero_lt_one
 have na:=abx (f:=f) ht.1
 refine ⟨f,t,hf,cH,gJ,eo,ht,isOpen_lt continuous_const hf.continuous,
  ?_,cH.of_isClosed_subset isClosed_closure na,na.trans gJ,
  ajB hf.continuous cH ht.1.ne',iL,?_⟩
 ·intro z hz
  change t<f z
  rw [bK.self_of_nhdsSet z hz]
  exact ht.2
 ·intro z hz
  exact (frontier_lt_subset_eq continuous_const hf.continuous hz).symm
set_option maxHeartbeats 480000 in
lemma aeu :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 ∀ (aD:bt) {A F V:Set ℂ} (hA:IsCompact A) (hAF:A⊆F) (hFA:IsClosed (F \ A)) (hV:IsOpen V) (hAV:A⊆V),∃ (f:ℂ->ℝ) (t:ℝ),ContDiff ℝ ∞ f∧t∈Ioo 0 1 ∧
   IsOpen {z | t<f z}∧A⊆{z | t<f z} ∧
   IsCompact (closure {z | t<f z})∧closure {z | t<f z}⊆V ∧
   closure {z | t<f z}∩F=A∧IsCompact {z | f z=t} ∧
   fb f t∧Disjoint {z | f z=t} F ∧
   Disjoint (frontier {z | t<f z}) F:=by
 intro fb bt aD A F V hA hAF hFA hV hAV
 let O:Set ℂ:=V∩(F \ A)ᶜ
 have hO:IsOpen O:=hV.inter hFA.isOpen_compl
 have hAO:A⊆O:=fun z hz=>⟨hAV hz,fun aI=>aI.2 hz⟩
 obtain ⟨f,t,hf,_,gJ,_,ht,eU,hAU,cH,Gp,
  a9,iL,a5⟩:=aF5 aD hA hO hAO
 have SR:closure {z | t<f z}∩F=A:=by
  apply Set.Subset.antisymm
  ·intro z hz
   have hnot:z∉F \ A:=(Gp hz.1).2
   by_contra hzA
   exact hnot ⟨hz.2,hzA⟩
  ·intro z hz
   exact ⟨subset_closure (hAU hz),hAF hz⟩
 have av:Disjoint {z | f z=t} F:=by
  apply Set.disjoint_left.mpr
  intro z hz hzF
  have Vh:z∈tsupport f:=subset_tsupport f (by
   change f z≠0
   rw [hz]
   exact ht.1.ne')
  have hzA:z∈A:=by
   by_contra hnot
   exact (gJ Vh).2 ⟨hzF,hnot⟩
  have:=hAU hzA
  change t<f z at this
  rw [hz] at this
  exact lt_irrefl _ this
 exact ⟨f,t,hf,ht,eU,hAU,cH,fun z hz=>(Gp hz).1,
  SR,a9,iL,av,av.mono_left a5⟩
end J
lemma qH (L:ℂ →L[ℝ] ℝ) (z:ℂ) :
  L z=z.re*L 1+z.im*L Complex.I:=by
 have hz:z=z.re • (1:ℂ)+z.im • Complex.I:=by
  apply Complex.ext <;> simp [Complex.real_smul]
 calc
  L z=L (z.re • (1:ℂ)+z.im • Complex.I):=congrArg L hz
  _=_:=by simp only [map_add,map_smul,smul_eq_mul]
lemma abW (L:ℂ →L[ℝ] ℝ) :
  ‖(L 1:ℂ)+(L Complex.I:ℂ)*Complex.I‖ ≤ ‖L‖:=by
 let z:ℂ:=(L 1:ℂ)+(L Complex.I:ℂ)*Complex.I
 have ah7:z.re=L 1:=by simp [z]
 have ah5:z.im=L Complex.I:=by simp [z]
 have bu: ‖z‖ ^ 2=(L 1) ^ 2+(L Complex.I) ^ 2:=by
  rw [Complex.sq_norm,Complex.normSq_apply,ah7,ah5]
  ring
 have fL:L z = ‖z‖ ^ 2:=by
  rw [qH,ah7,ah5,bu]
  ring
 have hle:=L.le_opNorm z
 rw [fL,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hle
 by_cases hz: ‖z‖ = 0
 ·change ‖z‖ ≤ ‖L‖
  rw [hz]
  exact norm_nonneg _
 ·have bkI:0 < ‖z‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  change ‖z‖ ≤ ‖L‖
  nlinarith
lemma avS (A B:ℂ →L[ℝ] ℝ) :
  |A 1*B Complex.I - A Complex.I*B 1| ≤ ‖A‖ * ‖B‖:=by
 let z:ℂ:=(B 1:ℂ)+(B Complex.I:ℂ)*Complex.I
 let w:ℂ:=-Complex.I*z
 have aUH:w.re=B Complex.I:=by simp [w,z]
 have aUy:w.im = -B 1:=by simp [w,z]
 have fL:A w=A 1*B Complex.I - A Complex.I*B 1:=by
  rw [qH,aUH,aUy]
  ring
 have aUD: ‖w‖ = ‖z‖:=by simp only [w,norm_mul,norm_neg,Complex.norm_I,one_mul]
 calc
  _ = ‖A w‖:=by rw [fL,Real.norm_eq_abs]
  _ ≤ ‖A‖ * ‖w‖:=A.le_opNorm w
  _ = ‖A‖ * ‖z‖:=by rw [aUD]
  _ ≤ ‖A‖ * ‖B‖:=mul_le_mul_of_nonneg_left
   (abW B) (norm_nonneg _)
section J
open scoped ContDiff NNReal
lemma abZ {f:ℂ->ℝ} (hf:ContDiff ℝ ∞ f) :
 let vj (f:ℂ->ℝ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1:ℂ)+(fderiv ℝ f z Complex.I:ℂ)*Complex.I
 ContDiff ℝ ∞ (vj f):=by
 intro vj
 have hd:=hf.fderiv_right (m:=(⊤: ℕ∞)) (by simp)
 exact (Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).add
  ((Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).mul contDiff_const)
lemma abY {f:ℂ->ℝ} {z:ℂ} (hz:fderiv ℝ f z≠0) :
 let vj (f:ℂ->ℝ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1:ℂ)+(fderiv ℝ f z Complex.I:ℂ)*Complex.I
 0<fderiv ℝ f z (vj f z):=by
 intro vj
 have he:fderiv ℝ f z (vj f z) =
   (fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2:=by
  rw [qH]
  simp only [vj,Complex.add_re,Complex.add_im,Complex.ofReal_re,
   Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring
 rw [he]
 have hn:fderiv ℝ f z 1≠0∨fderiv ℝ f z Complex.I≠0:=by
  by_contra! hc
  apply hz
  ext v
  rw [qH,hc.1,hc.2]
  simp
 rcases hn with hn | hn <;> nlinarith [sq_pos_of_ne_zero hn,
  sq_nonneg (fderiv ℝ f z 1),sq_nonneg (fderiv ℝ f z Complex.I)]
lemma aBz {f:ℂ->ℝ} (hf:ContDiff ℝ ∞ f) {K:Set ℂ} (hK:IsCompact K) (iL: ∀ z∈K,fderiv ℝ f z≠0) :
 ∃ (V:ℂ->ℂ) (L:ℝ≥0),ContDiff ℝ ∞ V∧HasCompactSupport V ∧
   LipschitzWith L V ∧ ∀ z∈K,0<fderiv ℝ f z (V z):=by
 let vj (f:ℂ->ℝ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1:ℂ)+(fderiv ℝ f z Complex.I:ℂ)*Complex.I
 obtain ⟨χ,hχ,hc,_,_,bK⟩:=
  K4 hK isOpen_univ (subset_univ _)
 let V:ℂ->ℂ:=fun z=>χ z • vj f z
 have hs:ContDiff ℝ ∞ V:=hχ.smul (abZ hf)
 have hVc:HasCompactSupport V:=hc.smul_right
 obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hVc hs (by simp)
 refine ⟨V,L,hs,hVc,hL,?_⟩
 intro z hz
 have V2:=bK.self_of_nhdsSet z hz
 simpa only [V,V2,one_smul] using abY (iL z hz)
lemma avW (f:ℂ->ℝ) (z:ℂ) :
 let vj (f:ℂ->ℝ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1:ℂ)+(fderiv ℝ f z Complex.I:ℂ)*Complex.I
 (fderiv ℝ f z) (Complex.I*vj f z)=0:=by
 intro vj
 rw [qH]
 simp only [vj,Complex.mul_re,Complex.mul_im,Complex.add_re,
  Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
 ring
lemma avV {f:ℂ->ℝ} {z:ℂ} (hz:fderiv ℝ f z≠0) :
 let vj (f:ℂ->ℝ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1:ℂ)+(fderiv ℝ f z Complex.I:ℂ)*Complex.I
 vj f z≠0:=by
 intro vj
 have abY: ∀ {f:ℂ->ℝ} {z:ℂ} (hz:fderiv ℝ f z≠0),0<fderiv ℝ f z (vj f z):=@abY
 intro h
 have hp:=abY hz
 rw [h,map_zero] at hp
 exact (lt_irrefl 0) hp
lemma adM {f:ℂ->ℝ} (hf:ContDiff ℝ ∞ f) {K:Set ℂ} (hK:IsCompact K) (iL: ∀ z∈K,fderiv ℝ f z≠0) :
 ∃ (V:ℂ->ℂ) (L:ℝ≥0),ContDiff ℝ ∞ V∧HasCompactSupport V ∧
   LipschitzWith L V∧(∀ z,(fderiv ℝ f z) (V z)=0) ∧
   (∀ z∈K,V z≠0):=by
 let vj (f:ℂ->ℝ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1:ℂ)+(fderiv ℝ f z Complex.I:ℂ)*Complex.I
 have abZ: ∀ {f:ℂ->ℝ} (hf:ContDiff ℝ ∞ f),ContDiff ℝ ∞ (vj f):=@abZ
 have avW: ∀ (f:ℂ->ℝ) (z:ℂ),(fderiv ℝ f z) (Complex.I*vj f z)=0:=@avW
 have avV: ∀ {f:ℂ->ℝ} {z:ℂ} (hz:fderiv ℝ f z≠0),vj f z≠0:=@avV
 obtain ⟨χ,hχ,hc,_,_,bK⟩:=
  K4 hK isOpen_univ (subset_univ _)
 let V:ℂ->ℂ:=fun z=>χ z • (Complex.I*vj f z)
 have hs:ContDiff ℝ ∞ V:=hχ.smul (contDiff_const.mul (abZ hf))
 have hVc:HasCompactSupport V:=hc.smul_right
 obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hVc hs (by simp)
 refine ⟨V,L,hs,hVc,hL,?_,?_⟩
 ·intro z
  simp only [V,map_smul,avW,smul_zero]
 ·intro z hz
  have V2:=bK.self_of_nhdsSet z hz
  simp only [V,V2,one_smul]
  exact mul_ne_zero Complex.I_ne_zero (avV (iL z hz))
lemma ai6 {f:ℂ->ℝ} (hf:ContDiff ℝ ∞ f)
  {V:ℂ->ℂ} (aTx: ∀ z,(fderiv ℝ f z) (V z)=0)
  {γ:ℝ->ℂ} (hγ: ∀ t,HasDerivAt γ (V (γ t)) t) (s t:ℝ) :
  f (γ s)=f (γ t):=by
 have hd (t:ℝ):HasDerivAt (f∘γ) 0 t:=by
  have h:=(hf.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  simpa only [aTx] using h
 exact is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt)
  (fun t=>(hd t).deriv) s t
end J
section J
open Metric
open scoped ContDiff Manifold NNReal
set_option maxHeartbeats 480000 in
lemma abU {V:ℂ->ℂ}
  (hV:ContDiff ℝ ∞ V) (hc:HasCompactSupport V) (x:ℂ) :
  ∃ γ:ℝ->ℂ,γ 0=x ∧ ∀ t,HasDerivAt γ (V (γ t)) t:=by
 obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hc hV (by simp)
 obtain ⟨C,hC⟩:=hc.exists_bound_of_continuous hV.continuous
 let M:ℝ≥0:=⟨max C 0,le_max_right _ _⟩
 have hM (z:ℂ): ‖V z‖ ≤ M:=(hC z).trans (le_max_left _ _)
 have cd (z:ℂ): ∃ γ:ℝ->ℂ,γ 0=z ∧
   ∀ t∈Ioo (-1:ℝ) 1,HasDerivAt γ (V (γ t)) t:=by
  let t₀:Icc (-1:ℝ) 1:=⟨0,by norm_num⟩
  have hp:IsPicardLindelof (fun _:ℝ=>V) t₀ z (M+1) 0 M L:=by
   refine ⟨fun _ _=>hL.lipschitzOnWith,fun _ _=>continuousOn_const,
    fun _ _ w _=>hM w,?_⟩
   simp only [t₀,NNReal.coe_add,NNReal.coe_one,NNReal.coe_zero,sub_zero,zero_sub,
    neg_neg,max_self]
   simp
  obtain ⟨γ,pn,hγ⟩:=hp.exists_eq_forall_mem_Icc_hasDerivWithinAt
   (mem_closedBall_self (show (0:ℝ)≤(0:ℝ≥0) from le_rfl))
  refine ⟨γ,pn,?_⟩
  intro t ht
  exact (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
 have hv:ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ)).tangent 1
   (fun z:ℂ=>(⟨z,V z⟩:TangentBundle (𝓘(ℝ,ℂ)) ℂ)):=by
  intro z
  apply (Bundle.contMDiffAt_section (IB:=𝓘(ℝ,ℂ))
   (E:=TangentSpace (𝓘(ℝ,ℂ))) (s:=fun z:ℂ=>V z) z).mpr
  convert (postTransparency:=.instances) ((hV.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).contMDiff).contMDiffAt using 1
  simp [mfld_simps]
 obtain ⟨γ,pn,hγ⟩:=exists_isMIntegralCurve_of_isMIntegralCurveOn hv
  (show (0:ℝ)<1 by norm_num) (fun z=>by
   obtain ⟨γ,pn,hγ⟩:=cd z
   refine ⟨γ,pn,?_⟩
   intro t ht
   exact (hasMFDerivAt_iff_hasFDerivAt.mpr (hγ t ht).hasFDerivAt).hasMFDerivWithinAt) x
 refine ⟨γ,pn,?_⟩
 intro t
 exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp (hγ t))
end J
section J
open scoped ContDiff NNReal
lemma ape {V:ℂ->ℂ} (hV:ContDiff ℝ ∞ V)
  {γ:ℝ->ℂ} (hγ: ∀ t,HasDerivAt γ (V (γ t)) t):ContDiff ℝ ∞ γ:=by
 have hd:Differentiable ℝ γ:=fun t=>(hγ t).differentiableAt
 have he:deriv γ=V∘γ:=funext fun t=>(hγ t).deriv
 apply contDiff_infty.mpr
 intro n
 induction n with
 | zero=>exact contDiff_zero.mpr hd.continuous
 | succ n ih =>
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
  refine ⟨hd,by simp,?_⟩
  rw [he]
  exact (contDiff_infty.mp hV n).comp ih
end J
section J
open scoped Manifold ContDiff
lemma afa {L:ℂ →L[ℝ] ℝ} (hL:L≠0) :
  Module.finrank ℝ L.ker=1:=by
 have kM:(L:ℂ →ₗ[ℝ] ℝ)≠0:=by
  intro h
  apply hL
  ext z
  exact congrArg (fun T:ℂ →ₗ[ℝ] ℝ=>T z) h
 have h:=Module.Dual.finrank_ker_add_one_of_ne_zero kM
 rw [Complex.finrank_real_complex] at h
 change Module.finrank ℝ L.ker+1=2 at h
 omega
set_option maxHeartbeats 480000 in
lemma zE {f:ℂ->ℝ}
  (hf:ContDiff ℝ ∞ f) {z:ℂ} (hz:fderiv ℝ f z≠0) :
  ∃ e:OpenPartialHomeomorph ℂ (ℝ × ℝ),z∈e.source ∧
   (∀ w,(e w).1=f w)∧ContDiff ℝ ∞ e ∧
   ContDiffOn ℝ ∞ e.symm e.target:=by
 let L:=fderiv ℝ f z
 have hL:L≠0:=hz
 have kM:(L:ℂ →ₗ[ℝ] ℝ)≠0:=by
  intro h
  apply hL
  ext w
  exact congrArg (fun T:ℂ →ₗ[ℝ] ℝ=>T w) h
 have ar:L.range = ⊤:=Module.Dual.range_eq_top_of_ne_zero kM
 have hd:HasStrictFDerivAt f L z:=hf.contDiffAt.hasStrictFDerivAt (by simp)
 let p:=hd.implicitFunctionDataOfComplemented f L ar
  L.ker_closedComplemented_of_finiteDimensional_range
 let k:L.ker ≃L[ℝ] ℝ:=ContinuousLinearEquiv.ofFinrankEq (by
  rw [afa hL,Module.finrank_self])
 let c:(ℝ × L.ker) ≃L[ℝ] (ℝ × ℝ):=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) k
 let g:ℂ->ℝ × ℝ:=c∘p.prodFun
 have hp:ContDiff ℝ ∞ p.prodFun:=by
  apply hf.prodMk
  exact (Classical.choose L.ker_closedComplemented_of_finiteDimensional_range).contDiff.comp
   (contDiff_id.sub contDiff_const)
 have hg:ContDiff ℝ ∞ g:=c.contDiff.comp hp
 let d:ℂ ≃L[ℝ] (ℝ × L.ker):=
  p.leftDeriv.equivProdOfSurjectiveOfIsCompl p.rightDeriv
   p.range_leftDeriv p.range_rightDeriv p.isCompl_ker
 have hgd:HasFDerivAt g ((d.trans c:ℂ ≃L[ℝ] (ℝ × ℝ)):ℂ →L[ℝ] (ℝ × ℝ)) z:=
  c.hasFDerivAt.comp z p.hasStrictFDerivAt.hasFDerivAt
 let e₀:=hg.contDiffAt.toOpenPartialHomeomorph g hgd (by simp)
 let S:={w | (fderiv ℝ g w).IsInvertible}
 have hS:IsOpen S:=
  ContinuousLinearEquiv.isOpen.preimage (hg.continuous_fderiv (by simp))
 have hzS:z∈S:=by
  change (fderiv ℝ g z).IsInvertible
  rw [hgd.fderiv]
  exact ContinuousLinearMap.isInvertible_equiv
 let e:=e₀.restrOpen S hS
 have he:(e:ℂ->ℝ × ℝ)=g:=rfl
 refine ⟨e,⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hgd (by simp),hzS⟩,
  ?_,he ▸ hg,?_⟩
 ·intro w
  rfl
 ·intro y hy
  obtain ⟨d',hd'⟩:=(e.map_target hy).2
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiffAt_symm hy (f₀':=d')
  ·rw [he,hd']
   exact hg.differentiable (by simp) |>.differentiableAt.hasFDerivAt
  ·rw [he]
   exact hg.contDiffAt
end J
section J
open scoped Manifold ContDiff Classical
lemma Nl {f:ℂ->ℝ} {t:ℝ} (e:OpenPartialHomeomorph ℂ (ℝ × ℝ)) (he: ∀ w,(e w).1=f w) (z:{w // f w=t}) {y:ℝ} (hy:(t,y)∈e.target) :
 let Ig {f:ℂ->ℝ} {t:ℝ}
   (e:OpenPartialHomeomorph ℂ (ℝ × ℝ))
   (he: ∀ w,(e w).1=f w) (z:{w // f w=t}) (y:ℝ):{w // f w=t}:=by
  classical
  exact if h:(t,y)∈e.target then
   ⟨e.symm (t,y),by
    rw [← he,e.right_inv h]⟩
  else z
 (Ig e he z y:ℂ)=e.symm (t,y):=by
 intro Ig
 simp only [Ig,dif_pos hy]
end J
section J
open scoped Manifold ContDiff
lemma YD {f:ℂ->ℝ} {t:ℝ} (hf:ContDiff ℝ ∞ f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let Bj {f:ℂ->ℝ} {t:ℝ}
   (hf:ContDiff ℝ (⊤: ℕ∞) f) (ht:fb f t) (z:{w // f w=t}) :
   OpenPartialHomeomorph ℂ (ℝ × ℝ):=
  Classical.choose (zE hf (ht z z.property))
 ∀ (ht:fb f t) (z:{w // f w=t}),z.val∈(Bj hf ht z).source ∧
   (∀ w,(Bj hf ht z w).1=f w) ∧
   ContDiff ℝ ∞ (Bj hf ht z) ∧
   ContDiffOn ℝ ∞ (Bj hf ht z).symm
    (Bj hf ht z).target:=by
 intro fb Bj ht z
 exact Classical.choose_spec (zE hf (ht z z.property))
end J
section J
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 480000 in
lemma bcX {f:ℂ->ℝ} {t:ℝ} (hf:ContDiff ℝ ∞ f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 ∀ (ht:fb f t),LocallyConnectedSpace {w // f w=t}:=by
 intro fb ht
 let Ig {f:ℂ->ℝ} {t:ℝ}
   (e:OpenPartialHomeomorph ℂ (ℝ × ℝ))
   (he: ∀ w,(e w).1=f w) (z:{w // f w=t}) (y:ℝ):{w // f w=t}:=by
  classical
  exact if h:(t,y)∈e.target then
   ⟨e.symm (t,y),by
    rw [← he,e.right_inv h]⟩
  else z
 let am9 {f:ℂ->ℝ} {t:ℝ}
   (e:OpenPartialHomeomorph ℂ (ℝ × ℝ))
   (he: ∀ w,(e w).1=f w) (z:{w // f w=t}) :
   OpenPartialHomeomorph {w // f w=t} ℝ:={
  toFun w:=(e w).2
  invFun:=Ig e he z
  source:=Subtype.val ⁻¹' e.source
  target:=(fun y:ℝ=>(t,y)) ⁻¹' e.target
  map_source':=by
   intro w hw
   change (t,(e w).2)∈e.target
   have hp:(t,(e w).2)=e w:=
    Prod.ext ((he w).trans w.property).symm rfl
   rw [hp]
   exact e.map_source hw
  map_target':=by
   intro y hy
   change (Ig e he z y:ℂ)∈e.source
   rw [Nl e he z hy]
   exact e.map_target hy
  left_inv':=by
   intro w hw
   apply Subtype.ext
   have hw':(t,(e w).2)∈e.target:=by
    have hp:(t,(e w).2)=e w:=
     Prod.ext ((he w).trans w.property).symm rfl
    rw [hp]
    exact e.map_source hw
   rw [Nl e he z hw']
   have hp:(t,(e w).2)=e w:=
    Prod.ext ((he w).trans w.property).symm rfl
   rw [hp,e.left_inv hw]
  right_inv':=by
   intro y hy
   rw [Nl e he z hy,e.right_inv hy]
  open_source:=e.open_source.preimage continuous_subtype_val
  open_target:=e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun:=
   (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hw=>hw)).snd
  continuousOn_invFun:=by
   apply continuousOn_iff_continuous_domRestrict.mpr
   apply continuous_induced_rng.mpr
   have hc:ContinuousOn (fun y:ℝ=>(Ig e he z y:ℂ))
     {y | (t,y)∈e.target}:=by
    apply (e.continuousOn_symm.comp
     (continuous_const.prodMk continuous_id).continuousOn (fun _ hy=>hy)).congr
    intro y hy
    exact Nl e he z hy
   exact continuousOn_iff_continuous_domRestrict.mp hc}
 let Bj {f:ℂ->ℝ} {t:ℝ}
   (hf:ContDiff ℝ (⊤: ℕ∞) f) (ht:fb f t) (z:{w // f w=t}) :
   OpenPartialHomeomorph ℂ (ℝ × ℝ):=
  Classical.choose (zE hf (ht z z.property))
 let aoh {f:ℂ->ℝ} {t:ℝ}
   (hf:ContDiff ℝ (⊤: ℕ∞) f) (ht:fb f t) :
   ChartedSpace ℝ {w // f w=t}:={
  atlas:=Set.range (fun z=>am9 (Bj hf ht z)
   (YD hf ht z).2.1 z)
  chartAt z:=am9 (Bj hf ht z)
   (YD hf ht z).2.1 z
  mem_chart_source z:=(YD hf ht z).1
  chart_mem_atlas z:=Set.mem_range_self z}
 let:=aoh hf ht
 exact ChartedSpace.locallyConnectedSpace ℝ {w // f w=t}
end J
section J
open scoped Manifold ContDiff
lemma aHE {f:ℂ->ℝ} {t:ℝ} (hf:ContDiff ℝ ∞ f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 ∀ (ht:fb f t) (hc:IsCompact {w | f w=t}),Finite (ConnectedComponents {w // f w=t}):=by
 intro fb ht hc
 let:CompactSpace {w // f w=t}:=isCompact_iff_compactSpace.mp hc
 let:=bcX hf ht
 infer_instance
end J
namespace al
lemma DS (z:ℂ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 bS z=(Complex.arg z/(2*Real.pi):ℝ):=by
 intro bS
 change ((Complex.arg z*((2*Real.pi)⁻¹*1):ℝ):UnitAddCircle)=_
 congr 1
 simp only [mul_one,div_eq_mul_inv]
lemma tX {z:ℂ} (hz:z≠0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 ContinuousAt bS z:=by
 intro bS
 exact ((AddCircle.homeomorphAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero).continuous.continuousAt).comp
  (Complex.continuousAt_arg_coe_angle hz)
lemma a6K {z w:ℂ} (hz:z≠0) (hw:w≠0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 bS (z*w)=bS z+bS w:=by
 intro bS
 let e:Real.Angle ≃+ UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero
 change e (Complex.arg (z*w):Real.Angle)=e (Complex.arg z)+e (Complex.arg w)
 rw [Complex.arg_mul_coe_angle hz hw]
 exact e.map_add _ _
section J
open scoped ContDiff
lemma WU {a w:ℂ} (ha:a≠0) (hw:w≠0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let wv (a w:ℂ):ℝ:=
  (Complex.log (w/a)).im/(2*Real.pi)+Complex.arg a/(2*Real.pi)
 (wv a w:UnitAddCircle)=bS w:=by
 intro bS wv
 have DS: ∀ (z:ℂ),bS z=(Complex.arg z/(2*Real.pi):ℝ):=@DS
 have a6K: ∀ {z w:ℂ} (hz:z≠0) (hw:w≠0),bS (z*w)=bS z+bS w:=@a6K
 unfold wv
 rw [Complex.log_im,AddCircle.coe_add,← DS,
  ← DS,← a6K (div_ne_zero hw ha) ha]
 rw [div_mul_cancel₀ _ ha]
lemma WV {a:ℂ} (ha:a≠0) :
 let wv (a w:ℂ):ℝ:=
  (Complex.log (w/a)).im/(2*Real.pi)+Complex.arg a/(2*Real.pi)
 ContDiffAt ℝ ∞ (wv a) a:=by
 intro wv
 have hsl:a/a∈Complex.slitPlane:=by simpa only [div_self ha] using Complex.one_mem_slitPlane
 have hv:ContDiffAt ℝ ∞ (fun w:ℂ=>w/a) a:=contDiffAt_id.div_const a
 have hh:ContDiffAt ℝ ∞ (fun w:ℂ=>Complex.log (w/a)) a:=
  ((Complex.contDiffAt_log hsl).restrict_scalars ℝ).comp (f:=fun w:ℂ=>w/a) a hv
 exact ((Complex.imCLM.contDiff.contDiffAt.comp a hh).div_const _).add contDiffAt_const
end J
end al
section J
open al
open scoped Manifold ContDiff
lemma aqa (z:Circle) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 AddCircle.toCircle (bS (z:ℂ))=z:=by
 intro bS
 have DS: ∀ (z:ℂ),bS z=(Complex.arg z/(2*Real.pi):ℝ):=@DS
 rw [DS,AddCircle.toCircle_apply_mk]
 have he:2*Real.pi/(1:ℝ)*(Complex.arg (z:ℂ)/(2*Real.pi)) =
   Complex.arg (z:ℂ):=by field_simp
 rw [he,Circle.exp_arg]
lemma a6H (t:ℝ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 bS (Circle.exp (2*Real.pi*t):ℂ)=(t:UnitAddCircle):=by
 intro bS
 have aqa: ∀ (z:Circle),AddCircle.toCircle (bS (z:ℂ))=z:=@aqa
 apply AddCircle.injective_toCircle one_ne_zero
 rw [aqa,AddCircle.toCircle_apply_mk,div_one]
lemma a6J :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 Injective (fun z:Circle=>bS (z:ℂ)):=by
 intro bS
 have aqa: ∀ (z:Circle),AddCircle.toCircle (bS (z:ℂ))=z:=@aqa
 intro z w h
 have he:=congrArg AddCircle.toCircle h
 simpa only [aqa] using he
lemma a8e {γ:ℝ->ℂ} (hγ:Periodic γ 1) (t:ℝ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let uU {γ:ℝ->ℂ} (hγ:Periodic γ 1) (z:Circle):ℂ:=
  hγ.lift (bS (z:ℂ))
 uU hγ (Circle.exp (2*Real.pi*t))=γ t:=by
 intro bS uU
 have a6H: ∀ (t:ℝ),bS (Circle.exp (2*Real.pi*t):ℂ)=(t:UnitAddCircle):=@a6H
 unfold uU;rw [a6H,hγ.lift_coe]
lemma amK {γ:ℝ->ℂ} (hγ:Periodic γ 1) (hs:ContDiff ℝ ∞ γ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let uU {γ:ℝ->ℂ} (hγ:Periodic γ 1) (z:Circle):ℂ:=
  hγ.lift (bS (z:ℂ))
 ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ (uU hγ):=by
 intro bS uU
 let wv (a w:ℂ):ℝ:=
  (Complex.log (w/a)).im/(2*Real.pi)+Complex.arg a/(2*Real.pi)
 have WU: ∀ {a w:ℂ} (ha:a≠0) (hw:w≠0),(wv a w:UnitAddCircle)=bS w:=@WU
 have WV: ∀ {a:ℂ} (ha:a≠0),ContDiffAt ℝ ∞ (wv a) a:=@WV
 let:Fact (Module.finrank ℝ ℂ=1+1):=⟨by norm_num⟩
 have SV:ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ (fun z:Circle=>(z:ℂ)):=
  contMDiff_coe_sphere
 intro z
 let u:ℂ->ℂ:=γ∘wv (z:ℂ)
 have hu:ContDiffAt ℝ ∞ u (z:ℂ):=
  hs.contDiffAt.comp _ (WV z.coe_ne_zero)
 have he:uU hγ=ᶠ[𝓝 z] (fun w:Circle=>u (w:ℂ)):=by
  filter_upwards [] with w
  dsimp [uU,u,Function.comp_def]
  rw [← WU z.coe_ne_zero w.coe_ne_zero,hγ.lift_coe]
 exact (hu.contMDiffAt.comp z SV.contMDiffAt).congr_of_eventuallyEq he
lemma a8f {γ:ℝ->ℂ} (hγ:Periodic γ 1) (hi:InjOn γ (Ico 0 1)) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let uU {γ:ℝ->ℂ} (hγ:Periodic γ 1) (z:Circle):ℂ:=
  hγ.lift (bS (z:ℂ))
 Injective (uU hγ):=by
 intro bS uU
 intro z w he
 let r:=AddCircle.equivIco 1 0 (bS (z:ℂ))
 let s:=AddCircle.equivIco 1 0 (bS (w:ℂ))
 have hr:(r.val:UnitAddCircle)=bS (z:ℂ):=AddCircle.coe_equivIco
 have hs:(s.val:UnitAddCircle)=bS (w:ℂ):=AddCircle.coe_equivIco
 have he':γ r.val=γ s.val:=by
  simpa only [uU,← hr,← hs,hγ.lift_coe] using he
 have hrs:=hi (by simpa only [zero_add] using r.property)
  (by simpa only [zero_add] using s.property) he'
 exact a6J
  (hr.symm.trans ((congrArg (fun t:ℝ=>(t:UnitAddCircle)) hrs).trans hs))
lemma a8g {γ:ℝ->ℂ} (hγ:Periodic γ 1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let uU {γ:ℝ->ℂ} (hγ:Periodic γ 1) (z:Circle):ℂ:=
  hγ.lift (bS (z:ℂ))
 range (uU hγ)=range γ:=by
 intro bS uU
 apply Subset.antisymm
 ·rintro y ⟨z,rfl⟩
  let r:=AddCircle.equivIco 1 0 (bS (z:ℂ))
  refine ⟨r.val,?_⟩
  have hr:(r.val:UnitAddCircle)=bS (z:ℂ):=AddCircle.coe_equivIco
  unfold uU;rw [← hr,hγ.lift_coe]
 ·rintro y ⟨t,rfl⟩
  exact ⟨Circle.exp (2*Real.pi*t),a8e hγ t⟩
end J
lemma b2 (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 IsOpen (ag H):=by
 intro ag
 exact H.isOpenMap _ Metric.isOpen_ball
lemma qB (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=by
 intro ag
 unfold ag;rw [← H.image_closure,closure_ball _ one_ne_zero]
lemma fM (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 IsCompact (closure (ag H)):=by
 intro ag
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 rw [qB]
 exact (isCompact_closedBall (0:ℂ) 1).image H.continuous
lemma uF (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 interior (closure (ag H))=ag H:=by
 intro ag
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 rw [qB,← H.image_interior,interior_closedBall _ one_ne_zero]
lemma l8 (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=by
 intro ag
 unfold ag;rw [← H.image_frontier,frontier_ball _ one_ne_zero]
lemma rY (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 IsConnected (ag H):=by
 intro ag
 exact (Metric.isConnected_ball zero_lt_one).image H H.continuous.continuousOn
lemma anj:IsConnected (Metric.sphere (0:ℂ) 1):=
 isConnected_sphere (by rw [Complex.rank_real_complex];norm_num) 0 zero_le_one
lemma pw (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 IsConnected (frontier (ag H)):=by
 intro ag
 have l8: ∀ (H:ℂ ≃ₜ ℂ),frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=@l8
 rw [l8]
 exact anj.image H H.continuous.continuousOn
lemma a92 :
  IsConnected (Metric.closedBall (0:ℂ) 1)ᶜ:=by
 let g:ℂ × ℝ->ℂ:=fun p=>p.2 • p.1
 have hg:Continuous g:=continuous_snd.smul continuous_fst
 have heq:g '' (Metric.sphere (0:ℂ) 1 ×ˢ Ioi (1:ℝ)) =
   (Metric.closedBall (0:ℂ) 1)ᶜ:=by
  ext z
  constructor
  ·rintro ⟨⟨w,r⟩,⟨hw,hr⟩,rfl⟩
   have hw': ‖w‖ = 1:=mem_sphere_zero_iff_norm.mp hw
   have hr0:0<r:=zero_lt_one.trans hr
   simpa [g,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,hw'] using hr
  ·intro hz
   have hz':1 < ‖z‖:=by simpa using hz
   have hn: ‖z‖ ≠ 0:=(zero_lt_one.trans hz').ne'
   refine ⟨(‖z‖⁻¹ • z,‖z‖),⟨?_,hz'⟩,?_⟩
   ·apply mem_sphere_zero_iff_norm.mpr
    simp [hn]
   ·simp [g,hn]
 rw [← heq]
 exact (anj.prod isConnected_Ioi).image g hg.continuousOn
lemma Na (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 IsConnected (closure (ag H))ᶜ:=by
 intro ag
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 rw [qB,← H.image_compl]
 exact a92.image H H.continuous.continuousOn
lemma Zl {S U:Set ℂ} (hU:IsOpen U)
  (hS:IsPreconnected S) (av:Disjoint S (frontier U)) :
  S⊆U∨S⊆(closure U)ᶜ:=by
 apply hS.subset_or_subset hU isClosed_closure.isOpen_compl
 ·exact Set.disjoint_left.mpr (fun z hz hz'=>hz' (subset_closure hz))
 ·intro z hz
  by_cases hzU:z∈U
  ·exact Or.inl hzU
  ·right
   intro pl
   apply Set.disjoint_left.mp av hz
   rw [frontier,hU.interior_eq]
   exact ⟨pl,hzU⟩
lemma aHf {U:Set ℂ} (hU:Bornology.IsBounded U) :
  ¬ Bornology.IsBounded Uᶜ:=by
 intro hUc
 apply NormedSpace.unbounded_univ ℝ ℂ
 simpa only [union_compl_self] using hU.union hUc
lemma abt {U V:Set ℂ}
  (hU:IsOpen U) (_hV:IsOpen V)
  (Sr:interior (closure V)=V)
  (sR:IsCompact (closure U)) (Sp:IsCompact (closure V))
  (aLp:IsPreconnected (closure V)ᶜ)
  (a5:frontier U⊆V):closure U⊆V:=by
 have av:Disjoint (closure V)ᶜ (frontier U):=
  Set.disjoint_left.mpr (fun z hz hz'=>hz (subset_closure (a5 hz')))
 have hext:(closure V)ᶜ⊆(closure U)ᶜ:=by
  rcases Zl hU aLp av with h | h
  ·exact False.elim (aHf Sp.isBounded
    ((sR.isBounded.subset subset_closure).subset h))
  ·exact h
 have hcl:closure U⊆closure V:=compl_subset_compl.mp hext
 have hUV:U⊆V:=by
  calc
   U=interior U:=hU.interior_eq.symm
   _⊆interior (closure V):=interior_mono (subset_closure.trans hcl)
   _=V:=Sr
 rw [closure_eq_self_union_frontier]
 exact union_subset hUV a5
lemma EW (H K:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a5:frontier (ag H)⊆ag K),closure (ag H)⊆ag K:=by
 intro ag a5
 exact abt (b2 H) (b2 K)
  (uF K) (fM H)
  (fM K)
  (Na K).isPreconnected a5
lemma ayD {U V:Set ℂ}
  (hU:IsOpen U) (hV:IsOpen V)
  (Sr:interior (closure V)=V)
  (sR:IsCompact (closure U)) (Sp:IsCompact (closure V))
  (So:IsPreconnected (frontier U)) (k4:IsPreconnected V)
  (aLo:IsPreconnected (closure V)ᶜ)
  (av:Disjoint (frontier U) (frontier V)) :
  Disjoint (closure U) (closure V)∨closure U⊆V∨closure V⊆U:=by
 rcases Zl hV So av with a5 | a5
 ·exact Or.inr (Or.inl (abt hU hV Sr
   sR Sp aLo a5))
 ·have hd:Disjoint V (frontier U):=Set.disjoint_left.mpr (fun z hz hz' =>
   a5 hz' (subset_closure hz))
  rcases Zl hU k4 hd with hVU | aLt
  ·right;right
   intro z hz
   have aVr:=closure_mono hVU hz
   by_contra hzU
   have i1:z∈frontier U:=by
    rw [frontier,hU.interior_eq]
    exact ⟨aVr,hzU⟩
   exact a5 i1 hz
  ·left
   have aLn:closure V⊆Uᶜ:=by
    apply closure_minimal _ hU.isClosed_compl
    intro z hz hzU
    exact aLt hz (subset_closure hzU)
   apply Set.disjoint_left.mpr
   intro z hzU hzV
   have aRh:=aLn hzV
   have i1:z∈frontier U:=by
    rw [frontier,hU.interior_eq]
    exact ⟨hzU,aRh⟩
   exact a5 i1 hzV
lemma acT (H K:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (av:Disjoint (frontier (ag H)) (frontier (ag K))),Disjoint (closure (ag H)) (closure (ag K)) ∨
   closure (ag H)⊆ag K ∨
   closure (ag K)⊆ag H:=by
 intro ag av
 exact ayD (b2 H) (b2 K)
  (uF K) (fM H)
  (fM K) (pw H).isPreconnected
  (rY K).isPreconnected
  (Na K).isPreconnected av
set_option maxHeartbeats 480000 in
lemma Q7 {ι:Type} [Finite ι] (H:ι->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (av:Pairwise (fun i j=>Disjoint (frontier (ag (H i)))
   (frontier (ag (H j))))),∃ s:Set ι,s.Finite ∧
   s.Pairwise (fun i j=>Disjoint (closure (ag (H i)))
    (closure (ag (H j)))) ∧
   (∀ i,∃ j∈s,closure (ag (H i))⊆closure (ag (H j))) ∧
   (⋃ i∈s,closure (ag (H i))) = ⋃ i,closure (ag (H i)):=by
 intro ag av
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have pw: ∀ (H:ℂ ≃ₜ ℂ),IsConnected (frontier (ag H)):=@pw
 have acT: ∀ (H K:ℂ ≃ₜ ℂ) (av:Disjoint (frontier (ag H)) (frontier (ag K))),Disjoint (closure (ag H)) (closure (ag K))∨closure (ag H)⊆ag K∨closure (ag K)⊆ag H:=@acT
 classical
 let C:ι->Set ℂ:=fun i=>closure (ag (H i))
 let s:Set ι:={i | ∀ j,C i⊆C j->C j⊆C i}
 have ea (i:ι): ∃ j∈s,C i⊆C j:=by
  obtain ⟨D,hiD,hD⟩:=(Set.finite_range C).exists_le_maximal (Set.mem_range_self i)
  obtain ⟨j,rfl⟩:=hD.1
  exact ⟨j,fun k hk=>hD.2 (Set.mem_range_self k) hk,hiD⟩
 refine ⟨s,s.toFinite,?_,ea,?_⟩
 ·intro i hi j hj hij
  rcases acT (H i) (H j) (av hij) with h | h | h
  ·exact h
  ·have hji:C j⊆C i:=hi j (h.trans subset_closure)
   have aI:C j⊆ag (H j):=hji.trans h
   obtain ⟨z,hz⟩:=(pw (H j)).nonempty
   have hz':=aI (frontier_subset_closure hz)
   have hn:z∉ag (H j):=by
    exact fun h=>hz.2 ((b2 (H j)).interior_eq.symm ▸ h)
   exact (hn hz').elim
  ·have aPQ:C i⊆C j:=hj i (h.trans subset_closure)
   have aI:C i⊆ag (H i):=aPQ.trans h
   obtain ⟨z,hz⟩:=(pw (H i)).nonempty
   have hz':=aI (frontier_subset_closure hz)
   have hn:z∉ag (H i):=by
    exact fun h=>hz.2 ((b2 (H i)).interior_eq.symm ▸ h)
   exact (hn hz').elim
 ·apply Set.Subset.antisymm
  ·exact Set.iUnion₂_subset fun i _=>Set.subset_iUnion_of_subset i subset_rfl
  ·intro z hz
   obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
   obtain ⟨j,hj,hij⟩:=ea i
   exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hij hi⟩⟩
lemma sN (H:ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (hH: ∀ z:Circle,H (z:ℂ)=γ z) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 frontier (ag H)=range γ:=by
 intro ag
 have l8: ∀ (H:ℂ ≃ₜ ℂ),frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=@l8
 rw [l8]
 ext w
 constructor
 ·rintro ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz⟩,(hH ⟨z,hz⟩).symm⟩
 ·rintro ⟨z,rfl⟩
  exact ⟨z,z.property,hH z⟩
section J
open Metric
set_option maxHeartbeats 480000 in
lemma a0Y
  {X I:Type} [TopologicalSpace X] [PreconnectedSpace X] [Finite I]
  (U:I->Set X) (hU: ∀ i,IsOpen (U i))
  (a5: ∀ i,IsPreconnected (frontier (U i)))
  (av:Pairwise (Disjoint on fun i=>closure (U i))) :
  IsPreconnected (⋃ i,U i)ᶜ:=by
 classical
 let C:Set X:=(⋃ i,U i)ᶜ
 have hC:IsClosed C:=(isOpen_iUnion hU).isClosed_compl
 apply (isPreconnected_iff_subset_of_fully_disjoint_closed hC).mpr
 intro A B hA hB ay hAB
 let A₀:=A∩C
 let B₀:=B∩C
 have Tu (i:I):frontier (U i)⊆C:=by
  intro x hx hxU
  obtain ⟨j,hj⟩:=mem_iUnion.mp hxU
  by_cases hij:i=j
  ·subst j
   rw [(hU i).frontier_eq] at hx
   exact hx.2 hj
  ·exact Set.disjoint_left.mp (av hij) (frontier_subset_closure hx)
    (subset_closure hj)
 have nO (i:I):frontier (U i)⊆A₀∨frontier (U i)⊆B₀:=by
  apply (isPreconnected_iff_subset_of_disjoint_closed.mp (a5 i)) A₀ B₀
   (hA.inter hC) (hB.inter hC)
  ·intro x hx
   exact (ay (Tu i hx)).imp (fun h=>⟨h,Tu i hx⟩)
    (fun h=>⟨h,Tu i hx⟩)
  ·apply eq_empty_iff_forall_notMem.mpr
   rintro x ⟨_,hxA,hxB⟩
   exact Set.disjoint_left.mp hAB hxA.1 hxB.1
 let P:Set I:={i | frontier (U i)⊆A₀}
 have FV (i:I) (hi:i∉P):frontier (U i)⊆B₀:=
  (nO i).resolve_left hi
 let A':=A₀ ∪ ⋃ i∈P,closure (U i)
 let B':=B₀ ∪ ⋃ i∈Pᶜ,closure (U i)
 have hA':IsClosed A':=(hA.inter hC).union
  (P.toFinite.isClosed_biUnion (fun _ _=> isClosed_closure))
 have hB':IsClosed B':=(hB.inter hC).union
  (Pᶜ.toFinite.isClosed_biUnion (fun _ _=> isClosed_closure))
 have LH (i:I):closure (U i)∩C⊆frontier (U i):=by
  intro x hx
  rw [frontier,(hU i).interior_eq]
  exact ⟨hx.1,fun hxU=>hx.2 (mem_iUnion.mpr ⟨i,hxU⟩)⟩
 have aJc:Disjoint A' B':=by
  apply Set.disjoint_left.mpr
  intro x hxA hxB
  rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
  ·exact Set.disjoint_left.mp hAB hxA.1 hxB.1
  ·obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp hxB
   exact Set.disjoint_left.mp hAB hxA.1 (FV i hi (LH i ⟨hxi,hxA.2⟩)).1
  ·obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp hxA
   exact Set.disjoint_left.mp hAB (hi (LH i ⟨hxi,hxB.2⟩)).1 hxB.1
  ·obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp hxA
   obtain ⟨j,hj,hxj⟩:=mem_iUnion₂.mp hxB
   have hij:i≠j:=fun h=>hj (h ▸ hi)
   exact Set.disjoint_left.mp (av hij) hxi hxj
 have nU:(univ:Set X)⊆A'∪B':=by
  intro x _
  by_cases hx:x∈C
  ·exact (ay hx).imp (fun h=>Or.inl ⟨h,hx⟩) (fun h=>Or.inl ⟨h,hx⟩)
  ·have hxU:x ∈ ⋃ i,U i:=by simpa only [C,mem_compl_iff,not_not] using hx
   obtain ⟨i,hi⟩:=mem_iUnion.mp hxU
   by_cases hiP:i∈P
   ·exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i,hiP,subset_closure hi⟩))
   ·exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i,hiP,subset_closure hi⟩))
 have dR:=(isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
  isPreconnected_univ A' B' hA' hB' nU aJc
 rcases dR with dR | dR
 ·left
  intro x hx
  rcases dR (mem_univ x) with hxA | hxA
  ·exact hxA.1
  ·obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp hxA
   exact (hi (LH i ⟨hxi,hx⟩)).1
 ·right
  intro x hx
  rcases dR (mem_univ x) with hxB | hxB
  ·exact hxB.1
  ·obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp hxB
   exact (FV i hi (LH i ⟨hxi,hx⟩)).1
lemma Q0 {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (av:Pairwise (Disjoint on fun i=>closure (ag (H i)))) (O:I->Set ℂ) (hO: ∀ i,IsOpen (O i)) (aq: ∀ i,closure (ag (H i))⊆O i),∃ r:I->ℝ,(∀ i,1<r i) ∧
   (∀ i,H i '' closedBall (0:ℂ) (r i)⊆O i) ∧
   Pairwise (Disjoint on fun i=>H i '' closedBall (0:ℂ) (r i)):=by
 intro ag av O hO aq
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 classical
 let:Fintype I:=Fintype.ofFinite I
 have hn:Pairwise (Disjoint on fun i=>𝓝ˢ (closure (ag (H i)))):=by
  intro i j hij
  exact disjoint_nhdsSet_nhdsSet isClosed_closure isClosed_closure (av hij)
 obtain ⟨V,hV,Sq⟩:=hn.exists_mem_filter_basis_of_disjoint
  (fun i=>hasBasis_nhdsSet (closure (ag (H i))))
 have hex (i:I): ∃ r:ℝ,1<r ∧
   H i '' closedBall (0:ℂ) r⊆V i∩O i:=by
  have eU:IsOpen ((H i) ⁻¹' (V i∩O i)):=
   ((hV i).1.inter (hO i)).preimage (H i).continuous
  have mF:closedBall (0:ℂ) 1⊆(H i) ⁻¹' (V i∩O i):=by
   intro x hx
   have hx':H i x∈closure (ag (H i)):=by
    rw [qB]
    exact mem_image_of_mem _ hx
   exact ⟨(hV i).2 hx',aq i hx'⟩
  obtain ⟨δ,hδ,uy⟩:=
   (isCompact_closedBall (0:ℂ) 1).exists_cthickening_subset_open eU mF
  refine ⟨δ+1,by linarith,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply uy
  simpa only [cthickening_closedBall hδ.le zero_le_one] using hx
 choose r hr xQ using hex
 refine ⟨r,hr,fun i x hx=>(xQ i hx).2,?_⟩
 intro i j hij
 exact (Sq hij).mono (fun x hx=>(xQ i hx).1)
  (fun x hx=>(xQ j hx).1)
set_option maxHeartbeats 480000 in
lemma ajQ {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (av:Pairwise (Disjoint on fun i=>closure (ag (H i)))),IsPreconnected (⋃ i,closure (ag (H i)))ᶜ:=by
 intro ag av
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 classical
 apply isPreconnected_of_forall_pair
 intro x hx y hy
 let O:Set ℂ:=({x,y}:Set ℂ)ᶜ
 have hO:IsOpen O:=((Set.finite_singleton y).insert x).isClosed.isOpen_compl
 have aq (i:I):closure (ag (H i))⊆O:=by
  intro z hz Vm
  rcases Vm with rfl | Vm
  ·exact hx (mem_iUnion.mpr ⟨i,hz⟩)
  ·have hzy:z=y:=mem_singleton_iff.mp Vm
   subst z
   exact hy (mem_iUnion.mpr ⟨i,hz⟩)
 obtain ⟨r,hr,xQ,aSu⟩:=
  Q0 H av (fun _=>O) (fun _=>hO) aq
 let U:I->Set ℂ:=fun i=>H i '' ball (0:ℂ) (r i)
 have ue (i:I):IsOpen (U i):=(H i).isOpenMap _ isOpen_ball
 have CF (i:I):closure (U i)=H i '' closedBall (0:ℂ) (r i):=by
  change closure (H i '' ball (0:ℂ) (r i))=_
  rw [← (H i).image_closure,closure_ball _ (by linarith [hr i])]
 have So (i:I):IsPreconnected (frontier (U i)):=by
  change IsPreconnected (frontier (H i '' ball (0:ℂ) (r i)))
  rw [← (H i).image_frontier,frontier_ball _ (by linarith [hr i])]
  exact ((isConnected_sphere (by rw [Complex.rank_real_complex];norm_num)
   (0:ℂ) (by linarith [hr i])).image (H i) (H i).continuous.continuousOn).isPreconnected
 have hUd:Pairwise (Disjoint on fun i=>closure (U i)):=by
  intro i j hij
  simpa only [CF] using aSu hij
 refine ⟨(⋃ i,U i)ᶜ,?_,?_,?_,
  a0Y U ue So hUd⟩
 ·intro z hz pl
  obtain ⟨i,hi⟩:=mem_iUnion.mp pl
  rw [qB] at hi
  obtain ⟨w,hw,rfl⟩:=hi
  apply hz
  exact mem_iUnion.mpr ⟨i,w,(closedBall_subset_ball (hr i)) hw,rfl⟩
 ·intro hxU
  obtain ⟨i,hi⟩:=mem_iUnion.mp hxU
  have hxO:=xQ i (CF i ▸ subset_closure hi)
  exact hxO (by simp)
 ·intro hyU
  obtain ⟨i,hi⟩:=mem_iUnion.mp hyU
  have hyO:=xQ i (CF i ▸ subset_closure hi)
  exact hyO (by simp)
lemma amf {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (av:Pairwise (Disjoint on fun i=>closure (ag (H i)))) {U:Set ℂ} (hU:IsOpen U) (F9:Bornology.IsBounded U) (a5:frontier U ⊆ ⋃ i,closure (ag (H i))),U ⊆ ⋃ i,closure (ag (H i)):=by
 intro ag av U hU F9 a5
 let K:Set ℂ:=⋃ i,closure (ag (H i))
 have aKA:Bornology.IsBounded K:=
  (isCompact_iUnion (fun i=>fM (H i))).isBounded
 have hS:=ajQ H av
 have kP:Kᶜ⊆U∨Kᶜ⊆(closure U)ᶜ:=by
  apply hS.subset_or_subset hU isClosed_closure.isOpen_compl
  ·exact Set.disjoint_left.mpr (fun z hz hz'=>hz' (subset_closure hz))
  ·intro z hz
   by_cases hzU:z∈U
   ·exact Or.inl hzU
   ·right
    intro pl
    have i1:z∈frontier U:=by
     rw [hU.frontier_eq]
     exact ⟨pl,hzU⟩
    exact hz (a5 i1)
 rcases kP with hin | eL
 ·have aI:=aKA.union (F9.subset hin)
  rw [union_compl_self] at aI
  exact (NormedSpace.unbounded_univ ℝ ℂ aI).elim
 ·intro z hzU
  by_contra hzK
  exact eL hzK (subset_closure hzU)
lemma IN {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (av:Pairwise (Disjoint on fun i=>closure (ag (H i)))) {U:Set ℂ} (hU:IsOpen U) (F9:Bornology.IsBounded U) (ay:frontier U ⊆ ⋃ i,closure (ag (H i))) (ow: ∀ i,frontier (ag (H i))⊆frontier U),U ⊆ ⋃ i,ag (H i):=by
 intro ag av U hU F9 ay ow
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 intro x hx
 obtain ⟨i,hi⟩:=mem_iUnion.mp
  (amf H av hU F9 ay hx)
 refine mem_iUnion.mpr ⟨i,?_⟩
 by_contra hxi
 have p0:x∈frontier (ag (H i)):=by
  rw [(b2 (H i)).frontier_eq]
  exact ⟨hi,hxi⟩
 have hxf:=ow i p0
 rw [hU.frontier_eq] at hxf
 exact hxf.2 hx
end J
section J
open scoped ContDiff Manifold
lemma Rt {f:ℂ->ℝ} {t:ℝ} (hf:Continuous f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 ∀ (ht:fb f t),frontier {z | t<f z}={z | f z=t}:=by
 intro fb ht
 have hU:IsOpen {z | t<f z}:=isOpen_lt continuous_const hf
 apply Set.Subset.antisymm
 ·intro z hz
  exact (frontier_lt_subset_eq continuous_const hf hz).symm
 ·intro z hz
  change f z=t at hz
  rw [hU.frontier_eq]
  refine ⟨?_,by simp [hz]⟩
  by_contra hnot
  have cd:IsLocalMax f z:=by
   have TW:(closure {w | t<f w})ᶜ∈𝓝 z:=
    isClosed_closure.isOpen_compl.mem_nhds hnot
   filter_upwards [TW] with w hw
   have hw': ¬ t<f w:=fun h=>hw (subset_closure h)
   simpa only [hz] using le_of_not_gt hw'
  exact ht z hz cd.fderiv_eq_zero
lemma Kk (H:ℂ ≃ₜ ℂ) {V:Set ℂ} (hV:IsPreconnected Vᶜ) (vs: ¬ Bornology.IsBounded Vᶜ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a5:frontier (ag H)⊆V),closure (ag H)⊆V:=by
 intro ag a5
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have kP:Vᶜ⊆ag H∨Vᶜ⊆(closure (ag H))ᶜ:=by
  apply hV.subset_or_subset (b2 H) isClosed_closure.isOpen_compl
  ·exact Set.disjoint_left.mpr (fun z hz hz'=>hz' (subset_closure hz))
  ·intro z hz
   by_cases v5:z∈ag H
   ·exact Or.inl v5
   ·right
    intro pl
    apply hz
    apply a5
    rw [(b2 H).frontier_eq]
    exact ⟨pl,v5⟩
 rcases kP with hin | eL
 ·exact (vs ((fM H).isBounded.subset
   (hin.trans subset_closure))).elim
 ·exact compl_subset_compl.mp eL
end J
section J
open Topology
set_option maxHeartbeats 480000 in
lemma Kv
  {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PreconnectedSpace X] {F:Set X} (hF:IsClosed F) (ur:F≠univ)
  {x:X} (hx:x∈F) :
  (connectedComponentIn F x∩frontier F).Nonempty:=by
 classical
 by_contra vL
 have av:Disjoint (frontier F) (connectedComponentIn F x):=
  (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp vL)).symm
 let:CompactSpace F:=isCompact_iff_compactSpace.mp hF.isCompact
 let xf:F:=⟨x,hx⟩
 let K:Set F:=(Subtype.val:F->X) ⁻¹' frontier F
 have hK:IsClosed K:=isClosed_frontier.preimage continuous_subtype_val
 have hd:Disjoint K (connectedComponent xf):=by
  apply Set.disjoint_left.mpr
  intro z hzK hzC
  apply Set.disjoint_left.mp av hzK
  rw [connectedComponentIn_eq_image hx]
  exact ⟨z,hzC,rfl⟩
 rw [connectedComponent_eq_iInter_isClopen xf] at hd
 obtain ⟨s,hs⟩:=hK.isCompact.elim_finite_subfamily_closed
  (fun U:{U:Set F // IsClopen U∧xf∈U}=>U.val)
  (fun U=>U.property.1.isClosed) (disjoint_iff_inter_eq_empty.mp hd)
 let U:Set F:=⋂ V∈s,(V:Set F)
 have hU:IsClopen U:=isClopen_biInter_finset fun V _=>V.property.1
 have hxU:xf∈U:=mem_iInter₂.mpr fun V _=>V.property.2
 let W:Set X:=(Subtype.val:F->X) '' U
 have aLx:IsClosed W:=hF.isClosedMap_subtype_val U hU.isClosed
 have hWF:W⊆F:=by
  rintro _ ⟨z,_,rfl⟩
  exact z.property
 have aLz:W⊆interior F:=by
  rintro _ ⟨z,hz,rfl⟩
  by_contra hzi
  have hzK:z∈K:=⟨subset_closure z.property,hzi⟩
  exact Set.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hs) hzK hz
 obtain ⟨O,hO,hWO⟩:=
  Topology.IsInducing.subtypeVal.image_eq_isOpen_inter_range hU.isOpen
 change W=O∩range (Subtype.val:F->X) at hWO
 have aLy:W=O∩interior F:=by
  apply Subset.antisymm
  ·intro z hz
   exact ⟨(hWO ▸ hz).1,aLz hz⟩
  ·intro z hz
   rw [hWO]
   exact ⟨hz.1,⟨⟨z,interior_subset hz.2⟩,rfl⟩⟩
 have aLA:IsOpen W:=aLy ▸ hO.inter isOpen_interior
 have aLC:W=univ:=(show IsClopen W from ⟨aLx,aLA⟩).eq_univ
  ⟨x,xf,hxU,rfl⟩
 apply ur
 apply Set.eq_univ_of_univ_subset
 rw [← aLC]
 exact hWF
lemma axr
  {X:Type} [TopologicalSpace X] [T2Space X]
  {C F B:Set X} (hC:IsCompact C) (a1:IsConnected C)
  (hnt:C.Nontrivial) (hF:IsClosed F) (hB:IsTotallyDisconnected B)
  (aq:C⊆F∪B):C⊆F:=by
 classical
 let:CompactSpace C:=isCompact_iff_compactSpace.mp hC
 let:PreconnectedSpace C:=Subtype.preconnectedSpace a1.isPreconnected
 intro x hx
 by_contra hxF
 obtain ⟨y,hy,hyx⟩:=hnt.exists_ne x
 let xc:C:=⟨x,hx⟩
 let yc:C:=⟨y,hy⟩
 let O:Set C:=((Subtype.val:C->X) ⁻¹' F)ᶜ∩{yc}ᶜ
 have hO:IsOpen O:=(hF.preimage continuous_subtype_val).isOpen_compl.inter
  isClosed_singleton.isOpen_compl
 have hxO:xc∈O:=⟨hxF,fun h=>hyx (congrArg Subtype.val h).symm⟩
 obtain ⟨N,F3,LB,hNO⟩:=exists_mem_nhds_isClosed_subset (hO.mem_nhds hxO)
 have hxN:xc∈N:=mem_of_mem_nhds F3
 have Sb:N≠univ:=by
  intro h
  have hyN:yc∈N:=by rw [h];trivial
  exact (hNO hyN).2 rfl
 obtain ⟨z,hzC,i1⟩:=Kv LB Sb hxN
 have aNt:IsPreconnected (connectedComponentIn N xc):=
  isPreconnected_connectedComponentIn
 have aPR:(Subtype.val:C->X) '' connectedComponentIn N xc⊆B:=by
  rintro _ ⟨w,hw,rfl⟩
  have hwN:=connectedComponentIn_subset N xc hw
  exact (aq w.property).resolve_left (hNO hwN).1
 have gm:=hB _ aPR (aNt.image _ continuous_subtype_val.continuousOn)
 have aVM:z.val=x:=gm ⟨z,hzC,rfl⟩
  ⟨xc,mem_connectedComponentIn hxN,rfl⟩
 have aVL:z=xc:=Subtype.ext aVM
 have p0:xc∈frontier N:=aVL ▸ i1
 exact p0.2 (mem_interior_iff_mem_nhds.mpr F3)
end J
lemma adH
  {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (x:X) {O:Set X} (hO:IsOpen O) (hC:connectedComponent x⊆O) :
  ∃ V:Set X,IsClopen V∧x∈V∧V⊆O:=by
 classical
 have hd:Disjoint Oᶜ (connectedComponent x):=
  Set.disjoint_left.mpr (fun y hy hyC=>hy (hC hyC))
 rw [connectedComponent_eq_iInter_isClopen x] at hd
 obtain ⟨s,hs⟩:=hO.isClosed_compl.isCompact.elim_finite_subfamily_closed
  (fun V:{V:Set X // IsClopen V∧x∈V}=>V.val)
  (fun V=>V.property.1.isClosed) (disjoint_iff_inter_eq_empty.mp hd)
 refine ⟨⋂ V∈s,(V:Set X),isClopen_biInter_finset (fun V _=>V.property.1),
  mem_iInter₂.mpr (fun V _=>V.property.2),?_⟩
 intro y hy
 by_contra hyO
 exact Set.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hs) hyO hy
lemma aAX
  {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (x:X) (hC:connectedComponent x={x}) {O:Set X}
  (hO:IsOpen O) (hx:x∈O) :
  ∃ V:Set X,IsClopen V∧x∈V∧V⊆O:=
 adH x hO (by simpa only [hC,singleton_subset_iff] using hx)
section J
open Topology
set_option maxHeartbeats 480000 in
lemma aei
  {X:Type} [TopologicalSpace X] [T2Space X]
  {C U:Set X} (cH:IsCompact C) (a1:IsConnected C)
  (hnt:C.Nontrivial) {x:X} (hx:x∈C) (hU:IsOpen U) (hxU:x∈U) :
  ∃ D:Set X,IsCompact D∧IsConnected D∧D.Nontrivial∧x∈D∧D⊆C∩U:=by
 classical
 let:CompactSpace C:=isCompact_iff_compactSpace.mp cH
 let:PreconnectedSpace C:=Subtype.preconnectedSpace a1.isPreconnected
 obtain ⟨y,hy,hyx⟩:=hnt.exists_ne x
 let xc:C:=⟨x,hx⟩
 let yc:C:=⟨y,hy⟩
 let O:Set C:=(Subtype.val ⁻¹' U)∩{yc}ᶜ
 have hO:IsOpen O:=(hU.preimage continuous_subtype_val).inter
  isClosed_singleton.isOpen_compl
 have hxO:xc∈O:=⟨hxU,fun heq=>hyx (congrArg Subtype.val heq).symm⟩
 obtain ⟨N,F3,LB,hNO⟩:=exists_mem_nhds_isClosed_subset (hO.mem_nhds hxO)
 have hxN:xc∈N:=mem_of_mem_nhds F3
 have Sb:N≠univ:=by
  intro heq
  have hyN:yc∈N:=by rw [heq];trivial
  exact (hNO hyN).2 rfl
 obtain ⟨z,hz,i1⟩:=Kv LB Sb hxN
 let K:=connectedComponentIn N xc
 have zT:IsClosed K:=by
  change IsClosed (connectedComponentIn N xc)
  rw [connectedComponentIn_eq_image hxN]
  exact LB.isClosedMap_subtype_val _ isClosed_connectedComponent
 have aKB:IsConnected K:=isConnected_connectedComponentIn_iff.mpr hxN
 let D:Set X:=Subtype.val '' K
 have hxD:x∈D:=⟨xc,mem_connectedComponentIn hxN,rfl⟩
 have hzD:z.val∈D:=⟨z,hz,rfl⟩
 have hzx:z.val≠x:=by
  intro heq
  have hzc:z=xc:=Subtype.ext heq
  have p0:xc∈frontier N:=hzc ▸ i1
  exact p0.2 (mem_interior_iff_mem_nhds.mpr F3)
 refine ⟨D,zT.isCompact.image continuous_subtype_val,
  aKB.image _ continuous_subtype_val.continuousOn,
  ⟨x,hxD,z.val,hzD,hzx.symm⟩,hxD,?_⟩
 rintro _ ⟨w,hw,rfl⟩
 exact ⟨w.property,(hNO (connectedComponentIn_subset N xc hw)).1⟩
lemma awc
  {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F U:Set X} (hF:IsClosed F) {x:X} (hx:x∈F)
  (hU:IsOpen U) (hxU:x∈U)
  (hno: ∀ D:Set X,IsCompact D->IsConnected D->x∈D →
   D⊆F∩U -> ¬ D.Nontrivial) :
  connectedComponentIn F x={x}:=by
 have au:IsClosed (connectedComponentIn F x):=by
  rw [connectedComponentIn_eq_image hx]
  exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
 have a1:=isConnected_connectedComponentIn_iff.mpr hx
 have aq:(connectedComponentIn F x).Subsingleton:=by
  by_contra hn
  have hnt:(connectedComponentIn F x).Nontrivial:=Set.not_subsingleton_iff.mp hn
  obtain ⟨D,afE,FX,RN,hxD,uc⟩:=
   aei au.isCompact a1 hnt
    (mem_connectedComponentIn hx) hU hxU
  exact hno D afE FX hxD
   (fun y hy=>⟨connectedComponentIn_subset F x (uc hy).1,(uc hy).2⟩) RN
 exact aq.eq_singleton_of_mem (mem_connectedComponentIn hx)
lemma Qc
  {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F B:Set X} (hF:IsClosed F) (hB:IsClosed B)
  (htd:IsTotallyDisconnected B) {x:X} (hx:x∈F∪B)
  (fw:x∈F->connectedComponentIn F x={x}) :
  connectedComponentIn (F∪B) x={x}:=by
 let C:=connectedComponentIn (F∪B) x
 have au:IsClosed C:=by
  change IsClosed (connectedComponentIn (F∪B) x)
  rw [connectedComponentIn_eq_image hx]
  exact (hF.union hB).isClosedMap_subtype_val _ isClosed_connectedComponent
 have a1:IsConnected C:=isConnected_connectedComponentIn_iff.mpr hx
 have hxC:x∈C:=mem_connectedComponentIn hx
 have aq:C.Subsingleton:=by
  by_contra hn
  have hnt:C.Nontrivial:=Set.not_subsingleton_iff.mp hn
  have hCF:C⊆F:=axr
   au.isCompact a1 hnt hF htd (connectedComponentIn_subset (F∪B) x)
  have afB:C⊆{x}:=by
   rw [← fw (hCF hxC)]
   exact a1.isPreconnected.subset_connectedComponentIn hxC hCF
  exact hn (fun _ ha _ hb=>(mem_singleton_iff.mp (afB ha)).trans
   (mem_singleton_iff.mp (afB hb)).symm)
 exact aq.eq_singleton_of_mem hxC
lemma Qb
  {X ι:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (s:Finset ι) (H:ι->Set X) (hH: ∀ i∈s,IsClosed (H i))
  {x:X} (hx:x ∈ ⋃ i∈s,H i)
  (Ug:connectedComponentIn (⋃ i∈s,⋃ (_:x∈H i),H i) x={x}) :
  connectedComponentIn (⋃ i∈s,H i) x={x}:=by
 classical
 let F:=⋃ i∈s,H i
 let B:=⋃ i∈s.filter (fun i=>x∉H i),H i
 have hF:IsClosed F:=isClosed_biUnion_finset (fun i hi=>hH i hi)
 have hB:IsClosed B:=isClosed_biUnion_finset (fun i hi=>hH i (Finset.mem_filter.mp hi).1)
 have hxB:x∉B:=by
  simp only [B,mem_iUnion,exists_prop,Finset.mem_filter]
  rintro ⟨i,⟨_,hxi⟩,ahZ⟩
  exact hxi ahZ
 apply awc hF hx hB.isOpen_compl hxB
 intro D afE FX hxD uc RN
 have aq:D ⊆ ⋃ i∈s,⋃ (_:x∈H i),H i:=by
  intro y hy
  obtain ⟨i,hi,hyi⟩:=mem_iUnion₂.mp (uc hy).1
  have hxi:x∈H i:=by
   by_contra hn
   exact (uc hy).2 (mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩,hyi⟩)
  exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion.mpr ⟨hxi,hyi⟩⟩
 have gm:D⊆{x}:=by
  rw [← Ug]
  exact FX.isPreconnected.subset_connectedComponentIn hxD aq
 exact RN.not_subsingleton (fun _ ha _ hb=>(mem_singleton_iff.mp (gm ha)).trans
  (mem_singleton_iff.mp (gm hb)).symm)
lemma B2
  {X Y:Type} [TopologicalSpace X] (G:Set X) (π:X->Y)
  (hs:Function.Surjective π)
  (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) :
  ∀ y,IsConnected (π ⁻¹' {y}):=by
 intro y
 obtain ⟨x,rfl⟩:=hs y
 by_cases hx:x∈G
 ·have heq:π ⁻¹' {π x}={x}:=by
   ext z
   constructor
   ·intro hz
    rcases (hr x z).mp (show π x=π z from hz.symm) with heq | ⟨hx',_⟩
    ·exact heq.symm
    ·exact (hx' hx).elim
   ·rintro rfl
    rfl
  rw [heq]
  exact isConnected_singleton
 ·have heq:π ⁻¹' {π x}=connectedComponentIn Gᶜ x:=by
   ext z
   constructor
   ·intro hz
    rcases (hr x z).mp (show π x=π z from hz.symm) with heq | ⟨_,hz'⟩
    ·exact heq ▸ mem_connectedComponentIn hx
    ·exact hz'
   ·intro hz
    exact ((hr x z).mpr (Or.inr ⟨hx,hz⟩)).symm
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hx
end J
section J
open scoped Manifold ContDiff
set_option maxHeartbeats 480000 in
lemma QZ
  {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F V:Set X} (hF:IsClosed F) {x:X} (hx:x∈F)
  (ij:connectedComponentIn F x={x})
  (hV:IsOpen V) (hxV:x∈V) :
  ∃ A:Set X,IsCompact A∧x∈A∧A⊆F∧A⊆V∧IsClosed (F \ A):=by
 let:CompactSpace F:=isCompact_iff_compactSpace.mp hF.isCompact
 let xf:F:=⟨x,hx⟩
 have hcomp:connectedComponent xf={xf}:=by
  apply Set.Subset.antisymm
  ·intro y hy
   have hy':y.val∈connectedComponentIn F x:=by
    rw [connectedComponentIn_eq_image hx]
    exact ⟨y,hy,rfl⟩
   rw [ij] at hy'
   exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hy'))
  ·exact singleton_subset_iff.mpr mem_connectedComponent
 obtain ⟨B,hB,hxB,hBV⟩:=aAX xf hcomp
  (hV.preimage continuous_subtype_val) hxV
 let A:Set X:=Subtype.val '' B
 have gl:F \ A=Subtype.val '' Bᶜ:=by
  ext y
  constructor
  ·rintro ⟨hyF,hyA⟩
   exact ⟨⟨y,hyF⟩,fun h=>hyA ⟨⟨y,hyF⟩,h,rfl⟩,rfl⟩
  ·rintro ⟨y,hy,rfl⟩
   refine ⟨y.property,?_⟩
   rintro ⟨z,hz,hzy⟩
   have aVN:z=y:=Subtype.ext hzy
   exact hy (aVN ▸ hz)
 refine ⟨A,hB.isClosed.isCompact.image continuous_subtype_val,
  ⟨xf,hxB,rfl⟩,?_,?_,?_⟩
 ·rintro _ ⟨y,_,rfl⟩
  exact y.property
 ·rintro _ ⟨y,hy,rfl⟩
  exact hBV hy
 ·rw [gl]
  exact hF.isClosedMap_subtype_val _ hB.isOpen.isClosed_compl
lemma oG {K:Set Sphere} (hK:IsClosed K) (aU:OnePoint.infty∉K) :
  IsCompact (((↑):ℂ->Sphere) ⁻¹' K):=
 ((OnePoint.isClosed_iff_of_notMem aU).mp hK).2
end J
section J
open Metric
open scoped OnePoint
set_option maxHeartbeats 480000 in
lemma anK
  {X:Type} [TopologicalSpace X] [T1Space X]
  {S A B U:Set X} {p:X} (hp:p∉S)
  (a1:IsPreconnected (insert p S))
  (hA:IsClosed A) (hB:IsClosed B) (ay:S⊆A∪B)
  (hAB:S∩(A∩B) = ∅) (hU:U∈𝓝 p)
  (aNo:U \ {p}⊆A):S⊆A:=by
 have hpB:p∉closure (S∩B):=by
  intro h
  obtain ⟨z,hzU,hzS,hzB⟩:=mem_closure_iff_nhds.mp h U hU
  have hzp:z≠p:=fun heq=>hp (heq ▸ hzS)
  have hzA:=aNo ⟨hzU,by simpa using hzp⟩
  have aI:z∈S∩(A∩B):=⟨hzS,hzA,hzB⟩
  simp only [hAB,mem_empty_iff_false] at aI
 let A':=closure (S∩A)∪{p}
 let B':=closure (S∩B)
 have eE:insert p S⊆A'∪B':=by
  intro z hz
  rcases hz with rfl | hz
  ·exact Or.inl (Or.inr rfl)
  ·rcases ay hz with hzA | hzB
   ·exact Or.inl (Or.inl (subset_closure ⟨hz,hzA⟩))
   ·exact Or.inr (subset_closure ⟨hz,hzB⟩)
 have av:insert p S∩(A'∩B') = ∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz,hzA,hzB⟩
  rcases hz with rfl | hz
  ·exact hpB hzB
  ·have aVj:z∈A:=by
    rcases hzA with hzA | hzA
    ·exact closure_minimal inter_subset_right hA hzA
    ·exact (hp (mem_singleton_iff.mp hzA ▸ hz)).elim
   have Vg:z∈B:=closure_minimal inter_subset_right hB hzB
   have aI:z∈S∩(A∩B):=⟨hz,aVj,Vg⟩
   simp only [hAB,mem_empty_iff_false] at aI
 have dR:=(isPreconnected_iff_subset_of_disjoint_closed.mp a1) A' B'
  (isClosed_closure.union isClosed_singleton) isClosed_closure eE av
 rcases dR with dR | dR
 ·intro z hz
  rcases dR (Or.inr hz) with hzA | hzA
  ·exact closure_minimal inter_subset_right hA hzA
  ·exact (hp (mem_singleton_iff.mp hzA ▸ hz)).elim
 ·exact (hpB (dR (Or.inl rfl))).elim
lemma a02
  {X:Type} [TopologicalSpace X] [T1Space X]
  {S U:Set X} {p:X} (hp:p∉S)
  (a1:IsPreconnected (insert p S)) (hU:U∈𝓝 p)
  (hUS:U \ {p}⊆S) (Uj:IsPreconnected (U \ {p})) :
  IsPreconnected S:=by
 apply isPreconnected_iff_subset_of_disjoint_closed.mpr
 intro A B hA hB ay hAB
 have nO:=(isPreconnected_iff_subset_of_disjoint_closed.mp Uj)
  A B hA hB (hUS.trans ay) (by
   apply eq_empty_iff_forall_notMem.mpr
   rintro z ⟨hz,hzA,hzB⟩
   have aI:z∈S∩(A∩B):=⟨hUS hz,hzA,hzB⟩
   simp only [hAB,mem_empty_iff_false] at aI)
 rcases nO with nO | nO
 ·exact Or.inl (anK hp a1 hA hB ay hAB hU nO)
 ·right
  apply anK hp a1 hB hA
   (by simpa only [union_comm] using ay) _ hU nO
  simpa only [inter_comm A B] using hAB
lemma M9 {R:ℝ} (hR:0≤R) :
  IsConnected (closedBall (0:ℂ) R)ᶜ:=by
 let g:ℂ × ℝ->ℂ:=fun p=>p.2 • p.1
 have hg:Continuous g:=continuous_snd.smul continuous_fst
 have heq:g '' (sphere (0:ℂ) 1 ×ˢ Ioi R)=(closedBall (0:ℂ) R)ᶜ:=by
  ext z
  constructor
  ·rintro ⟨⟨w,r⟩,⟨hw,hr⟩,rfl⟩
   have hw': ‖w‖ = 1:=mem_sphere_zero_iff_norm.mp hw
   have hr0:0<r:=hR.trans_lt hr
   simpa [g,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,hw'] using hr
  ·intro hz
   have hz':R < ‖z‖:=by simpa using hz
   have hn: ‖z‖ ≠ 0:=(hR.trans_lt hz').ne'
   refine ⟨(‖z‖⁻¹ • z,‖z‖),⟨?_,hz'⟩,?_⟩
   ·apply mem_sphere_zero_iff_norm.mpr
    simp [hn]
   ·simp [g,hn]
 rw [← heq]
 exact ((isConnected_sphere (by rw [Complex.rank_real_complex];norm_num)
  (0:ℂ) zero_le_one).prod isConnected_Ioi).image g hg.continuousOn
set_option maxHeartbeats 480000 in
lemma zH {K:Set Sphere}
  (hK:IsPreconnected K) (aU: ∞ ∈ interior K) :
  IsPreconnected (((↑):ℂ->Sphere) ⁻¹' K) ∧
   ¬ Bornology.IsBounded (((↑):ℂ->Sphere) ⁻¹' K):=by
 have bh:=(OnePoint.isOpen_iff_of_mem aU).mp isOpen_interior
 obtain ⟨R,hR,hbound⟩:=bh.2.isBounded.exists_pos_norm_lt
 let E:Set ℂ:=(closedBall (0:ℂ) R)ᶜ
 let U:Set Sphere:=(((↑):ℂ->Sphere) '' closedBall (0:ℂ) R)ᶜ
 have ue:IsOpen U:=
  (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall,isCompact_closedBall _ _⟩).isOpen_compl
 have s0:(∞: Sphere)∈U:=OnePoint.infty_notMem_image_coe
 have afU:U \ {∞}=((↑):ℂ->Sphere) '' E:=by
  ext p
  cases p using OnePoint.rec with
  | infty=> simp [U]
  | coe z=> simp [U,E,OnePoint.coe_injective.mem_set_image]
 have hEs:E⊆((↑):ℂ->Sphere) ⁻¹' K:=by
  intro z hz
  by_contra hzK
  have aVH:z∈(((↑):ℂ->Sphere) ⁻¹' interior K)ᶜ:=by
   intro h
   apply hzK
   change (z:Sphere)∈K
   exact interior_subset h
  have hn:R < ‖z‖:=by simpa [E] using hz
  exact (not_lt_of_ge (hbound z aVH).le) hn
 have Uj:IsPreconnected (U \ {∞}):=by
  rw [afU]
  exact (M9 hR.le).isPreconnected.image _
   OnePoint.continuous_coe.continuousOn
 have iM:insert (∞: Sphere) (K \ {∞})=K:=by
  rw [insert_sdiff_singleton,insert_eq_of_mem (interior_subset aU)]
 have aH:IsPreconnected (K \ {∞}):=by
  apply a02
   (by simp) (iM.symm ▸ hK) (ue.mem_nhds s0) _ Uj
  rw [afU]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hEs hz,by simp⟩
 have dm:((↑):ℂ->Sphere) '' (((↑):ℂ->Sphere) ⁻¹' K)=K \ {∞}:=by
  ext p
  cases p using OnePoint.rec with
  | infty=> simp
  | coe z=> simp [OnePoint.coe_injective.mem_set_image]
 refine ⟨OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
  (dm.symm ▸ aH),?_⟩
 intro hb
 have bV:Bornology.IsBounded (closedBall (0:ℂ) R):=isBounded_closedBall
 have nU:=bV.union (hb.subset hEs)
 rw [union_compl_self] at nU
 exact NormedSpace.unbounded_univ ℝ ℂ nU
lemma a9s
  {X:Type} [TopologicalSpace X]
  (π:Sphere->X) (hπ:Continuous π) (au:IsClosedMap π)
  (ar:Surjective π) (qZ: ∀ x,IsConnected (π ⁻¹' {x}))
  {V:Set X} (hV:IsOpen V) (k4:IsConnected Vᶜ)
  (aU:π ∞ ∉ closure V) :
  IsPreconnected ((fun z:ℂ=>π (z:Sphere)) ⁻¹' V)ᶜ ∧
   ¬ Bornology.IsBounded ((fun z:ℂ=>π (z:Sphere)) ⁻¹' V)ᶜ:=by
 have hK:IsConnected (π ⁻¹' Vᶜ):=
  (au.isQuotientMap hπ ar).isCoinducing.isConnected_preimage_of_isClosed
   qZ hV.isClosed_compl k4
 have TW:π ⁻¹' (closure V)ᶜ∈𝓝 (∞: Sphere):=
  (isClosed_closure.isOpen_compl.preimage hπ).mem_nhds aU
 have eb:π ⁻¹' Vᶜ∈𝓝 (∞: Sphere):=
  Filter.mem_of_superset TW (preimage_mono (compl_subset_compl.mpr subset_closure))
 have h:=zH hK.isPreconnected
  (mem_interior_iff_mem_nhds.mpr eb)
 simpa only [preimage_compl,preimage_preimage,Function.comp_def] using h
lemma IZ
  {X:Type} [TopologicalSpace X]
  (G:Set Sphere) (π:Sphere->X) (hπ:Continuous π)
  (au:IsClosedMap π) (ar:Surjective π)
  (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x))
  {V:Set X} (hV:IsOpen V) (k4:IsConnected Vᶜ)
  (aU:π ∞ ∉ closure V) :
  IsPreconnected ((fun z:ℂ=>π (z:Sphere)) ⁻¹' V)ᶜ ∧
   ¬ Bornology.IsBounded ((fun z:ℂ=>π (z:Sphere)) ⁻¹' V)ᶜ:=
 a9s π hπ au ar
  (B2 G π ar hr) hV k4 aU
end J
section J
open scoped Manifold ContDiff
lemma Q5
  {X I:Type} [TopologicalSpace X] {S:Set X} (hS:IsConnected S)
  (U:I->Set X) (hU: ∀ i,IsOpen (U i))
  (hd:Pairwise (Disjoint on U)) (ay:S ⊆ ⋃ i,U i) :
  ∃ i,S⊆U i:=by
 classical
 obtain ⟨x,hx⟩:=hS.nonempty
 obtain ⟨i,hxi⟩:=mem_iUnion.mp (ay hx)
 let V:Set X:=⋃ j∈({i}ᶜ:Set I),U j
 have hV:IsOpen V:=isOpen_biUnion (fun j _=>hU j)
 have hUV:Disjoint (U i) V:=by
  apply Set.disjoint_left.mpr
  intro z hz hzV
  obtain ⟨j,hj,hzj⟩:=mem_iUnion₂.mp hzV
  exact Set.disjoint_left.mp (hd (fun h=>hj (mem_singleton_iff.mpr h.symm))) hz hzj
 have hSC:S⊆U i∪V:=by
  intro z hz
  obtain ⟨j,hzj⟩:=mem_iUnion.mp (ay hz)
  by_cases hji:j=i
  ·exact Or.inl (hji ▸ hzj)
  ·exact Or.inr (mem_iUnion₂.mpr ⟨j,by simpa using hji,hzj⟩)
 rcases hS.isPreconnected.subset_or_subset (hU i) hV hUV hSC with h | h
 ·exact ⟨i,h⟩
 ·exact (Set.disjoint_left.mp hUV hxi (h hx)).elim
lemma ajG
  {X:Type} (π:Sphere->X) (qZ: ∀ x,IsConnected (π ⁻¹' {x}))
  {x:X} (hne:π OnePoint.infty≠x) :
  IsConnected {z:ℂ | π (z:Sphere)=x}:=by
 have heq:((↑):ℂ->Sphere) '' {z:ℂ | π (z:Sphere)=x}=π ⁻¹' {x}:=by
  ext p
  cases p using OnePoint.rec with
  | infty=> simp [hne]
  | coe z=> simp [OnePoint.coe_injective.mem_set_image]
 have a1:IsConnected (((↑):ℂ->Sphere) '' {z:ℂ | π (z:Sphere)=x}):=
  heq.symm ▸ qZ x
 refine ⟨?_,OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
  a1.isPreconnected⟩
 obtain ⟨p,hp⟩:=a1.nonempty
 obtain ⟨z,hz,_⟩:=hp
 exact ⟨z,hz⟩
set_option maxHeartbeats 480000 in
lemma Pk.aFx {X:Type} {π:Sphere->X} {x:X} {V F:Set X} {G:Set Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let Pk {X:Type} (π:Sphere->X) (x:X)
   (V F:Set X) (G:Set Sphere):Prop:=
  ∃ (f:ℂ->ℝ) (t:ℝ)
   (γ:ConnectedComponents {z // f z=t}->Circle->ℂ)
   (H:ConnectedComponents {z // f z=t}->ℂ ≃ₜ ℂ)
   (s:Set (ConnectedComponents {z // f z=t})),
   s.Finite ∧
   (∀ z:ℂ,π (z:Sphere)=x->z ∈ ⋃ i∈s,ag (H i)) ∧
   s.Pairwise (fun i j=>Disjoint (closure (ag (H i)))
    (closure (ag (H j)))) ∧
   (∀ i∈s,closure (ag (H i)) ⊆
    (fun z:ℂ=>π (z:Sphere)) ⁻¹' V) ∧
   ∀ i∈s,ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ (γ i) ∧
    Topology.IsEmbedding (γ i)∧frontier (ag (H i))=range (γ i) ∧
    (∀ z∈frontier (ag (H i)),(z:Sphere)∈G∧π (z:Sphere)∉F)
 ∀ (ay:Pk π x V F G) (b7:IsConnected {z:ℂ | π (z:Sphere)=x}),∃ (H:ℂ ≃ₜ ℂ) (γ:Circle->ℂ),
   {z:ℂ | π (z:Sphere)=x}⊆ag H ∧
   closure (ag H)⊆(fun z:ℂ=>π (z:Sphere)) ⁻¹' V ∧
   ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ γ∧Topology.IsEmbedding γ ∧
   frontier (ag H)=range γ ∧
   ∀ z∈frontier (ag H),(z:Sphere)∈G∧π (z:Sphere)∉F:=by
 intro ag Pk ay b7
 classical
 obtain ⟨f,t,γ,H,s,_,eE,hd,ds,eF⟩:=ay
 have eC:Pairwise (Disjoint on fun i:s=>ag (H i)):=by
  intro i j hij
  exact (hd i.property j.property (fun h=>hij (Subtype.ext h))).mono
   subset_closure subset_closure
 have aNF:{z:ℂ | π (z:Sphere)=x} ⊆ ⋃ i:s,ag (H i):=by
  intro z hz
  obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.mp (eE z hz)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hzi⟩
 obtain ⟨i,hi⟩:=Q5 b7
  (fun i:s=>ag (H i)) (fun i=>b2 (H i)) eC aNF
 exact ⟨H i,γ i,hi,ds i i.property,eF i i.property⟩
end J
lemma anu
  {X Y:Type} [TopologicalSpace X]
  (π:X->Y) (qZ: ∀ y,IsPreconnected (π ⁻¹' {y}))
  {U:Set X} (hU:IsOpen U)
  (fw: ∀ p∈frontier U,∀ q,π q=π p->q=p) :
  π ⁻¹' (π '' U)=U:=by
 apply Set.Subset.antisymm
 ·rintro q ⟨p,hp,hpq⟩
  let K:Set X:=π ⁻¹' {π p}
  have hpK:p∈K:=rfl
  have bR:Disjoint K (frontier U):=by
   apply Set.disjoint_left.mpr
   intro z hz i1
   have hpz:p=z:=fw z i1 p hz.symm
   have Mf:p∈frontier U:=hpz.symm ▸ i1
   rw [hU.frontier_eq] at Mf
   exact Mf.2 hp
  have kP:K⊆U∨K⊆(closure U)ᶜ:=by
   apply (qZ (π p)).subset_or_subset hU isClosed_closure.isOpen_compl
   ·exact Set.disjoint_left.mpr (fun z hz hz'=>hz' (subset_closure hz))
   ·intro z hz
    by_cases hzU:z∈U
    ·exact Or.inl hzU
    ·right
     intro pl
     apply Set.disjoint_left.mp bR hz
     rw [hU.frontier_eq]
     exact ⟨pl,hzU⟩
  rcases kP with hin | eL
  ·exact hin hpq.symm
  ·exact (eL hpK (subset_closure hp)).elim
 ·exact subset_preimage_image π U
lemma qC (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 closure (((↑):ℂ->Sphere) '' ag H) =
   ((↑):ℂ->Sphere) '' closure (ag H):=by
 intro ag
 apply Set.Subset.antisymm
 ·apply closure_minimal (image_mono subset_closure)
  exact OnePoint.isClosed_image_coe.mpr
   ⟨isClosed_closure,fM H⟩
 ·exact image_closure_subset_closure_image OnePoint.continuous_coe
lemma qQ (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 frontier (((↑):ℂ->Sphere) '' ag H) =
   ((↑):ℂ->Sphere) '' frontier (ag H):=by
 intro ag
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have qC: ∀ (H:ℂ ≃ₜ ℂ),closure (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' closure (ag H):=@qC
 have ho:IsOpen (((↑):ℂ->Sphere) '' ag H):=
  OnePoint.isOpen_image_coe.mpr (b2 H)
 rw [ho.frontier_eq,qC,
  (b2 H).frontier_eq,Set.image_sdiff OnePoint.coe_injective]
lemma tB {Y:Type} (G:Set Sphere) (π:Sphere->Y) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ z∈frontier (ag H),(z:Sphere)∈G),π ⁻¹' (π '' (((↑):ℂ->Sphere) '' ag H)) =
   ((↑):ℂ->Sphere) '' ag H:=by
 intro ag aV
 have qQ: ∀ (H:ℂ ≃ₜ ℂ),frontier (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' frontier (ag H):=@qQ
 apply anu π
  (fun y=>(B2 G π ar hr y).isPreconnected)
  (OnePoint.isOpen_image_coe.mpr (b2 H))
 intro p hp q hqp
 rw [qQ] at hp
 obtain ⟨z,hz,rfl⟩:=hp
 rcases (hr (z:Sphere) q).mp hqp.symm with heq | ⟨tf,_⟩
 ·exact heq.symm
 ·exact (tf (aV z hz)).elim
lemma AX {Y:Type} [TopologicalSpace Y] (G:Set Sphere) (π:Sphere->Y) (hπ:Continuous π) (au:IsClosedMap π) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
  x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ z∈frontier (ag H),(z:Sphere)∈G),IsOpen (π '' (((↑):ℂ->Sphere) '' ag H)):=by
 intro ag aV
 apply (au.isQuotientMap hπ ar).isOpen_preimage.mp
 rw [tB G π ar hr H aV]
 exact OnePoint.isOpen_image_coe.mpr (b2 H)
section J
open Metric
open scoped OnePoint
lemma Wd {S:Set ℂ}
  (hS: ¬ Bornology.IsBounded S) :
  (∞: Sphere)∈closure (((↑):ℂ->Sphere) '' S):=by
 by_contra h
 have hc:=oG isClosed_closure h
 apply hS
 apply hc.isBounded.subset
 intro z hz
 exact subset_closure (mem_image_of_mem _ hz)
lemma ajF (c:ℂ) {R:ℝ} (hR:0≤R) :
  IsConnected (closedBall c R)ᶜ:=by
 have heq:(fun z:ℂ=>z+c) '' (closedBall (0:ℂ) R)ᶜ=(closedBall c R)ᶜ:=by
  ext z
  constructor
  ·rintro ⟨w,hw,rfl⟩
   simpa [mem_closedBall,dist_eq_norm] using hw
  ·intro hz
   refine ⟨z - c,?_,sub_add_cancel z c⟩
   simpa [mem_closedBall,dist_eq_norm] using hz
 rw [← heq]
 exact (M9 hR).image _
  (continuous_id.add_const c).continuousOn
lemma aqs (c:ℂ) (R:ℝ) :
  ¬ Bornology.IsBounded (closedBall c R)ᶜ:=by
 intro h
 have hb:=(isBounded_closedBall (x:=c) (r:=R)).union h
 rw [union_compl_self] at hb
 exact NormedSpace.unbounded_univ ℝ ℂ hb
lemma a0G (c:ℂ) {R:ℝ} (hR:0≤R) :
  IsConnected ((((↑):ℂ->Sphere) '' closedBall c R)ᶜ):=by
 let E:Set ℂ:=(closedBall c R)ᶜ
 have hE:IsConnected (((↑):ℂ->Sphere) '' E):=
  (ajF c hR).image _
   OnePoint.continuous_coe.continuousOn
 have R2:(∞: Sphere)∈closure (((↑):ℂ->Sphere) '' E):=
  Wd (aqs c R)
 apply hE.subset_closure
 ·rintro p ⟨z,hz,rfl⟩
  simpa [E,OnePoint.coe_injective.mem_set_image] using hz
 ·intro p hp
  cases p using OnePoint.rec with
  | infty=>exact R2
  | coe z =>
   apply subset_closure
   exact mem_image_of_mem _ (by simpa [E,OnePoint.coe_injective.mem_set_image] using hp)
lemma WE (c:ℂ) {R:ℝ} (hR:0<R) :
  IsConnected ((((↑):ℂ->Sphere) '' ball c R)ᶜ):=by
 have hE:IsConnected (ball c R)ᶜ:=by
  have hc:=(ajF c hR.le).closure
  simpa only [closure_compl,interior_closedBall c hR.ne'] using hc
 have hi:IsConnected (((↑):ℂ->Sphere) '' (ball c R)ᶜ):=
  hE.image _ OnePoint.continuous_coe.continuousOn
 have hu: ¬ Bornology.IsBounded (ball c R)ᶜ:=fun h =>
  aqs c R (h.subset (compl_subset_compl.mpr ball_subset_closedBall))
 have R2:=Wd hu
 apply hi.subset_closure
 ·rintro p ⟨z,hz,rfl⟩
  simpa [OnePoint.coe_injective.mem_set_image] using hz
 ·intro p hp
  cases p using OnePoint.rec with
  | infty=>exact R2
  | coe z =>
   apply subset_closure
   exact mem_image_of_mem _ (by simpa [OnePoint.coe_injective.mem_set_image] using hp)
set_option maxHeartbeats 480000 in
lemma K5
  {W:Set Sphere} (hW:IsOpen W) {x:Sphere} (hx:x∈W) :
  ∃ V:Set Sphere,IsOpen V∧x∈V∧closure V⊆W∧IsConnected Vᶜ:=by
 cases x using OnePoint.rec with
 | coe z =>
  have hn:((↑):ℂ->Sphere) ⁻¹' W∈𝓝 z:=
   (hW.preimage OnePoint.continuous_coe).mem_nhds hx
  obtain ⟨r,hr,bV⟩:=nhds_basis_closedBall.mem_iff.mp hn
  let V:Set Sphere:=((↑):ℂ->Sphere) '' ball z r
  have hcl:closure V=((↑):ℂ->Sphere) '' closedBall z r:=by
   apply Set.Subset.antisymm
   ·apply closure_minimal (image_mono ball_subset_closedBall)
    exact OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall,isCompact_closedBall _ _⟩
   ·rw [← closure_ball z hr.ne']
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  refine ⟨V,OnePoint.isOpen_image_coe.mpr isOpen_ball,
   mem_image_of_mem _ (mem_ball_self hr),?_,WE z hr⟩
  rw [hcl]
  rintro p ⟨w,hw,rfl⟩
  exact bV hw
 | infty =>
  have hc:=(OnePoint.isOpen_iff_of_mem hx).mp hW
  obtain ⟨R,hR,hbound⟩:=hc.2.isBounded.exists_pos_norm_lt
  let V:Set Sphere:=(((↑):ℂ->Sphere) '' closedBall (0:ℂ) R)ᶜ
  let T:Set Sphere:=(((↑):ℂ->Sphere) '' ball (0:ℂ) R)ᶜ
  have hV:IsOpen V:=
   (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall,isCompact_closedBall _ _⟩).isOpen_compl
  have hT:IsClosed T:=(OnePoint.isOpen_image_coe.mpr isOpen_ball).isClosed_compl
  have hVT:V⊆T:=compl_subset_compl.mpr (image_mono ball_subset_closedBall)
  have hTW:T⊆W:=by
   intro p hp
   cases p using OnePoint.rec with
   | infty=>exact hx
   | coe z =>
    by_contra hzW
    have hzR:=hbound z hzW
    apply hp
    exact mem_image_of_mem _ (by simpa using hzR)
  refine ⟨V,hV,OnePoint.infty_notMem_image_coe,
   (closure_minimal hVT hT).trans hTW,?_⟩
  change IsConnected (((((↑):ℂ->Sphere) '' closedBall (0:ℂ) R)ᶜ)ᶜ)
  rw [compl_compl]
  exact (Metric.isConnected_closedBall hR.le).image _ OnePoint.continuous_coe.continuousOn
end J
section J
open Metric
lemma aHL {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ:MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (aRN: ∀ ε:ℝ,0<ε -> ∃ δ:ℝ,0<δ ∧
   ∀ C:Set X,IsCompact C->IsConnected C->ε≤diam C->δ≤μ.real C) :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 lG X:=by
 intro lG
 classical
 intro ε hε
 obtain ⟨δ,hδ,ee⟩:=aRN ε hε
 obtain ⟨N,hN⟩:=exists_nat_gt (μ.real univ/δ)
 refine ⟨N,?_⟩
 intro S hS av
 have hsum:(S.card:ℝ)*δ ≤ ∑ C∈S,μ.real C:=by
  calc
   (S.card:ℝ)*δ = ∑ C∈S,δ:=by simp
   _ ≤ ∑ C∈S,μ.real C:=
    Finset.sum_le_sum (fun C hC=>ee C (hS C hC).1 (hS C hC).2.1 (hS C hC).2.2)
 have nU:(∑ C∈S,μ.real C)≤μ.real univ:=
  MeasureTheory.sum_measureReal_le_measureReal_univ
   (fun C hC=>(hS C hC).1.isClosed.measurableSet) av
 have k6:(S.card:ℝ)≤μ.real univ/δ:=
  (le_div_iff₀ hδ).mpr (hsum.trans nU)
 exact_mod_cast (k6.trans_lt hN).le
lemma ae2 {X:Type} [MetricSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 ∀ (hbound:lG X) {ε:ℝ} (hε:0<ε) {S:Set (Set X)} (hS: ∀ C∈S,IsCompact C∧IsConnected C∧ε≤diam C) (av:S.Pairwise Disjoint),S.Finite:=by
 intro lG hbound ε hε S hS av
 classical
 obtain ⟨N,hN⟩:=hbound ε hε
 by_contra aL
 obtain ⟨T,hTS,k6⟩:=(show S.Infinite from aL).exists_subset_card_eq (N+1)
 have hle:=hN T (fun C hC=>hS C (hTS hC))
  (fun C hC D hD hne=>av (hTS hC) (hTS hD) hne)
 omega
lemma auw {X:Type} [TopologicalSpace X]
  {F:Set X} (hF:IsClosed F) (x:X):IsClosed (connectedComponentIn F x):=by
 by_cases hx:x∈F
 ·rw [connectedComponentIn_eq_image hx]
  exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
 ·rw [connectedComponentIn_eq_empty hx]
  exact isClosed_empty
lemma axH {X:Type} [MetricSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 ∀ (hbound:lG X) {S:Set (Set X)} (hS: ∀ C∈S,IsCompact C∧IsConnected C∧C.Nontrivial) (av:S.Pairwise Disjoint),S.Countable:=by
 intro lG hbound S hS av
 let T:ℕ->Set (Set X):=fun n=>{C∈S | 1/((n:ℝ)+1)≤diam C}
 have aH (n:ℕ):(T n).Finite:=
  ae2 hbound (by positivity)
   (fun C hC=>⟨(hS C hC.1).1,(hS C hC.1).2.1,hC.2⟩)
   (av.mono (fun _ hC=>hC.1))
 apply (Set.countable_iUnion (fun n=>(aH n).countable)).mono
 intro C hC
 obtain ⟨n,hn⟩:=exists_nat_one_div_lt (diam_pos (hS C hC).2.2 (hS C hC).1.isBounded)
 exact mem_iUnion.mpr ⟨n,hC,hn.le⟩
lemma acG {X:Type} [MetricSpace X] [CompactSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 ∀ (hbound:lG X),{C:Set X | (∃ x,C=connectedComponent x)∧C.Nontrivial}.Countable:=by
 intro lG hbound
 apply axH hbound
 ·rintro C ⟨⟨x,rfl⟩,hC⟩
  exact ⟨isClosed_connectedComponent.isCompact,isConnected_connectedComponent,hC⟩
 ·rintro C ⟨⟨x,rfl⟩,hx⟩ D ⟨⟨y,rfl⟩,hy⟩ hne
  apply Set.disjoint_left.mpr
  intro z hxz hyz
  exact hne ((connectedComponent_eq hxz).trans (connectedComponent_eq hyz).symm)
set_option maxHeartbeats 480000 in
lemma aur {X:Type} [MetricSpace X] [CompactSpace X] [PreconnectedSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 ∀ (hbound:lG X) (x:X) {r:ℝ} (hr:0<r),connectedComponentIn (closedBall x r) x∈𝓝 x:=by
 intro lG hbound x r hr
 classical
 let F:=closedBall x r
 let C₀:=connectedComponentIn F x
 by_cases ur:F=univ
 ·change C₀∈𝓝 x
  simp only [C₀,ur,connectedComponentIn_univ,
   PreconnectedSpace.connectedComponent_eq_univ]
  exact univ_mem
 have hF:IsClosed F:=isClosed_closedBall
 let S:Set (Set X):={C | ∃ y∈ball x (r/2),C=connectedComponentIn F y}
 have hyF {y:X} (hy:y∈ball x (r/2)):y∈F:=by
  change dist y x≤r
  have ff:dist y x<r/2:=hy
  linarith
 have hS: ∀ C∈S,IsCompact C∧IsConnected C∧r/2≤diam C:=by
  rintro C ⟨y,hy,rfl⟩
  have hc:IsCompact (connectedComponentIn F y):=(auw hF y).isCompact
  have a1:IsConnected (connectedComponentIn F y):=
   isConnected_connectedComponentIn_iff.mpr (hyF hy)
  obtain ⟨z,hzC,i1⟩:=Kv hF ur (hyF hy)
  have ah4:dist z x=r:=frontier_closedBall_subset_sphere i1
  have bkG:dist y x<r/2:=hy
  have eT:=dist_le_diam_of_mem hc.isBounded hzC (mem_connectedComponentIn (hyF hy))
  have Mu:=dist_triangle z y x
  exact ⟨hc,a1,by linarith⟩
 have av:S.Pairwise Disjoint:=by
  rintro C ⟨y,hy,rfl⟩ D ⟨z,hz,rfl⟩ hne
  apply Set.disjoint_left.mpr
  intro w hwy hwz
  exact hne ((connectedComponentIn_eq hwy).trans (connectedComponentIn_eq hwz).symm)
 have aLa:S.Finite:=ae2 hbound (by positivity) hS av
 let B:Set X:=⋃₀ (S \ {C₀})
 have RE:IsClosed B:=
  by unfold B;rw [Set.sUnion_eq_biUnion];exact aLa.sdiff.isClosed_biUnion (fun C hC=>(hS C hC.1).1.isClosed)
 have aUP:x∉B:=by
  rintro ⟨C,hC,hxC⟩
  have hne:C≠C₀:=by simpa using hC.2
  obtain ⟨y,hy,rfl⟩:=hC.1
  exact hne (connectedComponentIn_eq hxC)
 have aLr:ball x (r/2)∩Bᶜ∈𝓝 x:=
  inter_mem (ball_mem_nhds x (by positivity)) (RE.isOpen_compl.mem_nhds aUP)
 apply Filter.mem_of_superset aLr
 rintro y ⟨hy,hyB⟩
 have hCy:connectedComponentIn F y∈S:=⟨y,hy,rfl⟩
 have aU9:=mem_connectedComponentIn (hyF hy)
 have heq:connectedComponentIn F y=C₀:=by
  by_contra hne
  apply hyB
  exact ⟨connectedComponentIn F y,⟨hCy,by simpa using hne⟩,aU9⟩
 change y∈C₀
 rwa [← heq]
lemma a23 {X:Type} [MetricSpace X] [CompactSpace X] [PreconnectedSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 ∀ (hbound:lG X),LocallyConnectedSpace X:=by
 intro lG hbound
 apply locallyConnectedSpace_iff_connected_subsets.mpr
 intro x U hU
 obtain ⟨r,hr,aq⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hU
 exact ⟨connectedComponentIn (closedBall x r) x,
  aur hbound x hr,isPreconnected_connectedComponentIn,
  (connectedComponentIn_subset _ _).trans aq⟩
lemma lG.subtype {X:Type} [MetricSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 ∀ (hbound:lG X) (K:Set X),lG K:=by
 intro lG hbound K
 classical
 intro ε hε
 obtain ⟨N,hN⟩:=hbound ε hε
 refine ⟨N,?_⟩
 intro S hS av
 let e:Set K->Set X:=Set.image Subtype.val
 have he:Function.Injective e:=Subtype.val_injective.image_injective
 have GO:Isometry ((↑):K->X):=fun _ _=>rfl
 have hle:=hN (S.image e) (by
  intro C hC
  obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hC
  obtain ⟨hc,a1,eT⟩:=hS D hD
  refine ⟨hc.image continuous_subtype_val,
   a1.image Subtype.val continuous_subtype_val.continuousOn,?_⟩
  simpa only [e,GO.diam_image] using eT) (by
  intro C hC D hD hne
  obtain ⟨C',hC',rfl⟩:=Finset.mem_image.mp hC
  obtain ⟨D',hD',rfl⟩:=Finset.mem_image.mp hD
  exact (Set.disjoint_image_iff Subtype.val_injective).mpr
   (av C' hC' D' hD' (fun h=>hne (congrArg e h))))
 rwa [Finset.card_image_of_injective S he] at hle
lemma a26 {X:Type} [MetricSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 ∀ (hbound:lG X) {K:Set X} (hK:IsCompact K) (a1:IsConnected K),LocallyConnectedSpace K:=by
 intro lG hbound K hK a1
 have a23: ∀ {X:Type} [MetricSpace X] [CompactSpace X] [PreconnectedSpace X] (hbound:lG X),LocallyConnectedSpace X:=@a23
 let:CompactSpace K:=isCompact_iff_compactSpace.mp hK
 let:PreconnectedSpace K:=Subtype.preconnectedSpace a1.isPreconnected
 exact a23 (_root_.OMA.S_arxiv_2603_15098.lG.subtype hbound K)
end J
section J
open Metric
open scoped ENNReal
lemma ac7
  {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {C:Set X} (hC:IsPreconnected C) {p q:X} (hp:p∈C) (hq:q∈C) :
  ENNReal.ofReal (dist q p)≤(μH[1]:Measure X) C:=by
 have dm:IsPreconnected ((fun z=>dist z p) '' C):=
  hC.image _ (LipschitzWith.dist_left p).continuous.continuousOn
 have pg:Icc 0 (dist q p)⊆(fun z=>dist z p) '' C:=
  dm.Icc_subset ⟨p,hp,dist_self p⟩ ⟨q,hq,rfl⟩
 calc
  ENNReal.ofReal (dist q p)=(μH[1]:Measure ℝ) (Icc 0 (dist q p)):=by
   rw [hausdorffMeasure_real,Real.volume_Icc]
   simp only [sub_zero]
  _≤(μH[1]:Measure ℝ) ((fun z=>dist z p) '' C):=measure_mono pg
  _≤(μH[1]:Measure X) C:=by
   simpa using (LipschitzWith.dist_left p).hausdorffMeasure_image_le
    (show (0:ℝ)≤1 by norm_num) C
set_option maxHeartbeats 480000 in
lemma bbM
  {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {C G:Set X} (cH:IsCompact C) (a1:IsConnected C)
  {p:X} (hp:p∈C) {r:ℝ} (hr:0<r)
  (bV:closedBall p r⊆G) (Tk: ∃ q∈C,r<dist q p) :
  ENNReal.ofReal r≤(μH[1]:Measure X) (C∩G):=by
 classical
 let:CompactSpace C:=isCompact_iff_compactSpace.mp cH
 let:PreconnectedSpace C:=Subtype.preconnectedSpace a1.isPreconnected
 let pc:C:=⟨p,hp⟩
 let F:Set C:=Subtype.val ⁻¹' closedBall p r
 have aJ8:IsClosed F:=isClosed_closedBall.preimage continuous_subtype_val
 have hpF:pc∈F:=by
  change dist p p≤r
  simpa using hr.le
 have ur:F≠univ:=by
  obtain ⟨q,hq,Un⟩:=Tk
  intro heq
  have hqF:(⟨q,hq⟩:C)∈F:=by rw [heq];trivial
  exact (not_le.mpr Un) hqF
 obtain ⟨z,hz,i1⟩:=Kv aJ8 ur hpF
 have aVq:z.val∈frontier (closedBall p r):=
  continuous_subtype_val.frontier_preimage_subset _ i1
 have ah4:dist z.val p=r:=frontier_closedBall_subset_sphere aVq
 let K:=connectedComponentIn F pc
 let D:Set X:=Subtype.val '' K
 have FX:IsPreconnected D:=
  isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
 have hpD:p∈D:=⟨pc,mem_connectedComponentIn hpF,rfl⟩
 have hzD:z.val∈D:=⟨z,hz,rfl⟩
 have uc:D⊆C∩G:=by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w.property,bV (connectedComponentIn_subset F pc hw)⟩
 calc
  ENNReal.ofReal r=ENNReal.ofReal (dist z.val p):=congrArg _ ah4.symm
  _≤(μH[1]:Measure X) D:=
   ac7 FX hpD hzD
  _≤(μH[1]:Measure X) (C∩G):=measure_mono uc
lemma aHM {X Y:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (π:Y->X) (hπ:Continuous π) (ar:Function.Surjective π) (b7: ∀ x,IsConnected (π ⁻¹' {x})) {G:Set Y} (iK:(μH[1]:Measure Y) G < ∞) (dT: ∀ ε:ℝ,0<ε -> ∃ r:ℝ,0<r ∧
   ∀ C:Set X,IsCompact C->IsConnected C->ε≤diam C →
    ∃ p∈π ⁻¹' C,closedBall p r⊆G ∧ ∃ q∈π ⁻¹' C,r<dist q p) :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 lG X:=by
 intro lG
 let ν:Measure Y:=(μH[1]:Measure Y).restrict G
 let:IsFiniteMeasure ν:=isFiniteMeasure_restrict.mpr iK.ne
 let μ:Measure X:=ν.map π
 apply aHL μ
 intro ε hε
 obtain ⟨r,hr,aNK⟩:=dT ε hε
 refine ⟨r,hr,?_⟩
 intro C cH a1 eT
 obtain ⟨p,hp,bV,Tk⟩:=aNK C cH a1 eT
 have afA:MeasurableSet C:=cH.isClosed.measurableSet
 have aR0:IsCompact (π ⁻¹' C):=(cH.isClosed.preimage hπ).isCompact
 have aR1:IsConnected (π ⁻¹' C):=
  Topology.IsCoinducing.isConnected_preimage_of_isClosed b7
   (hπ.isClosedMap.isQuotientMap hπ ar).isCoinducing cH.isClosed a1
 have ee:=bbM
  aR0 aR1 hp hr bV Tk
 have aWW:μ C=(μH[1]:Measure Y) ((π ⁻¹' C)∩G):=by
  change ν.map π C=_
  rw [Measure.map_apply hπ.measurable afA]
  exact Measure.restrict_apply (afA.preimage hπ.measurable)
 have aRM:ENNReal.ofReal r≤μ C:=aWW.symm ▸ ee
 have gd:=ENNReal.toReal_mono (measure_ne_top μ C) aRM
 simpa only [ENNReal.toReal_ofReal hr.le,measureReal_def] using gd
lemma axq
  {X ι:Type} [MetricSpace X] [CompactSpace X]
  {F C:Set X} (U:ι->Set X) (eU: ∀ i,IsOpen (U i))
  (av:Pairwise (Disjoint on U)) (ay:Fᶜ ⊆ ⋃ i,U i)
  {ε:ℝ} (bh: ∀ i,diam (U i)<ε)
  (a1:IsConnected C) (eT:ε≤diam C):(C∩F).Nonempty:=by
 classical
 by_contra kx
 have hCU:C ⊆ ⋃ i,U i:=by
  intro x hx
  apply ay
  intro hxF
  exact kx ⟨x,hx,hxF⟩
 obtain ⟨x,hx⟩:=a1.nonempty
 obtain ⟨i,hi⟩:=mem_iUnion.mp (hCU hx)
 let V:Set X:=⋃ j:{j:ι // j≠i},U j.val
 have aLs:IsOpen V:=isOpen_iUnion (fun j=>eU j.val)
 have hiV:Disjoint (U i) V:=by
  apply disjoint_iUnion_right.mpr
  intro j
  exact av j.property.symm
 have U0:C⊆U i∪V:=by
  intro y hy
  obtain ⟨j,hj⟩:=mem_iUnion.mp (hCU hy)
  by_cases hji:j=i
  ·exact Or.inl (hji ▸ hj)
  ·exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
 have hCi:=a1.isPreconnected.subset_left_of_subset_union
  (eU i) aLs hiV U0 ⟨x,hx,hi⟩
 have hd:diam C≤diam (U i):=
  diam_mono hCi (isCompact_univ.isBounded.subset (subset_univ _))
 exact (not_lt_of_ge (eT.trans hd)) (bh i)
set_option maxHeartbeats 480000 in
lemma biO
  {X Y:Type} [MetricSpace X] [MetricSpace Y] [CompactSpace Y]
  (π:Y->X) (hπ:Continuous π) (ar:Function.Surjective π)
  {G K:Set Y} (hG:IsOpen G) (hK:IsCompact K) (hKG:K⊆G)
  {ε:ℝ} (hε:0<ε)
  (d0: ∀ C:Set X,IsCompact C->IsConnected C->ε≤diam C →
   (C∩π '' K).Nonempty) :
  ∃ r:ℝ,0<r ∧ ∀ C:Set X,
   IsCompact C->IsConnected C->ε≤diam C →
   ∃ p∈π ⁻¹' C,closedBall p r⊆G ∧ ∃ q∈π ⁻¹' C,r<dist q p:=by
 obtain ⟨ρ,hρ,AB⟩:=hK.exists_cthickening_subset_open hG hKG
 obtain ⟨δ,hδ,bh⟩:=Metric.uniformContinuous_iff.mp
  (CompactSpace.uniformContinuous_of_continuous hπ) (ε/3) (by positivity)
 let r:=min ρ (δ/2)
 have hr:0<r:=lt_min hρ (half_pos hδ)
 refine ⟨r,hr,?_⟩
 intro C cH a1 eT
 obtain ⟨x,hxC,p,hpK,hpx⟩:=d0 C cH a1 eT
 have hpC:p∈π ⁻¹' C:=by simpa only [mem_preimage,hpx] using hxC
 refine ⟨p,hpC,?_,?_⟩
 ·exact (closedBall_subset_closedBall (min_le_left ρ (δ/2))).trans
   ((closedBall_subset_cthickening hpK ρ).trans AB)
 ·by_contra hno
  push Not at hno
  have aJC:C⊆closedBall (π p) (ε/3):=by
   intro y hy
   obtain ⟨q,hq⟩:=ar y
   have hqC:q∈π ⁻¹' C:=by simpa only [mem_preimage,hq] using hy
   have hqp:dist q p<δ:=
    (hno q hqC).trans_lt ((min_le_right ρ (δ/2)).trans_lt (half_lt_self hδ))
   have ff:=bh hqp
   change dist y (π p)≤ε/3
   exact hq ▸ ff.le
  have hd:=diam_le_of_subset_closedBall (by positivity:0≤ε/3) aJC
  linarith
lemma aHJ {X Y:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (π:Y->X) (hπ:Continuous π) (ar:Function.Surjective π) (b7: ∀ x,IsConnected (π ⁻¹' {x})) {G:Set Y} (hG:IsOpen G) (iK:(μH[1]:Measure Y) G < ∞) (aNE: ∀ ε:ℝ,0<ε -> ∃ K:Set Y,
   IsCompact K∧K⊆G ∧
   ∀ C:Set X,IsCompact C->IsConnected C->ε≤diam C →
    (C∩π '' K).Nonempty) :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 lG X:=by
 intro lG
 apply aHM π hπ ar b7 iK
 intro ε hε
 obtain ⟨K,hK,hKG,d0⟩:=aNE ε hε
 exact biO π hπ ar hG hK hKG hε d0
end J
section J
open Metric TopologicalSpace
set_option maxHeartbeats 480000 in
lemma aez
  {X:Type} [MetricSpace X] {B:Set X}
  (hB:IsCompact B) (hTD:IsTotallyDisconnected B)
  {ε:ℝ} (hε:0<ε) :
  ∃ (n:ℕ) (U:Fin n->Set X),
   (∀ i,IsOpen (U i))∧B ⊆ ⋃ i,U i ∧
   Pairwise (Disjoint on fun i=>closure (U i)) ∧
   ∀ i,diam (closure (U i))<ε:=by
 classical
 let:CompactSpace B:=isCompact_iff_compactSpace.mp hB
 let:TotallyDisconnectedSpace B:=totallyDisconnectedSpace_subtype_iff.mpr hTD
 have ay:IsOpenCover (fun b:B=>(⟨ball b (ε/4),isOpen_ball⟩:Opens B)):=by
  apply IsOpenCover.of_sets
  apply Set.eq_univ_of_forall
  intro b
  exact mem_iUnion.mpr ⟨b,mem_ball_self (by positivity)⟩
 obtain ⟨n,C,hC,aJF,aJP⟩:=ay.exists_finite_nonempty_disjoint_clopen_cover
 let A:Fin n->Set X:=fun i=>Subtype.val '' (C i:Set B)
 have hAc (i):IsCompact (A i):=(C i).isClosed.isCompact.image continuous_subtype_val
 have hAd:Pairwise (Disjoint on A):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,huv⟩
  have heq:v=u:=Subtype.ext huv
  subst v
  exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (aJP hij)) hu hv
 have hAn:Pairwise (Disjoint on fun i=>𝓝ˢ (A i)):=by
  intro i j hij
  exact disjoint_nhdsSet_nhdsSet (hAc i).isClosed (hAc j).isClosed (hAd hij)
 obtain ⟨V,hV,hVd⟩:=hAn.exists_mem_filter_basis_of_disjoint
  (fun i=>hasBasis_nhdsSet (A i))
 have bh (i:Fin n): ∃ b:B,A i⊆ball (b:X) (ε/4):=by
  obtain ⟨b,hb⟩:=(hC i).2
  refine ⟨b,?_⟩
  rintro z ⟨u,hu,rfl⟩
  exact hb hu
 choose b hb using bh
 have cO (i:Fin n): ∃ U:Set X,
   IsOpen U∧A i⊆U∧closure U⊆V i∩ball (b i:X) (ε/4):=by
  apply (hAc i).exists_isOpen_closure_subset
  exact ((hV i).1.inter isOpen_ball).mem_nhdsSet.mpr
   (subset_inter (hV i).2 (hb i))
 choose U hUo hAU hUV using cO
 refine ⟨n,U,hUo,?_,?_,?_⟩
 ·intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp (aJF (mem_univ (⟨x,hx⟩:B)))
  exact mem_iUnion.mpr ⟨i,hAU i ⟨⟨x,hx⟩,hi,rfl⟩⟩
 ·intro i j hij
  exact (hVd hij).mono (fun _ hx=>(hUV i hx).1) (fun _ hx=>(hUV j hx).1)
 ·intro i
  have eT:diam (closure (U i))≤2*(ε/4):=
   diam_le_of_subset_closedBall (by positivity)
    (fun _ hx=>ball_subset_closedBall ((hUV i hx).2))
  linarith
end J
section J
open Metric
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma aHK {X Y:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (π:Y->X) (hπ:Continuous π) (ar:Function.Surjective π) (b7: ∀ x,IsConnected (π ⁻¹' {x})) {G:Set Y} (hG:IsOpen G) {B:Set X} (hB:IsCompact B) (hTD:IsTotallyDisconnected B) (bW:π '' Gᶜ⊆B) (iK:(μH[1]:Measure Y) G < ∞) :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 lG X:=by
 intro lG
 apply aHJ π hπ ar b7 hG iK
 intro ε hε
 obtain ⟨n,U,eU,aNG,av,bh⟩:=
  aez hB hTD hε
 let K:Set Y:=π ⁻¹' (⋃ i,U i)ᶜ
 have hK:IsCompact K:=((isOpen_iUnion eU).isClosed_compl.preimage hπ).isCompact
 have hKG:K⊆G:=by
  intro p hp
  by_contra hpG
  have hpB:π p∈B:=bW ⟨p,hpG,rfl⟩
  exact hp (aNG hpB)
 have aND:(π '' K)ᶜ ⊆ ⋃ i,U i:=by
  intro x hx
  by_contra hxU
  obtain ⟨p,rfl⟩:=ar x
  exact hx ⟨p,hxU,rfl⟩
 have aLh:Pairwise (Disjoint on U):=by
  intro i j hij
  exact (av hij).mono subset_closure subset_closure
 have aLk (i:Fin n):diam (U i)<ε:=by
  simpa only [diam_closure] using bh i
 refine ⟨K,hK,hKG,?_⟩
 intro C _ a1 eT
 exact axq U eU aLh aND aLk a1 eT
lemma aw9 {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {π:Y->X} (hπ:Continuous π) (H:Set X) :
 let DC {X Y:Type} (π:Y->X) (H:Set X):(π ⁻¹' H)->H:=
  fun y=>⟨π y.val,y.property⟩
 Continuous (DC π H):=by
 intro DC
 exact (hπ.comp continuous_subtype_val).subtype_mk _
lemma apO {X Y:Type} {π:Y->X} (ar:Surjective π) (H:Set X) :
 let DC {X Y:Type} (π:Y->X) (H:Set X):(π ⁻¹' H)->H:=
  fun y=>⟨π y.val,y.property⟩
 Surjective (DC π H):=by
 intro DC
 intro x
 obtain ⟨y,hy⟩:=ar x.val
 have hyH:y∈π ⁻¹' H:=by simpa only [mem_preimage,hy] using x.property
 exact ⟨⟨y,hyH⟩,Subtype.ext hy⟩
lemma awn {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {π:Y->X} (ar:Surjective π) (b7: ∀ x,IsConnected (π ⁻¹' {x})) (H:Set X) (x:H) :
 let DC {X Y:Type} (π:Y->X) (H:Set X):(π ⁻¹' H)->H:=
  fun y=>⟨π y.val,y.property⟩
 IsConnected (DC π H ⁻¹' {x}):=by
 intro DC
 have dm:(Subtype.val:(π ⁻¹' H)->Y) '' (DC π H ⁻¹' {x}) =
   π ⁻¹' {x.val}:=by
  ext y
  constructor
  ·rintro ⟨z,hz,rfl⟩
   exact congrArg Subtype.val hz
  ·intro hy
   have hyH:y∈π ⁻¹' H:=by
    change π y∈H
    simpa only [show π y=x.val from hy] using x.property
   exact ⟨⟨y,hyH⟩,Subtype.ext hy,rfl⟩
 refine ⟨?_,Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
 ·obtain ⟨y,hy⟩:=apO ar H x
  exact ⟨y,hy⟩
 ·rw [dm]
  exact (b7 x.val).isPreconnected
set_option maxHeartbeats 480000 in
lemma aHN {X Y:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (π:Y->X) (hπ:Continuous π) (ar:Surjective π) (b7: ∀ x,IsConnected (π ⁻¹' {x})) {G:Set Y} (hG:IsOpen G) {B H:Set X} (hB:IsCompact B) (hTD:IsTotallyDisconnected B) (bW:π '' Gᶜ⊆B) (hH:IsCompact H) (iK:(μH[1]:Measure Y) ((π ⁻¹' H)∩G) < ∞) :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 lG H:=by
 intro lG
 let DC {X Y:Type} (π:Y->X) (H:Set X):(π ⁻¹' H)->H:=
  fun y=>⟨π y.val,y.property⟩
 let:CompactSpace H:=isCompact_iff_compactSpace.mp hH
 have aRZ:IsClosed (π ⁻¹' H):=hH.isClosed.preimage hπ
 let:CompactSpace (π ⁻¹' H):=isCompact_iff_compactSpace.mp aRZ.isCompact
 let GH:Set (π ⁻¹' H):=Subtype.val ⁻¹' G
 let BH:Set H:=Subtype.val ⁻¹' B
 have hGH:IsOpen GH:=hG.preimage continuous_subtype_val
 have hBH:IsCompact BH:=(hB.isClosed.preimage continuous_subtype_val).isCompact
 have aLc:IsTotallyDisconnected BH:=by
  apply isTotallyDisconnected_of_image continuous_subtype_val.continuousOn
   Subtype.val_injective
  intro C hC a1
  apply hTD C ?_ a1
  intro z hz
  obtain ⟨x,hx,rfl⟩:=hC hz
  exact hx
 have aOn:DC π H '' GHᶜ⊆BH:=by
  rintro _ ⟨y,hy,rfl⟩
  exact bW ⟨y.val,hy,rfl⟩
 have GO:Isometry (Subtype.val:(π ⁻¹' H)->Y):=fun _ _=>rfl
 have TR:(μH[1]:Measure (π ⁻¹' H)) GH < ∞:=by
  rw [← GO.hausdorffMeasure_image (Or.inl (by norm_num:(0:ℝ)≤1))]
  simpa only [GH,Subtype.image_preimage_coe] using iK
 exact aHK
  (DC π H) (aw9 hπ H)
  (apO ar H) (awn ar b7 H)
  hGH hBH aLc aOn TR
lemma akb {X Y:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (π:Y->X) (hπ:Continuous π) (ar:Surjective π) (b7: ∀ x,IsConnected (π ⁻¹' {x})) {G:Set Y} (hG:IsOpen G) {B H:Set X} (hB:IsCompact B) (hTD:IsTotallyDisconnected B) (bW:π '' Gᶜ⊆B) (hH:IsCompact H) (iK:(μH[1]:Measure Y) ((π ⁻¹' H)∩G) < ∞) :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 lG H ∧
   {C:Set H | (∃ x,C=connectedComponent x)∧C.Nontrivial}.Countable ∧
   ∀ C:Set H,IsCompact C->IsConnected C->LocallyConnectedSpace C:=by
 intro lG
 let:CompactSpace H:=isCompact_iff_compactSpace.mp hH
 have hbound:=aHN π hπ ar b7
  hG hB hTD bW hH iK
 exact ⟨hbound,acG hbound,
  fun _ cH a1 =>
   a26 hbound cH a1⟩
end J
lemma wt {X:Type} [TopologicalSpace X] [CompactSpace X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ x∈G,|f x| ≤ M) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 IsCompact (cx G f):=by
 intro cx
 apply (isCompact_univ.prod (isCompact_Icc:IsCompact (Icc (-M) M))).of_isClosed_subset
  isClosed_closure
 apply closure_minimal _ (isClosed_univ.prod isClosed_Icc)
 rintro _ ⟨x,hx,rfl⟩
 exact ⟨mem_univ x,abs_le.mp (hM x hx)⟩
lemma M6 {X:Type} [TopologicalSpace X] [T2Space X] {K:Set (X × ℝ)} (hK:IsCompact K) :
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 IsCompact (c0 K):=by
 intro c0
 apply ((hK.prod (hK.prod isCompact_Icc)).inter_right
  (isClosed_eq (continuous_fst.fst) (continuous_snd.fst.fst))).image
 exact continuous_fst.fst.prodMk
  (((continuous_const.sub continuous_snd.snd).mul continuous_fst.snd).add
   (continuous_snd.snd.mul continuous_snd.fst.snd))
lemma tv {X:Type} {K:Set (X × ℝ)} {x:X} {t:ℝ} :
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 (x,t)∈c0 K ↔
   ∃ a b s:ℝ,(x,a)∈K∧(x,b)∈K∧s∈Icc 0 1 ∧
    t=(1 - s)*a+s*b:=by
 intro c0
 constructor
 ·rintro ⟨⟨⟨y,a⟩,⟨z,b⟩,s⟩,⟨⟨ha,hb,hs⟩,heq⟩,eL⟩
  obtain ⟨rfl,ht⟩:=Prod.mk.inj eL
  change y=z at heq
  subst z
  exact ⟨a,b,s,ha,hb,hs,ht.symm⟩
 ·rintro ⟨a,b,s,ha,hb,hs,rfl⟩
  exact ⟨((x,a),(x,b),s),⟨⟨ha,hb,hs⟩,rfl⟩,rfl⟩
lemma Eu {X:Type} (K:Set (X × ℝ)) :
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 K⊆c0 K:=by
 intro c0
 rintro ⟨x,t⟩ ht
 apply tv.mpr
 exact ⟨t,t,0,ht,ht,by norm_num,by ring⟩
lemma WA {X:Type} [TopologicalSpace X] [T2Space X]
  {K:Set (X × ℝ)} (hK:IsCompact K) (x:X) :
  IsCompact {t:ℝ | (x,t)∈K}:=by
 have hc:IsCompact (Prod.snd '' (K∩{p | p.1=x})):=
  (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
 convert (postTransparency:=.instances) hc using 1
 ext t
 constructor
 ·intro ht
  exact ⟨(x,t),⟨ht,rfl⟩,rfl⟩
 ·rintro ⟨⟨y,a⟩,⟨ha,heq⟩,rfl⟩
  change y=x at heq
  change (x,a)∈K
  simpa only [heq] using ha
set_option maxHeartbeats 480000 in
lemma Wq {X:Type} [TopologicalSpace X] [T2Space X] {K:Set (X × ℝ)} (hK:IsCompact K) (x:X) (hne:{t:ℝ | (x,t)∈K}.Nonempty) :
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 {t:ℝ | (x,t)∈c0 K} =
   Icc (sInf {t:ℝ | (x,t)∈K}) (sSup {t:ℝ | (x,t)∈K}):=by
 intro c0
 let F:Set ℝ:={t | (x,t)∈K}
 have hlo:=(WA hK x).isLeast_sInf hne
 have hhi:=(WA hK x).isGreatest_sSup hne
 ext t
 constructor
 ·intro ht
  obtain ⟨a,b,s,ha,hb,hs,rfl⟩:=tv.mp ht
  constructor
  ·nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hlo.2 ha)),
    mul_nonneg hs.1 (sub_nonneg.mpr (hlo.2 hb))]
  ·nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hhi.2 ha)),
    mul_nonneg hs.1 (sub_nonneg.mpr (hhi.2 hb))]
 ·intro ht
  apply tv.mpr
  by_cases heq:sInf F=sSup F
  ·have C7:t=sInf F:=le_antisymm (ht.2.trans_eq heq.symm) ht.1
   refine ⟨sInf F,sSup F,0,hlo.1,hhi.1,by norm_num,?_⟩
   rw [C7]
   ring
  ·have hlt:sInf F< sSup F:=lt_of_le_of_ne (hlo.2 hhi.1) heq
   have hd:0< sSup F - sInf F:=sub_pos.mpr hlt
   refine ⟨sInf F,sSup F,(t - sInf F)/(sSup F - sInf F),hlo.1,hhi.1,
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,(div_le_one hd).mpr (by linarith [ht.2])⟩,?_⟩
   field_simp
   ring
lemma zi {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ x∈G,|f x| ≤ M) {x:X} (hx:x∈closure G) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 {t:ℝ | (x,t)∈cx G f}.Nonempty:=by
 intro cx
 have aq:closure G⊆Prod.fst '' cx G f:=by
  apply closure_minimal _ ((wt hM).image continuous_fst).isClosed
  intro y hy
  exact ⟨(y,f y),subset_closure ⟨y,hy,rfl⟩,rfl⟩
 obtain ⟨⟨y,t⟩,ht,heq⟩:=aq hx
 change y=x at heq
 exact ⟨t,heq ▸ ht⟩
lemma xg {X:Type} [TopologicalSpace X] {G:Set X} {f:X->ℝ} {x:X} (hf:ContinuousAt f x) {t:ℝ} :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 ∀ (ht:(x,t)∈cx G f),t=f x:=by
 intro cx ht
 have hc:ContinuousAt (fun p:X × ℝ=>p.2 - f p.1) (x,t):=
  continuousAt_snd.sub (hf.comp continuousAt_fst)
 have hz:t - f x∈closure ({0}:Set ℝ):=hc.continuousWithinAt.mem_closure ht (by
  rintro _ ⟨y,hy,rfl⟩
  simp)
 simpa only [closure_singleton,mem_singleton_iff,sub_eq_zero] using hz
lemma Wp {X:Type} [TopologicalSpace X] {G:Set X} (hG:IsOpen G) {f:X->ℝ} (hf:ContinuousOn f G) {x:X} (hx:x∈G) {t:ℝ} :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 (x,t)∈c0 (cx G f) ↔ t=f x:=by
 intro cx c0
 constructor
 ·intro ht
  obtain ⟨a,b,s,ha,hb,_,ht⟩:=tv.mp ht
  have hfx:=hf.continuousAt (hG.mem_nhds hx)
  rw [xg hfx ha,
   xg hfx hb] at ht
  nlinarith [ht]
 ·rintro rfl
  exact Eu _ (subset_closure ⟨x,hx,rfl⟩)
lemma x5 {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ x∈G,|f x| ≤ M) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 IsCompact (bm G f):=by
 intro cx c0 bm
 exact (M6 (wt hM)).image
  (continuous_fst.prodMk ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd))
lemma ze {X:Type} [TopologicalSpace X] {G:Set X} (hG:IsOpen G) {f:X->ℝ} (hf:ContinuousOn f G) {x:X} (hx:x∈G) {t:AddCircle (1:ℝ)} :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 (x,t)∈bm G f ↔ (f x:AddCircle (1:ℝ))=t:=by
 intro cx c0 bm
 constructor
 ·rintro ⟨⟨y,a⟩,ha,eL⟩
  obtain ⟨rfl,ht⟩:=Prod.mk.inj eL
  rwa [(Wp hG hf hx).mp ha] at ht
 ·intro ht
  exact ⟨(x,f x),(Wp hG hf hx).mpr rfl,
   Prod.ext rfl ht⟩
lemma a0q {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ x∈G,|f x| ≤ M) (t:AddCircle (1:ℝ)) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 IsCompact {x | (x,t)∈bm G f}:=by
 intro cx c0 bm
 exact ((x5 hM).isClosed.preimage (continuous_id.prodMk continuous_const)).isCompact
lemma DP {X:Type} [TopologicalSpace X] [FirstCountableTopology X] {G:Set X} {f:X->ℝ} {x:X} {t:ℝ} :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 (x,t)∈cx G f ↔ MapClusterPt t (𝓝[G] x) f:=by
 intro cx
 constructor
 ·intro ht
  obtain ⟨z,hz,hzt⟩:=mem_closure_iff_seq_limit.mp ht
  let v:ℕ->X:=fun n=>(z n).1
  have hvG: ∀ n,v n∈G:=by
   intro n
   obtain ⟨y,hy,heq⟩:=hz n
   simpa only [v,← heq] using hy
  have hv:Tendsto v atTop (𝓝[G] x):=
   tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.tendsto (x,t) |>.comp hzt,
    Eventually.of_forall hvG⟩
  have hfz:Tendsto (f∘v) atTop (𝓝 t):=by
   convert (postTransparency:=.instances) continuous_snd.tendsto (x,t) |>.comp hzt using 1
   funext n
   obtain ⟨y,hy,heq⟩:=hz n
   simp only [Function.comp_apply,v,← heq]
  exact hfz.mapClusterPt.of_comp hv
 ·intro ht
  obtain ⟨v,hfv,hv⟩:=ht.exists_seq_tendsto
  have eC:Tendsto (fun n=>(v n,f (v n))) atTop (𝓝 (x,t)):=
   (tendsto_nhdsWithin_iff.mp hv).1.prodMk_nhds hfv
  apply mem_closure_of_tendsto eC
  filter_upwards [(tendsto_nhdsWithin_iff.mp hv).2] with n hn
  exact ⟨v n,hn,rfl⟩
set_option maxHeartbeats 480000 in
lemma rd {X:Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ x∈G,|f x| ≤ M) {x:X} (hx:x∈closure G) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 {t:ℝ | (x,t)∈c0 (cx G f)} =
   Icc (liminf f (𝓝[G] x)) (limsup f (𝓝[G] x)):=by
 intro cx c0
 have wt: ∀ {X:Type} [TopologicalSpace X] [CompactSpace X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ x∈G,|f x| ≤ M),IsCompact (cx G f):=@wt
 have Wq: ∀ {X:Type} [TopologicalSpace X] [T2Space X] {K:Set (X × ℝ)} (hK:IsCompact K) (x:X) (hne:{t:ℝ | (x,t)∈K}.Nonempty),{t:ℝ | (x,t)∈c0 K}=Icc (sInf {t:ℝ | (x,t)∈K}) (sSup {t:ℝ | (x,t)∈K}):=@Wq
 have zi: ∀ {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ x∈G,|f x| ≤ M) {x:X} (hx:x∈closure G),{t:ℝ | (x,t)∈cx G f}.Nonempty:=@zi
 have DP: ∀ {X:Type} [TopologicalSpace X] [FirstCountableTopology X] {G:Set X} {f:X->ℝ} {x:X} {t:ℝ},(x,t)∈cx G f ↔ MapClusterPt t (𝓝[G] x) f:=@DP
 let:NeBot (𝓝[G] x):=mem_closure_iff_nhdsWithin_neBot.mp hx
 have vz: ∀ᶠ y in 𝓝[G] x,-M≤f y∧f y≤M:=by
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact abs_le.mp (hM y hy)
 have gH:IsBoundedUnder (· ≥ ·) (𝓝[G] x) f:=
  isBoundedUnder_of_eventually_ge (vz.mono (fun _ hy=>hy.1))
 have oA:IsBoundedUnder (· ≤ ·) (𝓝[G] x) f:=
  isBoundedUnder_of_eventually_le (vz.mono (fun _ hy=>hy.2))
 have aQl:=isLeast_mapClusterPt_liminf oA.isCoboundedUnder_ge gH
 have aPC:=isGreatest_mapClusterPt_limsup gH.isCoboundedUnder_le oA
 have heq:{t:ℝ | (x,t)∈cx G f} =
   {t | MapClusterPt t (𝓝[G] x) f}:=
  Set.ext (fun _=>DP)
 have cH:=WA (wt hM) x
 have vL:=zi hM hx
 have hlo:=cH.isLeast_sInf vL
 have hhi:=cH.isGreatest_sSup vL
 rw [heq] at hlo hhi
 rw [Wq (wt hM) x vL]
 simpa only [heq] using congrArg₂ Icc (hlo.unique aQl) (hhi.unique aPC)
namespace al
section J
open scoped ContDiff
lemma PI {h:ℝ} (hh:0<h) (x:ℝ) :
  h*(⌊x/h⌋: ℝ)≤x:=by
 have hx:=(le_div_iff₀ hh).mp (Int.floor_le (x/h))
 simpa only [mul_comm] using hx
lemma PJ {h:ℝ} (hh:0<h) (x:ℝ) :
  x<h*((⌊x/h⌋: ℝ)+1):=by
 have hx:=(div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/h))
 simpa only [mul_comm] using hx
lemma ao9 {h:ℝ} (hh:0≤h) (δ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 h*(⌊x/h⌋: ℝ)≤kg h δ x:=by
 intro kg
 unfold kg
 exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
  (Real.smoothTransition.nonneg _)) hh
lemma apa {h:ℝ} (hh:0≤h) (δ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 kg h δ x≤h*((⌊x/h⌋: ℝ)+1):=by
 intro kg
 unfold kg
 exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
  (Real.smoothTransition.le_one _)) hh
lemma ao6 {h:ℝ} (hh:0<h) (δ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 kg h δ (x+h)=kg h δ x+h:=by
 intro kg
 have q0: ⌊(x+h)/h⌋ = ⌊x/h⌋ + 1:=by
  rw [add_div,div_self hh.ne',Int.floor_add_one]
 have aSA:x+h - h*((⌊x/h⌋: ℝ)+1)=x - h*(⌊x/h⌋: ℝ):=by
  ring
 simp only [kg,q0,Int.cast_add,Int.cast_one,aSA]
 ring
lemma aqR {h:ℝ} (hh:0<h) (δ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 |kg h δ x - x| ≤ h:=by
 intro kg
 have hl:=ao9 hh.le δ x
 have hu:=apa hh.le δ x
 have hcl:=PI hh x
 have hcu:=PJ hh x
 apply abs_le.mpr
 constructor <;> nlinarith
lemma a5Y {h δ:ℝ} (hh:0<h) (hδ:0<δ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 Monotone (kg h δ):=by
 intro kg
 intro x y hxy
 have q0:=Int.floor_mono ((div_le_div_iff_of_pos_right hh).mpr hxy)
 rcases lt_or_eq_of_le q0 with hlt | heq
 ·have hi: ⌊x/h⌋ + 1 ≤ ⌊y/h⌋:=Int.add_one_le_iff.mpr hlt
  have hir:(⌊x/h⌋: ℝ)+1≤(⌊y/h⌋: ℝ):=by exact_mod_cast hi
  exact (apa hh.le δ x).trans
   ((mul_le_mul_of_nonneg_left hir hh.le).trans (ao9 hh.le δ y))
 ·simp only [kg,heq]
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply add_le_add (le_refl _)
  apply Real.smoothTransition.monotone
  apply (div_le_div_iff_of_pos_right (by positivity:0<2*δ)).mpr
  linarith
lemma bfC {h δ x:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (n:ℤ) (hl:h*n - h/4<x) (hu:x<h*n+h/4) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 kg h δ x=h*n:=by
 intro kg
 have nR:n - 1 ≤ ⌊x/h⌋:=by
  apply Int.le_floor.mpr
  apply (le_div_iff₀ hh).mpr
  simp only [Int.cast_sub,Int.cast_one]
  nlinarith
 have U2: ⌊x/h⌋ ≤ n:=by
  apply Int.floor_le_iff.mpr
  apply (div_lt_iff₀ hh).mpr
  nlinarith
 have aM8: ⌊x/h⌋ = n - 1 ∨ ⌊x/h⌋ = n:=by omega
 rcases aM8 with cr | cS
 ·have i8:1≤(x - h*((n - 1:ℤ):ℝ) - (h/2 - δ))/(2*δ):=by
   apply (le_div_iff₀ (by positivity:0<2*δ)).mpr
   simp only [Int.cast_sub,Int.cast_one]
   nlinarith
  simp only [kg,cr]
  rw [Real.smoothTransition.one_of_one_le i8]
  push_cast
  ring
 ·have i8:(x - h*(n:ℝ) - (h/2 - δ))/(2*δ)≤0:=by
   apply (div_le_iff₀ (by positivity:0<2*δ)).mpr
   nlinarith
  simp only [kg,cS,Real.smoothTransition.zero_of_nonpos i8,add_zero]
lemma ao8 {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (n:ℤ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 kg h δ=ᶠ[𝓝 (h*n)] (fun _=>h*n):=by
 intro kg
 filter_upwards [Ioo_mem_nhds (by linarith:h*(n:ℝ) - h/4<h*n)
  (by linarith:h*(n:ℝ)<h*n+h/4)] with y hy
 exact bfC hh hδ c5 n hy.1 hy.2
lemma ao7 {h δ x:ℝ} (hh:0<h) (n:ℤ) (hl:h*n<x) (hu:x<h*(n+1)) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 kg h δ=ᶠ[𝓝 x] (fun y=>h*((n:ℝ) +
   Real.smoothTransition ((y - h*n - (h/2 - δ))/(2*δ)))):=by
 intro kg
 filter_upwards [Ioo_mem_nhds hl hu] with y hy
 have q0: ⌊y/h⌋ = n:=by
  apply Int.floor_eq_iff.mpr
  constructor
  ·apply (le_div_iff₀ hh).mpr
   nlinarith [hy.1]
  ·apply (div_lt_iff₀ hh).mpr
   nlinarith [hy.2]
 simp only [kg,q0]
lemma B3 {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 ContDiff ℝ ∞ (kg h δ):=by
 intro kg
 apply contDiff_iff_contDiffAt.mpr
 intro x
 let n:ℤ:=⌊x/h⌋
 by_cases hx:x=h*n
 ·have heq:kg h δ=ᶠ[𝓝 x] (fun _=>h*n):=by
   simpa only [hx] using ao8 hh hδ c5 n
  exact contDiffAt_const.congr_of_eventuallyEq heq
 ·have hl:h*n<x:=lt_of_le_of_ne (PI hh x) (Ne.symm hx)
  have hu:x<h*(n+1):=PJ hh x
  have hc:ContDiff ℝ ∞ (fun y:ℝ=>h*((n:ℝ) +
    Real.smoothTransition ((y - h*n - (h/2 - δ))/(2*δ)))):=by
   fun_prop
  exact hc.contDiffAt.congr_of_eventuallyEq (ao7 hh n hl hu)
lemma bia {t:ℝ} (ht:t≤0) :
  HasDerivAt Real.smoothTransition 0 t:=by
 have hd:HasDerivWithinAt Real.smoothTransition 0 (Iic t) t:=
  (hasDerivWithinAt_const t (Iic t) (0:ℝ)).congr
   (fun y hy=>Real.smoothTransition.zero_of_nonpos (hy.trans ht))
   (Real.smoothTransition.zero_of_nonpos ht)
 have hzero:=hd.deriv_eq_zero (uniqueDiffWithinAt_Iic t)
 simpa only [hzero] using
  ((Real.smoothTransition.contDiff (n:=1)).differentiable_one t).hasDerivAt
lemma bib {t:ℝ} (ht:1≤t) :
  HasDerivAt Real.smoothTransition 0 t:=by
 have hd:HasDerivWithinAt Real.smoothTransition 0 (Ici t) t:=
  (hasDerivWithinAt_const t (Ici t) (1:ℝ)).congr
   (fun y hy=>Real.smoothTransition.one_of_one_le (ht.trans hy))
   (Real.smoothTransition.one_of_one_le ht)
 have hzero:=hd.deriv_eq_zero (uniqueDiffWithinAt_Ici t)
 simpa only [hzero] using
  ((Real.smoothTransition.contDiff (n:=1)).differentiable_one t).hasDerivAt
lemma ayv {h δ x:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (dM: ∀ n:ℤ,δ ≤ |x - h*((n:ℝ)+1/2)|) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 deriv (kg h δ) x=0:=by
 intro kg
 let n:ℤ:=⌊x/h⌋
 by_cases hx:x=h*n
 ·have heq:kg h δ=ᶠ[𝓝 x] (fun _=>h*n):=by
   simpa only [hx] using ao8 hh hδ c5 n
  exact ((hasDerivAt_const x (h*(n:ℝ))).congr_of_eventuallyEq heq).deriv
 ·have hl:h*n<x:=lt_of_le_of_ne (PI hh x) (Ne.symm hx)
  have hu:x<h*(n+1):=PJ hh x
  have oz:HasDerivAt Real.smoothTransition 0
    ((x - h*n - (h/2 - δ))/(2*δ)):=by
   rcases le_abs.mp (dM n) with hr | hl
   ·apply bib
    apply (le_div_iff₀ (by positivity:0<2*δ)).mpr
    nlinarith
   ·apply bia
    apply (div_le_iff₀ (by positivity:0<2*δ)).mpr
    nlinarith
  have i8:HasDerivAt
    (fun y:ℝ=>(y - h*n - (h/2 - δ))/(2*δ)) (1/(2*δ)) x:=
   (((hasDerivAt_id x).sub_const (h*n)).sub_const (h/2 - δ)).div_const (2*δ)
  have SP:HasDerivAt (fun y:ℝ=>h*((n:ℝ) +
    Real.smoothTransition ((y - h*n - (h/2 - δ))/(2*δ)))) 0 x:=by
   convert! ((oz.comp x i8).const_add (n:ℝ)).const_mul h using 1
   simp
  exact (SP.congr_of_eventuallyEq (ao7 hh n hl hu)).deriv
end J
lemma aZp {P:ℝ->ℝ} {h:ℝ}
  (hP:ContDiff ℝ 1 P) (kN: ∀ x,P (x+h)=P x+h) (x:ℝ) :
  (∫ θ in (0:ℝ)..h,deriv P (x - θ))=h:=by
 rw [intervalIntegral.integral_comp_sub_left,sub_zero,
  intervalIntegral.integral_deriv_of_contDiffOn_uIcc hP.contDiffOn]
 have heq:=kN (x - h)
 have hx:x - h+h=x:=by ring
 rw [hx] at heq
 linarith
lemma aY2 {P:ℝ->ℝ} {h:ℝ}
  (hP:ContDiff ℝ 1 P) (kN: ∀ x,P (x+h)=P x+h)
  (x χ:ℝ) :
  (∫ θ in (0:ℝ)..h,(1 - χ)+χ*deriv P (x - θ))=h:=by
 have hi:IntervalIntegrable (fun θ=>deriv P (x - θ)) volume 0 h:=
  (hP.continuous_deriv_one.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 h
 rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul χ),
  intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
  aZp hP kN]
 simp only [sub_zero,smul_eq_mul]
 ring
section J
open scoped ContDiff
lemma xk {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 ContDiff ℝ ∞ (b9 h δ θ):=by
 intro kg b9
 have hP:=B3 hh hδ c5
 unfold b9
 exact ((hP.comp ((contDiff_id.add contDiff_const).sub contDiff_const)).add
  contDiff_const).sub contDiff_const
lemma a5X {h δ:ℝ} (hh:0<h) (hδ:0<δ) (θ:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 Monotone (b9 h δ θ):=by
 intro kg b9
 intro x y hxy
 unfold b9
 exact sub_le_sub_right (add_le_add
  (a5Y hh hδ (by linarith)) (le_refl θ)) (h/2)
lemma BF {h:ℝ} (hh:0<h) (δ θ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 |b9 h δ θ x - x| ≤ h:=by
 intro kg b9
 have heq:b9 h δ θ x - x =
   kg h δ ((x+h/2) - θ) - ((x+h/2) - θ):=by
  unfold b9
  ring
 rw [heq]
 exact aqR hh δ _
lemma aoU {h:ℝ} (hh:0<h) (δ θ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 b9 h δ θ (x+h)=b9 h δ θ x+h:=by
 intro kg b9
 have ao6: ∀ {h:ℝ} (hh:0<h) (δ x:ℝ),kg h δ (x+h)=kg h δ x+h:=@ao6
 have heq:(x+h+h/2) - θ=((x+h/2) - θ)+h:=by ring
 simp only [b9,heq,ao6 hh]
 ring
lemma beD {h:ℝ} (hh:0<h) (δ θ x:ℝ) (N:ℕ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 b9 h δ θ (x+N*h)=b9 h δ θ x+N*h:=by
 intro kg b9
 have aoU: ∀ {h:ℝ} (hh:0<h) (δ θ x:ℝ),b9 h δ θ (x+h)=b9 h δ θ x+h:=@aoU
 induction N with
 | zero=> simp
 | succ N ih =>
  have heq:x+(↑(N+1):ℝ)*h=(x+N*h)+h:=by push_cast;ring
  rw [heq,aoU hh,ih]
  push_cast
  ring
lemma Ei {N:ℕ} (hN:0<N) (δ θ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 b9 (1/(N:ℝ)) δ θ (x+1) =
   b9 (1/(N:ℝ)) δ θ x+1:=by
 intro kg b9
 have hNr:0<(N:ℝ):=by exact_mod_cast hN
 have hmul:(N:ℝ)*(1/(N:ℝ))=1:=by field_simp [ne_of_gt hNr]
 simpa only [hmul] using beD
  (div_pos zero_lt_one hNr) δ θ x N
lemma KL {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 deriv (b9 h δ θ) x =
   deriv (kg h δ) ((x+h/2) - θ):=by
 intro kg b9
 have hP:=(B3 hh hδ c5).differentiable (by simp)
 have i8:HasDerivAt (fun t:ℝ=>(t+h/2) - θ) 1 x:=
  ((hasDerivAt_id x).add_const (h/2)).sub_const θ
 have hd:=(((hP ((x+h/2) - θ)).hasDerivAt.comp x i8).add_const θ).sub_const (h/2)
 convert! hd.deriv using 1
 simp [kg]
lemma QK {h δ:ℝ} (hh:0<h) (hδ:0<δ) (θ x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 0≤deriv (b9 h δ θ) x:=by
 intro kg b9
 exact (a5X hh hδ θ).deriv_nonneg
lemma ayu {h δ θ x:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (dM: ∀ n:ℤ,δ ≤ |x - (θ+h*n)|) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 deriv (b9 h δ θ) x=0:=by
 intro kg b9
 have KL: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ x:ℝ),deriv (b9 h δ θ) x=deriv (kg h δ) ((x+h/2) - θ):=@KL
 rw [KL hh hδ c5]
 apply ayv hh hδ c5
 intro n
 convert (postTransparency:=.instances) dM n using 1
 congr 1
 ring
lemma Qu {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 Continuous (fun θ=>deriv (b9 h δ θ) x):=by
 intro kg b9
 have KL: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ x:ℝ),deriv (b9 h δ θ) x=deriv (kg h δ) ((x+h/2) - θ):=@KL
 simp_rw [KL hh hδ c5]
 have hP:ContDiff ℝ 1 (kg h δ):=
  (B3 hh hδ c5).of_le (by simp)
 exact hP.continuous_deriv_one.comp (continuous_const.sub continuous_id)
lemma ajb {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (x χ:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 (∫ θ in (0:ℝ)..h,(1 - χ)+χ*deriv (b9 h δ θ) x)=h:=by
 intro kg b9
 have KL: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ x:ℝ),deriv (b9 h δ θ) x=deriv (kg h δ) ((x+h/2) - θ):=@KL
 simp_rw [KL hh hδ c5]
 exact aY2
  ((B3 hh hδ c5).of_le (by simp))
  (ao6 hh δ) (x+h/2) χ
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma aB3
  {X I:Type} [MetricSpace X] [Fintype I]
  (p:I->X) (hp:Injective p) (O:I->Set X)
  (hO: ∀ i,O i∈𝓝 (p i)) (ρ:I->ℝ) (hρ: ∀ i,0<ρ i) :
  ∃ r:I->ℝ,(∀ i,0<r i∧r i<ρ i) ∧
   (∀ i,closedBall (p i) (r i)⊆O i) ∧
   Pairwise (Disjoint on fun i=>closedBall (p i) (r i)):=by
 classical
 have av:Pairwise (Disjoint on fun i=>({p i}:Set X)):=by
  intro i j hij
  exact disjoint_singleton.mpr (fun h=>hij (hp h))
 have hn:Pairwise (Disjoint on fun i=>𝓝ˢ ({p i}:Set X)):=by
  intro i j hij
  exact disjoint_nhdsSet_nhdsSet isClosed_singleton isClosed_singleton (av hij)
 obtain ⟨V,hV,hVd⟩:=hn.exists_mem_filter_basis_of_disjoint
  (fun i=>hasBasis_nhdsSet ({p i}:Set X))
 have cd (i:I):V i∩O i∈𝓝 (p i):=
  inter_mem ((hV i).1.mem_nhds ((hV i).2 (mem_singleton _))) (hO i)
 have bV (i:I): ∃ R:ℝ,0<R∧closedBall (p i) R⊆V i∩O i:=
  nhds_basis_closedBall.mem_iff.mp (cd i)
 choose R hR hRV using bV
 let r:I->ℝ:=fun i=> min (R i/2) (ρ i/2)
 have hr (i:I):0<r i∧r i<ρ i:=by
  dsimp [r]
  exact ⟨lt_min (half_pos (hR i)) (half_pos (hρ i)),
   (min_le_right _ _).trans_lt (by linarith [hρ i])⟩
 have aq (i:I):closedBall (p i) (r i)⊆V i∩O i:=by
  apply (closedBall_subset_closedBall ?_).trans (hRV i)
  exact (min_le_left _ _).trans (by linarith [hR i])
 refine ⟨r,hr,fun i x hx=>(aq i hx).2,?_⟩
 intro i j hij
 exact (hVd hij).mono (fun _ hx=>(aq i hx).1) (fun _ hx=>(aq j hx).1)
lemma aAd
  {X:Type} [TopologicalSpace X] {G:Set X} {f:X->ℝ} {M:ℝ}
  (hM: ∀ y∈G,|f y| ≤ M) (x:X) {h:ℝ} (hh:0<h) :
  ∀ᶠ y in 𝓝[G] x,
   liminf f (𝓝[G] x) - h<f y∧f y<limsup f (𝓝[G] x)+h:=by
 have hb: ∀ᶠ y in 𝓝[G] x,-M≤f y∧f y≤M:=by
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact abs_le.mp (hM y hy)
 have hlo:IsBoundedUnder (· ≥ ·) (𝓝[G] x) f:=
  isBoundedUnder_of_eventually_ge (hb.mono (fun _ hy=>hy.1))
 have hhi:IsBoundedUnder (· ≤ ·) (𝓝[G] x) f:=
  isBoundedUnder_of_eventually_le (hb.mono (fun _ hy=>hy.2))
 exact (eventually_lt_of_lt_liminf (by linarith) hlo).and
  (eventually_lt_of_limsup_lt (by linarith) hhi)
lemma aGr
  {X I J:Type} [MetricSpace X] [Fintype I] [Fintype J]
  (p:I->X) (hp:Injective p) (O:I->Set X)
  (hO: ∀ i,O i∈𝓝 (p i)) (ρ:I->ℝ) (hρ: ∀ i,0<ρ i)
  (G:I->Set X) (f:I->J->X->ℝ) (M:I->J->ℝ)
  (hM: ∀ i j y,y∈G i -> |f i j y| ≤ M i j)
  (active:I->J->Prop) {h:ℝ} (hh:0<h) :
  ∃ r:I->ℝ,(∀ i,0<r i∧r i<ρ i) ∧
   (∀ i,closedBall (p i) (r i)⊆O i) ∧
   Pairwise (Disjoint on fun i=>closedBall (p i) (r i)) ∧
   ∀ i j,active i j -> ∀ y∈closedBall (p i) (r i)∩G i,
    liminf (f i j) (𝓝[G i] (p i)) - h<f i j y ∧
     f i j y<limsup (f i j) (𝓝[G i] (p i))+h:=by
 let Q:I->Set X:=fun i=>{y | y∈G i -> ∀ j,active i j →
  liminf (f i j) (𝓝[G i] (p i)) - h<f i j y ∧
   f i j y<limsup (f i j) (𝓝[G i] (p i))+h}
 have hQ (i:I):Q i∈𝓝 (p i):=by
  apply eventually_nhdsWithin_iff.mp
  apply eventually_all.mpr
  intro j
  exact (aAd (hM i j) (p i) hh).mono
   (fun _ hy _=>hy)
 obtain ⟨r,hr,aq,av⟩:=aB3
  p hp (fun i=>O i∩Q i) (fun i=> inter_mem (hO i) (hQ i)) ρ hρ
 refine ⟨r,hr,fun i y hy=>(aq i hy).1,av,?_⟩
 intro i j hj y hy
 exact (aq i hy.1).2 hy.2 j hj
lemma aqS
  {X:Type} [TopologicalSpace X] {G:Set X} {f:X->ℝ}
  {s x y:X} {a h:ℝ}
  (bO:limsup f (𝓝[G] s) - liminf f (𝓝[G] s)≤a)
  (hx:liminf f (𝓝[G] s) - h<f x∧f x<limsup f (𝓝[G] s)+h)
  (hy:liminf f (𝓝[G] s) - h<f y∧f y<limsup f (𝓝[G] s)+h) :
  |f x - f y| ≤ a+2*h:=by
 rw [abs_le]
 constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
lemma bhV {X:Type} [TopologicalSpace X] {G:Set X} {f:X->ℝ} {s x y:X} {a h:ℝ} (hh:0<h) (bO:limsup f (𝓝[G] s) - liminf f (𝓝[G] s)≤a) (hx:liminf f (𝓝[G] s) - h<f x∧f x<limsup f (𝓝[G] s)+h) (hy:liminf f (𝓝[G] s) - h<f y∧f y<limsup f (𝓝[G] s)+h) (δ θ:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 |b9 h δ θ (f x) - b9 h δ θ (f y)| ≤ a+4*h:=by
 intro kg b9
 have hu:=aqS bO hx hy
 have hpx:=BF hh δ θ (f x)
 have hpy:=BF hh δ θ (f y)
 rw [abs_le] at hu hpx hpy ⊢
 constructor <;> linarith [hu.1,hu.2,hpx.1,hpx.2,hpy.1,hpy.2]
lemma aGs {X I J:Type} [MetricSpace X] [Fintype I] [Fintype J] (p:I->X) (hp:Injective p) (O:I->Set X) (hO: ∀ i,O i∈𝓝 (p i)) (ρ:I->ℝ) (hρ: ∀ i,0<ρ i) (G:I->Set X) (f:I->J->X->ℝ) (M:I->J->ℝ) (hM: ∀ i j y,y∈G i -> |f i j y| ≤ M i j) (active:I->J->Prop) (a:I->J->ℝ) (dE: ∀ i j,active i j →
   limsup (f i j) (𝓝[G i] (p i)) - liminf (f i j) (𝓝[G i] (p i))≤a i j) {h:ℝ} (hh:0<h) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 ∃ r:I->ℝ,(∀ i,0<r i∧r i<ρ i) ∧
   (∀ i,closedBall (p i) (r i)⊆O i) ∧
   Pairwise (Disjoint on fun i=>closedBall (p i) (r i)) ∧
   ∀ i j,active i j -> ∀ δ θ:ℝ,
    ∀ x∈closedBall (p i) (r i)∩G i,
    ∀ y∈closedBall (p i) (r i)∩G i,
     |b9 h δ θ (f i j x) - b9 h δ θ (f i j y)| ≤
      a i j+4*h:=by
 intro kg b9
 obtain ⟨r,hr,aq,av,ui⟩:=
  aGr p hp O hO ρ hρ G f M hM active hh
 refine ⟨r,hr,aq,av,?_⟩
 intro i j hj δ θ x hx y hy
 exact bhV hh (dE i j hj)
  (ui i j hj x hx) (ui i j hj y hy) δ θ
end J
lemma a9Y (u v c:ℝ × ℝ) (q p r s:ℝ) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 cG (q • u+r • c) (p • v+s • c) =
  q*p*cG u v+q*s*cG u c+r*p*cG c v:=by
 intro cG
 simp only [cG,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
 ring
lemma ZY (u v c:ℝ × ℝ) {q p r s h:ℝ} (hq:0≤q) (hp:0≤p) (hr: |r| ≤ h) (hs: |s| ≤ h) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 |cG (q • u+r • c) (p • v+s • c)| ≤
   q*p * |cG u v| + h*q * |cG u c| +
    h*p * |cG c v|:=by
 intro cG
 have a9Y: ∀ (u v c:ℝ × ℝ) (q p r s:ℝ),cG (q • u+r • c) (p • v+s • c)=q*p*cG u v+q*s*cG u c+r*p*cG c v:=@a9Y
 rw [a9Y]
 calc
  |q*p*cG u v+q*s*cG u c+r*p*cG c v| ≤
    |q*p*cG u v| + |q*s*cG u c| +
     |r*p*cG c v|:=
   (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  _=q*p * |cG u v| + |s| * q * |cG u c| +
     |r| * p * |cG c v|:=by
   simp only [abs_mul,abs_of_nonneg hq,abs_of_nonneg hp]
   ring
  _≤_:=by
   gcongr
section J
open scoped ContDiff
lemma a9N (c:ℝ) (x:ℝ × ℝ) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 cK (fun _=>c) x=0:=by
 intro cK
 simp [cK]
end J
section J
open scoped ContDiff Classical
lemma aEM {ι:Type} (k:ι) {U A:Set (ℝ × ℝ)} (hU:IsOpen U) (hA:IsClosed A) (hAU:A⊆U) (f:ι->(ℝ × ℝ)->ℝ) (c:ι->ℝ) (hfk:ContDiffOn ℝ ∞ (f k) U) (GM: ∀ i,i≠k->EqOn (f i) (fun _=>c i) U) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 ∃ F:ι->(ℝ × ℝ)->ℝ,
   (∀ i,ContDiff ℝ ∞ (F i)) ∧
   (∀ᶠ x in 𝓝ˢ A,∀ i,F i x=f i x) ∧
   (∀ i x,x∉U->F i x=c i) ∧
   (∀ i j,i≠j -> ∀ x,cG (cK (F i) x)
    (cK (F j) x)=0):=by
 intro cG cK
 classical
 obtain ⟨g,hg,hag,hgc⟩:=Cr hU hA hAU hfk (c k)
 let F:ι->(ℝ × ℝ)->ℝ:=fun i=> if i=k then g else fun _=>c i
 refine ⟨F,?_,?_,?_,?_⟩
 ·intro i
  by_cases hi:i=k
  ·simpa [F,hi] using hg
  ·simpa [F,hi] using (contDiff_const:ContDiff ℝ ∞ (fun _:ℝ × ℝ=>c i))
 ·have aLj:U∈𝓝ˢ A:=hU.mem_nhdsSet.mpr hAU
  filter_upwards [hag,aLj] with x hx hxU i
  by_cases hi:i=k
  ·simpa [F,hi] using hx
  ·simpa [F,hi] using (GM i hi hxU).symm
 ·intro i x hx
  by_cases hi:i=k
  ·simpa [F,hi] using hgc x hx
  ·simp [F,hi]
 ·intro i j hij x
  by_cases hi:i=k
  ·have hj:j≠k:=fun hj=>hij (hi.trans hj.symm)
   simp [F,hj,cG,cK]
  ·simp [F,hi,cG,cK]
lemma XQ {X Y I:Type} (D:I->Set X) (g:I->X->Y) (f:X->Y) (hd:Pairwise (Disjoint on D)) {i:I} {x:X} (hx:x∈D i) :
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 lY D g f x=g i x:=by
 intro lY
 classical
 have he: ∃ j,x∈D j:=⟨i,hx⟩
 have hi:Classical.choose he=i:=by
  by_contra hne
  exact Set.disjoint_left.mp (hd hne) (Classical.choose_spec he) hx
 simp only [lY,dif_pos he,hi]
lemma IP {X Y I:Type} (D:I->Set X) (g:I->X->Y) (f:X->Y) {x:X} (hx: ∀ i,x∉D i) :
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 lY D g f x=f x:=by
 intro lY
 simp only [lY,dif_neg (not_exists.mpr hx)]
lemma NV {X Y I:Type} [TopologicalSpace X] (D:I->Set X) (g:I->X->Y) (f:X->Y) (hD: ∀ i,IsOpen (D i)) (hd:Pairwise (Disjoint on D)) {i:I} {x:X} (hx:x∈D i) :
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 lY D g f=ᶠ[𝓝 x] g i:=by
 intro lY
 filter_upwards [(hD i).mem_nhds hx] with y hy
 exact XQ D g f hd hy
lemma NW {X Y I:Type} [TopologicalSpace X] [Fintype I] (D:I->Set X) (g:I->X->Y) (f:X->Y) (hD: ∀ i,IsOpen (D i)) {x:X} (hx: ∀ i,x∉D i) (m9: ∀ i,x∈frontier (D i)->g i=ᶠ[𝓝 x] f) :
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 lY D g f=ᶠ[𝓝 x] f:=by
 intro lY
 have cd i: ∀ᶠ y in 𝓝 x,y∈D i->g i y=f y:=by
  by_cases hc:x∈closure (D i)
  ·have hb:x∈frontier (D i):=by
    rw [(hD i).frontier_eq]
    exact ⟨hc,hx i⟩
   exact (m9 i hb).mono (fun _ hy _=>hy)
  ·filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy bw
   exact (hy (subset_closure bw)).elim
 filter_upwards [eventually_all.mpr cd] with y hy
 by_cases hm: ∃ i,y∈D i
 ·simp only [lY,dif_pos hm]
  exact hy (Classical.choose hm) (Classical.choose_spec hm)
 ·exact IP D g f (not_exists.mp hm)
lemma awB {E I:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] (D:I->Set E) (g:I->E->ℝ) (f:E->ℝ) (hD: ∀ i,IsOpen (D i)) (hd:Pairwise (Disjoint on D)) {U:Set E} (hf: ∀ x∈U,(∀ i,x∉D i)->ContDiffAt ℝ ∞ f x) (hg: ∀ i,∀ x∈U∩D i,ContDiffAt ℝ ∞ (g i) x) (m9: ∀ i,∀ x∈U∩frontier (D i),g i=ᶠ[𝓝 x] f) :
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 ContDiffOn ℝ ∞ (lY D g f) U:=by
 intro lY
 intro x hx
 by_cases hm: ∃ i,x∈D i
 ·obtain ⟨i,hi⟩:=hm
  exact ((hg i x ⟨hx,hi⟩).congr_of_eventuallyEq
   (NV D g f hD hd hi)).contDiffWithinAt
 ·have hn:=not_exists.mp hm
  exact ((hf x hx hn).congr_of_eventuallyEq
   (NW D g f hD hn
    (fun i hi=> m9 i x ⟨hx,hi⟩))).contDiffWithinAt
lemma a7D {I L:Type} (D:I->Set (ℝ × ℝ)) (g:I->L->(ℝ × ℝ)->ℝ) (f:L->(ℝ × ℝ)->ℝ) (hD: ∀ i,IsOpen (D i)) (hd:Pairwise (Disjoint on D)) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 ∀ (hzero: ∀ i j k,j≠k -> ∀ x∈D i,
   cG (cK (g i j) x) (cK (g i k) x)=0) {i:I} {x:ℝ × ℝ} (hx:x∈D i) (j k:L) (hjk:j≠k),cG
   (cK (lY D (fun i=>g i j) (f j)) x)
   (cK (lY D (fun i=>g i k) (f k)) x)=0:=by
 intro cG cK lY hzero i x hx j k hjk
 have NV: ∀ {X Y I:Type} [TopologicalSpace X] (D:I->Set X) (g:I->X->Y) (f:X->Y) (hD: ∀ i,IsOpen (D i)) (hd:Pairwise (Disjoint on D)) {i:I} {x:X} (hx:x∈D i),lY D g f=ᶠ[𝓝 x] g i:=@NV
 have heq l:=(NV D (fun i=>g i l) (f l) hD hd hx).fderiv_eq
  (𝕜:=ℝ)
 simp only [cK,heq]
 exact hzero i j k hjk x hx
end J
section J
open Metric
open scoped ContDiff
lemma a0W {I:Type} (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 IsOpen (gj H):=by
 intro ag gj
 exact isOpen_iUnion fun i=>OnePoint.isOpen_image_coe.mpr (b2 (H i))
lemma PX {I:Type} (H:I->ℂ ≃ₜ ℂ) (z:ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 (z:Sphere)∈gj H ↔ ∃ i,z∈ag (H i):=by
 intro ag gj
 simp [gj,OnePoint.coe_injective.mem_set_image]
lemma avR {I J:Type} (T:I->ℂ ≃ₜ ℂ) (F:J->ℂ ≃ₜ ℂ) (G B:Set Sphere) (π:Sphere->Sphere) (aI: ∀ x∈Gᶜ,π x∈B) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 let vi {I J:Type} (T:I->ℂ ≃ₜ ℂ) (F:J->ℂ ≃ₜ ℂ):Set Sphere:=
  (gj T∪gj F)ᶜ
 ∀ (ay:π ⁻¹' B⊆gj T∪gj F),vi T F⊆G:=by
 intro ag gj vi ay
 intro x hx
 by_contra hxG
 exact hx (ay (aI x hxG))
lemma baB {I:Type} (T:I->ℂ ≃ₜ ℂ) (G:Set Sphere) (π:Sphere->Sphere) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 ∀ (aV: ∀ i z,z∈frontier (ag (T i))->(z:Sphere)∈G),π ⁻¹' (π '' gj T)=gj T:=by
 intro ag gj aV
 apply Set.Subset.antisymm
 ·rintro x ⟨y,hy,heq⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp hy
  have hx:x∈π ⁻¹' (π '' (((↑):ℂ->Sphere) '' ag (T i))):=
   ⟨y,hi,heq⟩
  rw [tB G π ar hr (T i)
   (aV i)] at hx
  exact mem_iUnion.mpr ⟨i,hx⟩
 ·exact subset_preimage_image π _
lemma aze {I J:Type} (T:I->ℂ ≃ₜ ℂ) (F:J->ℂ ≃ₜ ℂ) (G B:Set Sphere) (π:Sphere->Sphere) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 ∀ (aV: ∀ i z,z∈frontier (ag (T i))->(z:Sphere)∈G) (oq:π ⁻¹' (B \ (π '' gj T))⊆gj F),π ⁻¹' B⊆gj T∪gj F:=by
 intro ag gj aV oq
 intro x hxB
 by_cases hxT:π x∈π '' gj T
 ·left
  have hx:x∈π ⁻¹' (π '' gj T):=hxT
  rwa [baB T G π ar hr aV] at hx
 ·exact Or.inr (oq ⟨hxB,hxT⟩)
lemma bgu {I J:Type} (T:I->ℂ ≃ₜ ℂ) (F:J->ℂ ≃ₜ ℂ) (B:Set Sphere) (π:Sphere->Sphere) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 ∀ (aU:π OnePoint.infty∉B \ (π '' gj T)) (oq:(fun z:ℂ=>π (z:Sphere)) ⁻¹' (B \ (π '' gj T)) ⊆
   ⋃ j,ag (F j)),π ⁻¹' (B \ (π '' gj T))⊆gj F:=by
 intro ag gj aU oq
 intro x hx
 cases x using OnePoint.rec with
 | infty=>exact (aU hx).elim
 | coe z =>
  obtain ⟨j,hj⟩:=mem_iUnion.mp (oq hx)
  exact (PX F z).mpr ⟨j,hj⟩
lemma avQ {I J:Type} (T:I->ℂ ≃ₜ ℂ) (F:J->ℂ ≃ₜ ℂ) (G B:Set Sphere) (π:Sphere->Sphere) (aI: ∀ x∈Gᶜ,π x∈B) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let gj {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,((↑):ℂ->Sphere) '' ag (H i)
 let jh {I:Type} (T:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (gj T)ᶜ
 ∀ (ay:π ⁻¹' B⊆gj T∪gj F),jh T⊆G∪gj F:=by
 intro ag gj jh ay
 intro x hx
 by_cases hxG:x∈G
 ·exact Or.inl hxG
 ·rcases ay (aI x hxG) with hT | hF
  ·exact (hx hT).elim
  ·exact Or.inr hF
end J
end al
section J
open scoped OnePoint
lemma awl
  {X I:Type} [TopologicalSpace X] [Finite I]
  (C:I->Set X) (hC: ∀ i,IsClosed (C i))
  (a1: ∀ i,IsPreconnected (C i)) (av:Pairwise (Disjoint on C))
  {i:I} {p:X} (hp:p∈C i) :
  connectedComponentIn (⋃ j,C j) p=C i:=by
 classical
 let R:Set X:=⋃ j:{j:I // j≠i},C j
 have hR:IsClosed R:=isClosed_iUnion_of_finite (fun j=>hC j)
 have hCR:Disjoint (C i) R:=by
  apply Set.disjoint_left.mpr
  intro x hx hxR
  obtain ⟨j,hj⟩:=mem_iUnion.mp hxR
  exact Set.disjoint_left.mp (av j.property.symm) hx hj
 have ay:(⋃ j,C j)⊆C i∪R:=by
  intro x hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp hx
  by_cases hji:j=i
  ·exact Or.inl (hji ▸ hj)
  ·exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
 have aq:connectedComponentIn (⋃ j,C j) p⊆C i:=by
  have hs:=isPreconnected_iff_subset_of_disjoint_closed.mp
   (isPreconnected_connectedComponentIn (F:=⋃ j,C j) (x:=p))
   (C i) R (hC i) hR ((connectedComponentIn_subset _ _).trans ay)
   (by rw [hCR.inter_eq,inter_empty])
  rcases hs with h | h
  ·exact h
  ·exact fun x hx=>(Set.disjoint_left.mp hCR hp
    (h (mem_connectedComponentIn (mem_iUnion.mpr ⟨i,hp⟩)))).elim
 exact aq.antisymm ((a1 i).subset_connectedComponentIn hp (subset_iUnion C i))
end J
namespace al
section J
open scoped OnePoint
lemma p5 (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 IsCompact (ba H):=by
 intro ag ba
 exact (fM H).image OnePoint.continuous_coe
lemma AY (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 IsPreconnected (ba H):=by
 intro ag ba
 exact (rY H).isPreconnected.closure.image _ OnePoint.continuous_coe.continuousOn
lemma NM (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 (ba H).Nontrivial:=by
 intro ag ba
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 have hzero:H 0∈closure (ag H):=by
  rw [qB]
  exact ⟨0,by simp,rfl⟩
 have bK:H 1∈closure (ag H):=by
  rw [qB]
  exact ⟨1,by simp,rfl⟩
 refine ⟨(H 0:ℂ),⟨H 0,hzero,rfl⟩,(H 1:ℂ),⟨H 1,bK,rfl⟩,?_⟩
 intro heq
 exact zero_ne_one (H.injective (OnePoint.coe_injective heq))
lemma rC {I:Type} (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 ∀ (av:Pairwise (Disjoint on fun i=>closure (ag (H i)))),Pairwise (Disjoint on fun i=>ba (H i)):=by
 intro ag ba av
 intro i j hij
 apply Set.disjoint_left.mpr
 rintro p ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
 have hyx:y=x:=OnePoint.coe_injective heq
 exact Set.disjoint_left.mp (av hij) hx (hyx ▸ hy)
lemma p6 {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 let a2 {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,ba (H i))ᶜ
 IsOpen (a2 H):=by
 intro ag ba a2
 exact (isClosed_iUnion_of_finite fun i=>(p5 (H i)).isClosed).isOpen_compl
set_option maxHeartbeats 480000 in
lemma Dv {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 let a2 {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,ba (H i))ᶜ
 ∀ (av:Pairwise (Disjoint on fun i=>closure (ag (H i)))),IsConnected (a2 H):=by
 intro ag ba a2 av
 let S:Set ℂ:=(⋃ i,closure (ag (H i)))ᶜ
 have hS:IsPreconnected S:=ajQ H av
 have aL:(∞: Sphere)∈closure (((↑):ℂ->Sphere) '' S):=by
  have bw: ∀ᶠ z:ℂ in coclosedCompact ℂ,z∈S:=by
   rw [coclosedCompact_eq_cocompact]
   exact (isCompact_iUnion fun i=>fM (H i)).compl_mem_cocompact
  exact mem_closure_of_tendsto OnePoint.tendsto_coe_infty
   (bw.mono fun z hz=>⟨z,hz,rfl⟩)
 have aq:((↑):ℂ->Sphere) '' S⊆a2 H:=by
  rintro _ ⟨z,hz,rfl⟩ hb
  obtain ⟨i,x,hx,heq⟩:=mem_iUnion.mp hb
  have hxz:x=z:=OnePoint.coe_injective heq
  exact hz (mem_iUnion.mpr ⟨i,hxz ▸ hx⟩)
 have oA:a2 H⊆closure (((↑):ℂ->Sphere) '' S):=by
  intro p hp
  cases p using OnePoint.rec with
  | infty=>exact aL
  | coe z =>
   apply subset_closure
   refine ⟨z,?_,rfl⟩
   intro hz
   obtain ⟨i,hi⟩:=mem_iUnion.mp hz
   exact hp (mem_iUnion.mpr ⟨i,z,hi,rfl⟩)
 refine ⟨⟨∞,?_⟩,(hS.image _ OnePoint.continuous_coe.continuousOn).subset_closure aq oA⟩
 intro hb
 obtain ⟨i,z,_,heq⟩:=mem_iUnion.mp hb
 exact OnePoint.coe_ne_infty z heq
end J
section J
open al
set_option maxHeartbeats 480000 in
lemma biU :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let ba (H:ℂ ≃ₜ ℂ):Set Sphere:=
  ((↑):ℂ->Sphere) '' closure (ag H)
 let a2 {I:Type} (H:I->ℂ ≃ₜ ℂ):Set Sphere:=
  (⋃ i,ba (H i))ᶜ
 let nC:Prop:=
  ∀ (n:ℕ) (H:Fin n->ℂ ≃ₜ ℂ),
   Pairwise (Disjoint on fun i=>closure (ag (H i))) →
   ∀ e:Sphere ≃ₜ Sphere,∃ (V:Set Sphere) (f:Sphere->Sphere),
    IsCircleDomain V∧IsConformalEquivalence f (e '' a2 H) V
 ∀ (aQW:nC) {I:Type} [Finite I] (H:I->ℂ ≃ₜ ℂ) (hd:Pairwise (Disjoint on fun i=>closure (ag (H i)))) {W:Set Sphere} (e:Sphere ≃ₜ Sphere) (hW:W⊆a2 H) (he:IsConformalOn e W),∃ (V:Set Sphere) (f:Sphere->Sphere),
   IsCircleDomain V∧BijOn f (a2 H) V∧IsConformalOn f W ∧
    IsConformalEquivalence (f∘e.symm) (e '' a2 H) V:=by
 intro ag ba a2 nC aQW I _ H hd W e hW he
 classical
 let:Fintype I:=Fintype.ofFinite I
 let a:I ≃ Fin (Fintype.card I):=Fintype.equivFin I
 let H':Fin (Fintype.card I)->ℂ ≃ₜ ℂ:=fun i=>H (a.symm i)
 have hd':Pairwise (Disjoint on fun i=>closure (ag (H' i))):=
  fun _ _ hij=>hd (a.symm.injective.ne hij)
 have fF:a2 H'=a2 H:=by
  apply congrArg compl
  ext p
  constructor
  ·intro hp
   obtain ⟨i,hi⟩:=mem_iUnion.mp hp
   exact mem_iUnion.mpr ⟨a.symm i,hi⟩
  ·intro hp
   obtain ⟨i,hi⟩:=mem_iUnion.mp hp
   apply mem_iUnion.mpr
   refine ⟨a i,?_⟩
   simpa only [H',a.symm_apply_apply] using hi
 obtain ⟨V,g,hV,hg⟩:=aQW (Fintype.card I) H' hd' e
 rw [fF] at hg
 refine ⟨V,g∘e,hV,hg.bijOn.comp e.injective.bijOn_image,
  hg.1.comp he (fun p hp=>⟨p,hW hp,rfl⟩),?_⟩
 have heq:(g∘e)∘e.symm=g:=by funext p;simp only [comp_apply,e.apply_symm_apply]
 simpa only [heq] using hg
end J
lemma alF {a b τ:ℝ} (ha:0≤a) (hb:0≤b) (hτ:0<τ) :
 let ID (a b τ:ℝ):ℝ:=
  a*Real.sqrt (b+τ)/Real.sqrt (a+τ) +
   b*Real.sqrt (a+τ)/Real.sqrt (b+τ)
 ID a b τ =
   (2*a*b+τ*(a+b))/Real.sqrt ((a+τ)*(b+τ)):=by
 intro ID
 have SC:0<a+τ:=add_pos_of_nonneg_of_pos ha hτ
 have agj:0<b+τ:=add_pos_of_nonneg_of_pos hb hτ
 have hsa:Real.sqrt (a+τ)≠0:=ne_of_gt (Real.sqrt_pos.2 SC)
 have hsb:Real.sqrt (b+τ)≠0:=ne_of_gt (Real.sqrt_pos.2 agj)
 have bkx:=Real.sq_sqrt SC.le
 have bky:=Real.sq_sqrt agj.le
 rw [Real.sqrt_mul SC.le]
 unfold ID
 field_simp
 nlinarith
lemma a5D {a b τ:ℝ} (ha:0≤a) (hb:0≤b) (hτ:0<τ) :
 let ID (a b τ:ℝ):ℝ:=
  a*Real.sqrt (b+τ)/Real.sqrt (a+τ) +
   b*Real.sqrt (a+τ)/Real.sqrt (b+τ)
 ID a b τ≤a+b:=by
 intro ID
 have alF: ∀ {a b τ:ℝ} (ha:0≤a) (hb:0≤b) (hτ:0<τ),ID a b τ=(2*a*b+τ*(a+b))/Real.sqrt ((a+τ)*(b+τ)):=@alF
 rw [alF ha hb hτ]
 have hp:0<(a+τ)*(b+τ):=
  mul_pos (add_pos_of_nonneg_of_pos ha hτ) (add_pos_of_nonneg_of_pos hb hτ)
 have hd:0<Real.sqrt ((a+τ)*(b+τ)):=Real.sqrt_pos.2 hp
 apply (div_le_iff₀ hd).2
 have hn:0≤2*a*b+τ*(a+b):=by positivity
 apply (sq_le_sq₀ hn (mul_nonneg (add_nonneg ha hb) hd.le)).mp
 rw [mul_pow,Real.sq_sqrt hp.le]
 have mH:0≤(a - b) ^ 2*(a*b+τ*(a+b)):=by positivity
 nlinarith
lemma apU {a b:ℝ} (ha:0≤a) :
  Tendsto (fun τ:ℝ=>a*Real.sqrt (b+τ)/Real.sqrt (a+τ)) (𝓝 0)
   (𝓝 (Real.sqrt a*Real.sqrt b)):=by
 by_cases ha0:a=0
 ·subst a
  simp
 have hsa:Real.sqrt a≠0:=Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne ha (Ne.symm ha0))
 have rU (c:ℝ):Tendsto (fun τ:ℝ=>Real.sqrt (c+τ)) (𝓝 0)
   (𝓝 (Real.sqrt c)):=by
  have rH:Tendsto (fun τ:ℝ=>c+τ) (𝓝 0) (𝓝 (c+0)):=
   tendsto_const_nhds.add tendsto_id
  simpa only [Function.comp_def,add_zero] using
   (Real.continuous_sqrt.tendsto (c+0)).comp rH
 have h:Tendsto (fun τ:ℝ=>a*Real.sqrt (b+τ)/Real.sqrt (a+τ)) (𝓝 0)
   (𝓝 (a*Real.sqrt b/Real.sqrt a)):=
  (tendsto_const_nhds.mul (rU b)).div (rU a) hsa
 have heq:a*Real.sqrt b/Real.sqrt a=Real.sqrt a*Real.sqrt b:=by
  apply (div_eq_iff hsa).2
  have hsq:=Real.sq_sqrt ha
  calc
   a*Real.sqrt b=Real.sqrt a ^ 2*Real.sqrt b:=by rw [hsq]
   _=Real.sqrt a*Real.sqrt b*Real.sqrt a:=by ring
 rwa [heq] at h
lemma bhF {a b:ℝ} (ha:0≤a) (hb:0≤b) :
 let ID (a b τ:ℝ):ℝ:=
  a*Real.sqrt (b+τ)/Real.sqrt (a+τ) +
   b*Real.sqrt (a+τ)/Real.sqrt (b+τ)
 Tendsto (ID a b) (𝓝[>] 0) (𝓝 (2*Real.sqrt (a*b))):=by
 intro ID
 have h:=(apU (b:=b) ha).add (apU (b:=a) hb)
 have heq:Real.sqrt a*Real.sqrt b+Real.sqrt b*Real.sqrt a =
   2*Real.sqrt (a*b):=by rw [Real.sqrt_mul ha];ring
 rw [heq] at h
 exact h.mono_left nhdsWithin_le_nhds
section J
open Finset
lemma afq (x y:ℕ->ℝ) (n:ℕ) :
  (∑ i∈range n,x i ^ 2)*(∑ i∈range n,y i ^ 2) -
   (∑ i∈range n,x i*y i) ^ 2 =
  ∑ j∈range n,∑ i∈range j,(x i*y j - x j*y i) ^ 2:=by
 induction n with
 | zero=> simp
 | succ n ih =>
  have hsum:(∑ i∈range n,(x i*y n - x n*y i) ^ 2) =
    y n ^ 2*(∑ i∈range n,x i ^ 2) +
    x n ^ 2*(∑ i∈range n,y i ^ 2) -
    (2*x n*y n)*(∑ i∈range n,x i*y i):=by
   calc
    _ = ∑ i∈range n,(y n ^ 2*x i ^ 2+x n ^ 2*y i ^ 2 -
      (2*x n*y n)*(x i*y i)):=by
     apply sum_congr rfl
     intro i _
     ring
    _=_:=by
     rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  simp only [sum_range_succ]
  rw [← ih,hsum]
  ring
lemma bgy (x y:ℕ->ℝ) (n:ℕ) :
  Real.sqrt ((∑ i∈range n,x i ^ 2)*(∑ i∈range n,y i ^ 2) -
   (∑ i∈range n,x i*y i) ^ 2) ≤
  ∑ j∈range n,∑ i∈range j,|x i*y j - x j*y i|:=by
 rw [afq]
 have Al (j:ℕ) :
   (∑ i∈range j,(x i*y j - x j*y i) ^ 2) ≤
    (∑ i∈range j,|x i*y j - x j*y i|) ^ 2:=by
  simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg
   (s:=range j) (f:=fun i => |x i*y j - x j*y i|)
   (fun i _=>abs_nonneg _)
 have ma (j:ℕ):0 ≤ ∑ i∈range j,|x i*y j - x j*y i|:=
  sum_nonneg fun _ _=>abs_nonneg _
 have hsum:=sum_le_sum (s:=range n) (fun j _=>Al j)
 have ph:=sum_sq_le_sq_sum_of_nonneg (s:=range n)
  (f:=fun j => ∑ i∈range j,|x i*y j - x j*y i|) (fun j _=> ma j)
 exact Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun j _=> ma j),hsum.trans ph⟩
end J
lemma Je {T D:ℝ} (hT:0≤T) (hD:0≤D) :
 let u6 (T D:ℝ):ℝ:=(T+Real.sqrt (T ^ 2 - 4*D))/2
 let uI (T D:ℝ):ℝ:=(T - Real.sqrt (T ^ 2 - 4*D))/2
 0≤u6 T D∧0≤uI T D:=by
 intro u6 uI
 have hs:Real.sqrt (T ^ 2 - 4*D)≤T:=
  Real.sqrt_le_iff.mpr ⟨hT,by nlinarith⟩
 constructor
 ·unfold u6
  positivity
 ·unfold uI
  linarith
lemma aoL (T D:ℝ) :
 let u6 (T D:ℝ):ℝ:=(T+Real.sqrt (T ^ 2 - 4*D))/2
 let uI (T D:ℝ):ℝ:=(T - Real.sqrt (T ^ 2 - 4*D))/2
 u6 T D+uI T D=T:=by
 intro u6 uI
 unfold u6 uI
 ring
lemma aoK {T D:ℝ} (sX:0≤T ^ 2 - 4*D) :
 let u6 (T D:ℝ):ℝ:=(T+Real.sqrt (T ^ 2 - 4*D))/2
 let uI (T D:ℝ):ℝ:=(T - Real.sqrt (T ^ 2 - 4*D))/2
 u6 T D*uI T D=D:=by
 intro u6 uI
 have hs:=Real.sq_sqrt sX
 unfold u6 uI
 nlinarith
lemma apY {T D τ:ℝ} (hT:0≤T) (hD:0≤D) (sX:0≤T ^ 2 - 4*D) (hτ:0<τ) :
 let ID (a b τ:ℝ):ℝ:=
  a*Real.sqrt (b+τ)/Real.sqrt (a+τ) +
   b*Real.sqrt (a+τ)/Real.sqrt (b+τ)
 let u6 (T D:ℝ):ℝ:=(T+Real.sqrt (T ^ 2 - 4*D))/2
 let uI (T D:ℝ):ℝ:=(T - Real.sqrt (T ^ 2 - 4*D))/2
 let sm (T D τ:ℝ):ℝ:=
  (2*D+τ*T)/Real.sqrt (D+τ*T+τ ^ 2)
 sm T D τ=ID (u6 T D) (uI T D) τ:=by
 intro ID u6 uI sm
 have alF: ∀ {a b τ:ℝ} (ha:0≤a) (hb:0≤b) (hτ:0<τ),ID a b τ=(2*a*b+τ*(a+b))/Real.sqrt ((a+τ)*(b+τ)):=@alF
 have Je: ∀ {T D:ℝ} (hT:0≤T) (hD:0≤D),0≤u6 T D∧0≤uI T D:=@Je
 have aoL: ∀ (T D:ℝ),u6 T D+uI T D=T:=@aoL
 have aoK: ∀ {T D:ℝ} (sX:0≤T ^ 2 - 4*D),u6 T D*uI T D=D:=@aoK
 obtain ⟨hhi,hlo⟩:=Je hT hD
 have hp:=aoK sX
 have hs:=aoL T D
 rw [alF hhi hlo hτ]
 have hn:2*u6 T D*uI T D +
   τ*(u6 T D+uI T D)=2*D+τ*T:=by
  rw [hs]
  nlinarith [hp]
 have hd:(u6 T D+τ)*(uI T D+τ)=D+τ*T+τ ^ 2:=by
  nlinarith [hp,hs]
 rw [hn,hd]
lemma bhN {T D τ:ℝ} (hT:0≤T) (hD:0≤D) (sX:0≤T ^ 2 - 4*D) (hτ:0<τ) :
 let sm (T D τ:ℝ):ℝ:=
  (2*D+τ*T)/Real.sqrt (D+τ*T+τ ^ 2)
 sm T D τ≤T:=by
 intro sm
 let ID (a b τ:ℝ):ℝ:=
  a*Real.sqrt (b+τ)/Real.sqrt (a+τ) +
   b*Real.sqrt (a+τ)/Real.sqrt (b+τ)
 let u6 (T D:ℝ):ℝ:=(T+Real.sqrt (T ^ 2 - 4*D))/2
 let uI (T D:ℝ):ℝ:=(T - Real.sqrt (T ^ 2 - 4*D))/2
 have a5D: ∀ {a b τ:ℝ} (ha:0≤a) (hb:0≤b) (hτ:0<τ),ID a b τ≤a+b:=@a5D
 have Je: ∀ {T D:ℝ} (hT:0≤T) (hD:0≤D),0≤u6 T D∧0≤uI T D:=@Je
 have aoL: ∀ (T D:ℝ),u6 T D+uI T D=T:=@aoL
 have apY: ∀ {T D τ:ℝ} (hT:0≤T) (hD:0≤D) (sX:0≤T ^ 2 - 4*D) (hτ:0<τ),sm T D τ=ID (u6 T D) (uI T D) τ:=@apY
 rw [apY hT hD sX hτ]
 exact (a5D (Je hT hD).1 (Je hT hD).2 hτ).trans_eq
  (aoL T D)
lemma bhK {T D:ℝ} (hT:0≤T) (hD:0≤D) (sX:0≤T ^ 2 - 4*D) :
 let sm (T D τ:ℝ):ℝ:=
  (2*D+τ*T)/Real.sqrt (D+τ*T+τ ^ 2)
 Tendsto (sm T D) (𝓝[>] 0) (𝓝 (2*Real.sqrt D)):=by
 intro sm
 have h:=bhF (Je hT hD).1 (Je hT hD).2
 rw [aoK sX] at h
 apply h.congr'
 filter_upwards [show ∀ᶠ τ:ℝ in 𝓝[>] 0,0<τ from self_mem_nhdsWithin] with τ hτ
 exact (apY hT hD sX hτ).symm
lemma bhD {X:Type} [MeasurableSpace X] {μ:Measure X} {T D:X->ℝ} (hT:Measurable T) (hD:Measurable D) (hT0: ∀ x,0≤T x) (hD0: ∀ x,0≤D x) (sX: ∀ x,0≤T x ^ 2 - 4*D x) (ef:Integrable T μ) :
 let sm (T D τ:ℝ):ℝ:=
  (2*D+τ*T)/Real.sqrt (D+τ*T+τ ^ 2)
 Tendsto (fun τ:ℝ => ∫ x,sm (T x) (D x) τ ∂μ) (𝓝[>] 0)
   (𝓝 (∫ x,2*Real.sqrt (D x) ∂μ)):=by
 intro sm
 have ft (τ:ℝ):Measurable (fun x=> sm (T x) (D x) τ):=by
  unfold sm
  fun_prop
 apply tendsto_integral_filter_of_dominated_convergence T
 ·exact Filter.Eventually.of_forall fun τ=>(ft τ).aestronglyMeasurable
 ·filter_upwards [show ∀ᶠ τ:ℝ in 𝓝[>] 0,0<τ from self_mem_nhdsWithin] with τ hτ
  apply Filter.Eventually.of_forall
  intro x
  have hn:0≤ sm (T x) (D x) τ:=by
   have ht:=hT0 x
   have hd:=hD0 x
   unfold sm
   positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact bhN (hT0 x) (hD0 x) (sX x) hτ
 ·exact ef
 ·exact Filter.Eventually.of_forall fun x=>bhK (hT0 x) (hD0 x) (sX x)
lemma axX (x y:ℕ->ℝ) (n:ℕ) :
 let qJ (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)+(∑ i∈Finset.range n,y i ^ 2)
 0≤qJ x y n:=by
 intro qJ
 unfold qJ
 positivity
lemma acL (x y:ℕ->ℝ) (n:ℕ) :
 let xp (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)*(∑ i∈Finset.range n,y i ^ 2) -
   (∑ i∈Finset.range n,x i*y i) ^ 2
 0≤xp x y n:=by
 intro xp
 unfold xp
 rw [afq]
 exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=> sq_nonneg _
lemma axZ (x y:ℕ->ℝ) (n:ℕ) :
 let qJ (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)+(∑ i∈Finset.range n,y i ^ 2)
 let xp (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)*(∑ i∈Finset.range n,y i ^ 2) -
   (∑ i∈Finset.range n,x i*y i) ^ 2
 0≤qJ x y n ^ 2 - 4*xp x y n:=by
 intro qJ xp
 unfold qJ xp
 nlinarith [sq_nonneg ((∑ i∈Finset.range n,x i ^ 2) -
  (∑ i∈Finset.range n,y i ^ 2)),sq_nonneg (∑ i∈Finset.range n,x i*y i)]
section J
open Matrix
lemma acS (a b c τ:ℝ) :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let wR (a b c τ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI a b c+τ • 1
 (wR a b c τ).det=(a*c - b ^ 2)+τ*(a+c)+τ ^ 2:=by
 intro yI wR
 simp [wR,yI,Matrix.det_fin_two]
 ring
lemma ayz {a b c τ:ℝ} (ha:0≤a) (hc:0≤c) (hD:0≤a*c - b ^ 2) (hτ:0<τ) :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let wR (a b c τ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI a b c+τ • 1
 0<(wR a b c τ).det:=by
 intro yI wR
 have acS: ∀ (a b c τ:ℝ),(wR a b c τ).det=(a*c - b ^ 2)+τ*(a+c)+τ ^ 2:=@acS
 rw [acS]
 exact add_pos_of_nonneg_of_pos (add_nonneg hD (mul_nonneg hτ.le (add_nonneg ha hc)))
  (sq_pos_of_pos hτ)
lemma bh7 {a b c τ:ℝ} (ha:0≤a) (hc:0≤c) (hD:0≤a*c - b ^ 2) (hτ:0<τ) :
 let sm (T D τ:ℝ):ℝ:=
  (2*D+τ*T)/Real.sqrt (D+τ*T+τ ^ 2)
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let wR (a b c τ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI a b c+τ • 1
 Matrix.trace ((wR a b c τ)⁻¹*yI a b c) *
   Real.sqrt (wR a b c τ).det =
   sm (a+c) (a*c - b ^ 2) τ:=by
 intro sm yI wR
 have acS: ∀ (a b c τ:ℝ),(wR a b c τ).det=(a*c - b ^ 2)+τ*(a+c)+τ ^ 2:=@acS
 have ayz: ∀ {a b c τ:ℝ} (ha:0≤a) (hc:0≤c) (hD:0≤a*c - b ^ 2) (hτ:0<τ),0<(wR a b c τ).det:=@ayz
 have a0:=ayz ha hc hD hτ
 have hne:=ne_of_gt a0
 have UG:0<Real.sqrt (wR a b c τ).det:=Real.sqrt_pos.mpr a0
 have hsq:=Real.sq_sqrt a0.le
 have ef:Matrix.trace ((wR a b c τ)⁻¹*yI a b c) =
   (2*(a*c - b ^ 2)+τ*(a+c))/(wR a b c τ).det:=by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two]
  simp [wR,yI,Matrix.trace_fin_two,div_eq_mul_inv]
  ring
 rw [ef];unfold sm;rw [← acS]
 have hmul:=congrArg (fun t:ℝ=>(2*(a*c - b ^ 2)+τ*(a+c))*t) hsq
 field_simp [hne,UG.ne']
 nlinarith only [hmul]
end J
section J
open Finset
set_option maxHeartbeats 480000 in
lemma aFb {X:Type} [MeasurableSpace X] {μ:Measure X} (x y:ℕ->X->ℝ) (n:ℕ) (hx: ∀ i,Measurable (x i)) (hy: ∀ i,Measurable (y i)) :
 let sm (T D τ:ℝ):ℝ:=
  (2*D+τ*T)/Real.sqrt (D+τ*T+τ ^ 2)
 let qJ (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)+(∑ i∈Finset.range n,y i ^ 2)
 let xp (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)*(∑ i∈Finset.range n,y i ^ 2) -
   (∑ i∈Finset.range n,x i*y i) ^ 2
 let lK (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  ∑ j∈Finset.range n,∑ i∈Finset.range j,|x i*y j - x j*y i|
 ∀ (ef:Integrable (fun z=>qJ (fun i=>x i z) (fun i=>y i z) n) μ) (Mw:Integrable (fun z=>lK (fun i=>x i z) (fun i=>y i z) n) μ) {ε:ℝ} (hε:(∫ z,2*lK (fun i=>x i z) (fun i=>y i z) n ∂μ)<ε),∃ τ:ℝ,0<τ ∧
   (∫ z,sm
    (qJ (fun i=>x i z) (fun i=>y i z) n)
    (xp (fun i=>x i z) (fun i=>y i z) n) τ ∂μ)<ε:=by
 intro sm qJ xp lK ef Mw ε hε
 let T:X->ℝ:=fun z=>qJ (fun i=>x i z) (fun i=>y i z) n
 let D:X->ℝ:=fun z=>xp (fun i=>x i z) (fun i=>y i z) n
 let W:X->ℝ:=fun z=>lK (fun i=>x i z) (fun i=>y i z) n
 have hT:Measurable T:=by
  dsimp [T,qJ]
  fun_prop
 have hD:Measurable D:=by
  dsimp [D,xp]
  fun_prop
 have aO (z:X):2*Real.sqrt (D z)≤2*W z:=by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact bgy (fun i=>x i z) (fun i=>y i z) n
 have hi:Integrable (fun z=>2*Real.sqrt (D z)) μ:=by
  apply (Mw.const_mul 2).mono'
   ((hD.sqrt.const_mul 2).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro z
  have ma:0≤2*Real.sqrt (D z):=by positivity
  simpa only [Real.norm_eq_abs,abs_of_nonneg ma] using aO z
 have aQA:(∫ z,2*Real.sqrt (D z) ∂μ)<ε:=
  (integral_mono hi (Mw.const_mul 2) aO).trans_lt hε
 have br:=bhD hT hD
  (fun z=>axX (fun i=>x i z) (fun i=>y i z) n)
  (fun z=>acL (fun i=>x i z) (fun i=>y i z) n)
  (fun z=>axZ (fun i=>x i z) (fun i=>y i z) n) ef
 have a0: ∀ᶠ τ:ℝ in 𝓝[>] 0,0<τ:=self_mem_nhdsWithin
 exact (a0.and (br.eventually (gt_mem_nhds aQA))).exists
end J
section J
open Matrix Finset
open scoped ContDiff Matrix.Norms.Elementwise
lemma afr (x y:ℕ->ℝ) (n:ℕ) :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈range n,x i ^ 2) (∑ i∈range n,x i*y i)
   (∑ i∈range n,y i ^ 2)
 kI x y n = ∑ i∈range n,Matrix.vecMulVec ![x i,y i] ![x i,y i]:=by
 intro yI kI
 ext i j
 fin_cases i <;> fin_cases j <;>
  simp [kI,yI,Matrix.vecMulVec,Matrix.sum_apply,pow_two,mul_comm]
lemma aI4 (x y:ℕ->ℝ) (n:ℕ) :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈range n,x i ^ 2) (∑ i∈range n,x i*y i)
   (∑ i∈range n,y i ^ 2)
 (kI x y n).PosSemidef:=by
 intro yI kI
 have afr: ∀ (x y:ℕ->ℝ) (n:ℕ),kI x y n = ∑ i∈range n,Matrix.vecMulVec ![x i,y i] ![x i,y i]:=@afr
 rw [afr]
 apply Matrix.posSemidef_sum
 intro i _
 simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star ![x i,y i]
lemma aI3 {τ:ℝ} (hτ:0<τ) (x y:ℕ->ℝ) (n:ℕ) :
 let sm (T D τ:ℝ):ℝ:=
  (2*D+τ*T)/Real.sqrt (D+τ*T+τ ^ 2)
 let qJ (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)+(∑ i∈Finset.range n,y i ^ 2)
 let xp (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)*(∑ i∈Finset.range n,y i ^ 2) -
   (∑ i∈Finset.range n,x i*y i) ^ 2
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈range n,x i ^ 2) (∑ i∈range n,x i*y i)
   (∑ i∈range n,y i ^ 2)
 Matrix.trace ((kI x y n+τ • 1)⁻¹*kI x y n) *
   Real.sqrt (kI x y n+τ • 1).det =
   sm (qJ x y n) (xp x y n) τ:=by
 intro sm qJ xp yI kI
 exact bh7
  (sum_nonneg (fun _ _=> sq_nonneg _)) (sum_nonneg (fun _ _=> sq_nonneg _))
  (acL x y n) hτ
set_option maxHeartbeats 480000 in
lemma aCB {X:Type} [MeasurableSpace X] {μ:Measure X} (x y:ℕ->X->ℝ) (n:ℕ) (hx: ∀ i,Measurable (x i)) (hy: ∀ i,Measurable (y i)) :
 let qJ (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)+(∑ i∈Finset.range n,y i ^ 2)
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let lK (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  ∑ j∈Finset.range n,∑ i∈Finset.range j,|x i*y j - x j*y i|
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈Finset.range n,x i ^ 2) (∑ i∈Finset.range n,x i*y i)
   (∑ i∈Finset.range n,y i ^ 2)
 ∀ (ef:Integrable (fun z=>qJ (fun i=>x i z) (fun i=>y i z) n) μ) (Mw:Integrable (fun z=>lK (fun i=>x i z) (fun i=>y i z) n) μ) {ε:ℝ} (hε:(∫ z,2*lK (fun i=>x i z) (fun i=>y i z) n ∂μ)<ε),∃ τ:ℝ,0<τ ∧
   (∀ z,(kI (fun i=>x i z) (fun i=>y i z) n+τ • 1).PosDef) ∧
   (∫ z,Matrix.trace
    ((kI (fun i=>x i z) (fun i=>y i z) n+τ • 1)⁻¹ *
     kI (fun i=>x i z) (fun i=>y i z) n) *
    Real.sqrt (kI (fun i=>x i z) (fun i=>y i z) n+τ • 1).det ∂μ)<ε:=by
 intro qJ yI lK kI ef Mw ε hε
 have aI4: ∀ (x y:ℕ->ℝ) (n:ℕ),(kI x y n).PosSemidef:=@aI4
 let sm (T D τ:ℝ):ℝ:=
  (2*D+τ*T)/Real.sqrt (D+τ*T+τ ^ 2)
 let xp (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)*(∑ i∈Finset.range n,y i ^ 2) -
   (∑ i∈Finset.range n,x i*y i) ^ 2
 have aFb: ∀ {X:Type} [MeasurableSpace X] {μ:Measure X} (x y:ℕ->X->ℝ) (n:ℕ) (hx: ∀ i,Measurable (x i)) (hy: ∀ i,Measurable (y i)) (ef:Integrable (fun z=>qJ (fun i=>x i z) (fun i=>y i z) n) μ) (Mw:Integrable (fun z=>lK (fun i=>x i z) (fun i=>y i z) n) μ) {ε:ℝ} (hε:(∫ z,2*lK (fun i=>x i z) (fun i=>y i z) n ∂μ)<ε),∃ τ:ℝ,0<τ∧(∫ z,sm (qJ (fun i=>x i z) (fun i=>y i z) n) (xp (fun i=>x i z) (fun i=>y i z) n) τ ∂μ)<ε:=@aFb
 have aI3: ∀ {τ:ℝ} (hτ:0<τ) (x y:ℕ->ℝ) (n:ℕ),Matrix.trace ((kI x y n+τ • 1)⁻¹*kI x y n)*Real.sqrt (kI x y n+τ • 1).det=sm (qJ x y n) (xp x y n) τ:=@aI3
 obtain ⟨τ,hτ,aF⟩:=aFb x y n hx hy ef Mw hε
 refine ⟨τ,hτ,fun z => ?_,?_⟩
 ·exact Matrix.PosDef.posSemidef_add (aI4 _ _ _)
   (Matrix.PosDef.one.smul hτ)
 ·simpa only [aI3 hτ] using aF
lemma aFT (x y:ℕ->(ℝ × ℝ)->ℝ) (n:ℕ) (hx: ∀ i,ContDiff ℝ ∞ (x i)) (hy: ∀ i,ContDiff ℝ ∞ (y i)) {S:Set (ℝ × ℝ)} (hS:Bornology.IsBounded S) {ε:ℝ} :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let lK (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  ∑ j∈Finset.range n,∑ i∈Finset.range j,|x i*y j - x j*y i|
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈range n,x i ^ 2) (∑ i∈range n,x i*y i)
   (∑ i∈range n,y i ^ 2)
 ∀ (hε:(∫ z in S,2*lK (fun i=>x i z) (fun i=>y i z) n)<ε),∃ τ:ℝ,0<τ ∧
   ContDiff ℝ ∞ (fun z=>kI (fun i=>x i z) (fun i=>y i z) n+τ • 1) ∧
   (∀ z,(kI (fun i=>x i z) (fun i=>y i z) n+τ • 1).PosDef) ∧
   (∫ z in S,Matrix.trace
    ((kI (fun i=>x i z) (fun i=>y i z) n+τ • 1)⁻¹ *
     kI (fun i=>x i z) (fun i=>y i z) n) *
    Real.sqrt (kI (fun i=>x i z) (fun i=>y i z) n+τ • 1).det)<ε:=by
 intro yI lK kI hε
 let qJ (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  (∑ i∈Finset.range n,x i ^ 2)+(∑ i∈Finset.range n,y i ^ 2)
 have hT:Continuous (fun z=>qJ (fun i=>x i z) (fun i=>y i z) n):=by
  unfold qJ
  fun_prop
 have hW:Continuous (fun z=>lK (fun i=>x i z) (fun i=>y i z) n):=by
  unfold lK
  fun_prop
 have hTi:IntegrableOn (fun z=>qJ (fun i=>x i z) (fun i=>y i z) n) S:=
  (hT.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set subset_closure
 have hWi:IntegrableOn (fun z=>lK (fun i=>x i z) (fun i=>y i z) n) S:=
  (hW.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set subset_closure
 obtain ⟨τ,hτ,hPD,hE⟩:=aCB x y n
  (fun i=>(hx i).continuous.measurable) (fun i=>(hy i).continuous.measurable) hTi hWi hε
 refine ⟨τ,hτ,?_,hPD,hE⟩
 apply contDiff_pi.mpr
 intro i
 apply contDiff_pi.mpr
 intro j
 fin_cases i <;> fin_cases j <;>
  simp [kI,yI]
  <;> fun_prop
end J
set_option maxHeartbeats 480000 in
lemma aY3 (u v c:ℝ × ℝ) {q p r s:ℝ->ℝ} {h:ℝ} (hh:0≤h) (hq:Continuous q) (hp:Continuous p) (hr:Continuous r) (hs:Continuous s) (hq0: ∀ t∈Icc 0 h,0≤q t) (hp0: ∀ t∈Icc 0 h,0≤p t) (hrh: ∀ t∈Icc 0 h,|r t| ≤ h) (hsh: ∀ t∈Icc 0 h,|s t| ≤ h) (ahp:(∫ t in Icc 0 h,q t)=h) (ahe:(∫ t in Icc 0 h,p t)=h) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 (∫ z in Icc 0 h ×ˢ Icc 0 h,
   |cG (q z.1 • u+r z.1 • c) (p z.2 • v+s z.2 • c)|
   ∂volume.prod volume) ≤
   h ^ 2 * |cG u v| + h ^ 3 *
    (|cG u c| + |cG c v|):=by
 intro cG
 let A:=|cG u v|
 let B:=|cG u c|
 let C:=|cG c v|
 let D:=Icc (0:ℝ) h ×ˢ Icc (0:ℝ) h
 have cH:IsCompact D:=isCompact_Icc.prod isCompact_Icc
 have hf:IntegrableOn (fun z:ℝ × ℝ =>
   |cG (q z.1 • u+r z.1 • c) (p z.2 • v+s z.2 • c)|)
   D (volume.prod volume):=by
  apply ContinuousOn.integrableOn_compact cH
  unfold cG
  fun_prop
 have hqp:IntegrableOn (fun z:ℝ × ℝ=>(q z.1*p z.2)*A)
   D (volume.prod volume):=by
  apply ContinuousOn.integrableOn_compact cH
  fun_prop
 have hq1:IntegrableOn (fun z:ℝ × ℝ=>(q z.1*1)*(h*B))
   D (volume.prod volume):=by
  apply ContinuousOn.integrableOn_compact cH
  fun_prop
 have h1p:IntegrableOn (fun z:ℝ × ℝ=>(1*p z.2)*(h*C))
   D (volume.prod volume):=by
  apply ContinuousOn.integrableOn_compact cH
  fun_prop
 have hbound:=setIntegral_mono_on hf ((hqp.add hq1).add h1p) cH.measurableSet
  (fun z hz=>(ZY u v c (hq0 _ hz.1)
   (hp0 _ hz.2) (hrh _ hz.1) (hsh _ hz.2)).trans_eq (by dsimp [A,B,C];ring))
 have bK:(∫ t in Icc (0:ℝ) h,(1:ℝ))=h:=by
  simp [hh]
 have CZ:(∫ z in Icc 0 h ×ˢ Icc 0 h,q z.1 ∂volume.prod volume)=h*h:=by
  simpa only [mul_one,ahp,bK] using
   (setIntegral_prod_mul (μ:=volume) (ν:=volume)
    q (fun _:ℝ=>(1:ℝ)) (Icc 0 h) (Icc 0 h))
 have Ue:(∫ z in Icc 0 h ×ˢ Icc 0 h,p z.2 ∂volume.prod volume)=h*h:=by
  simpa only [one_mul,ahe,bK] using
   (setIntegral_prod_mul (μ:=volume) (ν:=volume)
    (fun _:ℝ=>(1:ℝ)) p (Icc 0 h) (Icc 0 h))
 calc
  _≤(∫ z in D,(q z.1*p z.2)*A+(q z.1*1)*(h*B) +
    (1*p z.2)*(h*C) ∂volume.prod volume):=hbound
  _=h ^ 2*A+h ^ 3*(B+C):=by
   have rH:=integral_add (hqp.add hq1) h1p
   have af0:=integral_add hqp hq1
   simp only [Pi.add_apply] at rH af0
   rw [rH,af0]
   simp only [D,integral_mul_const,setIntegral_prod_mul,ahp,ahe,CZ,
    one_mul,Ue]
   ring
lemma Qv {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (x:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 Continuous (fun θ=>b9 h δ θ x):=by
 intro kg b9
 unfold b9
 exact (((B3 hh hδ c5).continuous.comp
  (continuous_const.sub continuous_id)).add continuous_id).sub continuous_const
set_option maxHeartbeats 480000 in
lemma aat (u v c:ℝ × ℝ) (x y:ℝ) {h δ χ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (kR:0≤χ) (kS:χ≤1) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 (∫ z in Icc 0 h ×ˢ Icc 0 h,
   |cG
    (((1 - χ)+χ*deriv (b9 h δ z.1) x) • u +
     (b9 h δ z.1 x - x) • c)
    (((1 - χ)+χ*deriv (b9 h δ z.2) y) • v +
     (b9 h δ z.2 y - y) • c)| ∂volume.prod volume)/h ^ 2 ≤
   |cG u v| + h*(|cG u c| + |cG c v|):=by
 intro kg b9 cG
 let q:=fun θ=>(1 - χ)+χ*deriv (b9 h δ θ) x
 let p:=fun θ=>(1 - χ)+χ*deriv (b9 h δ θ) y
 let r:=fun θ=>b9 h δ θ x - x
 let s:=fun θ=>b9 h δ θ y - y
 have hq:Continuous q:=continuous_const.add
  (continuous_const.mul (Qu hh hδ c5 x))
 have hp:Continuous p:=continuous_const.add
  (continuous_const.mul (Qu hh hδ c5 y))
 have hr:Continuous r:=(Qv hh hδ c5 x).sub continuous_const
 have hs:Continuous s:=(Qv hh hδ c5 y).sub continuous_const
 have hq0 (θ:ℝ):0≤q θ:=
  add_nonneg (sub_nonneg.mpr kS)
   (mul_nonneg kR (QK hh hδ θ x))
 have hp0 (θ:ℝ):0≤p θ:=
  add_nonneg (sub_nonneg.mpr kS)
   (mul_nonneg kR (QK hh hδ θ y))
 have hqm:(∫ θ in Icc 0 h,q θ)=h:=by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh.le]
  exact ajb hh hδ c5 x χ
 have hpm:(∫ θ in Icc 0 h,p θ)=h:=by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh.le]
  exact ajb hh hδ c5 y χ
 have hbound:=aY3 u v c hh.le hq hp hr hs
  (fun θ _=>hq0 θ) (fun θ _=>hp0 θ)
  (fun θ _=>BF hh δ θ x)
  (fun θ _=>BF hh δ θ y) hqm hpm
 apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
 exact hbound.trans_eq (by ring)
section J
open ProbabilityTheory
open scoped ENNReal
lemma Oz (h:ℝ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 f3 h=(ENNReal.ofReal h)⁻¹ • volume.restrict (Icc 0 h):=by
 intro f3
 simp only [f3,ProbabilityTheory.cond,Real.volume_Icc,sub_zero]
lemma yC {h:ℝ} (hh:0<h) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 IsProbabilityMeasure (f3 h):=by
 intro f3
 apply cond_isProbabilityMeasure_of_finite
 ·simp [Real.volume_Icc,hh]
 ·simp [Real.volume_Icc]
lemma aja (h:ℝ) (f:ℝ × ℝ->ℝ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 (∫ z,f z ∂(f3 h).prod (f3 h)) =
   (∫ z in Icc 0 h ×ˢ Icc 0 h,f z ∂volume.prod volume)/h ^ 2:=by
 intro f3
 have Oz: ∀ (h:ℝ),f3 h=(ENNReal.ofReal h)⁻¹ • volume.restrict (Icc 0 h):=@Oz
 rw [Oz,Measure.prod_smul_left,Measure.prod_smul_right,
  smul_smul,← Measure.prod_restrict,integral_smul_measure]
 simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,smul_eq_mul]
 by_cases hh:0≤h
 ·rw [ENNReal.toReal_ofReal hh]
  ring
 ·have he:Icc 0 h = ∅:=Icc_eq_empty_of_lt (lt_of_not_ge hh)
  simp [he]
lemma Xv (μ:Measure ℝ) [IsProbabilityMeasure μ]
  {n:ℕ} {i j:Fin n} (hij:i≠j) :
  MeasurePreserving (fun θ:Fin n->ℝ=>(θ i,θ j))
   (Measure.pi (fun _=>μ)) (μ.prod μ):=by
 refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),?_⟩
 have vI:=(iIndepFun_pi (μ:=fun _:Fin n=>μ)
  (X:=fun _=> id) (fun _=>aemeasurable_id)).indepFun hij
 have bn:=vI.map_prod_eq_prod_map_map
  (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
 simpa only [(measurePreserving_eval (fun _:Fin n=>μ) i).map_eq,
  (measurePreserving_eval (fun _:Fin n=>μ) j).map_eq] using bn
lemma aZc (μ:Measure ℝ) [IsProbabilityMeasure μ]
  {n:ℕ} {i j:Fin n} (hij:i≠j) (f:ℝ × ℝ->ℝ)
  (hf:AEStronglyMeasurable f (μ.prod μ)) :
  (∫ θ,f (θ i,θ j) ∂Measure.pi (fun _:Fin n=>μ)) =
   ∫ z,f z ∂μ.prod μ:=by
 have hp:=Xv μ hij
 rw [← hp.map_eq]
 exact (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hf)).symm
end J
lemma ir (N:ℕ) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 0<aY N:=by
 intro aY
 unfold aY
 positivity
lemma Ol (N:ℕ) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 aY N≤1:=by
 intro aY
 unfold aY
 apply (div_le_one (by positivity:0<(N:ℝ)+1)).mpr
 exact le_add_of_nonneg_left (Nat.cast_nonneg N)
lemma YB (N:ℕ) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 aY N*((N:ℝ)+1)=1:=by
 intro aY
 unfold aY
 exact div_mul_cancel₀ 1 (by positivity)
lemma Bi :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 Tendsto aY atTop (𝓝 0):=by
 intro aY
 exact tendsto_one_div_add_atTop_nhds_zero_nat
lemma aof (n N:ℕ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 IsProbabilityMeasure (jC n N):=by
 intro f3 aY jC
 let:=yC (ir N)
 unfold jC
 infer_instance
section J
open Metric
open scoped ContDiff Manifold
lemma bcQ :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 Antitone aY:=by
 intro aY
 intro m n hmn
 unfold aY
 apply one_div_le_one_div_of_le (by positivity)
 exact_mod_cast Nat.add_le_add_right hmn 1
lemma aX8 {E:Type} [MetricSpace E] {K:Set E} (hK:IsClosed K) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 (⋂ n:ℕ,thickening (aY n) K \ K) = ∅:=by
 intro aY
 apply eq_empty_iff_forall_notMem.mpr
 intro x hx
 have hx':=mem_iInter.mp hx
 have hxK:x∈closure K:=by
  rw [closure_eq_iInter_thickening]
  apply mem_iInter₂.mpr
  intro ε hε
  obtain ⟨n,hn⟩:=(Bi.eventually
   (gt_mem_nhds hε)).exists
  exact thickening_mono hn.le K (hx' n).1
 exact (hx' 0).2 (hK.closure_eq ▸ hxK)
lemma bhC {E:Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {μ:Measure E} {K:Set E} (hK:IsClosed K) {f:E->ℝ} (hf:IntegrableOn f (thickening 1 K) μ) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 Tendsto (fun n => ∫ x in thickening (aY n) K \ K,f x ∂μ)
   atTop (𝓝 0):=by
 intro aY
 have ht:=tendsto_setIntegral_of_antitone
  (fun n:ℕ=> isOpen_thickening.measurableSet.diff hK.measurableSet)
  (fun m n hmn=> sdiff_subset_sdiff_left (thickening_mono
   (bcQ hmn) K))
  (f:=f) (μ:=μ) ⟨0,by
   simpa only [aY,Nat.cast_zero,zero_add,div_one]
    using hf.mono_set sdiff_subset⟩
 simpa only [aX8 hK,setIntegral_empty] using ht
set_option maxHeartbeats 480000 in
lemma aFU {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ:Measure E} [IsFiniteMeasureOnCompacts μ] {K S U:Set E} (hK:IsCompact K) (hS:Bornology.IsBounded S) (hSm:MeasurableSet S) (hU:IsOpen U) (hKU:K⊆U) (H:E × ℝ->ℝ) (hH:ContinuousOn H (univ ×ˢ Icc 0 1)) {ε:ℝ} (hε:0<ε) :
 ∃ (N:Set E) (χ:E->ℝ),IsOpen N∧K⊆N∧N⊆U ∧
   ContDiff ℝ ∞ χ∧(∀ x,χ x∈Icc 0 1) ∧
   (∀ᶠ x in 𝓝ˢ K,χ x=0)∧(∀ x∉N,χ x=1) ∧
   (∫ x in S \ K,|H (x,χ x) - H (x,1)| ∂μ)<ε:=by
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 have kJ:=hK.cthickening (r:=1)
 have pj:IsCompact (cthickening 1 K ×ˢ Icc (0:ℝ) 1):=kJ.prod isCompact_Icc
 obtain ⟨B,hB⟩:=pj.exists_bound_of_continuousOn
  (hH.mono (prod_mono (subset_univ _) Subset.rfl))
 let C:ℝ:=2*max B 0
 have hC:0≤C:=mul_nonneg (by norm_num) (le_max_right _ _)
 have hbound {x:E} (hx:x∈cthickening 1 K) {t:ℝ} (ht:t∈Icc 0 1) :
   |H (x,t) - H (x,1)| ≤ C:=by
  calc
   |H (x,t) - H (x,1)| ≤ |H (x,t)| + |H (x,1)|:=abs_sub _ _
   _≤B+B:=add_le_add (hB _ ⟨hx,ht⟩) (hB _ ⟨hx,by norm_num⟩)
   _≤C:=by dsimp [C];linarith [le_max_left B 0]
 have hCi:IntegrableOn (fun _:E=>C) (thickening 1 K) μ:=
  (continuous_const.continuousOn.integrableOn_compact kJ).mono_set
   (thickening_subset_cthickening 1 K)
 have bh:=(bhC hK.isClosed hCi).eventually
  (gt_mem_nhds hε)
 obtain ⟨r,hr,hrU⟩:=hK.exists_cthickening_subset_open hU hKU
 have aTH:=Bi.eventually (gt_mem_nhds hr)
 obtain ⟨n,aRi,aRj⟩:=(bh.and aTH).exists
 let N:=thickening (aY n) K
 have hN:IsOpen N:=isOpen_thickening
 have hKN:K⊆N:=self_subset_thickening (ir n) K
 have hNU:N⊆U:=(thickening_subset_cthickening _ K).trans
  ((cthickening_mono aRj.le K).trans hrU)
 obtain ⟨χ,hzero,bK,wk⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
  (𝓘(ℝ,E)) hK.isClosed hN.isClosed_compl
  (disjoint_compl_right_iff_subset.mpr hKN) (n:=(⊤: ℕ∞))
 have hχ:ContDiff ℝ ∞ (χ:E->ℝ):=contMDiff_iff_contDiff.mp χ.contMDiff
 have jP: ∀ x∉N,χ x=1:=fun x hx=>bK.self_of_nhdsSet x hx
 have h1:Continuous (fun x:E=>H (x,1)):=
  hH.comp_continuous (by fun_prop) (by intro x;exact ⟨mem_univ x,by norm_num⟩)
 have hc:Continuous (fun x:E=>H (x,χ x)):=
  hH.comp_continuous (continuous_id.prodMk hχ.continuous)
   (fun x=>⟨mem_univ x,wk x⟩)
 let g:E->ℝ:=fun x => |H (x,χ x) - H (x,1)|
 have hgi:IntegrableOn g (S \ K) μ:=
  ((hc.sub h1).abs.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set
   (sdiff_subset.trans subset_closure)
 have hT:MeasurableSet (S \ K):=hSm.diff hK.isClosed.measurableSet
 have heq:(∫ x in S \ K,g x ∂μ) = ∫ x in (S \ K)∩N,g x ∂μ:=by
  have hz:(∫ x in (S \ K) \ N,g x ∂μ)=0:=by
   apply setIntegral_eq_zero_of_forall_eq_zero
   intro x hx
   simp only [g,jP x hx.2,sub_self,abs_zero]
  have rH:=integral_inter_add_sdiff hN.measurableSet hgi
  rw [hz,add_zero] at rH
  exact rH.symm
 have afy:IntegrableOn (fun _:E=>C) (N \ K) μ:=
  hCi.mono_set (sdiff_subset.trans (thickening_mono (Ol n) K))
 refine ⟨N,χ,hN,hKN,hNU,hχ,wk,hzero,jP,?_⟩
 change (∫ x in S \ K,g x ∂μ)<ε
 rw [heq]
 calc
  (∫ x in (S \ K)∩N,g x ∂μ) ≤ ∫ x in (S \ K)∩N,C ∂μ:=by
   apply setIntegral_mono_on (hgi.mono_set inter_subset_left)
    (afy.mono_set (by intro x hx;exact ⟨hx.2,hx.1.2⟩))
    (hT.inter hN.measurableSet)
   intro x hx
   exact hbound ((thickening_subset_cthickening _ K
    ((thickening_mono (Ol n) K) hx.2))) (wk x)
  _ ≤ ∫ x in N \ K,C ∂μ:=
   setIntegral_mono_set afy (Eventually.of_forall (fun _=>hC))
    (Eventually.of_forall (fun _ hx=>⟨hx.2,hx.1.2⟩))
  _<ε:=aRi
end J
section J
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
lemma BM (g:(Matrix (Fin 2) (Fin 2) ℝ)) :
 let pP (g:(Matrix (Fin 2) (Fin 2) ℝ)) (t:ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  (1 - t) • 1+t • g
 pP g 0=1:=by
 intro pP
 simp [pP]
lemma JZ (g:(Matrix (Fin 2) (Fin 2) ℝ)) :
 let pP (g:(Matrix (Fin 2) (Fin 2) ℝ)) (t:ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  (1 - t) • 1+t • g
 pP g 1=g:=by
 intro pP
 simp [pP]
lemma J0 {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {t:ℝ} (ht:t∈Icc 0 1) :
 let pP (g:(Matrix (Fin 2) (Fin 2) ℝ)) (t:ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  (1 - t) • 1+t • g
 (pP g t).PosDef:=by
 intro pP
 have BM: ∀ (g:(Matrix (Fin 2) (Fin 2) ℝ)),pP g 0=1:=@BM
 by_cases hz:t=0
 ·simpa only [hz,BM] using (Matrix.PosDef.one:(1:(Matrix (Fin 2) (Fin 2) ℝ)).PosDef)
 ·exact Matrix.PosDef.posSemidef_add
   (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht.2))
   (hg.smul (lt_of_le_of_ne ht.1 (Ne.symm hz)))
lemma acr {X:Type} [TopologicalSpace X] {D:Set X} {A g:X->(Matrix (Fin 2) (Fin 2) ℝ)} (hA:Continuous A) (hg:Continuous g) (hPD: ∀ x∈D,(g x).PosDef) :
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 ContinuousOn (fun x=>f5 (A x) (g x)) D:=by
 intro f5
 have hi:ContinuousOn (fun x=>(g x).det⁻¹) D:=
  hg.matrix_det.continuousOn.inv₀ (fun x hx=>(hPD x hx).det_pos.ne')
 have TF:ContinuousOn (fun x=>(g x).det⁻¹ • (g x).adjugate) D:=
  hi.smul hg.matrix_adjugate.continuousOn
 have hm:ContinuousOn (fun x=>((g x).det⁻¹ • (g x).adjugate)*A x) D:=
  TF.mul hA.continuousOn
 have ht:ContinuousOn (fun x=>Matrix.trace (((g x).det⁻¹ • (g x).adjugate)*A x)) D:=
  (continuous_id.matrix_trace:Continuous (Matrix.trace:(Matrix (Fin 2) (Fin 2) ℝ)->ℝ)).comp_continuousOn hm
 simpa only [f5,Matrix.inv_def,Ring.inverse_eq_inv,Pi.mul_def] using
  ht.mul hg.matrix_det.sqrt.continuousOn
set_option maxHeartbeats 480000 in
lemma aBR {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ:Measure E} [IsFiniteMeasureOnCompacts μ] {K S U:Set E} (hK:IsCompact K) (hS:Bornology.IsBounded S) (hSm:MeasurableSet S) (hU:IsOpen U) (hKU:K⊆U) (A g:E->(Matrix (Fin 2) (Fin 2) ℝ)) (hA:Continuous A) (hg:ContDiff ℝ ∞ g) (hPD: ∀ x,(g x).PosDef) {ε:ℝ} (hε:0<ε) :
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 ∃ (N:Set E) (g':E->(Matrix (Fin 2) (Fin 2) ℝ)),IsOpen N∧K⊆N∧N⊆U ∧
   ContDiff ℝ ∞ g'∧(∀ x,(g' x).PosDef) ∧
   (∀ᶠ x in 𝓝ˢ K,g' x=1)∧(∀ x∉N,g' x=g x) ∧
   (∫ x in S \ K,|f5 (A x) (g' x) - f5 (A x) (g x)| ∂μ)<ε:=by
 intro f5
 let pP (g:(Matrix (Fin 2) (Fin 2) ℝ)) (t:ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  (1 - t) • 1+t • g
 let H:E × ℝ->ℝ:=fun p=>f5 (A p.1) (pP (g p.1) p.2)
 have BM: ∀ (g:(Matrix (Fin 2) (Fin 2) ℝ)),pP g 0=1:=@BM
 have JZ: ∀ (g:(Matrix (Fin 2) (Fin 2) ℝ)),pP g 1=g:=@JZ
 have J0: ∀ {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {t:ℝ} (ht:t∈Icc 0 1),(pP g t).PosDef:=@J0
 have acr: ∀ {X:Type} [TopologicalSpace X] {D:Set X} {A g:X->(Matrix (Fin 2) (Fin 2) ℝ)} (hA:Continuous A) (hg:Continuous g) (hPD: ∀ x∈D,(g x).PosDef),ContinuousOn (fun x=>f5 (A x) (g x)) D:=@acr
 have aMQ:Continuous (fun p:E × ℝ=>pP (g p.1) p.2):=by
  unfold pP
  fun_prop
 have hH:ContinuousOn H (univ ×ˢ Icc 0 1):=
  acr (hA.comp continuous_fst) aMQ
   (fun p hp=>J0 (hPD p.1) hp.2)
 obtain ⟨N,χ,hN,hKN,hNU,hχ,eo,hzero,bK,SQ⟩:=
  aFU (μ:=μ) hK hS hSm hU hKU H hH hε
 let g':E->(Matrix (Fin 2) (Fin 2) ℝ):=fun x=>pP (g x) (χ x)
 refine ⟨N,g',hN,hKN,hNU,?_,?_,?_,?_,?_⟩
 ·dsimp [g',pP]
  exact (contDiff_const.sub hχ).smul contDiff_const |>.add (hχ.smul hg)
 ·exact fun x=>J0 (hPD x) (eo x)
 ·filter_upwards [hzero] with x hx
  simp only [g',hx,BM]
 ·intro x hx
  simp only [g',bK x hx,JZ]
 ·simpa only [H,g',JZ] using SQ
lemma acv {X:Type} [TopologicalSpace X] {A g:X->(Matrix (Fin 2) (Fin 2) ℝ)} (hA:Continuous A) (hg:Continuous g) (hPD: ∀ x,(g x).PosDef) :
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 Continuous (fun x=>f5 (A x) (g x)):=by
 intro f5
 exact continuousOn_univ.mp (acr hA hg (fun x _=>hPD x))
set_option maxHeartbeats 480000 in
lemma aeD (x y:ℕ->(ℝ × ℝ)->ℝ) (n:ℕ) (hx: ∀ i,ContDiff ℝ ∞ (x i)) (hy: ∀ i,ContDiff ℝ ∞ (y i)) {K S U:Set (ℝ × ℝ)} (hK:IsCompact K) (hS:Bornology.IsBounded S) (hSm:MeasurableSet S) (hU:IsOpen U) (hKU:K⊆U) {ε:ℝ} :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let lK (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  ∑ j∈Finset.range n,∑ i∈Finset.range j,|x i*y j - x j*y i|
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈Finset.range n,x i ^ 2) (∑ i∈Finset.range n,x i*y i)
   (∑ i∈Finset.range n,y i ^ 2)
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 ∀ (hε:(∫ z in S \ K,2*lK (fun i=>x i z) (fun i=>y i z) n)<ε),∃ (τ:ℝ) (N:Set (ℝ × ℝ)) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)),
   0<τ∧IsOpen N∧K⊆N∧N⊆U∧ContDiff ℝ ∞ g ∧
   (∀ z,(g z).PosDef)∧(∀ᶠ z in 𝓝ˢ K,g z=1) ∧
   (∀ z∉N,g z=kI (fun i=>x i z) (fun i=>y i z) n+τ • 1) ∧
   (∫ z in S \ K,f5 (kI (fun i=>x i z) (fun i=>y i z) n) (g z))<ε:=by
 intro yI lK kI f5 hε
 let A:=fun z=>kI (fun i=>x i z) (fun i=>y i z) n
 have aFT: ∀ (x y:ℕ->(ℝ × ℝ)->ℝ) (n:ℕ) (hx: ∀ i,ContDiff ℝ ∞ (x i)) (hy: ∀ i,ContDiff ℝ ∞ (y i)) {S:Set (ℝ × ℝ)} (hS:Bornology.IsBounded S) {ε:ℝ} (hε:(∫ z in S,2*lK (fun i=>x i z) (fun i=>y i z) n)<ε),∃ τ:ℝ,0<τ∧ContDiff ℝ ∞ (fun z=>kI (fun i=>x i z) (fun i=>y i z) n+τ • 1)∧(∀ z,(kI (fun i=>x i z) (fun i=>y i z) n+τ • 1).PosDef)∧(∫ z in S,Matrix.trace ((kI (fun i=>x i z) (fun i=>y i z) n+τ • 1)⁻¹*kI (fun i=>x i z) (fun i=>y i z) n)*Real.sqrt (kI (fun i=>x i z) (fun i=>y i z) n+τ • 1).det)<ε:=@aFT
 have aBR: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ:Measure E} [IsFiniteMeasureOnCompacts μ] {K S U:Set E} (hK:IsCompact K) (hS:Bornology.IsBounded S) (hSm:MeasurableSet S) (hU:IsOpen U) (hKU:K⊆U) (A g:E->(Matrix (Fin 2) (Fin 2) ℝ)) (hA:Continuous A) (hg:ContDiff ℝ ∞ g) (hPD: ∀ x,(g x).PosDef) {ε:ℝ} (hε:0<ε),∃ (N:Set E) (g':E->(Matrix (Fin 2) (Fin 2) ℝ)),IsOpen N∧K⊆N∧N⊆U∧ContDiff ℝ ∞ g'∧(∀ x,(g' x).PosDef)∧(∀ᶠ x in 𝓝ˢ K,g' x=1)∧(∀ x∉N,g' x=g x)∧(∫ x in S \ K,|f5 (A x) (g' x) - f5 (A x) (g x)| ∂μ)<ε:=@aBR
 have acv: ∀ {X:Type} [TopologicalSpace X] {A g:X->(Matrix (Fin 2) (Fin 2) ℝ)} (hA:Continuous A) (hg:Continuous g) (hPD: ∀ x,(g x).PosDef),Continuous (fun x=>f5 (A x) (g x)):=@acv
 obtain ⟨τ,hτ,fF,hPD,aF⟩:=aFT x y n hx hy
  (hS.subset sdiff_subset) hε
 let g₀:=fun z=>A z+τ • 1
 change ContDiff ℝ ∞ g₀ at fF
 change (∫ z in S \ K,f5 (A z) (g₀ z))<ε at aF
 have hAc:Continuous A:=by
  have h:=fF.continuous.sub (continuous_const (y:=τ • (1:(Matrix (Fin 2) (Fin 2) ℝ))))
  change Continuous (fun z=>A z+τ • 1 - τ • 1) at h
  simpa only [add_sub_cancel_right] using h
 have hci:=acv hAc fF.continuous hPD
 let I:=∫ z in S \ K,f5 (A z) (g₀ z)
 obtain ⟨N,g,hN,hKN,hNU,hg,LX,d0,eL,SQ⟩:=
  aBR (μ:=volume) hK hS hSm hU hKU A g₀ hAc fF hPD
   (sub_pos.mpr aF)
 have hgi:=acv hAc hg.continuous LX
 have SE:IntegrableOn (fun z=>f5 (A z) (g₀ z)) (S \ K):=
  (hci.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set
   (sdiff_subset.trans subset_closure)
 have TX:IntegrableOn (fun z=>f5 (A z) (g z)) (S \ K):=
  (hgi.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set
   (sdiff_subset.trans subset_closure)
 refine ⟨τ,N,g,hτ,hN,hKN,hNU,hg,LX,d0,eL,?_⟩
 have hle:(∫ z in S \ K,f5 (A z) (g z)) - I ≤
   ∫ z in S \ K,|f5 (A z) (g z) - f5 (A z) (g₀ z)|:=by
  dsimp only [I]
  rw [← integral_sub TX SE]
  exact integral_mono (TX.sub SE) (TX.sub SE).abs
   (fun _=>le_abs_self _)
 change (∫ z in S \ K,|f5 (A z) (g z) - f5 (A z) (g₀ z)|)<ε - I
  at SQ
 linarith
end J
end al
section J
open Matrix al
open scoped ContDiff NNReal Matrix.Norms.Elementwise
lemma NB {A:(Matrix (Fin 2) (Fin 2) ℝ)} (hA:A.PosDef) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 0<qa A:=by
 intro qa
 have h0:0<A 0 0:=hA.diag_pos
 have h1:0<A 1 1:=hA.diag_pos
 have hs:=Real.sqrt_nonneg A.det
 dsimp [qa]
 linarith
lemma alD {A:(Matrix (Fin 2) (Fin 2) ℝ)} (hA:A.PosDef) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 let jR (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℂ:=
  (⟨A 0 0 - A 1 1,2*A 0 1⟩:ℂ)/(qa A:ℂ)
 ‖jR A‖ < 1:=by
 intro qa jR
 have vX:A 1 0=A 0 1:=by
  have h:=congrFun (congrFun hA.isHermitian.eq (0:Fin 2)) (1:Fin 2)
  simpa only [Matrix.conjTranspose_apply,star_trivial] using h
 have iA:A.det=A 0 0*A 1 1 - (A 0 1)^2:=by
  rw [Matrix.det_fin_two,vX]
  ring
 have hd:=NB hA
 have hs:=Real.sqrt_pos.2 hA.det_pos
 have hsq:=Real.sq_sqrt hA.det_pos.le
 have hid:(A 0 0 - A 1 1)^2+(2*A 0 1)^2 =
   (qa A)^2 -
    4*Real.sqrt A.det*qa A:=by
  dsimp [qa]
  rw [iA] at hsq ⊢
  nlinarith only [hsq]
 have hn: ‖jR A‖^2 =
   ((A 0 0 - A 1 1)^2+(2*A 0 1)^2) /
    (qa A)^2:=by
  unfold jR;rw [norm_div,div_pow,Complex.norm_real,
   Real.norm_eq_abs,sq_abs,Complex.sq_norm]
  simp only [Complex.normSq_apply]
  ring
 have hlt: ‖jR A‖^2<1:=by
  rw [hn,div_lt_one (sq_pos_of_pos hd),hid]
  have a0:=mul_pos hs hd
  nlinarith
 nlinarith [norm_nonneg (jR A)]
lemma alE (r:ℝ) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 let jR (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℂ:=
  (⟨A 0 0 - A 1 1,2*A 0 1⟩:ℂ)/(qa A:ℂ)
 jR (r • (1:(Matrix (Fin 2) (Fin 2) ℝ)))=0:=by
 intro qa jR
 unfold jR
 have hn:(⟨(r • (1:(Matrix (Fin 2) (Fin 2) ℝ))) 0 0 - (r • (1:(Matrix (Fin 2) (Fin 2) ℝ))) 1 1,
   2*(r • (1:(Matrix (Fin 2) (Fin 2) ℝ))) 0 1⟩:ℂ)=0:=by
  apply Complex.ext <;> simp [Matrix.smul_apply]
 rw [hn,zero_div]
lemma acf {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:ContDiff ℝ ∞ g) (hPD: ∀ x,(g x).PosDef) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 let jR (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℂ:=
  (⟨A 0 0 - A 1 1,2*A 0 1⟩:ℂ)/(qa A:ℂ)
 ContDiff ℝ ∞ (fun x=>jR (g x)):=by
 intro qa jR
 have hc (i j:Fin 2):ContDiff ℝ ∞ (fun x=>g x i j):=by
  fun_prop
 have hd:ContDiff ℝ ∞ (fun x=>(g x).det):=by
  simp only [Matrix.det_fin_two]
  exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
 have hs:=hd.sqrt (fun x=>(hPD x).det_pos.ne')
 have iJ:ContDiff ℝ ∞ (fun x=>qa (g x)):=
  ((hc 0 0).add (hc 1 1)).add (contDiff_const.mul hs)
 have hn:ContDiff ℝ ∞ (fun x=>(⟨g x 0 0 - g x 1 1,2*g x 0 1⟩:ℂ)):=by
  have he (x:ℝ × ℝ):(⟨g x 0 0 - g x 1 1,2*g x 0 1⟩:ℂ) =
    ((g x 0 0 - g x 1 1:ℝ):ℂ)+((2*g x 0 1:ℝ):ℂ)*Complex.I:=by
   apply Complex.ext <;> simp
  simp_rw [he]
  exact (Complex.ofRealCLM.contDiff.comp ((hc 0 0).sub (hc 1 1))).add
   ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hc 0 1))).mul contDiff_const)
 have hinv:=iJ.inv (fun x=>(NB (hPD x)).ne')
 simpa only [jR,div_eq_mul_inv,Function.comp_apply,
  Pi.inv_apply,Complex.ofRealCLM_apply,Complex.ofReal_inv]
  using hn.mul (Complex.ofRealCLM.contDiff.comp hinv)
lemma a5A {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {R:ℝ} (dM: ∀ x∉Metric.closedBall 0 R,∃ r:ℝ,g x=r • 1) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 let jR (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℂ:=
  (⟨A 0 0 - A 1 1,2*A 0 1⟩:ℂ)/(qa A:ℂ)
 HasCompactSupport (fun x=>jR (g x)):=by
 intro qa jR
 have alE: ∀ (r:ℝ),jR (r • (1:(Matrix (Fin 2) (Fin 2) ℝ)))=0:=@alE
 apply (isCompact_closedBall (0:ℝ × ℝ) R).of_isClosed_subset (isClosed_tsupport _)
 apply closure_minimal _ Metric.isClosed_closedBall
 intro x hx
 by_contra bV
 obtain ⟨r,hr⟩:=dM x bV
 exact hx (by simp only [hr,alE])
lemma a5C {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:ContDiff ℝ ∞ g) (hPD: ∀ x,(g x).PosDef) {R:ℝ} (hR:0<R) (dM: ∀ x∉Metric.closedBall 0 R,∃ r:ℝ,g x=r • 1) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 let jR (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℂ:=
  (⟨A 0 0 - A 1 1,2*A 0 1⟩:ℂ)/(qa A:ℂ)
 ∃ k:ℝ≥0,k<1 ∧ ∀ x,‖jR (g x)‖ ≤ k:=by
 intro qa jR
 have alE: ∀ (r:ℝ),jR (r • (1:(Matrix (Fin 2) (Fin 2) ℝ)))=0:=@alE
 have hc:=(acf hg hPD).continuous.norm
 have hne:(Metric.closedBall (0:ℝ × ℝ) R).Nonempty:=
  ⟨0,Metric.mem_closedBall_self hR.le⟩
 obtain ⟨a,ha,ot⟩:=(isCompact_closedBall (0:ℝ × ℝ) R).exists_isMaxOn
  hne hc.continuousOn
 let k:ℝ≥0:=⟨(‖jR (g a)‖ + 1)/2,by positivity⟩
 have hlt:=alD (hPD a)
 refine ⟨k,?_,?_⟩
 ·change (‖jR (g a)‖ + 1)/2<(1:ℝ)
  linarith
 ·intro x
  change ‖jR (g x)‖ ≤
   (‖jR (g a)‖ + 1)/2
  by_cases hx:x∈Metric.closedBall 0 R
  ·have hb: ‖jR (g x)‖ ≤
    ‖jR (g a)‖:=ot hx
   linarith
  ·obtain ⟨r,hr⟩:=dM x hx
   simp only [hr,alE,norm_zero]
   positivity
end J
section J
open Matrix al
open scoped ContDiff Matrix.Norms.Elementwise
lemma a5B {A:(Matrix (Fin 2) (Fin 2) ℝ)} (hA:A.PosDef) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 let jR (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℂ:=
  (⟨A 0 0 - A 1 1,2*A 0 1⟩:ℂ)/(qa A:ℂ)
 let μ:=jR A
  let d:=qa A
  A 0 0=(d/4)*((1+μ.re)^2+μ.im^2) ∧
  A 1 1=(d/4)*((1 - μ.re)^2+μ.im^2) ∧
  A 0 1=(d/2)*μ.im:=by
 intro qa jR
 have NB: ∀ {A:(Matrix (Fin 2) (Fin 2) ℝ)} (hA:A.PosDef),0<qa A:=@NB
 have vX:A 1 0=A 0 1:=by
  have h:=congrFun (congrFun hA.isHermitian.eq (0:Fin 2)) (1:Fin 2)
  simpa only [Matrix.conjTranspose_apply,star_trivial] using h
 have iA:A.det=A 0 0*A 1 1 - (A 0 1)^2:=by
  rw [Matrix.det_fin_two,vX]
  ring
 have hd:=NB hA
 have hs:(Real.sqrt A.det)^2=A 0 0*A 1 1 - (A 0 1)^2:=by
  rw [Real.sq_sqrt hA.det_pos.le,iA]
 have hr:(jR A).re =
   (A 0 0 - A 1 1)/qa A:=by
  simp only [jR,Complex.div_ofReal_re]
 have hi:(jR A).im =
   (2*A 0 1)/qa A:=by
  simp only [jR,Complex.div_ofReal_im]
 dsimp only
 rw [hr,hi]
 constructor
 ·field_simp [hd.ne',NB hA |>.ne']
  dsimp [qa]
  nlinarith only [hs]
 constructor
 ·field_simp [hd.ne',NB hA |>.ne']
  dsimp [qa]
  nlinarith only [hs]
 ·field_simp [hd.ne',NB hA |>.ne']
end J
section J
open Matrix al
set_option maxHeartbeats 480000 in
lemma a5G {A:(Matrix (Fin 2) (Fin 2) ℝ)} (hA:A.PosDef) (L:ℂ →L[ℝ] ℂ) (a:ℂ) (ha:a≠0) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 let jR (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℂ:=
  (⟨A 0 0 - A 1 1,2*A 0 1⟩:ℂ)/(qa A:ℂ)
 ∀ (hL: ∀ z,L z=a*z+(jR A*a)*star z),∃ scale:ℝ,0< scale ∧
   (L 1).re^2+(L 1).im^2=scale*A 0 0 ∧
   (L Complex.I).re^2+(L Complex.I).im^2=scale*A 1 1 ∧
   (L 1).re*(L Complex.I).re+(L 1).im*(L Complex.I).im=scale*A 0 1 ∧
   0<(L 1).re*(L Complex.I).im - (L Complex.I).re*(L 1).im:=by
 intro qa jR hL
 let μ:=jR A
 have NB: ∀ {A:(Matrix (Fin 2) (Fin 2) ℝ)} (hA:A.PosDef),0<qa A:=@NB
 have alD: ∀ {A:(Matrix (Fin 2) (Fin 2) ℝ)} (hA:A.PosDef),‖jR A‖ < 1:=@alD
 have h1:L 1=a*(1+μ):=by rw [hL];dsimp [μ];simp;ring
 have hI:L Complex.I=a*(1 - μ)*Complex.I:=by
  rw [hL]
  dsimp [μ]
  simp only [Complex.conj_I]
  ring
 have hxx:(L 1).re^2+(L 1).im^2 =
   ‖a‖^2*((1+μ.re)^2+μ.im^2):=by
  rw [h1,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
   Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add]
  ring
 have hyy:(L Complex.I).re^2+(L Complex.I).im^2 =
   ‖a‖^2*((1 - μ.re)^2+μ.im^2):=by
  rw [hI,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
   Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
   Complex.I_re,Complex.I_im]
  ring
 have hxy:(L 1).re*(L Complex.I).re+(L 1).im*(L Complex.I).im =
   ‖a‖^2*(2*μ.im):=by
  rw [h1,hI,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
   Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
   Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  ring
 have iA:(L 1).re*(L Complex.I).im - (L Complex.I).re*(L 1).im =
   ‖a‖^2*(1 - ‖μ‖^2):=by
  rw [h1,hI]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
   Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
   Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  ring
 have hd:=NB hA
 have ha2:0 < ‖a‖^2:=sq_pos_of_pos (norm_pos_iff.mpr ha)
 have hr:=a5B hA
 change A 0 0=_∧A 1 1=_∧A 0 1=_ at hr
 refine ⟨4 * ‖a‖^2/qa A,div_pos (by positivity) hd,?_,?_,?_,?_⟩
 ·rw [hxx,hr.1]
  field_simp [hd.ne']
  ring
 ·rw [hyy,hr.2.1]
  field_simp [hd.ne']
  ring
 ·rw [hxy,hr.2.2]
  field_simp [hd.ne']
  ring
 ·rw [iA]
  apply mul_pos ha2
  have hm: ‖μ‖ < 1:=alD hA
  nlinarith [norm_nonneg μ]
end J
section J
open al
open scoped ContDiff NNReal Matrix.Norms.Elementwise
lemma aF3 (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (hg:ContDiff ℝ ∞ g) (hPD: ∀ x,(g x).PosDef) (dM: ∃ R:ℝ,0<R ∧ ∀ x∉Metric.closedBall 0 R,
   ∃ r:ℝ,g x=r • 1) :
 let qa (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  A 0 0+A 1 1+2*Real.sqrt A.det
 let jR (A:(Matrix (Fin 2) (Fin 2) ℝ)):ℂ:=
  (⟨A 0 0 - A 1 1,2*A 0 1⟩:ℂ)/(qa A:ℂ)
 ∃ μ:SchwartzMap ℂ ℂ,HasCompactSupport (μ:ℂ->ℂ) ∧
   (∀ z,μ z=jR (g (Complex.equivRealProdCLM z))) ∧
   ∃ k:ℝ≥0,k<1 ∧ ∀ z,‖μ z‖ ≤ k:=by
 intro qa jR
 obtain ⟨R,hR,dM⟩:=dM
 let u:ℂ->ℂ:=fun z=>jR (g (Complex.equivRealProdCLM z))
 have hu:ContDiff ℝ ∞ u:=
  (acf hg hPD).comp Complex.equivRealProdCLM.contDiff
 have hs:HasCompactSupport u:=
  (a5A dM).comp_homeomorph
   Complex.equivRealProdCLM.toHomeomorph
 obtain ⟨k,hk,hbound⟩:=a5C hg hPD hR dM
 exact ⟨hs.toSchwartzMap hu,hs,fun _=>rfl,k,hk,
  fun z=>hbound (Complex.equivRealProdCLM z)⟩
end J
namespace al
section J
open Matrix Finset
open scoped Matrix.Norms.Elementwise
lemma xq (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)) :
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 gF v g=f5 (Matrix.vecMulVec v v) g:=by
 intro f5 gF
 unfold f5;rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec]
 exact congrArg (fun a:ℝ=>a*Real.sqrt g.det) (dotProduct_comm _ _)
lemma KH (v:Fin 2->ℝ) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 0≤gF v g:=by
 intro gF
 apply mul_nonneg _ (Real.sqrt_nonneg _)
 simpa only [star_trivial] using hg.inv.posSemidef.dotProduct_mulVec_nonneg v
lemma KG (a b:ℝ) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 gF ![a,b] 1=a ^ 2+b ^ 2:=by
 intro gF
 simp [gF,dotProduct,Fin.sum_univ_two,pow_two]
lemma aI2 (x y:ℕ->ℝ) (n:ℕ) (g:(Matrix (Fin 2) (Fin 2) ℝ)) :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈range n,x i ^ 2) (∑ i∈range n,x i*y i)
   (∑ i∈range n,y i ^ 2)
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 f5 (kI x y n) g =
   ∑ i∈range n,gF ![x i,y i] g:=by
 intro yI kI f5 gF
 have afr: ∀ (x y:ℕ->ℝ) (n:ℕ),kI x y n = ∑ i∈range n,Matrix.vecMulVec ![x i,y i] ![x i,y i]:=@afr
 have xq: ∀ (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)),gF v g=f5 (Matrix.vecMulVec v v) g:=@xq
 rw [afr]
 simp only [xq,f5,Finset.mul_sum,
  Matrix.trace_sum,Finset.sum_mul]
end J
section J
open Metric
open scoped ContDiff Manifold Matrix.Norms.Elementwise
lemma aaD (t:ℝ) :
 let pP (g:(Matrix (Fin 2) (Fin 2) ℝ)) (t:ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  (1 - t) • 1+t • g
 pP 1 t=1:=by
 intro pP
 unfold pP;rw [← add_smul]
 simp
end J
section J
open Matrix Metric
open scoped ContDiff Matrix.Norms.Elementwise
lemma Ir (A:(Matrix (Fin 2) (Fin 2) ℝ)) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {c:ℝ} (hc:0<c) :
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 f5 A (c • g)=f5 A g:=by
 intro f5
 let:Invertible c:=invertibleOfNonzero hc.ne'
 have hinv:(c • g)⁻¹=c⁻¹ • g⁻¹:=by
  simpa only [invOf_eq_inv] using Matrix.inv_smul (A:=g) c
   (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
 unfold f5
 rw [hinv,smul_mul_assoc,Matrix.trace_smul,Matrix.det_smul]
 simp only [Fintype.card_fin,smul_eq_mul]
 rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
 field_simp
lemma wV (z:ℝ × ℝ) :
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 0<bT z:=by
 intro bT
 unfold bT
 positivity
lemma acj :
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 ContDiff ℝ ∞ bT:=by
 intro bT
 unfold bT
 apply ContDiff.div contDiff_const
 ·fun_prop
 ·intro z
  positivity
end J
end al
section J
open al
open scoped OnePoint Matrix.Norms.Elementwise
lemma avZ
  (A:ℂ →L[ℝ] ℂ) {q:ℝ} (hq:0<q)
  (hxx:(A 1).re ^ 2+(A 1).im ^ 2=q)
  (hyy:(A Complex.I).re ^ 2+(A Complex.I).im ^ 2=q)
  (hxy:(A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=0)
  (iA:0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im) :
  A Complex.I=Complex.I • A 1∧A 1≠0:=by
 let a:=(A 1).re
 let b:=(A Complex.I).re
 let c:=(A 1).im
 let d:=(A Complex.I).im
 change a ^ 2+c ^ 2=q at hxx
 change b ^ 2+d ^ 2=q at hyy
 change a*b+c*d=0 at hxy
 change 0<a*d - b*c at iA
 have Az:(a*d - b*c) ^ 2=q ^ 2:=by
  calc
   _=(a ^ 2+c ^ 2)*(b ^ 2+d ^ 2) - (a*b+c*d) ^ 2:=by ring
   _=q ^ 2:=by rw [hxx,hyy,hxy];ring
 have bkb:a*d - b*c=q:=(sq_eq_sq₀ iA.le hq.le).mp Az
 have hsum:(a - d) ^ 2+(b+c) ^ 2=0:=by nlinarith
 have had:a=d:=by nlinarith [sq_nonneg (b+c)]
 have hbc:b = -c:=by nlinarith [sq_nonneg (a - d)]
 constructor
 ·apply Complex.ext
  ·change b=(Complex.I*A 1).re
   simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] using hbc
  ·change d=(Complex.I*A 1).im
   simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] using had.symm
 ·intro hzero
  have ha:a=0:=congrArg Complex.re hzero
  have hc:c=0:=congrArg Complex.im hzero
  nlinarith
end J
section J
open al
open scoped OnePoint Matrix.Norms.Elementwise Classical
set_option maxHeartbeats 480000 in
lemma fO.ajC {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f:Sphere->Sphere} {p:Sphere} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 ∀ (hf:fO g f p) (vR: ∃ c:ℝ,0<c∧lD g p=c • (1:(Matrix (Fin 2) (Fin 2) ℝ))),IsConformalAt f p:=by
 intro c3 lD fO hf vR
 obtain ⟨hc,hd,scale,C3,hxx,hyy,hxy,iA⟩:=hf
 obtain ⟨c,a0,eO⟩:=vR
 rw [eO] at hxx hyy hxy
 norm_num [Matrix.smul_apply,Matrix.one_apply] at hxx hyy hxy
 obtain ⟨hCR,GX⟩:=avZ
  (fderiv ℝ (c3 f p) (chart p p)) (mul_pos C3 a0) hxx hyy hxy iA
 refine ⟨hc,fderiv ℝ (c3 f p) (chart p p) 1,GX,?_⟩
 exact complexOfReal_hasDerivAt hd hCR
lemma alG {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f:Sphere->Sphere} {U:Set Sphere} :
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 ∀ (hf: ∀ p∈U,fO g f p) (aMH: ∀ z:ℂ,(z:Sphere)∈U →
   g (Complex.equivRealProdCLM z)=bT (Complex.equivRealProdCLM z) • 1),IsConformalOn f U:=by
 intro bT c3 lD fO hf aMH
 have wV: ∀ (z:ℝ × ℝ),0<bT z:=@wV
 intro p hp
 apply _root_.OMA.S_arxiv_2603_15098.fO.ajC (hf p hp)
 cases p using OnePoint.rec with
 | infty =>
  refine ⟨4,by norm_num,?_⟩
  simp
 | coe z =>
  refine ⟨bT (Complex.equivRealProdCLM z),wV _,?_⟩
  simpa only [lD,OnePoint.coe_ne_infty,ite_false,finiteCoord,OnePoint.elim_some,id_eq] using aMH z hp
end J
end S_arxiv_2603_15098
namespace CannonBeltrami
section J
variable {X:Type} [MeasurableSpace X] {ν:Measure X}
lemma a5q (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
  {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν) :
  MemLp (fun x=> m x*f x) 2 ν:=by
 apply (Lp.memLp f).of_le_mul (c:=k) (hm.mul (Lp.memLp f).aestronglyMeasurable)
 filter_upwards [hb] with x hx
 change ‖m x*f x‖ ≤ k*‖f x‖
 rw [norm_mul]
 exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
lemma A9 (m:X->ℂ) (hm:AEStronglyMeasurable m ν) {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 r4 m hm hb f=ᵐ[ν] fun x=> m x*f x:=by
 intro r4
 exact MemLp.coeFn_toLp _
lemma a54 (m:X->ℂ) (hm:AEStronglyMeasurable m ν) {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f g:Lp ℂ 2 ν) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 r4 m hm hb (f+g)=r4 m hm hb f+r4 m hm hb g:=by
 intro r4
 apply Lp.ext
 filter_upwards [A9 m hm hb (f+g),A9 m hm hb f,
  A9 m hm hb g,Lp.coeFn_add f g,
  Lp.coeFn_add (r4 m hm hb f) (r4 m hm hb g)] with x h1 h2 h3 h4 h5
 simp only [Pi.add_apply] at h4 h5
 rw [h1,h5,h2,h3,h4,mul_add]
lemma a55 (m:X->ℂ) (hm:AEStronglyMeasurable m ν) {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (c:ℂ) (f:Lp ℂ 2 ν) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 r4 m hm hb (c • f)=c • r4 m hm hb f:=by
 intro r4
 apply Lp.ext
 filter_upwards [A9 m hm hb (c • f),A9 m hm hb f,
  Lp.coeFn_smul c f,Lp.coeFn_smul c (r4 m hm hb f)] with x h1 h2 h3 h4
 simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
 rw [h1,h4,h2,h3]
 exact mul_left_comm _ _ _
lemma NN (m:X->ℂ) (hm:AEStronglyMeasurable m ν) {k:ℝ} (_hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 ‖r4 m hm hb f‖ ≤ k*‖f‖:=by
 intro r4
 apply Lp.norm_le_mul_norm_of_ae_le_mul
 filter_upwards [A9 m hm hb f,hb] with x hx hx'
 rw [hx,norm_mul]
 exact mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
lemma mQ (m:X->ℂ) (hm:AEStronglyMeasurable m ν) {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 dD m hm hk hb f=ᵐ[ν] fun x=> m x*f x:=by
 intro r4 dD
 exact A9 m hm hb f
lemma a6v (m:X->ℂ) (hm:AEStronglyMeasurable m ν) (et: ∀ᵐ x ∂ν,‖m x‖=1) (f:Lp ℂ 2 ν) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 ‖dD m hm zero_le_one (et.mono (fun _ h=>h.le)) f‖=‖f‖:=by
 intro r4 dD
 let g:=dD m hm zero_le_one (et.mono (fun _ h=>h.le)) f
 have he: ∀ᵐ x ∂ν,‖g x‖=‖f x‖:=by
  filter_upwards [mQ m hm zero_le_one (et.mono (fun _ h=>h.le)) f,et] with x hx hx'
  dsimp [g]
  rw [hx,norm_mul,hx',one_mul]
 exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h=>h.le)))
  (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h=>h.ge)))
end J
section J
open scoped Classical
variable {X:Type} [MeasurableSpace X] {ν:Measure X}
lemma Xl :
 let nJ (z:ℂ):ℂ:=if z=0 then 1 else star z/z
 Measurable nJ:=by
 intro nJ
 exact Measurable.ite (measurableSet_singleton 0) measurable_const (continuous_star.measurable.div measurable_id)
lemma XD (z:ℂ) :
 let nJ (z:ℂ):ℂ:=if z=0 then 1 else star z/z
 ‖nJ z‖=1:=by
 intro nJ
 by_cases hz:z=0
 ·simp [nJ,hz]
 ·simp [nJ,hz,norm_ne_zero_iff.mpr hz]
lemma a6z (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 let nJ (z:ℂ):ℂ:=if z=0 then 1 else star z/z
 let Js:(Lp (α:=ℂ) ℂ 2 volume) →L[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  dD nJ Xl.aestronglyMeasurable zero_le_one
   (.of_forall (fun z=>(XD z).le))
 ‖Js f‖=‖f‖:=by
 intro r4 dD nJ Js
 exact a6v nJ Xl.aestronglyMeasurable
  (.of_forall XD) f
end J
section J
open FourierTransform
variable {X:Type} [MeasurableSpace X] {ν:Measure X}
lemma Ez (a:ℂ) (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 cT a f=ᵐ[volume] fun z=>f (z+a):=by
 intro cT
 exact Lp.coeFn_compMeasurePreserving _ _
lemma bic (a:ℂ) (f:SchwartzMap ℂ ℂ) :
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 cT a (f.toLp 2)=(f.compSubConstCLM ℂ (-a)).toLp 2:=by
 intro cT
 change Lp.compMeasurePreserving _ _ ((f.memLp 2 volume).toLp f)=_
 rw [Lp.toLp_compMeasurePreserving]
 apply Lp.ext
 filter_upwards [MemLp.coeFn_toLp ((f.memLp 2 volume).comp_measurePreserving
  (measurePreserving_add_right volume a)),(f.compSubConstCLM ℂ (-a)).coeFn_toLp 2 volume] with z h1 h2
 rw [h1,h2]
 simp
lemma acw (a:ℂ) :
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 Continuous (mV a):=by
 intro mV
 exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
lemma NO (a z:ℂ) :
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 ‖mV a z‖=1:=by
 intro mV
 exact Circle.norm_coe _
set_option maxHeartbeats 480000 in
lemma aIu (a:ℂ) (f:SchwartzMap ℂ ℂ) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 let b8:(Lp (α:=ℂ) ℂ 2 volume) ≃ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=Lp.fourierTransformₗᵢ ℂ ℂ
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 let yl (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →L[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  dD (mV a) (acw a).aestronglyMeasurable
   zero_le_one (.of_forall fun z=>(NO a z).le)
 b8 (cT a (f.toLp 2))=yl a (b8 (f.toLp 2)):=by
 intro r4 dD b8 cT mV yl
 rw [bic]
 change 𝓕 ((f.compSubConstCLM ℂ (-a)).toLp 2)=yl a (𝓕 (f.toLp 2))
 rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
 apply Lp.ext
 filter_upwards [(𝓕 (f.compSubConstCLM ℂ (-a))).coeFn_toLp 2 volume,
  mQ (mV a) (acw a).aestronglyMeasurable
   zero_le_one (.of_forall fun z=>(NO a z).le) ((𝓕 f).toLp 2),
  (𝓕 f).coeFn_toLp 2 volume] with z h1 h2 h3
 dsimp only [yl]
 rw [h1,h2,h3]
 have he:=congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
  (innerₗ ℂ) (f:ℂ->ℂ) a) z
 change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ)
  (fun z=>f (z- -a)) z=mV a z*
   VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) (f:ℂ->ℂ) z
 simpa only [Function.comp_def,mV,innerₗ_apply_apply,
  sub_neg_eq_add,Circle.smul_def,smul_eq_mul] using he
lemma Li (a:ℂ) (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 let b8:(Lp (α:=ℂ) ℂ 2 volume) ≃ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=Lp.fourierTransformₗᵢ ℂ ℂ
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 let yl (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →L[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  dD (mV a) (acw a).aestronglyMeasurable
   zero_le_one (.of_forall fun z=>(NO a z).le)
 b8 (cT a f)=yl a (b8 f):=by
 intro r4 dD b8 cT mV yl
 have he:=(SchwartzMap.denseRange_toLpCLM (E:=ℂ) (F:=ℂ) (μ:=volume)
  (p:=2) (by norm_num)).equalizer
   (b8.continuous.comp (cT a).continuous)
   ((yl a).continuous.comp b8.continuous)
   (funext (fun s=>aIu a s))
 exact congrFun he f
lemma a53 (m n:ℂ->ℂ) (hm:AEStronglyMeasurable m volume) (hn:AEStronglyMeasurable n volume) {k l:ℝ} (hk:0≤k) (hl:0≤l) (hb: ∀ᵐ z ∂volume,‖m z‖ ≤ k) (hc: ∀ᵐ z ∂volume,‖n z‖ ≤ l) (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 dD m hm hk hb (dD n hn hl hc f)=
   dD n hn hl hc (dD m hm hk hb f):=by
 intro r4 dD
 apply Lp.ext
 filter_upwards [mQ m hm hk hb (dD n hn hl hc f),
  mQ n hn hl hc (dD m hm hk hb f),
  mQ m hm hk hb f,mQ n hn hl hc f] with z h1 h2 h3 h4
 rw [h1,h2,h3,h4,mul_left_comm]
lemma aw3 (v:ℂ) :
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 Continuous (fJ v):=by
 intro fJ
 unfold fJ
 fun_prop
lemma bii (v z:ℂ) :
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 HasDerivAt (fun t:ℝ=> mV (t • v) z) (fJ v z) 0:=by
 intro mV fJ
 have h:=(Real.hasDerivAt_fourierChar (0*(inner ℝ v z))).scomp 0
  ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ v z))
 simpa [mV,fJ,inner_smul_left,Complex.real_smul,
  Function.comp_def,mul_comm,mul_left_comm,mul_assoc,mul_add] using h
lemma aql (v z:ℂ) :
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 Tendsto (fun t:ℝ=>t⁻¹ • (mV (t • v) z-1))
  (𝓝[≠] 0) (𝓝 (fJ v z)):=by
 intro mV fJ
 have bii (v z:ℂ):HasDerivAt (fun t:ℝ=> mV (t • v) z) (fJ v z) 0:=bii (v:=v) (z:=z)
 simpa [mV] using (bii v z).tendsto_slope_zero
set_option maxHeartbeats 480000 in
lemma alB (f:(Lp (α:=ℂ) ℂ 2 volume)) {C:ℝ} (hC:0≤C) :
 let b8:(Lp (α:=ℂ) ℂ 2 volume) ≃ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=Lp.fourierTransformₗᵢ ℂ ℂ
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 ∀ (hb: ∀ a:ℂ,‖cT a f-f‖ ≤ C*‖a‖) (v:ℂ),MemLp (fun z=>fJ v z*b8 f z) 2 volume ∧
   eLpNorm (fun z=>fJ v z*b8 f z) 2 volume ≤
    ENNReal.ofReal (C*‖v‖):=by
 intro b8 cT fJ hb v
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 let yl (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →L[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  dD (mV a) (acw a).aestronglyMeasurable
   zero_le_one (.of_forall fun z=>(NO a z).le)
 let q (t:ℝ):(Lp (α:=ℂ) ℂ 2 volume):=t⁻¹ • (b8 (cT (t • v) f)-b8 f)
 let F (t:ℝ) (z:ℂ):=(t⁻¹ • (mV (t • v) z-1))*b8 f z
 have bu (t:ℝ): ‖q t‖ ≤ C*‖v‖:=by
  by_cases ht:t=0
  ·simp [q,ht,mul_nonneg hC (norm_nonneg v)]
  ·calc
    ‖q t‖ = |t|⁻¹*‖cT (t • v) f-f‖:=by
     simp only [q,norm_smul,Real.norm_eq_abs,abs_inv,← map_sub,b8.norm_map]
    _ ≤ |t|⁻¹*(C*‖t • v‖):=
     mul_le_mul_of_nonneg_left (hb (t • v)) (inv_nonneg.mpr (abs_nonneg _))
    _=C*‖v‖:=by
     rw [norm_smul,Real.norm_eq_abs]
     field_simp
 have hae (t:ℝ):q t=ᵐ[volume] F t:=by
  have ht:=Li (t • v) f
  filter_upwards [Lp.coeFn_smul (t⁻¹) (b8 (cT (t • v) f)-b8 f),
   Lp.coeFn_sub (b8 (cT (t • v) f)) (b8 f),
   mQ (mV (t • v)) (acw (t • v)).aestronglyMeasurable zero_le_one
    (.of_forall fun z=>(NO (t • v) z).le) (b8 f)] with z h1 h2 h3
  dsimp only [q,F]
  simp only [Pi.smul_apply,Pi.sub_apply] at h1 h2
  rw [h1,h2,ht]
  change t⁻¹ • (yl (t • v) (b8 f) z-b8 f z)=_
  dsimp only [yl]
  rw [h3]
  simp only [smul_mul_assoc,sub_mul,one_mul]
 have hFm (t:ℝ):AEStronglyMeasurable (F t) volume:=
  ((Lp.memLp (q t)).aestronglyMeasurable.congr (hae t))
 have hbound: ∀ t,eLpNorm (F t) 2 volume≤ENNReal.ofReal (C*‖v‖):=by
  intro t
  rw [← eLpNorm_congr_ae (hae t),← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (bu t)
 have br: ∀ᵐ z ∂volume,Tendsto (fun t:ℝ=>F t z) (𝓝[≠] 0)
   (𝓝 (fJ v z*b8 f z)):=by
  exact .of_forall fun z=>(aql v z).mul_const (b8 f z)
 have ft:=(aw3 v).aestronglyMeasurable.mul
  (Lp.memLp (b8 f)).aestronglyMeasurable
 have he:=Lp.eLpNorm_le_of_ae_tendsto (.of_forall hbound) hFm br
 exact ⟨⟨ft,he.trans_lt ENNReal.ofReal_lt_top⟩,he⟩
end J
section J
open FourierTransform
open scoped ENNReal
variable {X:Type} [MeasurableSpace X] {ν:Measure X}
set_option maxHeartbeats 480000 in
lemma ac9 {ι:Type} {l:Filter ι} [l.IsCountablyGenerated]
  {f:ι->X->ℂ} (hf: ∀ n,MemLp (f n) 2 ν)
  {g:X->ℂ} (hg:MemLp g 2 ν)
  (hb: ∀ n,∀ᵐ x ∂ν,‖f n x‖ ≤ ‖g x‖)
  (hl: ∀ᵐ x ∂ν,Tendsto (fun n=>f n x) l (𝓝 0)) :
  Tendsto (fun n=>(hf n).toLp (f n)) l (𝓝 0):=by
 have hb': ∀ n,(fun x => ‖f n x‖ₑ ^ (2:ℝ))≤ᵐ[ν] (fun x => ‖g x‖ₑ ^ (2:ℝ)):=by
  intro n
  filter_upwards [hb n] with x hx
  exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr hx) (by norm_num)
 have bj:(∫⁻ x,‖g x‖ₑ ^ (2:ℝ) ∂ν) ≠ ⊤:=by
  exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num:(2:ℝ≥0∞)≠0)
   (by norm_num) hg.2).ne
 have br: ∀ᵐ x ∂ν,Tendsto (fun n => ‖f n x‖ₑ ^ (2:ℝ)) l (𝓝 (0:ℝ≥0∞)):=by
  filter_upwards [hl] with x hx
  have hc:Continuous (fun t:ℝ≥0∞ => t^(2:ℝ)):=ENNReal.continuous_rpow_const
  simpa only [Function.comp_def,enorm,nnnorm_zero,ENNReal.coe_zero,ENNReal.zero_rpow_of_pos (by norm_num:(0:ℝ)<2)] using
   hc.continuousAt.tendsto.comp (ENNReal.tendsto_coe.mpr hx.nnnorm)
 have hi:=tendsto_lintegral_filter_of_dominated_convergence' _
  (.of_forall fun n=>(hf n).aestronglyMeasurable.enorm.pow_const (2:ℝ))
  (.of_forall hb') bj br
 have Tb:Tendsto (fun n=>eLpNorm (f n) 2 ν) l (𝓝 0):=by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num:(2:ℝ≥0∞)≠0)
   (by norm_num:(2:ℝ≥0∞) ≠ ⊤)]
  have hc:Continuous (fun t:ℝ≥0∞ => t^(1/2:ℝ)):=ENNReal.continuous_rpow_const
  simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hi
 have h:=(Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf (0:X->ℂ) (MemLp.zero:MemLp (0:X->ℂ) 2 ν)).mpr
  (by simpa using Tb)
 simpa using h
lemma a8u (v z:ℂ) (t:ℝ) :
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 ‖t⁻¹ • (mV (t • v) z-1)‖ ≤ ‖fJ v z‖:=by
 intro mV fJ
 by_cases ht:t=0
 ·simp [ht]
 have he:mV (t • v) z=
   Complex.exp (Complex.I*((2*Real.pi*(t*(inner ℝ v z)):ℝ):ℂ)):=by
  simp [mV,Real.fourierChar_apply,
   mul_comm,mul_left_comm,mul_assoc,mul_add,add_mul]
 have hh:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(t*(inner ℝ v z)))
 rw [← he] at hh
 rw [norm_smul,Real.norm_eq_abs,abs_inv]
 calc
  |t|⁻¹*‖mV (t • v) z-1‖ ≤
    |t|⁻¹*‖2*Real.pi*(t*(inner ℝ v z))‖:=
   mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (abs_nonneg _))
  _ = ‖fJ v z‖:=by
   simp only [fJ,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num:(0:ℝ)<2),mul_one]
   norm_num
   field_simp
set_option maxHeartbeats 480000 in
lemma aIq (f:(Lp (α:=ℂ) ℂ 2 volume)) (v:ℂ) (t:ℝ) :
 let b8:(Lp (α:=ℂ) ℂ 2 volume) ≃ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=Lp.fourierTransformₗᵢ ℂ ℂ
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 (t⁻¹ • (b8 (cT (t • v) f)-b8 f):(Lp (α:=ℂ) ℂ 2 volume))=ᵐ[volume]
   fun z=>(t⁻¹ • (mV (t • v) z-1))*b8 f z:=by
 intro b8 cT mV
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 let yl (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →L[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  dD (mV a) (acw a).aestronglyMeasurable
   zero_le_one (.of_forall fun z=>(NO a z).le)
 have ht:=Li (t • v) f
 filter_upwards [Lp.coeFn_smul (t⁻¹) (b8 (cT (t • v) f)-b8 f),
  Lp.coeFn_sub (b8 (cT (t • v) f)) (b8 f),
  mQ (mV (t • v)) (acw (t • v)).aestronglyMeasurable zero_le_one
   (.of_forall fun z=>(NO (t • v) z).le) (b8 f)] with z h1 h2 h3
 simp only [Pi.smul_apply,Pi.sub_apply] at h1 h2
 rw [h1,h2,ht]
 dsimp only [yl]
 rw [h3]
 simp only [smul_mul_assoc,sub_mul,one_mul]
lemma OX (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 cT 0 f=f:=by
 intro cT
 have Ez (a:ℂ) (f:(Lp (α:=ℂ) ℂ 2 volume)):cT a f=ᵐ[volume] fun z=>f (z+a):=Ez (a:=a) (f:=f)
 apply Lp.ext
 simpa using Ez 0 f
set_option maxHeartbeats 480000 in
lemma SA (f:(Lp (α:=ℂ) ℂ 2 volume)) (v:ℂ) :
 let b8:(Lp (α:=ℂ) ℂ 2 volume) ≃ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=Lp.fourierTransformₗᵢ ℂ ℂ
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 ∀ (hd:MemLp (fun z=>fJ v z*b8 f z) 2 volume),HasDerivAt (fun t:ℝ=>cT (t • v) f)
   (b8.symm (hd.toLp (fun z=>fJ v z*b8 f z))) 0:=by
 intro b8 cT fJ hd
 let mV (a z:ℂ):ℂ:=Real.fourierChar (inner ℝ a z)
 let g (z:ℂ):=fJ v z*b8 f z
 let F (t:ℝ) (z:ℂ):=(t⁻¹ • (mV (t • v) z-1))*b8 f z
 let q (t:ℝ):(Lp (α:=ℂ) ℂ 2 volume):=t⁻¹ • (b8 (cT (t • v) f)-b8 f)
 have aql: ∀ (v z:ℂ),Tendsto (fun t:ℝ=>t⁻¹ • (mV (t • v) z-1)) (𝓝[≠] 0) (𝓝 (fJ v z)):=@aql
 have OX (f:(Lp (α:=ℂ) ℂ 2 volume)):cT 0 f=f:=OX (f:=f)
 have hae (t:ℝ):q t=ᵐ[volume] F t:=aIq f v t
 have hF (t:ℝ):MemLp (F t) 2 volume:=MemLp.ae_eq (hae t) (Lp.memLp (q t))
 have hE (t:ℝ):(hF t).toLp (F t)=q t:=by
  apply Lp.ext
  exact (MemLp.coeFn_toLp (hF t)).trans (hae t).symm
 have ea (t:ℝ): ∀ᵐ z ∂volume,‖(F t-g) z‖ ≤ ‖(2:ℂ)*g z‖:=by
  apply Filter.Eventually.of_forall
  intro z
  change ‖F t z-g z‖ ≤ ‖(2:ℂ)*g z‖
  calc
   ‖F t z-g z‖ ≤ ‖F t z‖+‖g z‖:=norm_sub_le _ _
   _ ≤ ‖fJ v z‖*‖b8 f z‖+‖g z‖:=by
    gcongr
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
     (a8u v z t) (norm_nonneg _))
   _ = ‖(2:ℂ)*g z‖:=by simp [g];ring
 have br: ∀ᵐ z ∂volume,Tendsto (fun t:ℝ=>(F t-g) z) (𝓝[≠] 0) (𝓝 0):=by
  exact .of_forall fun z=>by
   simpa only [F,g,Pi.sub_apply,sub_self] using
    ((aql v z).mul_const (b8 f z)).sub_const (g z)
 have hzero:=ac9 (fun t=>(hF t).sub hd)
  (hd.const_mul (2:ℂ)) ea br
 change Tendsto (fun t=>(hF t).toLp (F t)-hd.toLp g) (𝓝[≠] 0) (𝓝 0) at hzero
 simp only [hE] at hzero
 have ht:Tendsto q (𝓝[≠] 0) (𝓝 (hd.toLp g)):=by
  simpa using hzero.add_const (hd.toLp g)
 have hi:=b8.symm.continuous.continuousAt.tendsto.comp ht
 have hsmul (t:ℝ) (x:(Lp (α:=ℂ) ℂ 2 volume)):b8.symm (t • x)=t • b8.symm x:=
  b8.symm.toLinearEquiv.toLinearMap.map_smul_of_tower t x
 apply hasDerivAt_iff_tendsto_slope_zero.mpr
 simpa only [Function.comp_def,q,zero_add,zero_smul,OX,
  hsmul,map_sub,b8.symm_apply_apply] using hi
lemma alO {ι:Type} {l:Filter ι} [l.IsCountablyGenerated] (μ:ι->ℂ->ℂ) (ν:ℂ->ℂ) (hm: ∀ n,AEStronglyMeasurable (μ n) volume) (hn:AEStronglyMeasurable ν volume) {k:ℝ} (hk:0≤k) (hb: ∀ n,∀ᵐ z ∂volume,‖μ n z‖ ≤ k) (hc: ∀ᵐ z ∂volume,‖ν z‖ ≤ k) (ht: ∀ᵐ z ∂volume,Tendsto (fun n=>μ n z) l (𝓝 (ν z))) (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 Tendsto (fun n=>dD (μ n) (hm n) hk (hb n) f) l
   (𝓝 (dD ν hn hk hc f)):=by
 intro r4 dD
 let Q (n:ι):=dD (μ n) (hm n) hk (hb n) f-dD ν hn hk hc f
 let F (n:ι) (z:ℂ):=(μ n z-ν z)*f z
 have he (n:ι):Q n=ᵐ[volume] F n:=by
  filter_upwards [Lp.coeFn_sub (dD (μ n) (hm n) hk (hb n) f)
   (dD ν hn hk hc f),mQ (μ n) (hm n) hk (hb n) f,
   mQ ν hn hk hc f] with z h1 h2 h3
  dsimp only [Q,F]
  simp only [Pi.sub_apply] at h1
  rw [h1,h2,h3,sub_mul]
 have hF (n:ι):MemLp (F n) 2 volume:=MemLp.ae_eq (he n) (Lp.memLp (Q n))
 have ea (n:ι): ∀ᵐ z ∂volume,‖F n z‖ ≤ ‖((2*k:ℝ):ℂ)*f z‖:=by
  filter_upwards [hb n,hc] with z h2 h3
  dsimp only [F]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
   abs_of_nonneg (mul_nonneg (by norm_num) hk)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith)
 have br: ∀ᵐ z ∂volume,Tendsto (fun n=>F n z) l (𝓝 0):=by
  filter_upwards [ht] with z h2
  simpa only [F,sub_self,zero_mul] using (h2.sub_const (ν z)).mul_const (f z)
 have H:=ac9 hF
  ((Lp.memLp f).const_mul ((2*k:ℝ):ℂ)) ea br
 have hE (n:ι):(hF n).toLp (F n)=Q n:=by
  apply Lp.ext
  exact (MemLp.coeFn_toLp (hF n)).trans (he n).symm
 simp only [hE] at H
 exact (tendsto_sub_nhds_zero_iff).mp H
set_option maxHeartbeats 480000 in
lemma a52 {ι:Type} {l:Filter ι} [l.IsCountablyGenerated] (μ:ι->ℂ->ℂ) (ν:ℂ->ℂ) (hm: ∀ n,AEStronglyMeasurable (μ n) volume) (hn:AEStronglyMeasurable ν volume) {k:ℝ} (hk:0≤k) (hb: ∀ n,∀ᵐ z ∂volume,‖μ n z‖ ≤ k) (hc: ∀ᵐ z ∂volume,‖ν z‖ ≤ k) (ht: ∀ᵐ z ∂volume,Tendsto (fun n=>μ n z) l (𝓝 (ν z))) (f:ι->(Lp (α:=ℂ) ℂ 2 volume)) (g:(Lp (α:=ℂ) ℂ 2 volume)) (hf:Tendsto f l (𝓝 g)) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 Tendsto (fun n=>dD (μ n) (hm n) hk (hb n) (f n)) l
   (𝓝 (dD ν hn hk hc g)):=by
 intro r4 dD
 have alO: ∀ {ι:Type} {l:Filter ι} [l.IsCountablyGenerated] (μ:ι->ℂ->ℂ) (ν:ℂ->ℂ) (hm: ∀ n,AEStronglyMeasurable (μ n) volume) (hn:AEStronglyMeasurable ν volume) {k:ℝ} (hk:0≤k) (hb: ∀ n,∀ᵐ z ∂volume,‖μ n z‖ ≤ k) (hc: ∀ᵐ z ∂volume,‖ν z‖ ≤ k) (ht: ∀ᵐ z ∂volume,Tendsto (fun n=>μ n z) l (𝓝 (ν z))) (f:(Lp (α:=ℂ) ℂ 2 volume)),Tendsto (fun n=>dD (μ n) (hm n) hk (hb n) f) l (𝓝 (dD ν hn hk hc f)):=@alO
 have hzero:Tendsto (fun n=>dD (μ n) (hm n) hk (hb n) (f n-g)) l (𝓝 0):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun n=>norm_nonneg _)
   (fun n=>NN (μ n) (hm n) hk (hb n) (f n-g))
  simpa using (hf.sub_const g).norm.const_mul k
 have hconst:=alO μ ν hm hn hk hb hc ht g
 simpa only [map_sub,sub_add_cancel,zero_add] using hzero.add hconst
lemma a51 (a:ℝ->ℂ->ℂ) (hm: ∀ t,AEStronglyMeasurable (a t) volume) {k C:ℝ} (hk:0≤k) (hC:0≤C) (hb: ∀ t,∀ᵐ z ∂volume,‖a t z‖ ≤ k) (hq: ∀ t,∀ᵐ z ∂volume,‖t⁻¹ • (a t z-a 0 z)‖ ≤ C) (t:ℝ) (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 dD (fun z=>t⁻¹ • (a t z-a 0 z))
   (((hm t).sub (hm 0)).const_smul t⁻¹) hC (hq t) f=
   t⁻¹ • (dD (a t) (hm t) hk (hb t) f-
    dD (a 0) (hm 0) hk (hb 0) f):=by
 intro r4 dD
 apply Lp.ext
 filter_upwards [mQ (fun z=>t⁻¹ • (a t z-a 0 z)) (((hm t).sub (hm 0)).const_smul t⁻¹) hC (hq t) f,
  Lp.coeFn_smul t⁻¹ (dD (a t) (hm t) hk (hb t) f-
   dD (a 0) (hm 0) hk (hb 0) f),
  Lp.coeFn_sub (dD (a t) (hm t) hk (hb t) f)
   (dD (a 0) (hm 0) hk (hb 0) f),
  mQ (a t) (hm t) hk (hb t) f,
  mQ (a 0) (hm 0) hk (hb 0) f] with z h1 h2 h3 h4 h5
 simp only [Pi.smul_apply,Pi.sub_apply] at h2 h3
 rw [h1,h2,h3,h4,h5,smul_mul_assoc,sub_mul]
set_option maxHeartbeats 480000 in
lemma aMq (a:ℝ->ℂ->ℂ) (d:ℂ->ℂ) (hm: ∀ t,AEStronglyMeasurable (a t) volume) (hdm:AEStronglyMeasurable d volume) {k C:ℝ} (hk:0≤k) (hC:0≤C) (hb: ∀ t,∀ᵐ z ∂volume,‖a t z‖ ≤ k) (hq: ∀ t,∀ᵐ z ∂volume,‖t⁻¹ • (a t z-a 0 z)‖ ≤ C) (hdb: ∀ᵐ z ∂volume,‖d z‖ ≤ C) (hd: ∀ᵐ z ∂volume,HasDerivAt (fun t=>a t z) (d z) 0) (f:ℝ->(Lp (α:=ℂ) ℂ 2 volume)) (f':(Lp (α:=ℂ) ℂ 2 volume)) (hf:HasDerivAt f f' 0) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 HasDerivAt (fun t=>dD (a t) (hm t) hk (hb t) (f t))
   (dD (a 0) (hm 0) hk (hb 0) f'+dD d hdm hC hdb (f 0)) 0:=by
 intro r4 dD
 let am: ∀ t,AEStronglyMeasurable (fun z=>t⁻¹ • (a t z-a 0 z)) volume:=
  fun t=>((hm t).sub (hm 0)).const_smul t⁻¹
 have a52: ∀ {ι:Type} {l:Filter ι} [l.IsCountablyGenerated] (μ:ι->ℂ->ℂ) (ν:ℂ->ℂ) (hm: ∀ n,AEStronglyMeasurable (μ n) volume) (hn:AEStronglyMeasurable ν volume) {k:ℝ} (hk:0≤k) (hb: ∀ n,∀ᵐ z ∂volume,‖μ n z‖ ≤ k) (hc: ∀ᵐ z ∂volume,‖ν z‖ ≤ k) (ht: ∀ᵐ z ∂volume,Tendsto (fun n=>μ n z) l (𝓝 (ν z))) (f:ι->(Lp (α:=ℂ) ℂ 2 volume)) (g:(Lp (α:=ℂ) ℂ 2 volume)) (hf:Tendsto f l (𝓝 g)),Tendsto (fun n=>dD (μ n) (hm n) hk (hb n) (f n)) l (𝓝 (dD ν hn hk hc g)):=@a52
 have alO: ∀ {ι:Type} {l:Filter ι} [l.IsCountablyGenerated] (μ:ι->ℂ->ℂ) (ν:ℂ->ℂ) (hm: ∀ n,AEStronglyMeasurable (μ n) volume) (hn:AEStronglyMeasurable ν volume) {k:ℝ} (hk:0≤k) (hb: ∀ n,∀ᵐ z ∂volume,‖μ n z‖ ≤ k) (hc: ∀ᵐ z ∂volume,‖ν z‖ ≤ k) (ht: ∀ᵐ z ∂volume,Tendsto (fun n=>μ n z) l (𝓝 (ν z))) (f:(Lp (α:=ℂ) ℂ 2 volume)),Tendsto (fun n=>dD (μ n) (hm n) hk (hb n) f) l (𝓝 (dD ν hn hk hc f)):=@alO
 have a51 (a:ℝ->ℂ->ℂ) (hm: ∀ t,AEStronglyMeasurable (a t) volume) {k C:ℝ} (hk:0≤k) (hC:0≤C) (hb: ∀ t,∀ᵐ z ∂volume,‖a t z‖ ≤ k) (hq: ∀ t,∀ᵐ z ∂volume,‖t⁻¹ • (a t z-a 0 z)‖ ≤ C) (t:ℝ) (f:(Lp (α:=ℂ) ℂ 2 volume)):dD (fun z=>t⁻¹ • (a t z-a 0 z)) (((hm t).sub (hm 0)).const_smul t⁻¹) hC (hq t) f=t⁻¹ • (dD (a t) (hm t) hk (hb t) f- dD (a 0) (hm 0) hk (hb 0) f):=a51 (a:=a) (hm:=hm) (k:=k) (C:=C) (hk:=hk) (hC:=hC) (hb:=hb) (hq:=hq) (t:=t) (f:=f)
 have ht: ∀ᵐ z ∂volume,Tendsto (fun t:ℝ=>a t z) (𝓝[≠] 0) (𝓝 (a 0 z)):=
  hd.mono fun z hz=>hz.continuousAt.tendsto.mono_left inf_le_left
 have hqt: ∀ᵐ z ∂volume,
   Tendsto (fun t:ℝ=>t⁻¹ • (a t z-a 0 z)) (𝓝[≠] 0) (𝓝 (d z)):=by
  filter_upwards [hd] with z hz
  simpa only [zero_add] using hz.tendsto_slope_zero
 have fh:=a52 a (a 0) hm (hm 0) hk hb (hb 0) ht
  (fun t:ℝ=>t⁻¹ • (f t-f 0)) f' (by simpa using hf.tendsto_slope_zero)
 have uu:=alO
  (fun t z=>t⁻¹ • (a t z-a 0 z)) d am hdm hC hq hdb hqt (f 0)
 have he (t:ℝ) :
   dD (a t) (hm t) hk (hb t) (t⁻¹ • (f t-f 0))+
   dD (fun z=>t⁻¹ • (a t z-a 0 z)) (am t) hC (hq t) (f 0)=
   t⁻¹ • (dD (a t) (hm t) hk (hb t) (f t)-
    dD (a 0) (hm 0) hk (hb 0) (f 0)):=by
  rw [a51 a hm hk hC hb hq]
  have hsmul:dD (a t) (hm t) hk (hb t) (t⁻¹ • (f t-f 0))=
    t⁻¹ • dD (a t) (hm t) hk (hb t) (f t-f 0):=
   (dD (a t) (hm t) hk (hb t)).toLinearMap.map_smul_of_tower _ _
  rw [hsmul]
  simp only [map_sub,smul_sub]
  abel
 apply hasDerivAt_iff_tendsto_slope_zero.mpr
 simpa only [zero_add,he] using fh.add uu
lemma aqe (a:ℂ) (μ:ℂ->ℂ) (hm:AEStronglyMeasurable μ volume) {k:ℝ} (hk:0≤k) (hb: ∀ᵐ z ∂volume,‖μ z‖ ≤ k) (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 cT a (dD μ hm hk hb f)=
   dD (fun z=>μ (z+a))
    (hm.comp_quasiMeasurePreserving (measurePreserving_add_right volume a).quasiMeasurePreserving)
    hk ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae hb)
    (cT a f):=by
 intro r4 dD cT
 apply Lp.ext
 filter_upwards [Ez a (dD μ hm hk hb f),
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
   (mQ μ hm hk hb f),
  mQ (fun z=>μ (z+a)) (hm.comp_quasiMeasurePreserving (measurePreserving_add_right volume a).quasiMeasurePreserving) hk ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae hb) (cT a f),Ez a f]
   with z h1 h2 h3 h4
 simp only [Function.comp_def] at h2
 rw [h1,h2,h3,h4]
lemma akl (μ:ℂ->ℂ) {L:NNReal}
  (hL:LipschitzWith L μ) (v z:ℂ) (t:ℝ) :
  ‖t⁻¹ • (μ (z+t • v)-μ z)‖ ≤ L*‖v‖:=by
 by_cases ht:t=0
 ·simp only [ht,inv_zero,zero_smul,norm_zero]
  positivity
 have hh:=hL.dist_le_mul (z+t • v) z
 simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hh
 rw [norm_smul,Real.norm_eq_abs,abs_inv]
 calc
  |t|⁻¹*‖μ (z+t • v)-μ z‖ ≤ |t|⁻¹*(L*(|t| *‖v‖)):=
   mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (abs_nonneg _))
  _=L*‖v‖:=by field_simp
set_option maxHeartbeats 480000 in
lemma af8 (μ d:ℂ->ℂ) (hm:AEStronglyMeasurable μ volume) (hdm:AEStronglyMeasurable d volume) {k:ℝ} (hk:0≤k) (hb: ∀ᵐ z ∂volume,‖μ z‖ ≤ k) {L:NNReal} (hL:LipschitzWith L μ) (v:ℂ) (hd: ∀ z,HasDerivAt (fun t:ℝ=>μ (z+t • v)) (d z) 0) (hdb: ∀ᵐ z ∂volume,‖d z‖ ≤ L*‖v‖) (f f':(Lp (α:=ℂ) ℂ 2 volume)) :
 let r4 {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k) (f:Lp ℂ 2 ν):Lp ℂ 2 ν:=
  (a5q m hm hb f).toLp
 let dD {X:Type} [MeasurableSpace X] {ν:Measure X} (m:X->ℂ) (hm:AEStronglyMeasurable m ν)
   {k:ℝ} (hk:0≤k) (hb: ∀ᵐ x ∂ν,‖m x‖ ≤ k):Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=
  LinearMap.mkContinuous
   {toFun:=r4 m hm hb
    map_add':=a54 m hm hb
    map_smul':=a55 m hm hb}
   k (NN m hm hk hb)
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 ∀ (hf:HasDerivAt (fun t:ℝ=>cT (t • v) f) f' 0),HasDerivAt (fun t:ℝ=>cT (t • v) (dD μ hm hk hb f))
   (dD μ hm hk hb f'+
    dD d hdm (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdb f) 0:=by
 intro r4 dD cT hf
 let am (t:ℝ):=hm.comp_quasiMeasurePreserving
  (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving
 let ab (t:ℝ):=(measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae hb
 have aMq: ∀ (a:ℝ->ℂ->ℂ) (d:ℂ->ℂ) (hm: ∀ t,AEStronglyMeasurable (a t) volume) (hdm:AEStronglyMeasurable d volume) {k C:ℝ} (hk:0≤k) (hC:0≤C) (hb: ∀ t,∀ᵐ z ∂volume,‖a t z‖ ≤ k) (hq: ∀ t,∀ᵐ z ∂volume,‖t⁻¹ • (a t z-a 0 z)‖ ≤ C) (hdb: ∀ᵐ z ∂volume,‖d z‖ ≤ C) (hd: ∀ᵐ z ∂volume,HasDerivAt (fun t=>a t z) (d z) 0) (f:ℝ->(Lp (α:=ℂ) ℂ 2 volume)) (f':(Lp (α:=ℂ) ℂ 2 volume)) (hf:HasDerivAt f f' 0),HasDerivAt (fun t=>dD (a t) (hm t) hk (hb t) (f t)) (dD (a 0) (hm 0) hk (hb 0) f'+dD d hdm hC hdb (f 0)) 0:=@aMq
 have OX (f:(Lp (α:=ℂ) ℂ 2 volume)):cT 0 f=f:=OX (f:=f)
 have hq (t:ℝ): ∀ᵐ z ∂volume,
   ‖t⁻¹ • (μ (z+t • v)-μ (z+(0:ℝ) • v))‖ ≤ L*‖v‖:=by
  exact .of_forall fun z=>by simpa using akl μ hL v z t
 have ht:=aMq (fun t z=>μ (z+t • v)) d am hdm hk
  (mul_nonneg L.coe_nonneg (norm_nonneg v)) ab hq hdb (.of_forall hd)
  (fun t:ℝ=>cT (t • v) f) f' hf
 have he:(fun t:ℝ=>dD (fun z=>μ (z+t • v)) (am t) hk (ab t)
   (cT (t • v) f))=
   (fun t:ℝ=>cT (t • v) (dD μ hm hk hb f)):=by
  funext t
  exact (aqe (t • v) μ hm hk hb f).symm
 rw [he] at ht
 simpa only [zero_smul,add_zero,OX] using ht
lemma aqd (a b:ℂ) (f:(Lp (α:=ℂ) ℂ 2 volume)) :
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 cT a (cT b f)=cT (a+b) f:=by
 intro cT
 apply Lp.ext
 filter_upwards [Ez a (cT b f),
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp (Ez b f),
  Ez (a+b) f] with z h1 h2 h3
 simp only [Function.comp_def] at h2
 rw [h1,h2,h3,add_assoc]
lemma aMr (f f':(Lp (α:=ℂ) ℂ 2 volume)) (v:ℂ) :
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 ∀ (hf:HasDerivAt (fun t:ℝ=>cT (t • v) f) f' 0) (t:ℝ),HasDerivAt (fun s:ℝ=>cT (s • v) f) (cT (t • v) f') t:=by
 intro cT hf t
 have OX (f:(Lp (α:=ℂ) ℂ 2 volume)):cT 0 f=f:=OX (f:=f)
 have aqd (a b:ℂ) (f:(Lp (α:=ℂ) ℂ 2 volume)):cT a (cT b f)=cT (a+b) f:=aqd (a:=a) (b:=b) (f:=f)
 have ht:Tendsto (fun s:ℝ=> s⁻¹ • (cT (s • v) f-f))
   (𝓝[≠] 0) (𝓝 f'):=by
  simpa only [zero_add,zero_smul,OX] using hf.tendsto_slope_zero
 have bn:=(cT (t • v)).continuous.continuousAt.tendsto.comp ht
 have he (s:ℝ):cT (t • v) (s⁻¹ • (cT (s • v) f-f))=
   s⁻¹ • (cT ((t+s) • v) f-cT (t • v) f):=by
  have hsmul:cT (t • v) (s⁻¹ • (cT (s • v) f-f))=
    s⁻¹ • cT (t • v) (cT (s • v) f-f):=
   (cT (t • v)).toLinearMap.map_smul_of_tower _ _
  rw [hsmul,map_sub,aqd,← add_smul]
 apply hasDerivAt_iff_tendsto_slope_zero.mpr
 simpa only [Function.comp_def,he] using bn
lemma aqn (f f':(Lp (α:=ℂ) ℂ 2 volume)) (v:ℂ) :
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 ∀ (hf:HasDerivAt (fun t:ℝ=>cT (t • v) f) f' 0) (t:ℝ),‖cT (t • v) f-f‖ ≤ ‖f'‖*|t|:=by
 intro cT hf t
 have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (fun s (_:s∈(Set.univ:Set ℝ))=>(aMr f f' v hf s).hasDerivWithinAt)
  (fun s (_:s∈(Set.univ:Set ℝ))=>(cT (s • v)).norm_map f' |>.le)
  (convex_univ:Convex ℝ (Set.univ:Set ℝ)) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
 simpa only [zero_smul,OX,sub_zero,Real.norm_eq_abs] using hh
lemma bik (f fx fy:(Lp (α:=ℂ) ℂ 2 volume)) :
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 ∀ (hx:HasDerivAt (fun t:ℝ=>cT (t • (1:ℂ)) f) fx 0) (hy:HasDerivAt (fun t:ℝ=>cT (t • Complex.I) f) fy 0) (a:ℂ),‖cT a f-f‖ ≤ (‖fx‖+‖fy‖)*‖a‖:=by
 intro cT hx hy a
 have ha:a=(a.re:ℝ) • (1:ℂ)+(a.im:ℝ) • Complex.I:=by
  apply Complex.ext <;> simp
 have he: ‖cT a f-cT (a.re • (1:ℂ)) f‖=
   ‖cT (a.im • Complex.I) f-f‖:=by
  rw [show cT a f=cT (a.re • 1) (cT (a.im • Complex.I) f) by
   rw [aqd,← ha],← map_sub]
  exact (cT (a.re • (1:ℂ))).norm_map _
 calc
  ‖cT a f-f‖ ≤ ‖cT a f-cT (a.re • (1:ℂ)) f‖+
    ‖cT (a.re • (1:ℂ)) f-f‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
  _ = ‖cT (a.im • Complex.I) f-f‖+‖cT (a.re • (1:ℂ)) f-f‖:=by rw [he]
  _ ≤ ‖fy‖*|a.im|+‖fx‖*|a.re|:=
   add_le_add (aqn f fy Complex.I hy a.im)
    (aqn f fx 1 hx a.re)
  _≤(‖fx‖+‖fy‖)*‖a‖:=by
   nlinarith [mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm a) (norm_nonneg fy),
    mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm a) (norm_nonneg fx)]
lemma abD (μ d:ℂ->ℂ) {L:NNReal}
  (hL:LipschitzWith L μ) (v:ℂ)
  (hd: ∀ z,HasDerivAt (fun t:ℝ=>μ (z+t • v)) (d z) 0) (z:ℂ) :
  ‖d z‖ ≤ L*‖v‖:=by
 have ht:Tendsto (fun t:ℝ => ‖t⁻¹ • (μ (z+t • v)-μ z)‖)
   (𝓝[≠] 0) (𝓝 ‖d z‖):=by
  simpa only [zero_add,zero_smul,add_zero] using (hd z).tendsto_slope_zero.norm
 exact le_of_tendsto ht (.of_forall fun t=>akl μ hL v z t)
end J
section J
open FourierTransform
open scoped ENNReal SchwartzMap LineDeriv FourierTransform
variable {X:Type} [MeasurableSpace X] {ν:Measure X}
lemma bek (f:SchwartzMap ℂ ℂ): ∃ L:NNReal,LipschitzWith L f:=by
 let d:=SchwartzMap.fderivCLM ℝ ℂ ℂ f
 let K:NNReal:=⟨SchwartzMap.seminorm ℝ 0 0 d,apply_nonneg _ _⟩
 refine ⟨K,lipschitzWith_of_nnnorm_fderiv_le f.differentiable ?_⟩
 intro z
 change ‖fderiv ℝ f z‖₊ ≤ K
 exact_mod_cast d.norm_le_seminorm ℝ z
lemma bej (f:SchwartzMap ℂ ℂ) (v z:ℂ) :
  HasDerivAt (fun t:ℝ=>f (z+t • v)) (∂_{v} f z) 0:=by
 have ht:=((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
 have hf:=(f.hasFDerivAt (z+(0:ℝ) • v)).comp_hasDerivAt 0 ht
 convert (postTransparency:=.instances) hf using 1 <;> simp only [zero_smul,add_zero,one_smul,
  SchwartzMap.lineDerivOp_apply_eq_fderiv,Function.comp_def,id_eq]
lemma aIt (f:SchwartzMap ℂ ℂ) (v:ℂ) :
 let b8:(Lp (α:=ℂ) ℂ 2 volume) ≃ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=Lp.fourierTransformₗᵢ ℂ ℂ
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 b8 ((∂_{v} f).toLp 2)=ᵐ[volume]
   fun z=>fJ v z*b8 (f.toLp 2) z:=by
 intro b8 fJ
 have hd:b8 ((∂_{v} f).toLp 2)=(𝓕 (∂_{v} f)).toLp 2:=
  SchwartzMap.toLp_fourier_eq _
 have hf:b8 (f.toLp 2)=(𝓕 f).toLp 2:=SchwartzMap.toLp_fourier_eq _
 rw [hd,hf]
 filter_upwards [(𝓕 (∂_{v} f)).coeFn_toLp 2 volume,(𝓕 f).coeFn_toLp 2 volume] with z h1 h2
 rw [h1,h2,SchwartzMap.fourier_lineDerivOp_eq]
 have aTF:(inner ℝ · v).HasTemperateGrowth:=((innerSL ℝ).flip v).hasTemperateGrowth
 simp only [smul_apply,SchwartzMap.smulLeftCLM_apply_apply aTF]
 simp [fJ,real_inner_comm,smul_eq_mul,mul_assoc]
lemma aMs (f df:(Lp (α:=ℂ) ℂ 2 volume)) (v:ℂ) :
 let b8:(Lp (α:=ℂ) ℂ 2 volume) ≃ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=Lp.fourierTransformₗᵢ ℂ ℂ
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 ∀ (hae:b8 df=ᵐ[volume] fun z=>fJ v z*b8 f z),HasDerivAt (fun t:ℝ=>cT (t • v) f) df 0:=by
 intro b8 cT fJ hae
 have hd:MemLp (fun z=>fJ v z*b8 f z) 2 volume:=
  MemLp.ae_eq hae (Lp.memLp (b8 df))
 have he:hd.toLp (fun z=>fJ v z*b8 f z)=b8 df:=by
  apply Lp.ext
  exact (MemLp.coeFn_toLp hd).trans hae.symm
 have hh:=SA f v hd
 have hi:b8.symm (hd.toLp (fun z=>fJ v z*b8 f z))=df:=by
  rw [he,b8.symm_apply_apply]
 rw [hi] at hh
 exact hh
lemma bem (f:SchwartzMap ℂ ℂ) (v:ℂ) :
 let cT (a:ℂ):(Lp (α:=ℂ) ℂ 2 volume) →ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z:ℂ=>z+a) (measurePreserving_add_right volume a)
 HasDerivAt (fun t:ℝ=>cT (t • v) (f.toLp 2)) ((∂_{v} f).toLp 2) 0:=by
 intro cT
 exact aMs (f.toLp 2) ((∂_{v} f).toLp 2) v
  (aIt f v)
lemma ayC (z:ℂ) :
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 fJ 1 z ^ 2+fJ Complex.I z ^ 2 =
   -(4*Real.pi^2:ℂ)*(‖z‖^2:ℝ):=by
 intro fJ
 have hx:inner ℝ (1:ℂ) z=z.re:=by
  simp [real_inner_eq_re_inner,RCLike.inner_apply]
 have hy:inner ℝ Complex.I z=z.im:=by
  simp [real_inner_eq_re_inner,RCLike.inner_apply]
 unfold fJ;rw [hx,hy,Complex.sq_norm,Complex.normSq_apply]
 push_cast
 calc
  (2*↑Real.pi*Complex.I*↑z.re)^2+(2*↑Real.pi*Complex.I*↑z.im)^2 =
   4*↑Real.pi^2*Complex.I^2*((z.re:ℂ)^2+(z.im:ℂ)^2):=by ring
  _=_:=by rw [Complex.I_sq];ring
lemma asX (z w:ℂ) :
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 w-(4*Real.pi^2:ℂ)⁻¹*
   (fJ 1 z*(fJ 1 z*w)+
    fJ Complex.I z*(fJ Complex.I z*w)) =
   (1+(‖z‖^2:ℝ):ℂ)*w:=by
 intro fJ
 have hpi:(4*Real.pi^2:ℂ)≠0:=by
  exact_mod_cast (ne_of_gt (by positivity:(0:ℝ)<4*Real.pi^2))
 calc
  _=w-(4*Real.pi^2:ℂ)⁻¹*
   ((fJ 1 z^2+fJ Complex.I z^2)*w):=by ring
  _=_:=by rw [ayC];field_simp;ring
lemma aIo (f dxx dyy:(Lp (α:=ℂ) ℂ 2 volume)) :
 let b8:(Lp (α:=ℂ) ℂ 2 volume) ≃ₗᵢ[ℂ] (Lp (α:=ℂ) ℂ 2 volume):=Lp.fourierTransformₗᵢ ℂ ℂ
 b8 (f-(4*Real.pi^2:ℂ)⁻¹ • (dxx+dyy))=ᵐ[volume]
   fun z=>b8 f z-(4*Real.pi^2:ℂ)⁻¹*
    (b8 dxx z+b8 dyy z):=by
 intro b8
 let c:ℂ:=(4*Real.pi^2:ℂ)⁻¹
 rw [map_sub,map_smul,map_add]
 filter_upwards [Lp.coeFn_sub (b8 f) (c • (b8 dxx+b8 dyy)),
  Lp.coeFn_smul c (b8 dxx+b8 dyy),
  Lp.coeFn_add (b8 dxx) (b8 dyy)] with z h1 h2 h3
 simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply] at h1 h2 h3
 rw [h1,h2,h3]
 rfl
end J
section J
open FourierTransform
open scoped ENNReal SchwartzMap LineDeriv FourierTransform ContDiff
variable {X:Type} [MeasurableSpace X] {ν:Measure X}
lemma aZT:MemLp (fun z:ℂ=>(1+‖z‖^2)⁻¹) 2 volume:=by
 have hc:Continuous (fun z:ℂ=>(1+‖z‖^2)⁻¹):=
  (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun z:ℂ=> show 1+‖z‖^2≠0 from ne_of_gt (by positivity))
 apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
 have qW:(Module.finrank ℝ ℂ:ℝ)<4:=by norm_num
 have hi:Integrable (fun z:ℂ=>Real.rpow (1+‖z‖^2) (-4/2)) volume:=
  integrable_rpow_neg_one_add_norm_sq (E:=ℂ) qW
 apply hi.congr
 filter_upwards with z
 norm_num [Real.rpow_neg (by positivity:(0:ℝ)≤1+‖z‖^2),Real.rpow_two,inv_pow]
end J
section J
open FourierTransform
open scoped SchwartzMap Real ContDiff
lemma aZg {f g:ℂ->ℂ} (hf:Integrable f) (hg:Integrable g) :
  ∫ z,(𝓕⁻ f) z*g z = ∫ z,f z*(𝓕⁻ g) z:=by
 have hL:Continuous (fun p:ℂ × ℂ=>(-(innerₗ ℂ)) p.1 p.2):=
  continuous_inner.neg
 have he:(-(innerₗ ℂ)).flip= -(innerₗ ℂ):=by
  ext x y
  exact congrArg Neg.neg (real_inner_comm x y)
 have ht:=VectorFourier.integral_fourierIntegral_smul_eq_flip
  (L:=-(innerₗ ℂ)) Real.continuous_fourierChar hL hf hg
 rw [he] at ht
 exact ht
lemma aZS (f:Lp ℂ 2 (volume:Measure ℂ))
  (hf:Integrable (f:ℂ->ℂ)) (g:SchwartzMap ℂ ℂ) :
  ∫ z,g z*(𝓕⁻ f:Lp ℂ 2 (volume:Measure ℂ)) z =
   ∫ z,g z*(𝓕⁻ (f:ℂ->ℂ)) z:=by
 have ht:=congrArg (fun u:TemperedDistribution ℂ ℂ=>u g)
  (Lp.fourierInv_toTemperedDistribution_eq f)
 simp only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
  smul_eq_mul] at ht
 have hp:=aZg hf g.integrable
 calc
  _ = ∫ z,(𝓕⁻ g) z*f z:=ht.symm
  _ = ∫ z,f z*(𝓕⁻ (g:ℂ->ℂ)) z:=by
   congr 1;funext z;rw [mul_comm,SchwartzMap.fourierInv_coe]
  _ = ∫ z,(𝓕⁻ (f:ℂ->ℂ)) z*g z:=hp.symm
  _=_:=by congr 1;funext z;exact mul_comm _ _
lemma aZR (f:Lp ℂ 2 (volume:Measure ℂ))
  (hf:Integrable (f:ℂ->ℂ)) (g:ℂ->ℝ)
  (hgd:ContDiff ℝ ∞ g) (hgs:HasCompactSupport g) :
  ∫ z,g z • (𝓕⁻ f:Lp ℂ 2 (volume:Measure ℂ)) z =
   ∫ z,g z • (𝓕⁻ (f:ℂ->ℂ)) z:=by
 have aPF:HasCompactSupport (fun z=>(g z:ℂ)):=HasCompactSupport.comp_left (g:=Complex.ofReal) hgs Complex.ofReal_zero
 have aPk:ContDiff ℝ ∞ (fun z=>(g z:ℂ)):=Complex.ofRealCLM.contDiff.comp hgd
 let sg:SchwartzMap ℂ ℂ:=aPF.toSchwartzMap aPk
 have ht:=aZS f hf sg
 change (∫ z,(g z:ℂ)*(𝓕⁻ f:Lp ℂ 2 (volume:Measure ℂ)) z) =
  (∫ z,(g z:ℂ)*(𝓕⁻ (f:ℂ->ℂ)) z) at ht
 simpa only [Complex.real_smul] using ht
lemma aw8 {f:ℂ->ℂ} (hf:Integrable f) :
  Continuous (𝓕⁻ f):=
 VectorFourier.fourierIntegral_continuous (L:=-(innerₗ ℂ))
  Real.continuous_fourierChar continuous_inner.neg hf
lemma aZQ (f:Lp ℂ 2 (volume:Measure ℂ))
  (hf:Integrable (f:ℂ->ℂ)) :
  (𝓕⁻ f:Lp ℂ 2 (volume:Measure ℂ))=ᵐ[volume] 𝓕⁻ (f:ℂ->ℂ):=by
 have mJ:LocallyIntegrable (𝓕⁻ f:Lp ℂ 2 (volume:Measure ℂ)) volume:=
  (Lp.memLp (𝓕⁻ f)).locallyIntegrable (by norm_num)
 exact ae_eq_of_integral_contDiff_smul_eq mJ
  (aw8 hf).locallyIntegrable (aZR f hf)
end J
section J
open FourierTransform
open scoped SchwartzMap Real ContDiff RealInnerProductSpace
lemma aIn (f:ℂ->ℂ) (z v:ℂ) :
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 VectorFourier.fourierSMulRight (-(innerSL ℝ:ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) f z v =
  fJ v z*f z:=by
 intro fJ
 change -(2*(Real.pi:ℂ)*Complex.I) • (-inner ℝ z v) • f z=fJ v z*f z
 simp only [Complex.real_smul,smul_eq_mul,fJ]
 push_cast
 rw [real_inner_comm z v]
 ring
end J
section J
open FourierTransform Metric
open scoped SchwartzMap Real ContDiff
lemma alb :
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 Measurable kF:=by
 intro kF
 unfold kF
 fun_prop
lemma alR (z:ℂ) :
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 ‖kF z‖ = Real.pi⁻¹*‖z‖⁻¹:=by
 intro kF
 simp [kF,abs_of_pos Real.pi_pos,mul_comm]
lemma ato {z:ℂ} (hz:z∉ball (0:ℂ) 1) :
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 ‖kF z‖ ≤ Real.pi⁻¹:=by
 intro kF
 have alR: ∀ (z:ℂ),‖kF z‖ = Real.pi⁻¹*‖z‖⁻¹:=@alR
 have hz':1 ≤ ‖z‖:=by simpa only [mem_ball_zero_iff,not_lt] using hz
 rw [alR]
 exact mul_le_of_le_one_right (inv_pos.mpr Real.pi_pos).le (inv_le_one_of_one_le₀ hz')
set_option maxHeartbeats 480000 in
lemma J7 (f:SchwartzMap ℂ ℂ) (n:ℕ) :
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 Integrable (fun z => ‖z‖^n*‖kF z*f z‖) volume:=by
 intro kF
 let F:ℂ->ℝ:=fun z => ‖z‖^n*‖kF z*f z‖
 have hm:AEStronglyMeasurable F volume:=
  (continuous_norm.pow n).aestronglyMeasurable.mul
   (alb.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable).norm
 have hi:IntegrableOn F (ball (0:ℂ) 1) volume:=by
  apply integrableOn_ball_of_norm_le_rpow (by norm_num:1≤Module.finrank ℝ ℂ)
   (α:=1) (C:=Real.pi⁻¹*SchwartzMap.seminorm ℝ 0 0 f) (by norm_num) _ hm
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hz': ‖z‖ ≤ 1:=(mem_ball_zero_iff.mp hz).le
  have hn: ‖z‖^n≤1:=pow_le_one₀ (norm_nonneg _) hz'
  change ‖‖z‖^n*‖kF z*f z‖‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul,alR]
  rw [Real.rpow_neg_one]
  calc
   ‖z‖^n*(Real.pi⁻¹*‖z‖⁻¹*‖f z‖)≤1*(Real.pi⁻¹*‖z‖⁻¹*SchwartzMap.seminorm ℝ 0 0 f):=by
    gcongr
    exact f.norm_le_seminorm ℝ z
   _=_:=by ring
 have ho:IntegrableOn F (ball (0:ℂ) 1)ᶜ volume:=by
  apply ((f.integrable_pow_mul volume n).const_mul Real.pi⁻¹).integrableOn.mono' hm.restrict
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  change ‖‖z‖^n*‖kF z*f z‖‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul]
  calc
   ‖z‖^n*(‖kF z‖*‖f z‖) ≤ ‖z‖^n*(Real.pi⁻¹*‖f z‖):=by
    gcongr
    exact ato hz
   _=_:=by ring
 have hh:=hi.union ho
 simpa only [union_compl_self,integrableOn_univ] using hh
lemma aaW (f:SchwartzMap ℂ ℂ) :
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 Integrable (fun z=>kF z*f z) volume:=by
 intro kF
 apply integrable_norm_iff (alb.aestronglyMeasurable.mul
  f.continuous.aestronglyMeasurable) |>.mp
 simpa using J7 f 0
lemma E9 (f:SchwartzMap ℂ ℂ) :
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 let nK (f:SchwartzMap ℂ ℂ):ℂ->ℂ:=
  𝓕⁻ (fun z=>kF z*(𝓕 f) z)
 ContDiff ℝ ∞ (nK f):=by
 intro kF nK
 have hc:ContDiff ℝ ∞ (𝓕 (fun z=>kF z*(𝓕 f) z)):=
  Real.contDiff_fourier (fun n _=>J7 (𝓕 f) n)
 have he:nK f=(fun z=>(𝓕 (fun w=>kF w*(𝓕 f) w)) (-z)):=by
  funext z
  exact Real.fourierInv_eq_fourier_neg _ _
 rw [he]
 exact hc.comp contDiff_neg
lemma aaV (f:SchwartzMap ℂ ℂ) :
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 let nK (f:SchwartzMap ℂ ℂ):ℂ->ℂ:=
  𝓕⁻ (fun z=>kF z*(𝓕 f) z)
 Tendsto (nK f) (cocompact ℂ) (𝓝 0):=by
 intro kF nK
 have ht:Tendsto (𝓕 (fun z=>kF z*(𝓕 f) z)) (cocompact ℂ) (𝓝 0):=
  tendsto_integral_exp_inner_smul_cocompact _
 have he:nK f=(fun z=>(𝓕 (fun w=>kF w*(𝓕 f) w)) (-z)):=by
  funext z
  exact Real.fourierInv_eq_fourier_neg _ _
 rw [he]
 exact ht.comp (Homeomorph.neg ℂ).toCocompactMap.cocompact_tendsto'
end J
section J
open FourierTransform Metric
open scoped SchwartzMap Real ContDiff RealInnerProductSpace
lemma ajq (f:ℂ->ℂ) (hf:Integrable f volume) (hm:Integrable (fun z => ‖z‖*‖f z‖) volume) (x v:ℂ) :
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 fderiv ℝ (𝓕⁻ f) x v=𝓕⁻ (fun z=>fJ v z*f z) x:=by
 intro fJ
 let L:=-(innerSL ℝ:ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
 have hi:Integrable (VectorFourier.fourierSMulRight L f) volume:=by
  apply (hm.const_mul (2*Real.pi*‖L‖)).mono' hf.1.fourierSMulRight
  filter_upwards with z
  simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le L f z
 have hd:=VectorFourier.hasFDerivAt_fourierIntegral L hf hm x
 change HasFDerivAt (𝓕⁻ f) _ x at hd
 rw [hd.fderiv,Real.fourierIntegral_continuousLinearMap_apply' hi]
 have he:(fun z=>VectorFourier.fourierSMulRight L f z v)=
   (fun z=>fJ v z*f z):=funext (fun z=>aIn f z v)
 rw [he]
 rfl
end J
section J
open FourierTransform Metric
open scoped SchwartzMap Real ContDiff RealInnerProductSpace Classical
lemma atp {z:ℂ} (hz:z≠0) :
 let nJ (z:ℂ):ℂ:=if z=0 then 1 else star z/z
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 fJ 1 z*kF z=1+nJ z:=by
 intro nJ fJ kF
 have hpi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have hI:Complex.I≠0:=Complex.I_ne_zero
 have hx:inner ℝ (1:ℂ) z=z.re:=by simp [real_inner_eq_re_inner,RCLike.inner_apply]
 unfold fJ;rw [hx];unfold kF;unfold nJ;rw [if_neg hz]
 field_simp
 simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.star_def] using (Complex.add_conj z).symm
lemma atq {z:ℂ} (hz:z≠0) :
 let nJ (z:ℂ):ℂ:=if z=0 then 1 else star z/z
 let fJ (v z:ℂ):ℂ:=2*Real.pi*Complex.I*(inner ℝ v z:ℝ)
 let kF (z:ℂ):ℂ:=(Real.pi*Complex.I*z)⁻¹
 fJ Complex.I z*kF z=Complex.I*(nJ z-1):=by
 intro nJ fJ kF
 have hpi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have hI:Complex.I≠0:=Complex.I_ne_zero
 have hy:inner ℝ Complex.I z=z.im:=by simp [real_inner_eq_re_inner,RCLike.inner_apply]
 unfold fJ;rw [hy];unfold kF;unfold nJ;rw [if_neg hz]
 field_simp
 have hz':=Complex.sub_conj z
 apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
 ring
lemma aiZ (f:SchwartzMap ℂ ℂ) :
 let nJ (z:ℂ):ℂ:=if z=0 then 1 else star z/z
 Integrable (fun z=>nJ z*(𝓕 f) z) volume:=by
 intro nJ
 have XD (z:ℂ): ‖nJ z‖=1:=XD (z:=z)
 apply ((𝓕 f).integrable (μ:=volume)).norm.mono'
  (Xl.aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable)
 filter_upwards with z
 change ‖nJ z*(𝓕 f) z‖ ≤ ‖(𝓕 f) z‖
 rw [norm_mul,XD,one_mul]
end J
section J
open FourierTransform Metric
open scoped SchwartzMap Real ContDiff RealInnerProductSpace
lemma ajn {f g:ℂ->ℂ} (hf:Integrable f volume)
  (hg:Integrable g volume) (x:ℂ) :
  𝓕⁻ (fun z=>f z+g z) x=𝓕⁻ f x+𝓕⁻ g x:=by
 exact congrFun (VectorFourier.fourierIntegral_add (e:=Real.fourierChar)
  (L:= -innerₗ ℂ) Real.continuous_fourierChar (by exact continuous_inner.neg) hf hg) x
lemma ajo (f:ℂ->ℂ) (a x:ℂ) :
  𝓕⁻ (fun z=>a*f z) x=a*𝓕⁻ f x:=by
 exact congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
  (-innerₗ ℂ) f a) x
lemma aZJ {f g:ℂ->ℂ} (hf:Integrable f volume)
  (hg:Integrable g volume) (x:ℂ) :
  𝓕⁻ (fun z=>f z-g z) x=𝓕⁻ f x-𝓕⁻ g x:=by
 have he:(fun z=>f z-g z)=(fun z=>f z+(-1)*g z):=by ext z;ring
 rw [he,ajn hf (hg.const_mul (-1)),ajo]
 ring
end J
section J
open FourierTransform Metric
open scoped SchwartzMap Real ContDiff
lemma bcc (D:ℂ →L[ℝ] ℂ) (v:ℂ) :
  D v=(v.re:ℂ)*D 1+(v.im:ℂ)*D Complex.I:=by
 have hv:v=v.re • (1:ℂ)+v.im • Complex.I:=by
  apply Complex.ext <;> simp
 conv_lhs=>rw [hv,map_add,map_smul,map_smul]
 simp only [Complex.real_smul]
lemma Rj (f:ℂ->ℂ) (z v:ℂ) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 fderiv ℝ f z v=eD f z*v+fN f z*star v:=by
 intro eD fN
 rw [bcc]
 unfold eD fN
 have hv:=Complex.re_add_im v
 conv_rhs=>rw [← hv]
 simp only [map_add,map_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
 ring_nf
 simp [Complex.I_sq]
lemma ayA {f:ℂ->ℂ} {z:ℂ} (hf:DifferentiableAt ℝ f z) :
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 ∀ (h0:fN f z=0),DifferentiableAt ℂ f z:=by
 intro fN h0
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let A:ℂ →L[ℂ] ℂ:=(eD f z) • ContinuousLinearMap.id ℂ ℂ
 have Rj: ∀ (f:ℂ->ℂ) (z v:ℂ),fderiv ℝ f z v=eD f z*v+fN f z*star v:=@Rj
 apply (hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt (f':=A) ?_).differentiableAt
 ext v
 change eD f z*v=fderiv ℝ f z v
 rw [Rj,h0,zero_mul,add_zero]
lemma a7v (a z:ℂ) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 eD (fun _:ℂ=>a) z=0∧fN (fun _:ℂ=>a) z=0:=by
 intro eD fN
 simp [eD,fN]
lemma aml (z:ℂ) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 eD (fun w:ℂ=>w) z=1 ∧
  fN (fun w:ℂ=>w) z=0:=by
 intro eD fN
 simp [eD,fN]
lemma a7u {f g:ℂ->ℂ} {z:ℂ} (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 eD (fun w=>f w+g w) z=eD f z+eD g z ∧
  fN (fun w=>f w+g w) z=fN f z+fN g z:=by
 intro eD fN
 unfold eD fN
 have hd:HasFDerivAt (fun w=>f w+g w) (fderiv ℝ f z+fderiv ℝ g z) z:=
  hf.hasFDerivAt.add hg.hasFDerivAt
 rw [hd.fderiv]
 simp only [add_apply]
 constructor <;> ring
lemma amm {f g:ℂ->ℂ} {z:ℂ} (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 eD (fun w=>f w-g w) z=eD f z-eD g z ∧
  fN (fun w=>f w-g w) z=fN f z-fN g z:=by
 intro eD fN
 unfold eD fN
 have hd:HasFDerivAt (fun w=>f w-g w) (fderiv ℝ f z-fderiv ℝ g z) z:=
  hf.hasFDerivAt.sub hg.hasFDerivAt
 rw [hd.fderiv]
 simp only [sub_apply]
 constructor <;> ring
lemma a7w {f g:ℂ->ℂ} {z:ℂ} (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 eD (fun w=>f w*g w) z=eD f z*g z+f z*eD g z ∧
  fN (fun w=>f w*g w) z=fN f z*g z+f z*fN g z:=by
 intro eD fN
 unfold eD fN
 rw [show fderiv ℝ (fun w=>f w*g w) z =
  f z • fderiv ℝ g z+g z • fderiv ℝ f z from (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
 simp only [add_apply,smul_apply,smul_eq_mul]
 constructor <;> ring
lemma amk {f:ℂ->ℂ} {z:ℂ} (hf:DifferentiableAt ℝ f z) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 eD (fun w=>Complex.exp (f w)) z=Complex.exp (f z)*eD f z ∧
  fN (fun w=>Complex.exp (f w)) z=Complex.exp (f z)*fN f z:=by
 intro eD fN
 simp only [eD,fN,hf.hasFDerivAt.cexp.fderiv,
  smul_apply,smul_eq_mul]
 constructor <;> ring
lemma awF {f:ℂ->ℂ} (hf:ContDiff ℝ ∞ f) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 ContDiff ℝ ∞ (eD f)∧ContDiff ℝ ∞ (fN f):=by
 intro eD fN
 have hd:ContDiff ℝ ∞ (fderiv ℝ f):=hf.fderiv_right (by simp)
 have hx:ContDiff ℝ ∞ (fun z=>fderiv ℝ f z 1):=hd.clm_apply contDiff_const
 have hy:ContDiff ℝ ∞ (fun z=>fderiv ℝ f z Complex.I):=hd.clm_apply contDiff_const
 exact ⟨(hx.sub (contDiff_const.mul hy)).div_const 2,
  (hx.add (contDiff_const.mul hy)).div_const 2⟩
set_option maxHeartbeats 480000 in
lemma bjG {f:ℂ->ℂ} (hf:ContDiff ℝ ∞ f) (z:ℂ) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 fN (eD f) z=eD (fN f) z:=by
 intro eD fN
 have hd:Differentiable ℝ (fderiv ℝ f):=
  (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
 let Dx:ℂ->ℂ:=fun w=>fderiv ℝ f w 1
 let Dy:ℂ->ℂ:=fun w=>fderiv ℝ f w Complex.I
 have hx:DifferentiableAt ℝ Dx z:=(hd z).clm_apply (differentiableAt_const _)
 have hy:DifferentiableAt ℝ Dy z:=(hd z).clm_apply (differentiableAt_const _)
 have he (v w:ℂ):fderiv ℝ (fun u=>fderiv ℝ f u v) z w =
   fderiv ℝ (fderiv ℝ f) z w v:=by
  rw [fderiv_clm_apply (hd z) (differentiableAt_const _)]
  simp
 have hxy:fderiv ℝ Dx z Complex.I=fderiv ℝ Dy z 1:=by
  rw [he,he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField];exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)) _ _
 have hpx:fderiv ℝ (eD f) z =
   (2:ℂ)⁻¹ • (fderiv ℝ Dx z-Complex.I • fderiv ℝ Dy z):=by
  have heq:eD f=(fun w=>(2:ℂ)⁻¹*(Dx w-Complex.I*Dy w)):=by
   ext w;dsimp [eD,Dx,Dy];ring
  rw [heq]
  exact ((hx.hasFDerivAt.sub (hy.hasFDerivAt.const_mul Complex.I)).const_mul (2:ℂ)⁻¹).fderiv
 have hpy:fderiv ℝ (fN f) z =
   (2:ℂ)⁻¹ • (fderiv ℝ Dx z+Complex.I • fderiv ℝ Dy z):=by
  have heq:fN f=(fun w=>(2:ℂ)⁻¹*(Dx w+Complex.I*Dy w)):=by
   ext w;dsimp [fN,Dx,Dy];ring
  rw [heq]
  exact ((hx.hasFDerivAt.add (hy.hasFDerivAt.const_mul Complex.I)).const_mul (2:ℂ)⁻¹).fderiv
 change (fderiv ℝ (eD f) z 1+Complex.I*fderiv ℝ (eD f) z Complex.I)/2 =
  (fderiv ℝ (fN f) z 1-Complex.I*fderiv ℝ (fN f) z Complex.I)/2
 rw [hpx,hpy]
 simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
 rw [hxy]
 ring
lemma a2v {f:ℂ->ℂ} (hf:Differentiable ℝ f) :
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 ∀ (f8: ∀ z,fN f z=0) {c:ℂ} (ht:Tendsto f (cocompact ℂ) (𝓝 c)),∀ z,f z=c:=by
 intro fN f8 c ht
 have hc:Differentiable ℂ f:=fun z=>ayA (hf z) (f8 z)
 exact fun z=>hc.apply_eq_of_tendsto_cocompact z ht
lemma af7 {f:ℂ->ℂ} (hf:HasCompactSupport f) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 HasCompactSupport (eD f):=by
 intro eD
 apply hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))
 intro z hz
 by_contra hn
 have hd:=fderiv_of_notMem_tsupport (𝕜:=ℝ) hn
 exact hz (by simp [eD,hd])
lemma Pz {F:ℂ->ℂ} {z μ:ℂ} (hμ: ‖μ‖ < 1) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 ∀ (he:fN F z=μ*eD F z) (hn:eD F z≠0),Function.Injective (fderiv ℝ F z):=by
 intro eD fN he hn
 have Rj: ∀ (f:ℂ->ℂ) (z v:ℂ),fderiv ℝ f z v=eD f z*v+fN f z*star v:=@Rj
 apply (fderiv ℝ F z).toLinearMap.ker_eq_bot.mp
 apply LinearMap.ker_eq_bot'.mpr
 intro v hv
 change fderiv ℝ F z v=0 at hv
 rw [Rj,he] at hv
 have hv':v+μ*star v=0:=by
  apply (mul_eq_zero.mp (show eD F z*(v+μ*star v)=0 by linear_combination hv)).resolve_left hn
 have bu: ‖v‖ ≤ ‖μ‖*‖v‖:=by
  have heq:v= -(μ*star v):=eq_neg_iff_add_eq_zero.mpr hv'
  nth_rw 1 [heq]
  simp
 have hz: ‖v‖=0:=by nlinarith [norm_nonneg v]
 exact norm_eq_zero.mp hz
lemma a2H {F:ℂ->ℂ} (hf:ContDiff ℝ ∞ F) (μ:ℂ->ℂ) (hb: ∀ z,‖μ z‖ < 1) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 ∀ (he: ∀ z,fN F z=μ z*eD F z) (hn: ∀ z,eD F z≠0),IsLocalHomeomorphOn F univ:=by
 intro eD fN he hn
 intro z _
 have hi:=Pz (hb z) (he z) (hn z)
 let A:ℂ ≃L[ℝ] ℂ:=ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
  (LinearMap.ker_eq_bot.mpr hi)
  (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
 have hd:HasFDerivAt F (A:ℂ →L[ℝ] ℂ) z:=
  (hf.differentiable (by simp) z).hasFDerivAt
 exact ⟨hf.contDiffAt.toOpenPartialHomeomorph F hd (by simp),
  hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),rfl⟩
lemma a06 {F:ℂ->ℂ} (hc:Continuous F)
  (ht:Tendsto (fun z=>F z-z) (cocompact ℂ) (𝓝 0)):IsProperMap F:=by
 apply isProperMap_iff_tendsto_cocompact.mpr
 refine ⟨hc,?_⟩
 apply (show Tendsto (fun z => ‖F z‖) (cocompact ℂ) atTop →
  Tendsto F (cocompact ℂ) (cocompact ℂ) from fun h=>by
   simpa only [← cobounded_eq_cocompact] using tendsto_norm_atTop_iff_cobounded.mp h)
 have he: ∀ᶠ z in cocompact ℂ,‖F z-z‖ ≤ 1:=
  (ht.norm.eventually (eventually_le_nhds (by norm_num: ‖(0:ℂ)‖ < 1)))
 have hn:Tendsto (fun z:ℂ => ‖z‖-1) (cocompact ℂ) atTop:=by
  simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (cocompact ℂ) (-1)
   (tendsto_norm_cocompact_atTop (E:=ℂ))
 apply tendsto_atTop_mono' _ ?_ hn
 filter_upwards [he] with z hz
 have h:=norm_sub_le (F z) (F z-z)
 have hh:F z-(F z-z)=z:=by ring
 rw [hh] at h
 linarith
lemma aIY {F:ℂ->ℂ} (hp:IsProperMap F)
  (hl:IsLocalHomeomorphOn F univ): ∃ e:ℂ ≃ₜ ℂ,(e:ℂ->ℂ)=F:=by
 have eE:IsCoveringMap F:=by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  ·intro z _
   apply (hp.isCompact_preimage isCompact_singleton).finite
   apply IsDiscrete.of_openPartialHomeomorph F subset_rfl
   intro x hx
   obtain ⟨e,he,hFe⟩:=hl x (mem_univ _)
   exact ⟨e,he,hFe.symm⟩
  ·simpa only [preimage_univ] using hl
 obtain ⟨g,⟨hg0,hg⟩,bkA⟩:=eE.existsUnique_continuousMap_lifts
  (ContinuousMap.id ℂ) (F 0) 0 rfl
 have cS:Function.RightInverse g F:=fun x=>congrFun hg x
 have cr:Function.LeftInverse g F:=by
  have he:F∘(g∘F)=F∘id:=by ext x;exact cS (F x)
  have hh:=eE.eq_of_comp_eq (g.continuous.comp hp.continuous) continuous_id he 0 hg0
  exact fun x=>congrFun hh x
 exact ⟨{
   toFun:=F
   invFun:=g
   left_inv:=cr
   right_inv:=cS
   continuous_toFun:=hp.continuous
   continuous_invFun:=g.continuous},rfl⟩
lemma awG (F:ℂ ≃ₜ ℂ) (hf:ContDiff ℝ ∞ (F:ℂ->ℂ)) (μ:ℂ->ℂ) (hb: ∀ z,‖μ z‖ < 1) :
 let eD (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
 let fN (f:ℂ->ℂ) (z:ℂ):ℂ:=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
 ∀ (he: ∀ z,fN F z=μ z*eD F z) (hn: ∀ z,eD F z≠0),ContDiff ℝ ∞ (F.symm:ℂ->ℂ):=by
 intro eD fN he hn
 let A (z:ℂ):ℂ ≃L[ℝ] ℂ:=ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
  (LinearMap.ker_eq_bot.mpr (Pz (hb z) (he z) (hn z)))
  (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
   (Pz (hb z) (he z) (hn z))))
 exact F.contDiff_symm (f₀':=A) (fun z=>(hf.differentiable (by simp) z).hasFDerivAt) hf
end J
end CannonBeltrami
namespace S_arxiv_2603_15098
section J
open al
open scoped Matrix.Norms.Elementwise ContDiff NNReal
lemma Jo (F:ℂ ≃ₜ ℂ) (z:ℂ) :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 c3 F.onePointCongr (z:Sphere)=F:=by
 intro c3
 funext w
 simp [c3,Homeomorph.onePointCongr_apply,chart,chartSymm,finiteCoord]
end J
section J
open scoped OnePoint
lemma Pp (a b:ℂ) (ha:a≠0) (p:Sphere) :
 let affineHomeomorph (a b:ℂ) (ha:a≠0):ℂ ≃ₜ ℂ:={
  toFun z:=a*z+b
  invFun z:=(z - b)/a
  left_inv z:=by dsimp;field_simp;ring
  right_inv z:=by dsimp;field_simp;ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
 let iF (a b:ℂ) (ha:a≠0):Sphere ≃ₜ Sphere:=
  (affineHomeomorph a b ha).onePointCongr
 let BJ (a b:ℂ) (ha:a≠0):Mobius:=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a,b;0,1] (by simpa using ha)
 iF a b ha p=BJ a b ha • p:=by
 intro affineHomeomorph iF BJ
 cases p using OnePoint.rec with
 | infty=> simp [iF,OnePoint.smul_infty_eq_ite,BJ]
 | coe z=> simp [iF,affineHomeomorph,OnePoint.smul_some_eq_ite,BJ]
lemma a09 {K:Set Sphere} (hK:IsRoundClosedDisk K)
  (M:Mobius):IsRoundClosedDisk ((fun p:Sphere=>M • p) '' K):=by
 obtain ⟨N,rfl⟩:=hK
 refine ⟨M*N,?_⟩
 rw [Set.image_image]
 congr 1
 funext p
 exact (mul_smul M N p).symm
lemma ajr
  {U:Set Sphere} (hU:IsCircleDomain U) (M:Mobius) (e:Sphere ≃ₜ Sphere)
  (he: ∀ p,e p=M • p):IsCircleDomain (e '' U):=by
 refine ⟨e.isOpenMap _ hU.1,hU.2.1.image e e.continuous.continuousOn,?_⟩
 intro p hp
 have f0:e.symm p∈Uᶜ:=by
  intro hx
  exact hp ⟨e.symm p,hx,e.apply_symm_apply p⟩
 have ij:e '' connectedComponentIn Uᶜ (e.symm p) =
   connectedComponentIn (e '' U)ᶜ p:=by
  rw [e.image_connectedComponentIn f0,e.image_compl,e.apply_symm_apply]
 rcases hU.2.2 (e.symm p) f0 with ⟨q,hq⟩ | aSJ
 ·left
  refine ⟨e q,?_⟩
  rw [← ij,hq,image_singleton]
 ·right
  rw [← ij]
  have aOv:(e:Sphere->Sphere)=fun x=>M • x:=funext he
  simpa only [aOv] using a09 aSJ M
lemma anm (p:Sphere) :
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let affineHomeomorph (a b:ℂ) (ha:a≠0):ℂ ≃ₜ ℂ:={
  toFun z:=a*z+b
  invFun z:=(z - b)/a
  left_inv z:=by dsimp;field_simp;ring
  right_inv z:=by dsimp;field_simp;ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
 let iF (a b:ℂ) (ha:a≠0):Sphere ≃ₜ Sphere:=
  (affineHomeomorph a b ha).onePointCongr
 let nZ (p:Sphere):Sphere ≃ₜ Sphere:=
  p.elim (Homeomorph.refl _) (fun z =>
   (iF 1 (-z) one_ne_zero).trans inversion)
 nZ p p=OnePoint.infty:=by
 intro inversion affineHomeomorph iF nZ
 cases p using OnePoint.rec with
 | infty=>rfl
 | coe z =>
  change OMA.S_arxiv_2603_15098.sphereInv (iF 1 (-z) one_ne_zero (z:Sphere))=OnePoint.infty
  have heq:iF 1 (-z) one_ne_zero (z:Sphere)=((0:ℂ):Sphere):=by
   simp [iF,affineHomeomorph]
  rw [heq]
  exact CannonMobius.inv_zero
@[simp] lemma fP (z:ℂ):finiteCoord (z:Sphere)=z:=rfl
lemma FA (z:ℂ):finiteCoord (sphereInv (z:Sphere))=z⁻¹:=by
 change OMA.S_arxiv_2603_15098.finiteCoord (OMA.S_arxiv_2603_15098.sphereInv (z:Sphere))=z⁻¹
 exact CannonMobius.axz z
@[simp] lemma Kd (p:ℂ) (q:Sphere) :
  chart (p:Sphere) q=finiteCoord q:=by
 simp [chart]
@[simp] lemma sE (p:ℂ):chart (p:Sphere) (p:Sphere)=p:=by
 simp [finiteCoord]
@[simp] lemma ER (q:Sphere) :
 chart OnePoint.infty q=finiteCoord (sphereInv q):=by simp [chart]
@[simp] lemma bgb:sphereInv OnePoint.infty=((0:ℂ):Sphere):=rfl
@[simp] lemma apl:sphereInv ((0:ℂ):Sphere)=OnePoint.infty:=by
 simp [sphereInv]
@[simp] lemma xe:chart OnePoint.infty OnePoint.infty=0:=by
 simp [finiteCoord]
@[simp] lemma vf (p z:ℂ):chartSymm (p:Sphere) z=(z:Sphere):=by
 simp [chartSymm]
lemma JT (a b:ℂ) (ha:a≠0) (z:ℂ) :
 let affineHomeomorph (a b:ℂ) (ha:a≠0):ℂ ≃ₜ ℂ:={
  toFun z:=a*z+b
  invFun z:=(z - b)/a
  left_inv z:=by dsimp;field_simp;ring
  right_inv z:=by dsimp;field_simp;ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
 let iF (a b:ℂ) (ha:a≠0):Sphere ≃ₜ Sphere:=
  (affineHomeomorph a b ha).onePointCongr
 iF a b ha (z:Sphere)=((a*z+b:ℂ):Sphere):=by
 intro affineHomeomorph iF
 exact rfl
lemma arU (a b:ℂ) (ha:a≠0) :
 let affineHomeomorph (a b:ℂ) (ha:a≠0):ℂ ≃ₜ ℂ:={
  toFun z:=a*z+b
  invFun z:=(z - b)/a
  left_inv z:=by dsimp;field_simp;ring
  right_inv z:=by dsimp;field_simp;ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
 let iF (a b:ℂ) (ha:a≠0):Sphere ≃ₜ Sphere:=
  (affineHomeomorph a b ha).onePointCongr
 iF a b ha OnePoint.infty=OnePoint.infty:=by
 intro affineHomeomorph iF
 exact rfl
lemma arW (a b:ℂ) (ha:a≠0) (z:ℂ) :
 let affineHomeomorph (a b:ℂ) (ha:a≠0):ℂ ≃ₜ ℂ:={
  toFun z:=a*z+b
  invFun z:=(z - b)/a
  left_inv z:=by dsimp;field_simp;ring
  right_inv z:=by dsimp;field_simp;ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
 let iF (a b:ℂ) (ha:a≠0):Sphere ≃ₜ Sphere:=
  (affineHomeomorph a b ha).onePointCongr
 chart OnePoint.infty (iF a b ha (chartSymm OnePoint.infty z))=z/(a+b*z):=by
 intro affineHomeomorph iF
 have JT: ∀ (a b:ℂ) (ha:a≠0) (z:ℂ),iF a b ha (z:Sphere)=((a*z+b:ℂ):Sphere):=@JT
 by_cases hz:z=0
 ·simp [hz,chart,chartSymm,sphereInv,iF,finiteCoord]
 ·have iJ:a*z⁻¹+b=(a+b*z)/z:=by field_simp <;> first | ring | assumption
  have hs:chartSymm OnePoint.infty z=((z⁻¹:ℂ):Sphere):=by
   simp [chartSymm,sphereInv,hz]
  rw [hs,JT a b ha]
  rw [ER,FA,iJ,inv_div]
set_option maxHeartbeats 480000 in
lemma H7 (a b:ℂ) (ha:a≠0) (p:Sphere) :
 let affineHomeomorph (a b:ℂ) (ha:a≠0):ℂ ≃ₜ ℂ:={
  toFun z:=a*z+b
  invFun z:=(z - b)/a
  left_inv z:=by dsimp;field_simp;ring
  right_inv z:=by dsimp;field_simp;ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
 let iF (a b:ℂ) (ha:a≠0):Sphere ≃ₜ Sphere:=
  (affineHomeomorph a b ha).onePointCongr
 IsConformalAt (iF a b ha) p:=by
 intro affineHomeomorph iF
 have JT: ∀ (a b:ℂ) (ha:a≠0) (z:ℂ),iF a b ha (z:Sphere)=((a*z+b:ℂ):Sphere):=@JT
 have arW: ∀ (a b:ℂ) (ha:a≠0) (z:ℂ),chart OnePoint.infty (iF a b ha (chartSymm OnePoint.infty z))=z/(a+b*z):=@arW
 refine ⟨(iF a b ha).continuous.continuousAt,?_⟩
 cases p using OnePoint.rec with
 | infty =>
  refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
  have hd:=(hasDerivAt_id (0:ℂ)).div
   ((hasDerivAt_const (0:ℂ) a).add ((hasDerivAt_id (0:ℂ)).const_mul b))
   (by simpa using ha)
  have heq:(fun z=>chart (iF a b ha OnePoint.infty)
    (iF a b ha (chartSymm OnePoint.infty z)))=fun z=>z/(a+b*z):=by
   funext z
   exact arW a b ha z
  rw [heq,xe]
  have vR:(1*(a+b*0) - 0*(0+b*1))/(a+b*0) ^ 2=a⁻¹:=by
   simp only [mul_zero,add_zero,zero_mul,sub_zero,one_mul]
   field_simp
  convert (postTransparency:=.instances) hd using 1
  ·rfl
  ·exact vR.symm
 | coe z =>
  refine ⟨a,ha,?_⟩
  simpa only [JT,Kd,vf,
   finiteCoord,OnePoint.elim_some,id_eq,mul_one] using
    ((hasDerivAt_id z).const_mul a).add_const b
end J
section J
open scoped ContDiff
lemma oX.comp {f g:Sphere->Sphere} {p:Sphere} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let oX (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧ContDiffAt ℝ (⊤: ℕ∞) (c3 f p) (chart p p)
 ∀ (hg:oX g (f p)) (hf:oX f p),oX (g∘f) p:=by
 intro c3 oX hg hf
 refine ⟨hg.1.comp hf.1,?_⟩
 have hx:c3 f p (chart p p)=chart (f p) (f p):=by
  simp only [c3,mA]
 have hd:=(hx.symm ▸ hg.2).comp (chart p p) hf.2
 have dZ:Tendsto (fun z=>f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)):=by
  have hfc:ContinuousAt f (chartSymm p (chart p p)):=by
   rw [mA]
   exact hf.1
  simpa only [Function.comp_def,mA] using
   (hfc.comp (zo p).continuousAt).tendsto
 apply hd.congr_of_eventuallyEq
 filter_upwards [dZ.eventually (Cg (f p))] with z hz
 change chart (g (f p)) (g (f (chartSymm p z))) =
  chart (g (f p)) (g (chartSymm (f p) (chart (f p) (f (chartSymm p z)))))
 rw [hz]
lemma EI
  {f:Sphere->Sphere} {U:Set Sphere} (hU:IsOpen U)
  (hf:IsConformalOn f U) {z:ℂ} (hz:(z:Sphere)∈U)
  (aH:f (z:Sphere)≠OnePoint.infty) :
  AnalyticAt ℂ (fun w:ℂ=>finiteCoord (f (w:Sphere))) z:=by
 apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
 have bw: ∀ᶠ w:ℂ in 𝓝 z,(w:Sphere)∈U:=
  OnePoint.continuous_coe.continuousAt.eventually (hU.mem_nhds hz)
 have bj: ∀ᶠ w:ℂ in 𝓝 z,f (w:Sphere)≠OnePoint.infty:=
  ((hf _ hz).1.comp OnePoint.continuous_coe.continuousAt).eventually
   (isOpen_compl_singleton.mem_nhds aH)
 filter_upwards [bw,bj] with w hw hfw
 obtain ⟨_,d,_,hd⟩:=hf _ hw
 have heq:(fun y=>chart (f (w:Sphere)) (f (chartSymm (w:Sphere) y))) =
   (fun y:ℂ=>finiteCoord (f (y:Sphere))):=by
  funext y
  simp only [chart,hfw,ite_false,vf]
 rw [heq,sE] at hd
 exact hd.differentiableAt
end J
section J
open scoped OnePoint
lemma arV (a b:ℂ) (ha:a≠0) :
 let affineHomeomorph (a b:ℂ) (ha:a≠0):ℂ ≃ₜ ℂ:={
  toFun z:=a*z+b
  invFun z:=(z - b)/a
  left_inv z:=by dsimp;field_simp;ring
  right_inv z:=by dsimp;field_simp;ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
 let iF (a b:ℂ) (ha:a≠0):Sphere ≃ₜ Sphere:=
  (affineHomeomorph a b ha).onePointCongr
 (iF a b ha).symm=iF a⁻¹ (-b/a) (inv_ne_zero ha):=by
 intro affineHomeomorph iF
 apply Homeomorph.ext
 intro p
 cases p using OnePoint.rec with
 | infty=>rfl
 | coe z =>
  change (((z - b)/a:ℂ):Sphere)=((a⁻¹*z + -b/a:ℂ):Sphere)
  congr 1
  ring
lemma ajD (a b:ℂ) (ha:a≠0) (p:Sphere) :
 let affineHomeomorph (a b:ℂ) (ha:a≠0):ℂ ≃ₜ ℂ:={
  toFun z:=a*z+b
  invFun z:=(z - b)/a
  left_inv z:=by dsimp;field_simp;ring
  right_inv z:=by dsimp;field_simp;ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop}
 let iF (a b:ℂ) (ha:a≠0):Sphere ≃ₜ Sphere:=
  (affineHomeomorph a b ha).onePointCongr
 IsConformalAt (iF a b ha).symm p:=by
 intro affineHomeomorph iF
 have arV: ∀ (a b:ℂ) (ha:a≠0),(iF a b ha).symm=iF a⁻¹ (-b/a) (inv_ne_zero ha):=@arV
 have H7: ∀ (a b:ℂ) (ha:a≠0) (p:Sphere),IsConformalAt (iF a b ha) p:=@H7
 rw [arV a b ha]
 exact H7 a⁻¹ _ (inv_ne_zero ha) p
end J
section J
open Asymptotics
lemma EH {u:ℂ->ℂ} (hu:AnalyticAt ℂ u 0) :
  AnalyticAt ℂ (dslope u 0) 0:=by
 obtain ⟨p,hp⟩:=hu
 exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
lemma bcS {u:ℂ->ℂ}
  (hu:AnalyticAt ℂ u 0) (hu0:u 0=0) (hdu:deriv u 0≠0) :
  ∃ (a b:ℂ) (R:ℂ->ℂ),a≠0∧AnalyticAt ℂ R 0 ∧
   ∀ z:ℂ,z≠0->a*(u z)⁻¹+b=z⁻¹+z*R z:=by
 let v:=dslope u 0
 have hv:AnalyticAt ℂ v 0:=EH hu
 have hv0:v 0≠0:=by simpa only [v,dslope_same] using hdu
 let q:ℂ->ℂ:=fun z=>(v z)⁻¹
 have hq:AnalyticAt ℂ q 0:=hv.inv hv0
 let r:=dslope q 0
 let t:=dslope r 0
 have ht:AnalyticAt ℂ t 0:=EH (EH hq)
 have Hg (z:ℂ):u z=z*v z:=by
  simpa only [sub_zero,smul_eq_mul,hu0] using (sub_smul_dslope u 0 z).symm
 have aR9 (z:ℂ):q z=q 0+z*r 0+z ^ 2*t z:=by
  have h1:z*r z=q z - q 0:=by
   simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope q 0 z
  have h2:z*t z=r z - r 0:=by
   simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope r 0 z
  calc
   q z=q 0+z*r z:=by linear_combination -h1
   _=q 0+z*r 0+z ^ 2*t z:=by linear_combination -z*h2
 refine ⟨v 0,-(v 0*r 0),fun z=>v 0*t z,hv0,analyticAt_const.mul ht,?_⟩
 intro z hz
 calc
  v 0*(u z)⁻¹ + -(v 0*r 0)=v 0*z⁻¹*q z - v 0*r 0:=by
   rw [Hg,mul_inv_rev]
   dsimp only [q]
   ring
  _=z⁻¹+z*(v 0*t z):=by
   rw [aR9]
   dsimp only [q]
   field_simp
   ring
lemma aHs (p:Sphere):finiteCoord (sphereInv p)=(finiteCoord p)⁻¹:=by
 cases p using OnePoint.rec with
 | infty=> simp [finiteCoord]
 | coe z=> simpa only [fP] using FA z
end J
lemma ab2 (a z:ℂ) :
  (a*z).re ^ 2+(a*z).im ^ 2 =
   (a.re ^ 2+a.im ^ 2)*(z.re ^ 2+z.im ^ 2):=by
 simp only [Complex.mul_re,Complex.mul_im]
 ring
lemma av1 (a z w:ℂ) :
  (a*z).re*(a*w).re+(a*z).im*(a*w).im =
   (a.re ^ 2+a.im ^ 2)*(z.re*w.re+z.im*w.im):=by
 simp only [Complex.mul_re,Complex.mul_im]
 ring
lemma av0 (a z w:ℂ) :
  (a*z).re*(a*w).im - (a*w).re*(a*z).im =
   (a.re ^ 2+a.im ^ 2)*(z.re*w.im - w.re*z.im):=by
 simp only [Complex.mul_re,Complex.mul_im]
 ring
lemma Ku {a:ℂ} (ha:a≠0):0<a.re ^ 2+a.im ^ 2:=by
 have hn:a.re ^ 2+a.im ^ 2≠0:=by
  intro h
  have hr:a.re=0:=by nlinarith [sq_nonneg a.im]
  have hi:a.im=0:=by nlinarith [sq_nonneg a.re]
  exact ha (Complex.ext hr hi)
 exact lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hn.symm
section J
open scoped Classical
set_option maxHeartbeats 480000 in
lemma fO.P1 {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {f h:Sphere->Sphere} {p:Sphere} :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 ∀ (hf:fO g f p) (hh:IsConformalAt h (f p)),fO g (h∘f) p:=by
 intro c3 lD fO hf hh
 obtain ⟨hfc,hd,scale,C3,hxx,hyy,hxy,iA⟩:=hf
 obtain ⟨hhc,a,ha,aMf⟩:=hh
 have hx:c3 f p (chart p p)=chart (f p) (f p):=by
  simp only [c3,mA]
 have had:HasFDerivAt (c3 h (f p))
   ((ContinuousLinearMap.smulRight (1:ℂ →L[ℂ] ℂ) a).restrictScalars ℝ)
   (c3 f p (chart p p)):=by
  rw [hx]
  exact aMf.hasFDerivAt.restrictScalars ℝ
 have hcomp:=had.comp (chart p p) hd.hasFDerivAt
 have dZ:Tendsto (fun z=>f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)):=by
  have Tp:ContinuousAt f (chartSymm p (chart p p)):=by
   rw [mA]
   exact hfc
  have hc:=Tp.comp (zo p).continuousAt
  simpa only [Function.comp_def,mA] using hc.tendsto
 have heq:c3 (h∘f) p=ᶠ[𝓝 (chart p p)]
   (c3 h (f p))∘c3 f p:=by
  filter_upwards [dZ.eventually (Cg (f p))] with z hz
  simp only [c3,Function.comp_apply]
  rw [hz]
 have agp:=hcomp.congr_of_eventuallyEq heq
 have j8 (z:ℂ):fderiv ℝ (c3 (h∘f) p) (chart p p) z =
   a*fderiv ℝ (c3 f p) (chart p p) z:=by
  rw [agp.fderiv]
  change fderiv ℝ (c3 f p) (chart p p) z*a =
   a*fderiv ℝ (c3 f p) (chart p p) z
  exact mul_comm _ _
 refine ⟨hhc.comp hfc,agp.differentiableAt,
  (a.re ^ 2+a.im ^ 2)*scale,mul_pos (Ku ha) C3,?_,?_,?_,?_⟩
 ·simp only [j8,ab2,hxx]
  ring
 ·simp only [j8,ab2,hyy]
  ring
 ·simp only [j8,av1,hxy]
  ring
 ·simp only [j8,av0]
  exact mul_pos (Ku ha) iA
end J
section J
open Metric
lemma Z1 (a b:ℝ) :
  ((↑):ℝ->AddCircle (1:ℝ)) '' Icc a b ⊆
   closedBall (((a+b)/2:ℝ):AddCircle (1:ℝ)) ((b - a)/2):=by
 rintro _ ⟨x,hx,rfl⟩
 rw [mem_closedBall,dist_eq_norm,← QuotientAddGroup.mk_sub]
 apply QuotientAddGroup.norm_mk_le_norm.trans
 rw [Real.norm_eq_abs,abs_le]
 constructor <;> linarith [hx.1,hx.2]
lemma O9 (a b:ℝ) :
  volume (((↑):ℝ->AddCircle (1:ℝ)) '' Icc a b) ≤
   ENNReal.ofReal (min 1 (b - a)):=by
 calc
  _≤volume (closedBall (((a+b)/2:ℝ):AddCircle (1:ℝ)) ((b - a)/2)):=
   measure_mono (Z1 a b)
  _=_:=by rw [AddCircle.volume_closedBall];congr 2;ring
lemma Kg {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) (x:X) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 {t:AddCircle (1:ℝ) | (x,t)∈bm G f} =
   ((↑):ℝ->AddCircle (1:ℝ)) ''
    {r:ℝ | (x,r)∈c0 (cx G f)}:=by
 intro cx c0 bm
 ext t
 constructor
 ·rintro ⟨⟨y,r⟩,hr,he⟩
  have hy:y=x:=congrArg Prod.fst he
  subst y
  exact ⟨r,hr,congrArg Prod.snd he⟩
 ·rintro ⟨r,hr,rfl⟩
  exact ⟨(x,r),hr,rfl⟩
lemma ZQ {X:Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ y∈G,|f y| ≤ M) {x:X} (hx:x∈closure G) {a:ℝ} (dE:Filter.limsup f (𝓝[G] x) - Filter.liminf f (𝓝[G] x)≤a) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 volume {t:AddCircle (1:ℝ) | (x,t)∈bm G f} ≤
   ENNReal.ofReal a:=by
 intro cx c0 bm
 rw [Kg,
  rd hM hx]
 exact (O9 _ _).trans
  (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans dE))
end J
namespace al
section J
open Metric
lemma ll (h a b:ℝ) :
  (a:AddCircle h)=(b:AddCircle h) ↔ ∃ k:ℤ,a=b+(k:ℝ)*h:=by
 rw [← AddCommGroup.modEq_iff_eq_mod_zmultiples,AddCommGroup.modEq_comm,
  AddCommGroup.modEq_iff_eq_add_zsmul]
 simp only [zsmul_eq_mul]
lemma aj7 (h a b:ℝ) :
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 wu h a b =
   ((↑):ℝ->AddCircle h) ⁻¹' (((↑):ℝ->AddCircle h) '' Icc a b):=by
 intro wu
 ext θ
 constructor
 ·rintro ⟨k,hk⟩
  refine ⟨θ+(k:ℝ)*h,hk,?_⟩
  exact (ll h _ _).mpr ⟨k,rfl⟩
 ·rintro ⟨x,hx,heq⟩
  obtain ⟨k,hk⟩:=(ll h x θ).mp heq
  exact ⟨k,hk ▸ hx⟩
lemma Nq {h:ℝ} (hh:0<h) (a b:ℝ) :
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 MeasurableSet (wu h a b):=by
 intro wu
 have aj7: ∀ (h a b:ℝ),wu h a b=((↑):ℝ->AddCircle h) ⁻¹' (((↑):ℝ->AddCircle h) '' Icc a b):=@aj7
 let:Fact (0<h):=⟨hh⟩
 rw [aj7]
 exact ((isCompact_Icc.image (AddCircle.continuous_mk' h)).isClosed.measurableSet).preimage
  (AddCircle.continuous_mk' h).measurable
lemma bjj {h:ℝ} [Fact (0<h)] (a b:ℝ) :
  volume (((↑):ℝ->AddCircle h) '' Icc a b) ≤
   ENNReal.ofReal (min h (b - a)):=by
 have aq:((↑):ℝ->AddCircle h) '' Icc a b ⊆
   closedBall (((a+b)/2:ℝ):AddCircle h) ((b - a)/2):=by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_closedBall,dist_eq_norm,← QuotientAddGroup.mk_sub]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hx.1,hx.2]
 calc
  _≤volume (closedBall (((a+b)/2:ℝ):AddCircle h) ((b - a)/2)):=
   measure_mono aq
  _=_:=by rw [AddCircle.volume_closedBall];congr 2;ring
lemma beC {h:ℝ} [Fact (0<h)] (a b:ℝ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 f3 h (wu h a b) =
   volume (((↑):ℝ->AddCircle h) '' Icc a b)/ENNReal.ofReal h:=by
 intro f3 wu
 have Oz: ∀ (h:ℝ),f3 h=(ENNReal.ofReal h)⁻¹ • volume.restrict (Icc 0 h):=@Oz
 have aj7: ∀ (h a b:ℝ),wu h a b=((↑):ℝ->AddCircle h) ⁻¹' (((↑):ℝ->AddCircle h) '' Icc a b):=@aj7
 have ft:MeasurableSet (((↑):ℝ->AddCircle h) '' Icc a b):=
  (isCompact_Icc.image (AddCircle.continuous_mk' h)).isClosed.measurableSet
 have Uk:=(AddCircle.measurePreserving_mk (T:=h) 0).measure_preimage
  ft.nullMeasurableSet
 change (volume.restrict (Ioc 0 (0+h)))
  (((↑):ℝ->AddCircle h) ⁻¹' (((↑):ℝ->AddCircle h) '' Icc a b))=_ at Uk
 rw [Oz,Measure.smul_apply,smul_eq_mul,
  ← restrict_Ioc_eq_restrict_Icc,aj7]
 rw [zero_add] at Uk
 rw [Uk,div_eq_mul_inv,mul_comm]
lemma aoT {h:ℝ} (hh:0<h) (a b:ℝ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 f3 h (wu h a b) ≤
   ENNReal.ofReal (min 1 ((b - a)/h)):=by
 intro f3 wu
 let:Fact (0<h):=⟨hh⟩
 rw [beC]
 calc
  _≤ENNReal.ofReal (min h (b - a))/ENNReal.ofReal h:=
   ENNReal.div_le_div_right (bjj a b) _
  _=ENNReal.ofReal (min h (b - a)/h):=(ENNReal.ofReal_div_of_pos hh).symm
  _=_:=by rw [← min_div_div_right hh.le,div_self hh.ne']
lemma ajy {h:ℝ} (hh:0<h) (θ:ℝ) :
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 IsClosed (lC h θ):=by
 intro lC
 let:Fact (0<h):=⟨hh⟩
 have heq:lC h θ =
   ((↑):ℝ->AddCircle h) ⁻¹' {(θ:AddCircle h)}:=by
  ext x
  simp only [lC,mem_range,mem_preimage,mem_singleton_iff,
   ll]
  constructor
  ·rintro ⟨k,rfl⟩
   exact ⟨k,by ring⟩
  ·rintro ⟨k,hk⟩
   exact ⟨k,by rw [hk];ring⟩
 rw [heq]
 exact isClosed_singleton.preimage (AddCircle.continuous_mk' h)
lemma aGE {h θ:ℝ} (hh:0<h) {E:Set ℝ} (hE:IsCompact E) :
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 ∀ (cv:Disjoint E (lC h θ)),∃ ρ:ℝ,0<ρ ∧ ∀ x∈E,∀ k:ℤ,ρ ≤ |x - (θ+h*k)|:=by
 intro lC cv
 have hne:(lC h θ).Nonempty:=⟨θ+h*(0:ℤ),⟨0,rfl⟩⟩
 obtain ⟨ρ,hρ,ff⟩:=hE.exists_forall_le'
  (continuous_infDist_pt (lC h θ)).continuousOn
  (fun x hx=>((ajy hh θ).notMem_iff_infDist_pos hne).mp
   (fun hxL=>Set.disjoint_left.mp cv hx hxL))
 refine ⟨ρ,hρ,fun x hx k=>(ff x hx).trans ?_⟩
 simpa only [Real.dist_eq] using
  infDist_le_dist_of_mem (x:=x) (show θ+h*k∈lC h θ from ⟨k,rfl⟩)
set_option maxHeartbeats 480000 in
lemma azX {X:Type} [TopologicalSpace X] {C:Set X} (hC:IsCompact C) (a1:IsPreconnected C) (u:X->ℝ) (hu:ContinuousOn u C) {h θ:ℝ} (hh:0<h) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 ∀ (cv:Disjoint (u '' C) (lC h θ)),∀ᶠ δ:ℝ in 𝓝[>] 0,
   (∀ x∈C,deriv (b9 h δ θ) (u x)=0) ∧
   ∀ x∈C,∀ y∈C,b9 h δ θ (u x)=b9 h δ θ (u y):=by
 intro kg b9 lC cv
 have xk: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ),ContDiff ℝ (⊤: ℕ∞) (b9 h δ θ):=@xk
 have ayu: ∀ {h δ θ x:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (dM: ∀ n:ℤ,δ ≤ |x - (θ+h*n)|),deriv (b9 h δ θ) x=0:=@ayu
 have aGE: ∀ {h θ:ℝ} (hh:0<h) {E:Set ℝ} (hE:IsCompact E) (cv:Disjoint E (lC h θ)),∃ ρ:ℝ,0<ρ ∧ ∀ x∈E,∀ k:ℤ,ρ ≤ |x - (θ+h*k)|:=@aGE
 obtain ⟨ρ,hρ,ff⟩:=aGE hh
  (hC.image_of_continuousOn hu) cv
 have aWv: ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ∧δ< min ρ (h/4):=by
  have hp: ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ:=self_mem_nhdsWithin
  exact hp.and
   ((eventually_lt_nhds (lt_min hρ (by positivity))).filter_mono nhdsWithin_le_nhds)
 filter_upwards [aWv] with δ hδ
 have c5:δ<h/4:=hδ.2.trans_le (min_le_right _ _)
 have hzero: ∀ z∈u '' C,deriv (b9 h δ θ) z=0:=by
  intro z hz
  apply ayu hh hδ.1 c5
  intro k
  exact (hδ.2.trans_le (min_le_left _ _)).le.trans (ff z hz k)
 refine ⟨fun x hx=>hzero (u x) ⟨x,hx,rfl⟩,?_⟩
 intro x hx y hy
 have gl:=(xk hh hδ.1 c5 θ).differentiable (by simp)
 have hbound:=Convex.norm_image_sub_le_of_norm_deriv_le (C:=0)
  (fun z (_:z∈u '' C)=>gl z)
  (fun z hz=>by simp only [hzero z hz,norm_zero,le_refl])
  (a1.image u hu).ordConnected.convex ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
 have heq:b9 h δ θ (u y) - b9 h δ θ (u x)=0:=by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [zero_mul] using hbound) (norm_nonneg _)
 exact (sub_eq_zero.mp heq).symm
lemma a0D
  {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C:Set E} (hc:IsCompact C) (a1:IsConnected C) {δ:ℝ} (hδ:0≤δ) :
  IsConnected (cthickening δ C):=by
 obtain ⟨x,hx⟩:=a1.nonempty
 have hp:IsPreconnected (⋃ z:C,C∪closedBall (z:E) δ):=by
  apply isPreconnected_iUnion
  ·exact ⟨x,mem_iInter.mpr (fun _=>Or.inl hx)⟩
  ·intro z
   exact a1.isPreconnected.union (z:E) z.property (mem_closedBall_self hδ)
    isPreconnected_closedBall
 have heq:(⋃ z:C,C∪closedBall (z:E) δ)=cthickening δ C:=by
  rw [hc.cthickening_eq_biUnion_closedBall hδ]
  ext y
  constructor
  ·intro hy
   obtain ⟨z,hy⟩:=mem_iUnion.mp hy
   rcases hy with hy | hy
   ·exact mem_iUnion₂.mpr ⟨y,hy,mem_closedBall_self hδ⟩
   ·exact mem_iUnion₂.mpr ⟨z,z.property,hy⟩
  ·intro hy
   obtain ⟨z,hz,hy⟩:=mem_iUnion₂.mp hy
   exact mem_iUnion.mpr ⟨⟨z,hz⟩,Or.inr hy⟩
 exact ⟨⟨x,self_subset_cthickening C hx⟩,heq ▸ hp⟩
lemma aBg
  {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {C U:Set E} (hc:IsCompact C) (a1:IsConnected C)
  (hU:IsOpen U) (hCU:C⊆U) :
  ∃ K:Set E,IsCompact K∧IsConnected K∧K∈𝓝ˢ C∧K⊆U:=by
 obtain ⟨δ,hδ,aq⟩:=hc.exists_cthickening_subset_open hU hCU
 exact ⟨cthickening δ C,hc.cthickening,a0D hc a1 hδ.le,
  cthickening_mem_nhdsSet C hδ,aq⟩
end J
section J
open Finset
lemma KC {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (χ x:ℝ) (u c:ℝ × ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 Continuous (fun θ=> iQ h δ χ θ x u c):=by
 intro kg b9 iQ
 unfold iQ
 exact ((continuous_const.add
  (continuous_const.mul (Qu hh hδ c5 x))).smul
  continuous_const).add
  (((Qv hh hδ c5 x).sub continuous_const).smul
   continuous_const)
set_option maxHeartbeats 480000 in
lemma aGR {X:Type} [MeasurableSpace X] {μ:Measure X} [SFinite μ] {n:ℕ} {i j:Fin n} (hij:i≠j) (u v c:X->ℝ × ℝ) (x y χ:X->ℝ) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 ∀ (GQ:Integrable (fun p:(ℝ × ℝ) × X =>
   |cG
    (iQ h δ (χ p.2) p.1.1 (x p.2) (u p.2) (c p.2))
    (iQ h δ (χ p.2) p.1.2 (y p.2) (v p.2) (c p.2))|)
   (((f3 h).prod (f3 h)).prod μ)) (hbound:Integrable (fun z => |cG (u z) (v z)| +
   h*(|cG (u z) (c z)| + |cG (c z) (v z)|)) μ),(∫ θ,(∫ z,|cG
   (iQ h δ (χ z) (θ i) (x z) (u z) (c z))
   (iQ h δ (χ z) (θ j) (y z) (v z) (c z))| ∂μ)
    ∂Measure.pi (fun _:Fin n=>f3 h)) ≤
   ∫ z,|cG (u z) (v z)| +
    h*(|cG (u z) (c z)| + |cG (c z) (v z)|) ∂μ:=by
 intro kg b9 cG f3 iQ GQ hbound
 let:IsProbabilityMeasure (f3 h):=yC hh
 let f:(ℝ × ℝ)->X->ℝ:=fun θ z => |cG
  (iQ h δ (χ z) θ.1 (x z) (u z) (c z))
  (iQ h δ (χ z) θ.2 (y z) (v z) (c z))|
 change (∫ θ,(∫ z,f (θ i,θ j) z ∂μ)
  ∂Measure.pi (fun _:Fin n=>f3 h))≤_
 rw [aZc (f3 h) hij (fun θ => ∫ z,f θ z ∂μ)
  GQ.integral_prod_left.aestronglyMeasurable]
 rw [integral_integral_swap GQ]
 apply integral_mono GQ.integral_prod_right hbound
 intro z
 change (∫ θ,f θ z ∂(f3 h).prod (f3 h)) ≤
  |cG (u z) (v z)| +
   h*(|cG (u z) (c z)| + |cG (c z) (v z)|)
 rw [aja]
 exact aat (u z) (v z) (c z) (x z) (y z)
  hh hδ c5 (kR z) (kS z)
end J
section J
open scoped ENNReal
lemma x3 {X:Type} [MeasurableSpace X] {μ:Measure X} {u v:X->ℝ × ℝ} (hu:MemLp u 2 μ) (hv:MemLp v 2 μ) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 Integrable (fun z => |cG (u z) (v z)|) μ:=by
 intro cG
 have hu1:=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hu
 have hu2:=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hu
 have hv1:=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hv
 have hv2:=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hv
 have h12:MemLp (fun z=>(u z).1*(v z).2) 1 μ:=hv2.mul hu1
 have h21:MemLp (fun z=>(u z).2*(v z).1) 1 μ:=hv1.mul hu2
 exact ((memLp_one_iff_integrable.mp h12).sub (memLp_one_iff_integrable.mp h21)).abs
lemma aYN
  {A B:Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ:Measure A} {ν:Measure B} [SFinite μ] [SFinite ν]
  {f:A × B->ℝ} (hf:AEStronglyMeasurable f (μ.prod ν))
  (h0: ∀ p,0≤f p) (hi: ∀ y,Integrable (fun x=>f (x,y)) μ)
  {b:B->ℝ} (hb:Integrable b ν)
  (hbound: ∀ y,(∫ x,f (x,y) ∂μ)≤b y):Integrable f (μ.prod ν):=by
 refine ⟨hf,(hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).mpr ?_⟩
 rw [lintegral_prod_symm _ hf.aemeasurable.ennreal_ofReal]
 have hb0: ∀ y,0≤b y:=fun y =>
  (integral_nonneg (fun x=>h0 (x,y))).trans (hbound y)
 calc
  _ = ∫⁻ y,ENNReal.ofReal (∫ x,f (x,y) ∂μ) ∂ν:=by
   apply lintegral_congr
   intro y
   exact (ofReal_integral_eq_lintegral_ofReal (hi y)
    (Filter.Eventually.of_forall (fun x=>h0 (x,y)))).symm
  _ ≤ ∫⁻ y,ENNReal.ofReal (b y) ∂ν:=
   lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (hbound y))
  _ < ∞:=(hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hb0)).mp hb.2
lemma aYO {h:ℝ} (hh:0<h) {f:ℝ × ℝ->ℝ} (hf:Continuous f) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 Integrable f ((f3 h).prod (f3 h)):=by
 intro f3
 have Oz: ∀ (h:ℝ),f3 h=(ENNReal.ofReal h)⁻¹ • volume.restrict (Icc 0 h):=@Oz
 rw [Oz,Measure.prod_smul_left,Measure.prod_smul_right,
  smul_smul,Measure.prod_restrict]
 exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).smul_measure
  (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hh))
   (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hh)))
lemma Nz {Ω:Type} [MeasurableSpace Ω] {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) {χ θ x:Ω->ℝ} {u c:Ω->ℝ × ℝ} (hχ:Measurable χ) (hθ:Measurable θ) (hx:Measurable x) (hu:Measurable u) (hc:Measurable c) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 Measurable (fun ω=> iQ h δ (χ ω) (θ ω) (x ω) (u ω) (c ω)):=by
 intro kg b9 iQ
 have KL: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ x:ℝ),deriv (b9 h δ θ) x=deriv (kg h δ) ((x+h/2) - θ):=@KL
 have hP:=B3 hh hδ c5
 have hd:Measurable (deriv (kg h δ)):=
  (hP.continuous_deriv (by simp)).measurable
 have hv:Measurable (kg h δ):=hP.continuous.measurable
 simp only [iQ,KL hh hδ c5,b9]
 fun_prop
set_option maxHeartbeats 480000 in
lemma ai3 {X:Type} [MeasurableSpace X] {μ:Measure X} [SFinite μ] (u v c:X->ℝ × ℝ) (x y χ:X->ℝ) (hu:Measurable u) (hv:Measurable v) (hc:Measurable c) (hx:Measurable x) (hy:Measurable y) (hχ:Measurable χ) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 ∀ (hbound:Integrable (fun z => |cG (u z) (v z)| +
   h*(|cG (u z) (c z)| + |cG (c z) (v z)|)) μ),Integrable (fun p:(ℝ × ℝ) × X => |cG
   (iQ h δ (χ p.2) p.1.1 (x p.2) (u p.2) (c p.2))
   (iQ h δ (χ p.2) p.1.2 (y p.2) (v p.2) (c p.2))|)
   (((f3 h).prod (f3 h)).prod μ):=by
 intro kg b9 cG f3 iQ hbound
 let:=yC hh
 let f:(ℝ × ℝ) × X->ℝ:=fun p => |cG
  (iQ h δ (χ p.2) p.1.1 (x p.2) (u p.2) (c p.2))
  (iQ h δ (χ p.2) p.1.2 (y p.2) (v p.2) (c p.2))|
 have hmu:Measurable (fun p:(ℝ × ℝ) × X =>
   iQ h δ (χ p.2) p.1.1 (x p.2) (u p.2) (c p.2)):=
  Nz hh hδ c5
  (hχ.comp measurable_snd) (measurable_fst.fst) (hx.comp measurable_snd)
  (hu.comp measurable_snd) (hc.comp measurable_snd)
 have hmv:Measurable (fun p:(ℝ × ℝ) × X =>
   iQ h δ (χ p.2) p.1.2 (y p.2) (v p.2) (c p.2)):=
  Nz hh hδ c5
  (hχ.comp measurable_snd) (measurable_fst.snd) (hy.comp measurable_snd)
  (hv.comp measurable_snd) (hc.comp measurable_snd)
 have hmf:Measurable f:=((hmu.fst.mul hmv.snd).sub (hmu.snd.mul hmv.fst)).abs
 refine aYN hmf.aestronglyMeasurable
  (fun _=>abs_nonneg _) ?_ hbound ?_
 ·intro z
  apply aYO hh
  exact (((KC hh hδ c5 (χ z) (x z) (u z) (c z)).comp
   continuous_fst).fst.mul
   (((KC hh hδ c5 (χ z) (y z) (v z) (c z)).comp
    continuous_snd).snd)).sub
    ((((KC hh hδ c5 (χ z) (x z) (u z) (c z)).comp
     continuous_fst).snd).mul
     (((KC hh hδ c5 (χ z) (y z) (v z) (c z)).comp
      continuous_snd).fst)) |>.abs
 ·intro z
  rw [aja]
  simpa only [f,iQ] using
   aat (u z) (v z) (c z) (x z) (y z)
   hh hδ c5 (kR z) (kS z)
end J
end al
section J
open scoped ENNReal
lemma alu {T ι:Type} [MeasurableSpace T] [Countable ι] (E:ι->Set T) (m:ι->ℝ) (hE: ∀ s,MeasurableSet (E s)) :
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 Measurable (yP E m):=by
 intro yP
 exact Measurable.tsum (fun s=> measurable_const.indicator (hE s))
lemma bjo {T ι:Type} (E:ι->Set T) (m:ι->ℝ) (hm: ∀ s,0≤ m s) (t:T) :
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 (yP E m t).toReal = ∑' s,(E s).indicator (fun _=> m s) t:=by
 intro yP
 classical
 unfold yP;rw [ENNReal.tsum_toReal_eq]
 ·apply tsum_congr
  intro s
  by_cases ht:t∈E s
  ·simp only [indicator_of_mem ht,ENNReal.toReal_ofReal (hm s)]
  ·simp only [indicator_of_notMem ht,ENNReal.toReal_zero]
 ·intro s
  by_cases ht:t∈E s
  ·simpa only [indicator_of_mem ht] using ENNReal.ofReal_ne_top
  ·simp only [indicator_of_notMem ht,ne_eq,ENNReal.zero_ne_top,not_false_eq_true]
lemma a2s {T ι:Type} [MeasurableSpace T] [Countable ι] (ν:Measure T) (E:ι->Set T) (m:ι->ℝ) (hE: ∀ s,MeasurableSet (E s)) :
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 ∫⁻ t,yP E m t ∂ν = ∑' s,ENNReal.ofReal (m s)*ν (E s):=by
 intro yP
 unfold yP
 rw [lintegral_tsum]
 ·apply tsum_congr
  intro s
  exact lintegral_indicator_const (hE s) _
 ·intro s
  exact (measurable_const.indicator (hE s)).aemeasurable
end J
namespace al
lemma alJ {ι:Type} {a b:ι->ℝ} {h:ℝ}
  (ha: ∀ s,0≤a s) (hb: ∀ s,0≤b s) (hh:0≤h) (s:ι) :
  ‖min h (a s)*min h (b s)‖ ≤ a s*b s:=by
 rw [Real.norm_eq_abs,abs_of_nonneg
  (mul_nonneg (le_min hh (ha s)) (le_min hh (hb s)))]
 exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
  (le_min hh (hb s)) (ha s)
lemma bha {ι:Type} {a b:ι->ℝ} {h:ℝ}
  (ha: ∀ s,0≤a s) (hb: ∀ s,0≤b s)
  (ha2:Summable (fun s=>a s ^ 2)) (hb2:Summable (fun s=>b s ^ 2))
  (hh:0≤h):Summable (fun s=> min h (a s)*min h (b s)):=
 (LengthArea.Zp ha2 hb2).of_norm_bounded
  (alJ ha hb hh)
lemma bhL {ι:Type} {a b:ι->ℝ}
  (ha: ∀ s,0≤a s) (hb: ∀ s,0≤b s)
  (ha2:Summable (fun s=>a s ^ 2)) (hb2:Summable (fun s=>b s ^ 2)) :
  Tendsto (fun h:ℝ => ∑' s,min h (a s)*min h (b s))
   (𝓝[>] 0) (𝓝 0):=by
 have hid:Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0):=
  tendsto_id.mono_left nhdsWithin_le_nhds
 have aO: ∀ s,Tendsto (fun h:ℝ=> min h (a s)*min h (b s))
   (𝓝[>] 0) (𝓝 (0:ℝ)):=by
  intro s
  have GV:Tendsto (fun h:ℝ=> min h (a s)) (𝓝[>] 0) (𝓝 (min 0 (a s))):=
   hid.min tendsto_const_nhds
  have TT:Tendsto (fun h:ℝ=> min h (b s)) (𝓝[>] 0) (𝓝 (min 0 (b s))):=
   hid.min tendsto_const_nhds
  simpa only [min_eq_left (ha s),min_eq_left (hb s),zero_mul] using
   GV.mul TT
 have a0: ∀ᶠ h:ℝ in 𝓝[>] 0,0<h:=self_mem_nhdsWithin
 have hbound: ∀ᶠ h:ℝ in 𝓝[>] 0,∀ s,
   ‖min h (a s)*min h (b s)‖ ≤ a s*b s:=by
  filter_upwards [a0] with h hh
  exact alJ ha hb hh.le
 simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
  (LengthArea.Zp ha2 hb2) aO hbound
section J
open scoped ENNReal
lemma Xc {n:ℕ} {h:ℝ} (hh:0<h) (a b c d:ℝ) (i j:Fin n) :
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 MeasurableSet (DW h a b c d i j):=by
 intro wu DW
 exact ((Nq hh a b).preimage (measurable_pi_apply i)).inter
  ((Nq hh c d).preimage (measurable_pi_apply j))
lemma a5o {n:ℕ} {h:ℝ} (hh:0<h) (a b c d:ℝ) {i j:Fin n} (hij:i≠j) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 (Measure.pi (fun _:Fin n=>f3 h)) (DW h a b c d i j) ≤
   ENNReal.ofReal (min 1 ((b - a)/h))*ENNReal.ofReal (min 1 ((d - c)/h)):=by
 intro f3 wu DW
 let:=yC hh
 have pj:=(Xv (f3 h) hij).measure_preimage
  (((Nq hh a b).prod
   (Nq hh c d)).nullMeasurableSet)
 change (Measure.pi (fun _:Fin n=>f3 h))
  (DW h a b c d i j)=_ at pj
 rw [pj,Measure.prod_prod]
 exact mul_le_mul' (aoT hh a b)
  (aoT hh c d)
lemma ake {n:ℕ} {P S:Type} [Fintype P] [Countable S] {h:ℝ} (hh:0<h) (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 (∫⁻ θ,o4 h pairs a b θ
   ∂Measure.pi (fun _:Fin n=>f3 h)) ≤
   ∑ p,∑' s,ENNReal.ofReal (min 1 ((b (pairs p).1 s - a (pairs p).1 s)/h)) *
    ENNReal.ofReal (min 1 ((b (pairs p).2 s - a (pairs p).2 s)/h)):=by
 intro f3 wu yP DW o4
 unfold o4
 rw [a2s]
 ·simp only [ENNReal.ofReal_one,one_mul]
  rw [ENNReal.tsum_prod',tsum_fintype]
  exact Finset.sum_le_sum (fun p _=>ENNReal.tsum_le_tsum fun s =>
   a5o hh _ _ _ _ (iZ p))
 ·intro ps
  exact Xc hh _ _ _ _ _ _
lemma bg9 {S:Type} {h:ℝ} (hh:0<h)
  (a b:S->ℝ) (ha: ∀ s,0≤a s) (hb: ∀ s,0≤b s)
  (ha2:Summable (fun s=>a s ^ 2)) (hb2:Summable (fun s=>b s ^ 2)) :
  Summable (fun s=> min 1 (a s/h)*min 1 (b s/h)):=by
 have hs:=(LengthArea.Zp ha2 hb2).div_const (h*h)
 apply hs.of_norm_bounded
 intro s
 have hma:0≤ min 1 (a s/h):=le_min zero_le_one (div_nonneg (ha s) hh.le)
 have hmb:0≤ min 1 (b s/h):=le_min zero_le_one (div_nonneg (hb s) hh.le)
 rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hma hmb)]
 calc
  _≤(a s/h)*(b s/h):=
   mul_le_mul (min_le_right _ _) (min_le_right _ _) hmb (div_nonneg (ha s) hh.le)
  _=(a s*b s)/(h*h):=by ring
lemma biw {S:Type} {h:ℝ} (hh:0<h)
  (a b:S->ℝ) (ha: ∀ s,0≤a s) (hb: ∀ s,0≤b s)
  (ha2:Summable (fun s=>a s ^ 2)) (hb2:Summable (fun s=>b s ^ 2)) :
  (∑' s,ENNReal.ofReal (min 1 (a s/h))*ENNReal.ofReal (min 1 (b s/h))) < ∞:=by
 have ma (s):0≤ min 1 (a s/h)*min 1 (b s/h):=
  mul_nonneg (le_min zero_le_one (div_nonneg (ha s) hh.le))
   (le_min zero_le_one (div_nonneg (hb s) hh.le))
 have heq:(∑' s,ENNReal.ofReal (min 1 (a s/h)) *
   ENNReal.ofReal (min 1 (b s/h))) =
   ENNReal.ofReal (∑' s,min 1 (a s/h)*min 1 (b s/h)):=by
  rw [ENNReal.ofReal_tsum_of_nonneg ma
   (bg9 hh a b ha hb ha2 hb2)]
  apply tsum_congr
  intro s
  exact (ENNReal.ofReal_mul (le_min zero_le_one (div_nonneg (ha s) hh.le))).symm
 rw [heq]
 exact ENNReal.ofReal_lt_top
lemma akf {n:ℕ} {P S:Type} [Fintype P] [Countable S] {h:ℝ} (hh:0<h) (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 (∫⁻ θ,o4 h pairs a b θ
   ∂Measure.pi (fun _:Fin n=>f3 h)) < ∞:=by
 intro f3 wu yP DW o4
 apply (ake hh pairs iZ a b).trans_lt
 apply ENNReal.sum_lt_top.mpr
 intro p _
 exact biw hh
  (fun s=>b (pairs p).1 s - a (pairs p).1 s)
  (fun s=>b (pairs p).2 s - a (pairs p).2 s)
  (ec (pairs p).1) (ec (pairs p).2)
  (i0 (pairs p).1) (i0 (pairs p).2)
lemma beg {h a b:ℝ} (hh:0<h) :
  h ^ 2*(min 1 (a/h)*min 1 (b/h))=min h a*min h b:=by
 have ha:min 1 (a/h)=min h a/h:=by
  rw [← min_div_div_right hh.le,div_self hh.ne']
 have hb:min 1 (b/h)=min h b/h:=by
  rw [← min_div_div_right hh.le,div_self hh.ne']
 rw [ha,hb]
 field_simp
set_option maxHeartbeats 480000 in
lemma bef {n:ℕ} {P S:Type} [Fintype P] [Countable S] {h:ℝ} (hh:0<h) (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 ENNReal.ofReal (h ^ 2) *
   (∫⁻ θ,o4 h pairs a b θ
    ∂Measure.pi (fun _:Fin n=>f3 h)) ≤
   ENNReal.ofReal (∑ p,∑' s,
    min h (b (pairs p).1 s - a (pairs p).1 s) *
     min h (b (pairs p).2 s - a (pairs p).2 s)):=by
 intro f3 wu yP DW o4
 have pZ (p:P) (s:S) :
   ENNReal.ofReal (h ^ 2) *
    (ENNReal.ofReal (min 1 ((b (pairs p).1 s - a (pairs p).1 s)/h)) *
     ENNReal.ofReal (min 1 ((b (pairs p).2 s - a (pairs p).2 s)/h))) =
   ENNReal.ofReal (min h (b (pairs p).1 s - a (pairs p).1 s) *
    min h (b (pairs p).2 s - a (pairs p).2 s)):=by
  rw [← ENNReal.ofReal_mul (le_min zero_le_one
   (div_nonneg (ec (pairs p).1 s) hh.le)),
   ← ENNReal.ofReal_mul (sq_nonneg h),beg hh]
 calc
  _≤ENNReal.ofReal (h ^ 2) *
    (∑ p,∑' s,ENNReal.ofReal (min 1 ((b (pairs p).1 s - a (pairs p).1 s)/h)) *
     ENNReal.ofReal (min 1 ((b (pairs p).2 s - a (pairs p).2 s)/h))):=
   mul_le_mul_right (ake hh pairs iZ a b) _
  _ = ∑ p,∑' s,ENNReal.ofReal
    (min h (b (pairs p).1 s - a (pairs p).1 s) *
     min h (b (pairs p).2 s - a (pairs p).2 s)):=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro p _
   rw [← ENNReal.tsum_mul_left]
   exact tsum_congr (pZ p)
  _=_:=by
   rw [ENNReal.ofReal_sum_of_nonneg]
   ·apply Finset.sum_congr rfl
    intro p _
    exact (ENNReal.ofReal_tsum_of_nonneg
     (fun s=> mul_nonneg (le_min hh.le (ec (pairs p).1 s))
      (le_min hh.le (ec (pairs p).2 s)))
     (bha (ec (pairs p).1) (ec (pairs p).2)
      (i0 (pairs p).1) (i0 (pairs p).2) hh.le)).symm
   ·intro p _
    exact tsum_nonneg (fun s=> mul_nonneg (le_min hh.le (ec (pairs p).1 s))
     (le_min hh.le (ec (pairs p).2 s)))
lemma YV {n:ℕ} {P S:Type} [Fintype P] [Countable S] {h:ℝ} (hh:0<h) (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 Integrable (fun θ=>(o4 h pairs a b θ).toReal)
   (Measure.pi (fun _:Fin n=>f3 h)) ∧
  h ^ 2*(∫ θ,(o4 h pairs a b θ).toReal
   ∂Measure.pi (fun _:Fin n=>f3 h)) ≤
   ∑ p,∑' s,min h (b (pairs p).1 s - a (pairs p).1 s) *
    min h (b (pairs p).2 s - a (pairs p).2 s):=by
 intro f3 wu yP DW o4
 have ft:Measurable (o4 h pairs a b):=
  alu _ _ (fun ps =>
   Xc hh _ _ _ _ _ _)
 have aH:=akf hh pairs iZ a b ec i0
 refine ⟨integrable_toReal_of_lintegral_ne_top ft.aemeasurable aH.ne,?_⟩
 rw [integral_toReal ft.aemeasurable (ae_lt_top ft aH.ne)]
 have hb:=ENNReal.toReal_mono ENNReal.ofReal_ne_top
  (bef hh pairs iZ a b ec i0)
 rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg h),
  ENNReal.toReal_ofReal] at hb
 ·exact hb
 ·exact Finset.sum_nonneg (fun p _=>tsum_nonneg (fun s =>
   mul_nonneg (le_min hh.le (ec (pairs p).1 s))
    (le_min hh.le (ec (pairs p).2 s))))
set_option maxHeartbeats 480000 in
lemma bed {n:ℕ} {P S:Type} [Fintype P] [Countable S] (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 Tendsto (fun N=>aY N ^ 2 *
   (∫ θ,(o4 (aY N) pairs a b θ).toReal
    ∂jC n N)) atTop (𝓝 0):=by
 intro f3 aY jC wu yP DW o4
 have gn:Tendsto aY atTop (𝓝[>] 0):=
  tendsto_nhdsWithin_iff.mpr ⟨Bi,
   Eventually.of_forall ir⟩
 have aMT:Tendsto (fun N => ∑ p,∑' s,
   min (aY N) (b (pairs p).1 s - a (pairs p).1 s) *
    min (aY N) (b (pairs p).2 s - a (pairs p).2 s))
   atTop (𝓝 0):=by
  simpa only [Finset.sum_const_zero,Function.comp_apply] using
   tendsto_finsetSum Finset.univ (fun p _ =>
    (bhL (ec (pairs p).1) (ec (pairs p).2)
     (i0 (pairs p).1) (i0 (pairs p).2)).comp gn)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds aMT
 ·intro N
  exact mul_nonneg (sq_nonneg _) (integral_nonneg (fun _=>ENNReal.toReal_nonneg))
 ·intro N
  exact (YV (ir N)
   pairs iZ a b ec i0).2
lemma aBA
  {X:Type} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
  (F:ℕ->X->ℝ≥0∞) (hF: ∀ n,AEMeasurable (F n) μ)
  {P:X->Prop} (hP: ∀ᵐ x ∂μ,P x) {c:ℝ≥0∞} (hc:c<1)
  (kv: ∀ n,(∫⁻ x,F n x ∂μ)≤c) :
  ∃ x,P x ∧ ∃ᶠ n in atTop,F n x<1:=by
 have br:(∫⁻ x,liminf (fun n=>F n x) atTop ∂μ)≤c:=by
  apply (lintegral_liminf_le' hF).trans
  exact liminf_le_of_frequently_le' (Frequently.of_forall kv)
 have cj: ∃ x,P x∧liminf (fun n=>F n x) atTop<1:=by
  by_contra hno
  push Not at hno
  have aO: ∀ᵐ x ∂μ,(1:ℝ≥0∞)≤liminf (fun n=>F n x) atTop:=
   hP.mono (fun x hx=>hno x hx)
  have hge:=lintegral_mono_ae aO
  have aPo:(1:ℝ≥0∞) ≤ ∫⁻ x,liminf (fun n=>F n x) atTop ∂μ:=by
   simpa using hge
  exact (not_lt_of_ge (aPo.trans br)) hc
 obtain ⟨x,hx,bh⟩:=cj
 exact ⟨x,hx,frequently_lt_of_liminf_lt (by isBoundedDefault) bh⟩
lemma aBB
  {X:Type} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
  (W:ℕ->X->ℝ≥0∞) (J:X->ℝ≥0∞)
  (hW: ∀ n,AEMeasurable (W n) μ) (hJ:AEMeasurable J μ)
  {P:X->Prop} (hP: ∀ᵐ x ∂μ,P x) {c:ℝ≥0∞} (hc:c<1)
  (kv: ∀ n,(∫⁻ x,W n x+J x ∂μ)≤c) :
  ∃ x,P x∧J x<1 ∧ ∃ᶠ n in atTop,W n x<1:=by
 obtain ⟨x,hx,cj⟩:=aBA
  (fun n x=>W n x+J x) (fun n=>(hW n).add hJ) hP hc kv
 obtain ⟨n,hn⟩:=cj.exists
 refine ⟨x,hx,(le_add_left le_rfl).trans_lt hn,?_⟩
 exact cj.mono (fun n hn=>(le_add_right le_rfl).trans_lt hn)
set_option maxHeartbeats 480000 in
lemma aBC
  {X:Type} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
  (W:ℕ->X->ℝ) (J:X->ℝ) {P:X->Prop} {A B:ℝ}
  (hA:0<A) (hB:0<B)
  (hWi: ∀ k,Integrable (W k) μ) (hJi:Integrable J μ)
  (hW0: ∀ k,∀ᵐ x ∂μ,0≤W k x) (hJ0: ∀ᵐ x ∂μ,0≤J x)
  (hP: ∀ᵐ x ∂μ,P x)
  (Ge: ∀ k,(∫ x,W k x ∂μ)<A/4)
  (R3:(∫ x,J x ∂μ)<B/4) :
  ∃ x,P x∧J x<B ∧ ∃ᶠ k in atTop,W k x<A:=by
 let U:ℕ->X->ℝ≥0∞:=fun k x=>ENNReal.ofReal (W k x/A)
 let V:X->ℝ≥0∞:=fun x=>ENNReal.ofReal (J x/B)
 have hU k:AEMeasurable (U k) μ:=
  ((hWi k).div_const A).aestronglyMeasurable.aemeasurable.ennreal_ofReal
 have hV:AEMeasurable V μ:=
  (hJi.div_const B).aestronglyMeasurable.aemeasurable.ennreal_ofReal
 have kv k:(∫⁻ x,U k x+V x ∂μ)≤ENNReal.ofReal (1/2:ℝ):=by
  rw [lintegral_add_left' (hU k)]
  have hWu:(∫⁻ x,U k x ∂μ)=ENNReal.ofReal ((∫ x,W k x ∂μ)/A):=by
   dsimp [U]
   rw [← ofReal_integral_eq_lintegral_ofReal ((hWi k).div_const A)
    ((hW0 k).mono (fun _ hx=>div_nonneg hx hA.le)),integral_div]
  have hJv:(∫⁻ x,V x ∂μ)=ENNReal.ofReal ((∫ x,J x ∂μ)/B):=by
   dsimp [V]
   rw [← ofReal_integral_eq_lintegral_ofReal (hJi.div_const B)
    (hJ0.mono (fun _ hx=>div_nonneg hx hB.le)),integral_div]
  rw [hWu,hJv,← ENNReal.ofReal_add
   (div_nonneg (integral_nonneg_of_ae (hW0 k)) hA.le)
   (div_nonneg (integral_nonneg_of_ae hJ0) hB.le)]
  apply ENNReal.ofReal_le_ofReal
  have bj6:(∫ x,W k x ∂μ)/A<1/4:=
   (div_lt_iff₀ hA).mpr (by linarith [Ge k])
  have bj3:(∫ x,J x ∂μ)/B<1/4:=
   (div_lt_iff₀ hB).mpr (by linarith [R3])
  linarith
 obtain ⟨x,hxP,hxJ,hxW⟩:=aBB U V hU hV hP
  (ENNReal.ofReal_lt_one.mpr (by norm_num:(1/2:ℝ)<1)) kv
 refine ⟨x,hxP,?_,?_⟩
 ·exact (div_lt_one hB).mp (ENNReal.ofReal_lt_one.mp hxJ)
 ·exact hxW.mono (fun k hk=>(div_lt_one hA).mp (ENNReal.ofReal_lt_one.mp hk))
lemma aEX {n:ℕ} (W:ℕ->ℕ->(Fin n->ℝ)->ℝ) (J:ℕ->(Fin n->ℝ)->ℝ) (P:ℕ->(Fin n->ℝ)->Prop) {η δ:ℝ} (hη:0<η) (hδ:0<δ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 ∀ (hWi: ∀ N k,Integrable (W N k) (jC n N)) (hJi: ∀ N,Integrable (J N) (jC n N)) (hW0: ∀ N k,∀ᵐ θ ∂jC n N,0≤W N k θ) (hJ0: ∀ N,∀ᵐ θ ∂jC n N,0≤J N θ) (hP: ∀ N,∀ᵐ θ ∂jC n N,P N θ) (Ge: ∀ᶠ N in atTop,∀ k,
   (∫ θ,W N k θ ∂jC n N)<η/4) (R3:Tendsto
   (fun N=>aY N ^ 2*(∫ θ,J N θ ∂jC n N))
   atTop (𝓝 0)),∃ (N:ℕ) (θ:Fin n->ℝ),aY N<δ∧P N θ ∧
   aY N*Real.sqrt (J N θ)<η ∧
   ∃ᶠ k in atTop,W N k θ<η:=by
 intro f3 aY jC hWi hJi hW0 hJ0 hP Ge R3
 have bh: ∀ᶠ N in atTop,
   aY N<δ ∧
   (∀ k,(∫ θ,W N k θ ∂jC n N)<η/4) ∧
   aY N ^ 2*(∫ θ,J N θ ∂jC n N)<η ^ 2/4:=by
  filter_upwards [Bi.eventually_lt_const hδ,Ge,
   R3.eventually_lt_const (by positivity:0<η ^ 2/4)] with N hN hW hJ
  exact ⟨hN,hW,hJ⟩
 obtain ⟨N,hN,hW,hJ⟩:=bh.exists
 let:=aof n N
 let C:(Fin n->ℝ)->ℝ:=fun θ=>aY N ^ 2*J N θ
 have hCi:Integrable C (jC n N):=(hJi N).const_mul _
 have hC0: ∀ᵐ θ ∂jC n N,0≤C θ:=
  (hJ0 N).mono (fun _ hx=> mul_nonneg (sq_nonneg _) hx)
 have aJE:(∫ θ,C θ ∂jC n N)<η ^ 2/4:=by
  simpa only [C,integral_const_mul] using hJ
 obtain ⟨θ,hθ,bkL,aWT⟩:=aBC
  (W N) C hη (sq_pos_of_pos hη) (hWi N) hCi (hW0 N) hC0
  ((hP N).and (hJ0 N)) hW aJE
 refine ⟨N,θ,hN,hθ.1,?_,aWT⟩
 have Az:(aY N*Real.sqrt (J N θ)) ^ 2<η ^ 2:=by
  rwa [mul_pow,Real.sq_sqrt hθ.2]
 exact (sq_lt_sq₀
  (mul_nonneg (ir N).le (Real.sqrt_nonneg _)) hη.le).mp Az
lemma aHw {T I:Type} (E:I->Set T) (t:T) :
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 ∀ (aH:yP E (fun _=>1) t ≠ ∞),{i | t∈E i}.Finite:=by
 intro yP aH
 have hf:=ENNReal.finite_const_le_of_tsum_ne_top aH
  (by norm_num:(1:ℝ≥0∞)≠0)
 apply hf.subset
 intro i hi
 have hi':t∈E i:=hi
 change 1≤(E i).indicator (fun _=>ENNReal.ofReal 1) t
 rw [indicator_of_mem hi',ENNReal.ofReal_one]
lemma bjx {T I:Type} (E:I->Set T) (t:T) (aH:{i | t∈E i}.Finite) :
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 (yP E (fun _=>1) t).toReal=({i | t∈E i}.ncard:ℝ):=by
 intro yP
 classical
 rw [bjo E (fun _=>1) (fun _=>zero_le_one),
  tsum_eq_sum (s:=aH.toFinset)]
 ·rw [ncard_eq_toFinset_card _ aH]
  calc
   _ = ∑ _i∈aH.toFinset,(1:ℝ):=by
    apply Finset.sum_congr rfl
    intro i hi
    exact indicator_of_mem (show t∈E i from aH.mem_toFinset.mp hi) _
   _=_:=by simp
 ·intro i hi
  exact indicator_of_notMem (s:=E i)
   (fun h=>hi (aH.mem_toFinset.mpr h)) _
set_option maxHeartbeats 480000 in
lemma aHH {n:ℕ} {P S:Type} (F:Set S) (hF:F.Finite) (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ) (θ:Fin n->ℝ) :
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 let gG {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):Set S:=
  F∪{s | ∃ p,θ∈DW h
   (a (pairs p).1 s) (b (pairs p).1 s)
   (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}
 let zM {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ:=
  (F.ncard:ℝ)+(o4 h pairs a b θ).toReal
 ∀ (aH:o4 h pairs a b θ ≠ ∞),(gG F h pairs a b θ).Finite ∧
   ((gG F h pairs a b θ).ncard:ℝ) ≤
    zM F h pairs a b θ:=by
 intro wu yP DW o4 gG zM aH
 let E:P × S->Set (Fin n->ℝ):=fun ps=>DW h
  (a (pairs ps.1).1 ps.2) (b (pairs ps.1).1 ps.2)
  (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2) (pairs ps.1).1 (pairs ps.1).2
 let A:Set (P × S):={ps | θ∈E ps}
 have hA:A.Finite:=aHw E θ aH
 have iM:gG F h pairs a b θ=F∪Prod.snd '' A:=by
  ext s
  simp only [gG,mem_union,mem_ofPred_eq,mem_image,Prod.exists,
   A,E,exists_eq_right]
 refine ⟨iM ▸ hF.union (hA.image _),?_⟩
 have en:(o4 h pairs a b θ).toReal=(A.ncard:ℝ):=
  bjx E θ hA
 unfold zM;rw [en,iM]
 exact_mod_cast (ncard_union_le F (Prod.snd '' A)).trans
  (Nat.add_le_add_left (ncard_image_le hA) F.ncard)
lemma aYK {n:ℕ} {P S:Type} [Fintype P] [Countable S] (F:Set S) {h:ℝ} (hh:0<h) (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 let zM {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ:=
  (F.ncard:ℝ)+(o4 h pairs a b θ).toReal
 Integrable (zM F h pairs a b)
   (Measure.pi (fun _:Fin n=>f3 h)):=by
 intro f3 wu yP DW o4 zM
 let:=yC hh
 exact (integrable_const _).add
  (YV hh pairs iZ a b ec i0).1
lemma aI9 {n:ℕ} {P S:Type} (F:Set S) (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ) (θ:Fin n->ℝ) :
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 let zM {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ:=
  (F.ncard:ℝ)+(o4 h pairs a b θ).toReal
 0≤zM F h pairs a b θ:=by
 intro wu yP DW o4 zM
 exact add_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
set_option maxHeartbeats 480000 in
lemma bee {n:ℕ} {P S:Type} [Fintype P] [Countable S] (F:Set S) (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 let zM {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ:=
  (F.ncard:ℝ)+(o4 h pairs a b θ).toReal
 Tendsto (fun N=>aY N ^ 2 *
   (∫ θ,zM F (aY N) pairs a b θ
    ∂jC n N)) atTop (𝓝 0):=by
 intro f3 aY jC wu yP DW o4 zM
 have ir: ∀ (N:ℕ),0<aY N:=@ir
 have Bi:Tendsto aY atTop (𝓝 0):=@Bi
 have aof: ∀ (n N:ℕ),IsProbabilityMeasure (jC n N):=@aof
 have YV: ∀ {n:ℕ} {P S:Type} [Fintype P] [Countable S] {h:ℝ} (hh:0<h) (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)),Integrable (fun θ=>(o4 h pairs a b θ).toReal) (Measure.pi (fun _:Fin n=>f3 h))∧h ^ 2*(∫ θ,(o4 h pairs a b θ).toReal ∂Measure.pi (fun _:Fin n=>f3 h)) ≤ ∑ p,∑' s,min h (b (pairs p).1 s - a (pairs p).1 s)*min h (b (pairs p).2 s - a (pairs p).2 s):=@YV
 have bed: ∀ {n:ℕ} {P S:Type} [Fintype P] [Countable S] (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)),Tendsto (fun N=>aY N ^ 2*(∫ θ,(o4 (aY N) pairs a b θ).toReal ∂jC n N)) atTop (𝓝 0):=@bed
 have hconst:Tendsto (fun N=>aY N ^ 2*(F.ncard:ℝ))
   atTop (𝓝 0):=by
  simpa using (Bi.pow 2).mul_const (F.ncard:ℝ)
 have hsum:=hconst.add
  (bed pairs iZ a b ec i0)
 simp only [zero_add] at hsum
 convert (postTransparency:=.instances) hsum using 1
 funext N
 let:=aof n N
 have hi:=(YV (ir N)
  pairs iZ a b ec i0).1
 change Integrable (fun θ=>(o4 (aY N) pairs a b θ).toReal)
  (jC n N) at hi
 dsimp only [zM]
 rw [integral_add (integrable_const _) hi,integral_const,
  probReal_univ,one_smul,mul_add]
lemma aCE {n:ℕ} {P S:Type} [Fintype P] [Countable S] (F:Set S) (hF:F.Finite) (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) (W:ℕ->ℕ->(Fin n->ℝ)->ℝ) (Q:ℕ->(Fin n->ℝ)->Prop) {η δ:ℝ} (hη:0<η) (hδ:0<δ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let gG {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):Set S:=
  F∪{s | ∃ p,θ∈DW h
   (a (pairs p).1 s) (b (pairs p).1 s)
   (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}
 ∀ (hWi: ∀ N k,Integrable (W N k) (jC n N)) (hW0: ∀ N k,∀ᵐ θ ∂jC n N,0≤W N k θ) (hQ: ∀ N,∀ᵐ θ ∂jC n N,Q N θ) (Ge: ∀ᶠ N in atTop,∀ k,
   (∫ θ,W N k θ ∂jC n N)<η/4),∃ (N:ℕ) (θ:Fin n->ℝ),aY N<δ∧Q N θ ∧
   (gG F (aY N) pairs a b θ).Finite ∧
   aY N *
    Real.sqrt ((gG F (aY N) pairs a b θ).ncard:ℝ)<η ∧
   ∃ᶠ k in atTop,W N k θ<η:=by
 intro f3 aY jC wu DW gG hWi hW0 hQ Ge
 let yP {T ι:Type}
   (E:ι->Set T) (m:ι->ℝ) (t:T):ℝ≥0∞:=
  ∑' s,(E s).indicator (fun _=>ENNReal.ofReal (m s)) t
 let o4 {n:ℕ} {P S:Type}
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ≥0∞:=
  yP
   (fun ps:P × S=>DW h (a (pairs ps.1).1 ps.2)
    (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
    (pairs ps.1).1 (pairs ps.1).2) (fun _=>1) θ
 let zM {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):ℝ:=
  (F.ncard:ℝ)+(o4 h pairs a b θ).toReal
 have aH N: ∀ᵐ θ ∂jC n N,
   o4 (aY N) pairs a b θ ≠ ∞:=by
  have hm:Measurable (o4 (aY N) pairs a b):=
   alu _ _ (fun _ =>
    Xc (ir N) _ _ _ _ _ _)
  exact (ae_lt_top hm (akf
   (ir N) pairs iZ a b ec i0).ne).mono
    (fun _ hx=>hx.ne)
 obtain ⟨N,θ,hN,hθ,hJ,hW⟩:=aEX
  W (fun N=>zM F (aY N) pairs a b)
  (fun N θ=>Q N θ∧o4 (aY N) pairs a b θ ≠ ∞)
  hη hδ hWi
  (fun N=>aYK F (ir N)
   pairs iZ a b ec i0)
  hW0 (fun N=>Filter.Eventually.of_forall (aI9 F _ pairs a b))
  (fun N=>(hQ N).and (aH N)) Ge
  (bee F pairs iZ a b ec i0)
 obtain ⟨pZ,k6⟩:=aHH
  F hF _ pairs a b θ hθ.2
 exact ⟨N,θ,hN,hθ.1,pZ,
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt k6)
   (ir N).le).trans_lt hJ,hW⟩
end J
lemma OL {h:ℝ} (hh:0<h) (k:ℕ) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let fC (h:ℝ) (k:ℕ):ℝ:=
  h/8*aY k
 0<fC h k:=by
 intro aY fC
 exact mul_pos (by positivity) (ir k)
lemma Zj {h:ℝ} (hh:0<h) (k:ℕ) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let fC (h:ℝ) (k:ℕ):ℝ:=
  h/8*aY k
 fC h k<h/4:=by
 intro aY fC
 have hle:=mul_le_mul_of_nonneg_left (Ol k)
  (by positivity:0≤h/8)
 dsimp only [fC]
 nlinarith
lemma bgF (h:ℝ) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let fC (h:ℝ) (k:ℕ):ℝ:=
  h/8*aY k
 Tendsto (fC h) atTop (𝓝 0):=by
 intro aY fC
 change Tendsto (fun k=>h/8*aY k) atTop (𝓝 0)
 simpa only [mul_zero] using Bi.const_mul (h/8)
set_option maxHeartbeats 480000 in
lemma aYQ {X:Type} [MeasurableSpace X] {μ:Measure X} [SFinite μ] {n:ℕ} (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ) (x:Fin n->X->ℝ) (χ:X->ℝ) (hu: ∀ i,Measurable (u i)) (hc:Measurable c) (hx: ∀ i,Measurable (x i)) (hχ:Measurable χ) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) {i j:Fin n} (hij:i≠j) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 let apw {X:Type} [MeasurableSpace X]
   (μ:Measure X) {n:ℕ} (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (i j:Fin n) (θ:Fin n->ℝ):ℝ:=
  ∫ z,|cG
   (iQ h δ (χ z) (θ i) (x i z) (u i z) (c z))
   (iQ h δ (χ z) (θ j) (x j z) (u j z) (c z))| ∂μ
 ∀ (hbound:Integrable (fun z => |cG (u i z) (u j z)| +
   h*(|cG (u i z) (c z)| + |cG (c z) (u j z)|)) μ),Integrable (apw μ u c x χ h δ i j)
   (Measure.pi (fun _:Fin n=>f3 h)):=by
 intro kg b9 cG f3 iQ apw hbound
 let:=yC hh
 have GQ:=ai3 (u i) (u j) c (x i) (x j) χ
  (hu i) (hu j) hc (hx i) (hx j) hχ hh hδ c5 kR kS hbound
 exact (Xv (f3 h) hij).integrable_comp_of_integrable
  GQ.integral_prod_left
section J
open scoped ContDiff
lemma lh.xy {I L:Type} [Fintype I] {D:I->Set (ℝ × ℝ)} {Ω:Set (ℝ × ℝ)} {v F:L->(ℝ × ℝ)->ℝ} :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let lh {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->ℝ):Prop:=
  (∀ l,ContDiffOn ℝ ∞ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (cK (F l) x) (cK (F m) x)=0
 ∀ (hF:lh D Ω v F) (hD: ∀ i,IsOpen (D i)) {x:ℝ × ℝ} (hx: ∀ i,x∉D i) (l:L),F l=ᶠ[𝓝 x] v l:=by
 intro cG cK lh hF hD x hx l
 by_cases hb: ∃ i,x∈frontier (D i)
 ·obtain ⟨i,hi⟩:=hb
  exact ((hF.2.2.1 i).filter_mono (nhds_le_nhdsSet hi)).mono (fun _ h=>h l)
 ·have hc (i:I):x∉closure (D i):=by
   intro hi
   apply hb
   refine ⟨i,?_⟩
   rw [(hD i).frontier_eq]
   exact ⟨hi,hx i⟩
  have hn: ∀ᶠ y in 𝓝 x,∀ i,y∉closure (D i):=
   eventually_all.mpr (fun i=> isClosed_closure.isOpen_compl.mem_nhds (hc i))
  filter_upwards [hn] with y hy
  exact hF.2.1 l y (fun i hi=>hy i (subset_closure hi))
end J
section J
open scoped ContDiff Classical
set_option maxHeartbeats 480000 in
lemma aCL {L:Type} [Fintype L] {A O:Set (ℝ × ℝ)} (hAc:IsCompact A) (aJk:IsConnected A) (hO:IsOpen O) (hAO:A⊆O) (u:L->(ℝ × ℝ)->ℝ) (hu: ∀ l,ContDiffOn ℝ ∞ (u l) O) (active:L) {h:ℝ} (hh:0<h) (θ:L->ℝ) :
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 ∀ (cv: ∀ l,l≠active->Disjoint (u l '' A) (lC h (θ l))),∃ C:Set (ℝ × ℝ),IsCompact C∧IsConnected C∧C∈𝓝ˢ A∧C⊆O ∧
   ∀ l,l≠active->Disjoint (u l '' C) (lC h (θ l)):=by
 intro lC cv
 classical
 let V:Set (ℝ × ℝ):=O ∩ ⋂ l:L,
  if l=active then O else O∩(u l) ⁻¹' (lC h (θ l))ᶜ
 have hVo:IsOpen V:=hO.inter (isOpen_iInter_of_finite fun l=>by
  by_cases hl:l=active
  ·simpa only [if_pos hl] using hO
  ·simpa only [if_neg hl] using (hu l).continuousOn.isOpen_inter_preimage hO
    (ajy hh (θ l)).isOpen_compl)
 have hAV:A⊆V:=by
  intro x hx
  refine ⟨hAO hx,mem_iInter.mpr fun l => ?_⟩
  by_cases hl:l=active
  ·simpa only [if_pos hl] using hAO hx
  ·simp only [if_neg hl,mem_inter_iff,mem_preimage,mem_compl_iff]
   exact ⟨hAO hx,fun h=>Set.disjoint_left.mp (cv l hl) ⟨x,hx,rfl⟩ h⟩
 obtain ⟨C,hCc,zP,hCA,hCV⟩:=
  aBg hAc aJk hVo hAV
 refine ⟨C,hCc,zP,hCA,(fun x hx=>(hCV hx).1),?_⟩
 intro l hl
 apply Set.disjoint_left.mpr
 rintro y ⟨x,hx,rfl⟩ hy
 have hv:=mem_iInter.mp (hCV hx).2 l
 simp only [if_neg hl,mem_inter_iff,mem_preimage,mem_compl_iff] at hv
 exact hv.2 hy
end J
section J
open scoped ContDiff
lemma uY (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 IsOpen (de H) ∧
   IsCompact (frontier (de H)) ∧
   IsConnected (frontier (de H)):=by
 intro ag de
 let e:=Complex.equivRealProdCLM.toHomeomorph
 have a5:frontier (de H)=e '' frontier (ag H):=
  (e.image_frontier _).symm
 refine ⟨e.isOpenMap _ (b2 H),?_,?_⟩
 ·rw [a5]
  exact ((fM H).of_isClosed_subset
   isClosed_frontier frontier_subset_closure).image e.continuous
 ·rw [a5]
  exact (pw H).image e e.continuous.continuousOn
lemma a7o {I:Type} (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 ∀ (hH:Pairwise (Disjoint on fun i=>closure (ag (H i)))),Pairwise (Disjoint on fun i=>closure (de (H i))):=by
 intro ag de hH
 let e:=Complex.equivRealProdCLM.toHomeomorph
 intro i j hij
 change Disjoint (closure (e '' ag (H i)))
  (closure (e '' ag (H j)))
 rw [← e.image_closure,← e.image_closure]
 exact Set.disjoint_image_of_injective e.injective (hH hij)
set_option maxHeartbeats 480000 in
lemma a9O {u χ:(ℝ × ℝ)->ℝ} {z:ℝ × ℝ} (hu:DifferentiableAt ℝ u z) (hχ:DifferentiableAt ℝ χ z) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 cK (kH u χ (b9 h δ θ)) z =
   iQ h δ (χ z) θ (u z) (cK u z) (cK χ z):=by
 intro kH kg b9 cK iQ
 have xk: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ),ContDiff ℝ (⊤: ℕ∞) (b9 h δ θ):=@xk
 have aMu: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u χ:E->ℝ} {P:ℝ->ℝ} {x:E} {du dχ:E →L[ℝ] ℝ} {p:ℝ} (hu:HasFDerivAt u du x) (hχ:HasFDerivAt χ dχ x) (hP:HasDerivAt P p (u x)),HasFDerivAt (kH u χ P) ((1 - χ x+χ x*p) • du+(P (u x) - u x) • dχ) x:=@aMu
 have hP:=((xk hh hδ c5 θ).differentiable (by simp) (u z)).hasDerivAt
 have hd:=(aMu hu.hasFDerivAt hχ.hasFDerivAt hP).fderiv
 ext <;> simp [cK,hd,iQ,smul_eq_mul]
end J
section J
open Finset
lemma ZK {n:ℕ} :
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 ∀ (p:n8 n),(c8 p).1≠(c8 p).2:=by
 intro n8 c8 p
 intro heq
 have h:=congrArg Fin.val heq
 exact (Nat.ne_of_lt p.2.isLt) h
lemma bi3 {n:ℕ} (i j:Fin n) (hij:i≠j) :
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 ∃ p:n8 n,c8 p=(i,j)∨c8 p=(j,i):=by
 intro n8 c8
 have hne:i.val≠j.val:=fun h=>hij (Fin.ext h)
 rcases lt_or_gt_of_ne hne with h | h
 ·refine ⟨⟨j,⟨i.val,h⟩⟩,Or.inl ?_⟩
  rfl
 ·refine ⟨⟨i,⟨j.val,h⟩⟩,Or.inr ?_⟩
  rfl
lemma axY (x y:ℕ->ℝ) (n:ℕ) :
 let lK (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  ∑ j∈Finset.range n,∑ i∈Finset.range j,|x i*y j - x j*y i|
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 lK x y n =
   ∑ p:n8 n,|x p.2.val*y p.1.val - x p.1.val*y p.2.val|:=by
 intro lK n8
 rw [Fintype.sum_sigma]
 unfold lK
 rw [Finset.sum_range]
 apply sum_congr rfl
 intro j _
 exact Finset.sum_range (fun i:ℕ => |x i*y j.val - x j.val*y i|)
end J
lemma a8i {h δ:ℝ} (hh:0<h) (θ:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 Function.Periodic (deriv (b9 h δ θ)) h:=by
 intro kg b9
 intro x
 have heq:(fun t=>b9 h δ θ (t+h)) =
   (fun t=>b9 h δ θ t+h):=
  funext (aoU hh δ θ)
 have hd:=congrArg (fun f:ℝ->ℝ=>deriv f x) heq
 simpa only [deriv_comp_add_const,deriv_add_const] using hd
lemma aaP {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 ∃ C:ℝ,0≤C ∧ ∀ (χ x:ℝ),χ∈Icc 0 1 →
   0≤(1 - χ)+χ*deriv (b9 h δ θ) x ∧
   (1 - χ)+χ*deriv (b9 h δ θ) x≤C:=by
 intro kg b9
 have hc:=(xk hh hδ c5 θ).continuous_deriv (by simp)
 obtain ⟨B,hB⟩:=((a8i hh θ).compact_of_continuous
  hh.ne' hc).exists_bound_of_continuousOn continuous_id.continuousOn
 let C:ℝ:=1+max B 0
 refine ⟨C,by dsimp [C];positivity,?_⟩
 intro χ x hχ
 have hd0:=QK hh hδ θ x
 have hdB:deriv (b9 h δ θ) x≤ max B 0:=
  (le_abs_self _).trans ((hB _ (mem_range_self x)).trans (le_max_left B 0))
 refine ⟨add_nonneg (sub_nonneg.mpr hχ.2) (mul_nonneg hχ.1 hd0),?_⟩
 have hmul:χ*deriv (b9 h δ θ) x≤ max B 0:=by
  calc
   _≤χ*max B 0:=mul_le_mul_of_nonneg_left hdB hχ.1
   _≤1*max B 0:=mul_le_mul_of_nonneg_right hχ.2 (le_max_right _ _)
   _=_:=one_mul _
 dsimp [C]
 linarith [hχ.1]
set_option maxHeartbeats 480000 in
lemma aYR {X:Type} [MeasurableSpace X] {μ:Measure X} (u v c:X->ℝ × ℝ) (x y χ:X->ℝ) (hu:Measurable u) (hv:Measurable v) (hc:Measurable c) (hx:Measurable x) (hy:Measurable y) (hχ:Measurable χ) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 ∀ (huv:Integrable (fun z => |cG (u z) (v z)|) μ) (huc:Integrable (fun z => |cG (u z) (c z)|) μ) (hcv:Integrable (fun z => |cG (c z) (v z)|) μ) (θ φ:ℝ),Integrable (fun z => |cG
   (iQ h δ (χ z) θ (x z) (u z) (c z))
   (iQ h δ (χ z) φ (y z) (v z) (c z))|) μ:=by
 intro kg b9 cG iQ huv huc hcv θ φ
 obtain ⟨A,hA0,hA⟩:=aaP hh hδ c5 θ
 obtain ⟨B,hB0,hB⟩:=aaP hh hδ c5 φ
 have uq:=((huv.const_mul (A*B)).add (huc.const_mul (h*A))).add
  (hcv.const_mul (h*B))
 have hmu:=Nz hh hδ c5 hχ measurable_const hx hu hc
  (θ:=fun _=>θ)
 have hmv:=Nz hh hδ c5 hχ measurable_const hy hv hc
  (θ:=fun _=>φ)
 apply uq.mono' (((hmu.fst.mul hmv.snd).sub (hmu.snd.mul hmv.fst)).abs.aestronglyMeasurable)
 apply Eventually.of_forall
 intro z
 rw [Real.norm_eq_abs,abs_abs]
 have hAz:=hA (χ z) (x z) ⟨kR z,kS z⟩
 have hBz:=hB (χ z) (y z) ⟨kR z,kS z⟩
 have he:=ZY (u z) (v z) (c z) hAz.1 hBz.1
  (BF hh δ θ (x z))
  (BF hh δ φ (y z))
 apply he.trans
 dsimp only [Pi.add_apply]
 gcongr <;> first | exact hAz.1 | exact hAz.2 | exact hBz.1 | exact hBz.2
lemma aYS {X:Type} [MeasurableSpace X] {μ:Measure X} (u v c:X->ℝ × ℝ) (x y χ:X->ℝ) (hu:Measurable u) (hv:Measurable v) (hc:Measurable c) (hx:Measurable x) (hy:Measurable y) (hχ:Measurable χ) (hu2:MemLp u 2 μ) (hv2:MemLp v 2 μ) (hc2:MemLp c 2 μ) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) (θ φ:ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 Integrable (fun z => |cG
   (iQ h δ (χ z) θ (x z) (u z) (c z))
   (iQ h δ (χ z) φ (y z) (v z) (c z))|) μ:=by
 intro kg b9 cG iQ
 exact aYR u v c x y χ hu hv hc hx hy hχ hh hδ c5 kR kS
  (x3 hu2 hv2)
  (x3 hu2 hc2)
  (x3 hc2 hv2) θ φ
set_option maxHeartbeats 480000 in
lemma aBh
  {G K₀:Set (ℝ × ℝ)} (hG:IsOpen G) (o6:IsCompact K₀) (o7:K₀⊆G)
  {f:(ℝ × ℝ)->ℝ} (hf:IntegrableOn f G) (hf0: ∀ z,0≤f z)
  {ε:ℝ} (hε:0<ε) :
  ∃ K:Set (ℝ × ℝ),IsCompact K∧K₀⊆interior K∧K⊆G ∧
   (∫ z in G \ K,f z)<ε:=by
 let:LocallyCompactSpace G:=hG.locallyCompactSpace
 let C:=CompactExhaustion.choice G
 let T:ℕ->Set (ℝ × ℝ):=fun n=>Subtype.val '' C n
 have hTc (n:ℕ):IsCompact (T n):=(C.isCompact n).image continuous_subtype_val
 have hTG (n:ℕ):T n⊆G:=by
  rintro z ⟨x,_,rfl⟩
  exact x.property
 have hD:Antitone (fun n=>G \ T n):=by
  intro m n hmn z hz
  exact ⟨hz.1,fun hzT=>hz.2 (image_mono (C.subset hmn) hzT)⟩
 have pa:(⋂ n,G \ T n) = ∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hzG:=(mem_iInter.mp hz 0).1
  obtain ⟨n,hn⟩:=C.exists_mem ⟨z,hzG⟩
  exact (mem_iInter.mp hz n).2 ⟨⟨z,hzG⟩,hn,rfl⟩
 have ht:Tendsto (fun n => ∫ z in G \ T n,f z) atTop (𝓝 0):=by
  have ht:=tendsto_setIntegral_of_antitone
   (fun n=>hG.measurableSet.diff (hTc n).isClosed.measurableSet) hD
   ⟨0,hf.mono_set sdiff_subset⟩
  simpa only [pa,setIntegral_empty] using ht
 obtain ⟨n,hn⟩:=(ht.eventually (eventually_lt_nhds hε)).exists
 have hA:IsCompact (K₀∪T n):=o6.union (hTc n)
 obtain ⟨V,hV,hAV,hVG,hVc⟩:=exists_open_between_and_isCompact_closure hA hG
  (union_subset o7 (hTG n))
 refine ⟨closure V,hVc,(subset_union_left.trans hAV).trans hV.subset_interior_closure,hVG,?_⟩
 apply lt_of_le_of_lt _ hn
 apply setIntegral_mono_set (hf.mono_set sdiff_subset) (Eventually.of_forall hf0)
 exact Eventually.of_forall (fun z hz=>⟨hz.1,fun hzT =>
  hz.2 (subset_closure (hAV (Or.inr hzT)))⟩)
section J
open scoped ContDiff Manifold
lemma axf {f:(ℝ × ℝ)->ℝ} (hf:ContDiff ℝ ∞ f) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 Continuous (cK f):=by
 intro cK
 have hd:Continuous (fderiv ℝ f):=(hf.fderiv_right (m:=∞) (by simp)).continuous
 exact (hd.clm_apply continuous_const).prodMk (hd.clm_apply continuous_const)
lemma aMn {f:(ℝ × ℝ)->ℝ} (hf:HasCompactSupport f) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 HasCompactSupport (cK f):=by
 intro cK
 apply hf.mono'
 intro z hz
 by_contra hzf
 have hd:fderiv ℝ f z=0:=fderiv_of_notMem_tsupport ℝ hzf
 exact hz (by simp [cK,hd])
end J
section J
open scoped ContDiff
lemma a4W (f:(ℝ × ℝ)->ℝ) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 Measurable (cK f):=by
 intro cK
 exact (measurable_fderiv_apply_const ℝ f (1,0)).prodMk
  (measurable_fderiv_apply_const ℝ f (0,1))
end J
section J
open scoped ContDiff Manifold
lemma aEV :
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 ∀ (aD:bt) {f:(ℝ × ℝ)->ℝ} (hf:ContDiff ℝ ∞ f) (cH:HasCompactSupport f) {a b:ℝ} (hab:a<b),∃ t∈Ioo a b,∀ z,f z=t->fderiv ℝ f z≠0:=by
 intro bt aD f hf cH a b hab
 let e:=Complex.equivRealProdCLM
 let g:ℂ->ℝ:=f∘e
 have hg:ContDiff ℝ ∞ g:=hf.comp e.contDiff
 have hgc:HasCompactSupport g:=cH.comp_homeomorph e.toHomeomorph
 obtain ⟨t,ht,iL⟩:=aev aD hg hgc hab
 refine ⟨t,ht,?_⟩
 intro z hz hzero
 apply iL (e.symm z) (by simpa only [g,Function.comp_apply,e.apply_symm_apply] using hz)
 change fderiv ℝ (f∘e) (e.symm z)=0
 rw [fderiv_comp (e.symm z) (hf.differentiable (by simp) _) e.differentiableAt,
  e.fderiv,e.apply_symm_apply,hzero,ContinuousLinearMap.zero_comp]
lemma aeG
  {A O:Set (ℝ × ℝ)} (hA:IsCompact A) (hO:IsOpen O) (hAO:A⊆O) :
  ∃ f:(ℝ × ℝ)->ℝ,ContDiff ℝ ∞ f∧HasCompactSupport f ∧
   tsupport f⊆O∧(∀ z,f z∈Icc 0 1)∧(∀ᶠ z in 𝓝ˢ A,f z=1):=by
 obtain ⟨V,hV,hAV,hVO,hVc⟩:=exists_open_between_and_isCompact_closure hA hO hAO
 obtain ⟨f,hzero,bK,eo⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
  (𝓘(ℝ,ℝ × ℝ)) hV.isClosed_compl hA.isClosed
  (disjoint_compl_left_iff_subset.mpr hAV) (n:=(⊤: ℕ∞))
 have fA:support (f:(ℝ × ℝ)->ℝ)⊆V:=by
  intro z hz
  by_contra hzV
  exact hz (hzero.self_of_nhdsSet z hzV)
 have hts:tsupport (f:(ℝ × ℝ)->ℝ)⊆closure V:=closure_mono fA
 exact ⟨f,contMDiff_iff_contDiff.mp f.contMDiff,
  hVc.of_isClosed_subset isClosed_closure hts,hts.trans hVO,eo,bK⟩
set_option maxHeartbeats 480000 in
lemma aE4 :
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 ∀ (aD:bt) {G K₀:Set (ℝ × ℝ)} (hG:IsOpen G) (hGc:IsCompact Gᶜ) (o6:IsClosed K₀) (o7:K₀⊆G) {f:(ℝ × ℝ)->ℝ} (hf:IntegrableOn f G) (hf0: ∀ z,0≤f z) {ε:ℝ} (hε:0<ε),∃ (ψ:(ℝ × ℝ)->ℝ) (t:ℝ) (K:Set (ℝ × ℝ)),
   ContDiff ℝ ∞ ψ∧HasCompactSupport ψ∧t∈Ioo 0 1 ∧
   (∀ z,ψ z=t->fderiv ℝ ψ z≠0)∧K={z | ψ z≤t} ∧
   IsClosed K∧K₀⊆interior K∧K⊆G∧IsCompact (closure Kᶜ) ∧
   (∫ z in G \ K,f z)<ε:=by
 intro bt aD G K₀ hG hGc o6 o7 f hf hf0 ε hε
 obtain ⟨A,hAc,_,hAG,cI⟩:=aBh hG isCompact_empty
  (empty_subset G) hf hf0 hε
 have hB:IsClosed (K₀∪A):=o6.union hAc.isClosed
 have hBG:K₀∪A⊆G:=union_subset o7 hAG
 obtain ⟨ψ,hψ,AU,aX5,_,bK⟩:=aeG hGc hB.isOpen_compl
  (fun z hzG hzB=>hzG (hBG hzB))
 obtain ⟨t,ht,fF⟩:=aEV aD hψ AU zero_lt_one
 let K:Set (ℝ × ℝ):={z | ψ z≤t}
 have hzero (z:ℝ × ℝ) (hz:z∈K₀∪A):ψ z=0:=
  image_eq_zero_of_notMem_tsupport (fun hs=>aX5 hs hz)
 have hBK:K₀∪A⊆K:=fun z hz=>by
  change ψ z≤t
  rw [hzero z hz]
  exact ht.1.le
 have au:IsClosed K:=isClosed_le hψ.continuous continuous_const
 have d0:K₀⊆interior K:=by
  have bh:{z | ψ z<t}⊆interior K:=by
   apply interior_maximal ?_ (isOpen_lt hψ.continuous continuous_const)
   intro z hz
   change ψ z≤t
   exact hz.le
  intro z hz
  apply bh
  change ψ z<t
  rw [hzero z (Or.inl hz)]
  exact ht.1
 have hKG:K⊆G:=by
  intro z hz
  by_contra hzG
  have h1:=bK.self_of_nhdsSet z hzG
  have hle:ψ z≤t:=hz
  rw [h1] at hle
  exact (not_le.mpr ht.2) hle
 have gJ:Kᶜ⊆tsupport ψ:=by
  intro z hz
  apply subset_tsupport
  change ψ z≠0
  intro heq
  apply hz
  change ψ z≤t
  rw [heq]
  exact ht.1.le
 refine ⟨ψ,t,K,hψ,AU,ht,fF,rfl,au,d0,hKG,
  AU.of_isClosed_subset isClosed_closure (closure_minimal gJ (isClosed_tsupport ψ)),?_⟩
 apply lt_of_le_of_lt _ cI
 apply setIntegral_mono_set (hf.mono_set sdiff_subset) (Eventually.of_forall hf0)
 exact Eventually.of_forall (fun z hz=>⟨hz.1,fun hzA=>hz.2 (hBK (Or.inr hzA))⟩)
lemma aB0 {G K:Set (ℝ × ℝ)} (hGc:IsCompact Gᶜ) (hK:IsClosed K) (hKG:K⊆G) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 ∃ χ:(ℝ × ℝ)->ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ ∧
   (∀ z,χ z∈Icc 0 1)∧(∀ᶠ z in 𝓝ˢ K,χ z=0) ∧
   (∀ᶠ z in 𝓝ˢ Gᶜ,χ z=1)∧MemLp (cK χ) 2 volume:=by
 intro cK
 obtain ⟨χ,hχ,Dq,fA,eo,bK⟩:=aeG hGc hK.isOpen_compl
  (fun z hzG hzK=>hzG (hKG hzK))
 refine ⟨χ,hχ,Dq,eo,?_,bK,
  (axf hχ).memLp_of_hasCompactSupport (aMn Dq)⟩
 apply eventually_nhdsSet_iff_forall.mpr
 intro z hz
 exact notMem_tsupport_iff_eventuallyEq.mp (fun hs=>fA hs hz)
end J
section J
open Metric
open scoped ContDiff
lemma qD (K:Set (ℝ × ℝ)) (z:ℂ) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 (z:Sphere)∈g0 K ↔ Complex.equivRealProdCLM z∈K:=by
 intro g0
 simp [g0,OnePoint.coe_injective.mem_set_image]
lemma pr (K:Set (ℝ × ℝ)) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 OnePoint.infty∈g0 K:=by
 intro g0
 simp [g0]
lemma a0u {K:Set (ℝ × ℝ)} (hK:IsClosed K) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 IsCompact (g0 K):=by
 intro g0
 apply IsClosed.isCompact
 exact (OnePoint.isOpen_image_coe.mpr
  (hK.isOpen_compl.preimage Complex.equivRealProdCLM.continuous)).isClosed_compl
lemma bgn {G:Set Sphere} {K:Set (ℝ × ℝ)} (aU:OnePoint.infty∈G) (hKG: ∀ z:ℂ,Complex.equivRealProdCLM z∈K->(z:Sphere)∈G) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 g0 K⊆G:=by
 intro g0
 intro x hx
 cases x using OnePoint.rec with
 | infty=>exact aU
 | coe z=>exact hKG z ((qD K z).mp hx)
lemma bbE
  {G C:Set Sphere} (π:Sphere->Sphere) (hCG:C⊆G)
  (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) :
  Disjoint (π '' C) (π '' Gᶜ):=by
 apply Set.disjoint_left.mpr
 rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
 rcases (hr x y).mp heq.symm with hxy | hxG
 ·exact hy (hxy ▸ hCG hx)
 ·exact hxG.1 (hCG hx)
lemma Yk
  {G C:Set Sphere} (π:Sphere->Sphere) (hπ:Continuous π)
  (hC:IsCompact C) (hCG:C⊆G)
  (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) :
  IsOpen (π '' C)ᶜ∧π '' Gᶜ⊆(π '' C)ᶜ ∧
   Disjoint (π ⁻¹' (π '' C)ᶜ) C:=by
 refine ⟨(hC.image hπ).isClosed.isOpen_compl,?_,?_⟩
 ·exact Set.disjoint_left.mp (bbE π hCG hr).symm
 ·exact Set.disjoint_left.mpr (fun x hx hc=>hx ⟨x,hc,rfl⟩)
lemma aBy
  {Q K:Set (ℝ × ℝ)} (hQ:IsClosed Q) (hK:IsCompact (closure Kᶜ)) :
  ∃ R:ℝ,0<R∧IsCompact (Q∩closedBall 0 R) ∧
   Q \ K=(Q∩closedBall 0 R) \ K:=by
 obtain ⟨R,hR,hbound⟩:=hK.isBounded.exists_pos_norm_lt
 refine ⟨R,hR,(isCompact_closedBall (0:ℝ × ℝ) R).of_isClosed_subset
  (hQ.inter isClosed_closedBall) inter_subset_right,?_⟩
 ext z
 constructor
 ·intro hz
  refine ⟨⟨hz.1,?_⟩,hz.2⟩
  apply ball_subset_closedBall
  simpa only [mem_ball,dist_zero_right] using hbound z (subset_closure hz.2)
 ·exact fun hz=>⟨hz.1.1,hz.2⟩
end J
end al
section J
open al
open scoped ContDiff Matrix.Norms.Elementwise
lemma rF
  {U:Set Sphere} {f:Sphere->Sphere} (hinj:InjOn f U)
  (hU:OnePoint.infty∈U) (hf:f OnePoint.infty=OnePoint.infty)
  {z:ℂ} (hz:(z:Sphere)∈U):f (z:Sphere)≠OnePoint.infty:=by
 intro h
 exact OnePoint.coe_ne_infty z (hinj hz hU (h.trans hf.symm))
end J
section J
open Asymptotics Bornology
lemma Wu {F:ℂ->ℂ} (hF: ∀ᶠ z in cobounded ℂ,DifferentiableAt ℂ F z) (ht:Tendsto (fun z=>F z - z) (cobounded ℂ) (𝓝 0)) :
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 AnalyticAt ℂ (mP F) 0:=by
 intro mP
 apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
 ·have hd:=(tendsto_inv₀_nhdsNE_zero (α:=ℂ)).eventually hF
  filter_upwards [hd,self_mem_nhdsWithin] with w hw hw0
  have hn:w≠0:=hw0
  have hi:DifferentiableAt ℂ (fun z:ℂ=>z⁻¹) w:=differentiableAt_inv hn
  have hh:=(hw.comp w hi).sub hi
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hn] with z hz
  exact Function.update_of_ne hz _ _
 ·exact continuousAt_update_same.mpr
   (ht.comp (tendsto_inv₀_nhdsNE_zero (α:=ℂ)))
lemma anC {F:ℂ->ℂ} (hF: ∀ᶠ z in cobounded ℂ,DifferentiableAt ℂ F z) (ht:Tendsto (fun z=>F z - z) (cobounded ℂ) (𝓝 0)) :
 ∃ (c:ℂ) (T:ℂ->ℂ),AnalyticAt ℂ T 0 ∧
   ∀ z:ℂ,z≠0->F z - z=c*z⁻¹+z⁻¹ ^ 2*T z⁻¹:=by
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 let u:=mP F
 have hu:AnalyticAt ℂ u 0:=Wu hF ht
 have hu0:u 0=0:=Function.update_self _ _ _
 let v:=dslope u 0
 let T:=dslope v 0
 have hv:AnalyticAt ℂ v 0:=EH hu
 refine ⟨v 0,T,EH hv,?_⟩
 intro z hz
 have h1:z⁻¹*v z⁻¹=u z⁻¹:=by
  simpa only [sub_zero,smul_eq_mul,hu0] using sub_smul_dslope u 0 z⁻¹
 have h2:z⁻¹*T z⁻¹=v z⁻¹ - v 0:=by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope v 0 z⁻¹
 have he:u z⁻¹=F z - z:=by
  dsimp only [u,mP]
  rw [Function.update_of_ne (inv_ne_zero hz),inv_inv]
 rw [he] at h1
 linear_combination -h1 - z⁻¹*h2
end J
lemma baX (F:ℂ->ℂ) :
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 let yr (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>(F w⁻¹)⁻¹) 0 0
 yr F =
   fun w=>w/(1+w*mP F w):=by
 intro mP yr
 funext w
 by_cases hw:w=0
 ·subst w
  simp [yr]
 ·simp only [yr,mP,
   Function.update_of_ne hw]
  have he:1+w*(F w⁻¹ - w⁻¹)=w*F w⁻¹:=by
   rw [mul_sub,mul_inv_cancel₀ hw]
   ring
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
   _=(w*w⁻¹)*(F w⁻¹)⁻¹:=by rw [mul_inv_cancel₀ hw,one_mul]
   _=_:=by ring
section J
open Bornology
lemma baW {F:ℂ->ℂ} (hF: ∀ᶠ z in Bornology.cobounded ℂ,DifferentiableAt ℂ F z) (ht:Tendsto (fun z=>F z - z) (Bornology.cobounded ℂ) (𝓝 0)) :
 let yr (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>(F w⁻¹)⁻¹) 0 0
 AnalyticAt ℂ (yr F) 0 ∧
   HasDerivAt (yr F) 1 0:=by
 intro yr
 let mP (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>F w⁻¹ - w⁻¹) 0 0
 have Wu: ∀ {F:ℂ->ℂ} (hF: ∀ᶠ z in cobounded ℂ,DifferentiableAt ℂ F z) (ht:Tendsto (fun z=>F z - z) (cobounded ℂ) (𝓝 0)),AnalyticAt ℂ (mP F) 0:=@Wu
 have baX: ∀ (F:ℂ->ℂ),yr F=fun w=>w/(1+w*mP F w):=@baX
 have hR:=Wu hF ht
 have iJ:1+(0:ℂ)*mP F 0≠0:=by simp
 rw [baX]
 constructor
 ·exact analyticAt_id.div (analyticAt_const.add (analyticAt_id.mul hR)) iJ
 ·have hd:=(hasDerivAt_id (0:ℂ)).div
   ((hasDerivAt_const (0:ℂ) (1:ℂ)).add ((hasDerivAt_id (0:ℂ)).mul hR.differentiableAt.hasDerivAt)) iJ
  convert (postTransparency:=.instances) hd using 1
  ·funext w
   rfl
  ·simp
end J
section J
open scoped ContDiff OnePoint
lemma apo (F:ℂ ≃ₜ ℂ) :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let yr (F:ℂ->ℂ):ℂ->ℂ:=
  Function.update (fun w=>(F w⁻¹)⁻¹) 0 0
 c3 F.onePointCongr OnePoint.infty=yr F:=by
 intro c3 yr
 funext w
 by_cases hw:w=0
 ·subst w
  simp [c3,yr,Homeomorph.onePointCongr_apply,
   chart,chartSymm,sphereInv,finiteCoord]
 ·simp only [yr,Function.update_of_ne hw]
  simp only [c3,Homeomorph.onePointCongr_apply,OnePoint.map_infty,OnePoint.map_some,ER,
   chartSymm,ite_true,sphereInv,OnePoint.elim_some,hw,ite_false]
  exact FA _
lemma asa (e:Sphere ≃ₜ Sphere) (he:e OnePoint.infty=OnePoint.infty) :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 ∀ (ha:AnalyticAt ℂ (c3 e OnePoint.infty) 0) (hd:deriv (c3 e OnePoint.infty) 0≠0),AnalyticAt ℂ (c3 e.symm OnePoint.infty) 0:=by
 intro c3 ha hd
 have hei:e.symm OnePoint.infty=OnePoint.infty:=by
  apply e.injective
  rw [e.apply_symm_apply,he]
 have hzero:c3 e OnePoint.infty 0=0:=by
  simp [c3,he,chartSymm,sphereInv,finiteCoord]
 have ht:Tendsto (fun z:ℂ=>e (chartSymm OnePoint.infty z)) (𝓝 0) (𝓝 (OnePoint.infty:Sphere)):=by
  have hc:ContinuousAt (fun z:ℂ=>e (chartSymm OnePoint.infty z)) 0:=
   e.continuous.continuousAt.comp (zo OnePoint.infty).continuousAt
  simpa [chartSymm,sphereInv,he] using hc.tendsto
 have hinv:(c3 e.symm OnePoint.infty∘c3 e OnePoint.infty)=ᶠ[𝓝 0] id:=by
  filter_upwards [ht.eventually (Cg OnePoint.infty)] with z hz
  change chart (e.symm OnePoint.infty) (e.symm (chartSymm OnePoint.infty
   (chart (e OnePoint.infty) (e (chartSymm OnePoint.infty z)))))=z
  rw [he,hz,e.symm_apply_apply,hei,PM]
 have hcomp:AnalyticAt ℂ (c3 e.symm OnePoint.infty∘c3 e OnePoint.infty) 0:=
  analyticAt_id.congr hinv.symm
 simpa only [hzero] using (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp hcomp
end J
section J
open al
open scoped Matrix.Norms.Elementwise Classical
set_option maxHeartbeats 480000 in
lemma IsConformalAt.a0P {f:Sphere->Sphere} {p:Sphere} (hf:IsConformalAt f p) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {c:ℝ} (hc:0<c) :
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 ∀ (hg:lD g p=c • (1:(Matrix (Fin 2) (Fin 2) ℝ))),fO g f p:=by
 intro c3 lD fO hg
 obtain ⟨dZ,a,ha,had⟩:=hf
 have hd:=had.hasFDerivAt.restrictScalars ℝ
 change HasFDerivAt (c3 f p) _ (chart p p) at hd
 have h1:fderiv ℝ (c3 f p) (chart p p) 1=a:=by
  rw [hd.fderiv]
  simp
 have hI:fderiv ℝ (c3 f p) (chart p p) Complex.I=Complex.I*a:=by
  rw [hd.fderiv]
  simp [smul_eq_mul]
 refine ⟨dZ,hd.differentiableAt,(a.re ^ 2+a.im ^ 2)/c,
  div_pos (Ku ha) hc,?_,?_,?_,?_⟩
 ·rw [h1,hg]
  norm_num [Matrix.smul_apply,Matrix.one_apply]
  exact (div_mul_cancel₀ _ hc.ne').symm
 ·rw [hI,hg]
  norm_num [Matrix.smul_apply,Matrix.one_apply,Complex.mul_re,Complex.mul_im]
  rw [div_mul_cancel₀ _ hc.ne']
  ring
 ·rw [h1,hI,hg]
  norm_num [Matrix.smul_apply,Matrix.one_apply,Complex.mul_re,Complex.mul_im]
  ring
 ·rw [h1,hI]
  simpa only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
   zero_mul,one_mul,zero_sub,zero_add,neg_mul,sub_neg_eq_add,← pow_two] using
   Ku ha
end J
section J
open al
open scoped Matrix.Norms.Elementwise ContDiff OnePoint Classical
set_option maxHeartbeats 480000 in
lemma a5H {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} {F:ℂ ≃ₜ ℂ} :
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let c3 (f:Sphere->Sphere) (p:Sphere):ℂ->ℂ:=
  fun z=>chart (f p) (f (chartSymm p z))
 let lD (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (p:Sphere):(Matrix (Fin 2) (Fin 2) ℝ):=by
  classical
  exact if p=OnePoint.infty then (4:ℝ) • (1:(Matrix (Fin 2) (Fin 2) ℝ)) else g (Complex.equivRealProdCLM (finiteCoord p))
 let fO (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (f:Sphere->Sphere) (p:Sphere):Prop:=
  ContinuousAt f p∧DifferentiableAt ℝ (c3 f p) (chart p p) ∧
   let A:=fderiv ℝ (c3 f p) (chart p p)
   ∃ scale:ℝ,0< scale ∧
    (A 1).re ^ 2+(A 1).im ^ 2=scale*lD g p 0 0 ∧
    (A Complex.I).re ^ 2+(A Complex.I).im ^ 2=scale*lD g p 1 1 ∧
    (A 1).re*(A Complex.I).re+(A 1).im*(A Complex.I).im=scale*lD g p 0 1 ∧
    0<(A 1).re*(A Complex.I).im - (A Complex.I).re*(A 1).im
 ∀ (eO: ∀ z:ℂ,fO g F.onePointCongr (z:Sphere)) (dM: ∃ R:ℝ,0<R ∧ ∀ z∉Metric.closedBall 0 R,
   g z=bT z • 1),∀ᶠ z in Bornology.cobounded ℂ,DifferentiableAt ℂ (F:ℂ->ℂ) z:=by
 intro bT c3 lD fO eO dM
 have wV: ∀ (z:ℝ × ℝ),0<bT z:=@wV
 have Jo: ∀ (F:ℂ ≃ₜ ℂ) (z:ℂ),c3 F.onePointCongr (z:Sphere)=F:=@Jo
 obtain ⟨R,_,hR⟩:=dM
 have hc:IsCompact (Complex.equivRealProdCLM ⁻¹' Metric.closedBall 0 R):=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
 rw [Metric.cobounded_eq_cocompact]
 filter_upwards [hc.compl_mem_cocompact] with z hz
 have hg:=hR (Complex.equivRealProdCLM z) hz
 have hm:=_root_.OMA.S_arxiv_2603_15098.fO.ajC (eO z)
  ⟨bT (Complex.equivRealProdCLM z),wV _,by
   simpa [lD,finiteCoord] using hg⟩
 obtain ⟨_,d,_,hd⟩:=hm
 have hd':HasDerivAt (F:ℂ->ℂ) d z:=by
  change HasDerivAt (c3 F.onePointCongr (z:Sphere)) d
   (chart (z:Sphere) (z:Sphere)) at hd
  simpa only [Jo,sE] using hd
 exact hd'.differentiableAt
end J
section J
open scoped ENNReal NNReal
variable (A Z:Type) [MeasurableSpace A] [StandardBorelSpace A]
 [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
set_option maxHeartbeats 480000 in
lemma aYo :
 let c6 (A:Type) (Z:Type) [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] (σ:Measure Z) (K:A->FiniteMeasure Z):ℝ≥0∞:=
  ⨅ (h:Z->ℝ≥0∞) (_:Measurable h)
   (_: ∀ a,1 ≤ ∫⁻ z,h z ∂(K a:Measure Z)),∫⁻ z,h z ^ 2 ∂σ
 let mw [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] (A Z:Type) [MeasurableSpace A] [StandardBorelSpace A]
   [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]:Prop:=
  ∀ (K:A->FiniteMeasure Z),Measurable K →
  ∀ (σ:Measure Z),IsFiniteMeasure σ →
  ∀ (c:ℝ≥0),0<c->(c:ℝ≥0∞)<c6 A Z σ K →
  ∃ (η:ProbabilityMeasure (FiniteMeasure Z)) (q:Z->ℝ≥0∞),
   Measurable q ∧
   (∀ᵐ v ∂(η:Measure (FiniteMeasure Z)),v∈range K) ∧
   (∀ E,MeasurableSet E →
    (∫⁻ v,(v:Measure Z) E ∂(η:Measure (FiniteMeasure Z)))=σ.withDensity q E) ∧
   (∫⁻ z,q z ^ 2 ∂σ)≤(c:ℝ≥0∞)⁻¹
 let mx [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] (A Z:Type) [MeasurableSpace A] [StandardBorelSpace A]
   [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]:Prop:=
  ∀ (K:A->FiniteMeasure Z) (hK:Measurable K),
  ∀ (η:ProbabilityMeasure (FiniteMeasure Z)),
   (∀ᵐ v ∂(η:Measure (FiniteMeasure Z)),v∈range K) →
   ∃ P:ProbabilityMeasure A,P.map hK.aemeasurable=η
 ∀ (gV:mw A Z) (hlift:mx A Z) (K:A->FiniteMeasure Z) (hK:Measurable K) (σ:Measure Z) [IsFiniteMeasure σ] (c:ℝ≥0) (hc:0<c) (eY:(c:ℝ≥0∞)<c6 A Z σ K),∃ (P:ProbabilityMeasure A) (q:Z->ℝ≥0∞),Measurable q ∧
   (∀ E,MeasurableSet E →
    (∫⁻ a,(K a:Measure Z) E ∂(P:Measure A))=σ.withDensity q E) ∧
   (∫⁻ z,q z ^ 2 ∂σ)≤(c:ℝ≥0∞)⁻¹:=by
 intro c6 mw mx gV hlift K hK σ _ c hc eY
 obtain ⟨η,q,hq,eo,f8,aF⟩:=gV K hK σ inferInstance c hc eY
 obtain ⟨P,hP⟩:=hlift K hK η eo
 refine ⟨P,q,hq,?_,aF⟩
 intro E hE
 have hev:Measurable (fun v:FiniteMeasure Z=>(v:Measure Z) E):=
  (Measure.measurable_coe hE).comp measurable_subtype_coe
 have hb:=f8 E hE
 rw [← hP,ProbabilityMeasure.toMeasure_map,lintegral_map hev hK] at hb
 exact hb
end J
lemma alm
  {X Z:Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
  {F:X->ProbabilityMeasure Z} (hF:Continuous F) :
  Measurable (fun x=>(F x:Measure Z)):=by
 apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
  (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
 intro S hS
 apply measurable_of_tendsto_metrizable
  (fun n=>((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
   (hS.apprSeq n)).comp hF).measurable)
 apply tendsto_pi_nhds.mpr
 intro x
 exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hS (F x:Measure Z)
section J
open TopologicalSpace Topology
open scoped NNReal BoundedContinuousFunction
set_option maxHeartbeats 480000 in
lemma P5
  (Z:Type) [TopologicalSpace Z] [MetrizableSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]:BorelSpace (ProbabilityMeasure Z):=by
 let:MetricSpace Z:=TopologicalSpace.metrizableSpaceMetric Z
 let:SeparableSpace (Z →ᵇ ℝ≥0):=
  (ContinuousMap.isometryEquivBoundedOfCompact Z ℝ≥0).surjective.denseRange.separableSpace
   (ContinuousMap.isometryEquivBoundedOfCompact Z ℝ≥0).continuous
 obtain ⟨b,hb⟩:=exists_dense_seq (Z →ᵇ ℝ≥0)
 let e:ProbabilityMeasure Z->(ℕ->ℝ≥0):=
  fun μ n=>μ.toFiniteMeasure.testAgainstNN (b n)
 have hec:Continuous e:=continuous_pi (fun n =>
  ProbabilityMeasure.continuous_testAgainstNN_eval (b n))
 have hei:Injective e:=by
  intro μ ν heq
  apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding Z).injective
  apply FiniteMeasure.injective_toWeakDualBCNN
  apply DFunLike.ext
  intro f
  change μ.toFiniteMeasure.testAgainstNN f=ν.toFiniteMeasure.testAgainstNN f
  exact hb.induction_on f
   (isClosed_eq μ.toFiniteMeasure.testAgainstNN_lipschitz.continuous
    ν.toFiniteMeasure.testAgainstNN_lipschitz.continuous)
   (fun n=>congrFun heq n)
 have he:IsClosedEmbedding e:=hec.isClosedEmbedding hei
 have hem:Measurable e:=by
  apply measurable_pi_iff.mpr
  intro n
  exact (Measure.measurable_lintegral ((ENNReal.continuous_coe.comp (b n).continuous).measurable)).ennreal_toNNReal.comp
   measurable_subtype_coe
 have hlo:(inferInstance:MeasurableSpace (ProbabilityMeasure Z))≤borel (ProbabilityMeasure Z):=by
  have h: @Measurable (ProbabilityMeasure Z) (Measure Z)
    (borel (ProbabilityMeasure Z)) inferInstance (fun μ=>(μ:Measure Z)):=by
   let:MeasurableSpace (ProbabilityMeasure Z):=borel (ProbabilityMeasure Z)
   let:BorelSpace (ProbabilityMeasure Z):=⟨rfl⟩
   exact alm continuous_id
  exact h.comap_le
 have hup:borel (ProbabilityMeasure Z)≤(inferInstance:MeasurableSpace (ProbabilityMeasure Z)):=by
  rw [he.isEmbedding.eq_induced,borel_comap,← BorelSpace.measurable_eq]
  exact hem.comap_le
 exact ⟨le_antisymm hlo hup⟩
lemma Ks
  (Z:Type) [TopologicalSpace Z] [MetrizableSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]:PolishSpace (ProbabilityMeasure Z):=by
 let:MetricSpace (ProbabilityMeasure Z):=TopologicalSpace.metrizableSpaceMetric _
 infer_instance
end J
section J
open Topology TopologicalSpace
set_option maxHeartbeats 480000 in
lemma a0L
  {A B:Type} [TopologicalSpace A] [IsCompletelyMetrizableSpace A]
  [TopologicalSpace B] [MetrizableSpace B] {f:A->B} (hf:IsEmbedding f) :
  IsGδ (range f):=by
 let:=upgradeIsCompletelyMetrizable A
 let:MetricSpace B:=metrizableSpaceMetric B
 let U:ℕ->Set B:=fun n => ⋃₀ {V:Set B | IsOpen V ∧
  ∀ a b:A,f a∈V->f b∈V->dist a b<1/(n+1:ℝ)}
 have hU: ∀ n,IsOpen (U n):=fun n=> isOpen_sUnion fun V hV=>hV.1
 have aq: ∀ n,range f⊆U n:=by
  intro n y hy
  obtain ⟨x,rfl⟩:=hy
  obtain ⟨V,hVo,hV⟩:=hf.isInducing.isOpen_iff.mp
   (Metric.isOpen_ball (x:=x) (ε:=(1/(n+1:ℝ))/2))
  refine mem_sUnion.mpr ⟨V,⟨hVo,?_⟩,?_⟩
  ·intro a b ha hb
   have ha':dist a x<(1/(n+1:ℝ))/2:=by
    have haa:a∈f ⁻¹' V:=ha
    rw [hV] at haa
    exact haa
   have hb':dist b x<(1/(n+1:ℝ))/2:=by
    have hbb:b∈f ⁻¹' V:=hb
    rw [hV] at hbb
    exact hbb
   linarith [dist_triangle_right a b x]
  ·have hx:x∈Metric.ball x ((1/(n+1:ℝ))/2):=
    Metric.mem_ball_self (by positivity)
   rwa [← hV] at hx
 have heq:range f=closure (range f) ∩ ⋂ n,U n:=by
  apply Subset.antisymm
  ·exact fun y hy=>⟨subset_closure hy,mem_iInter.mpr (fun n=>aq n hy)⟩
  ·intro y hy
   obtain ⟨ys,hys,br⟩:=mem_closure_iff_seq_limit.mp hy.1
   choose xs hxs using hys
   have LU:Tendsto (fun n=>f (xs n)) atTop (𝓝 y):=by
    simpa only [hxs] using br
   have hc:CauchySeq xs:=Metric.cauchySeq_iff.mpr (by
    intro ε hε
    obtain ⟨n,hn⟩:=exists_nat_one_div_lt hε
    obtain ⟨V,hV,hyV⟩:=mem_sUnion.mp (mem_iInter.mp hy.2 n)
    obtain ⟨N,hN⟩:=eventually_atTop.mp (LU (hV.1.mem_nhds hyV))
    exact ⟨N,fun i hi j hj=>(hV.2 _ _ (hN i hi) (hN j hj)).trans hn⟩)
   obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete hc
   exact ⟨x,tendsto_nhds_unique (hf.continuous.tendsto x |>.comp hx) LU⟩
 rw [heq]
 exact isClosed_closure.isGδ.inter (IsGδ.iInter_of_isOpen hU)
end J
section J
open Metric
open scoped ENNReal
lemma ZF {a b:ℝ} :
  (a:UnitAddCircle)=(b:UnitAddCircle) ↔ ∃ k:ℤ,a=b+(k:ℝ):=by
 rw [← AddCommGroup.modEq_iff_eq_mod_zmultiples,AddCommGroup.modEq_comm,
  AddCommGroup.modEq_iff_eq_add_zsmul]
 simp only [zsmul_eq_mul,mul_one]
lemma biV {Z:Type} (f:Z->ℝ) (t:ℝ) :
  {x | (f x:UnitAddCircle)=(t:UnitAddCircle)} =
   ⋃ k:ℤ,{x | f x=t+(k:ℝ)}:=by
 ext x
 simp only [mem_ofPred_eq,mem_iUnion,ZF]
lemma ZG
  {Z:Type} (f:Z->ℝ) (D:Set Z) (t:ℝ) :
  D∩{x | (f x:UnitAddCircle)=(t:UnitAddCircle)} =
   ⋃ k:ℤ,D∩{x | f x=t+(k:ℝ)}:=by
 rw [biV,inter_iUnion]
lemma aYc:(⋃ k:ℤ,Ico (k:ℝ) ((k:ℝ)+1))=univ:=by
 apply Set.eq_univ_of_forall
 intro x
 exact mem_iUnion.mpr ⟨⌊x⌋,Int.floor_le x,Int.lt_floor_add_one x⟩
lemma a7n :
  Pairwise (Disjoint on fun k:ℤ=>Ico (k:ℝ) ((k:ℝ)+1)):=by
 intro i j hij
 apply Set.disjoint_left.mpr
 rintro x ⟨hxi,ahZ⟩ ⟨hxj,bkE⟩
 rcases lt_or_gt_of_ne hij with hlt | hgt
 ·have gn:i+1≤j:=by omega
  have hcast:(i:ℝ)+1≤(j:ℝ):=by exact_mod_cast gn
  linarith
 ·have gn:j+1≤ i:=by omega
  have hcast:(j:ℝ)+1≤(i:ℝ):=by exact_mod_cast gn
  linarith
lemma a2p (L:ℝ->ℝ≥0∞) (hL:Measurable L) :
 let wL (L:ℝ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∑' k:ℤ,L (t+(k:ℝ))
 ∫⁻ t in Ico (0:ℝ) 1,wL L t = ∫⁻ t,L t:=by
 intro wL
 unfold wL
 have hm (k:ℤ):AEMeasurable (fun t:ℝ=>L (t+(k:ℝ)))
   (volume.restrict (Ico (0:ℝ) 1)):=
  (hL.comp (measurable_id.add_const (k:ℝ))).aemeasurable
 rw [lintegral_tsum hm]
 have Mp (k:ℤ) :
   ∫⁻ t in Ico (0:ℝ) 1,L (t+(k:ℝ)) =
    ∫⁻ t in Ico (k:ℝ) ((k:ℝ)+1),L t:=by
  have h:=(measurePreserving_add_right volume (k:ℝ)).setLIntegral_comp_emb
   (Homeomorph.addRight (k:ℝ)).isClosedEmbedding.measurableEmbedding L (Ico 0 1)
  simpa only [image_add_const_Ico,zero_add,add_comm (1:ℝ) (k:ℝ)] using h
 simp_rw [Mp]
 rw [← lintegral_iUnion (fun _:ℤ=> measurableSet_Ico) a7n,
  aYc,Measure.restrict_univ]
lemma Xg {D:Set ℂ} (hD:IsOpen D)
  {f:ℂ->ℝ} (hf:ContinuousOn f D) (t:ℝ) :
  MeasurableSet (D∩{z | f z=t}):=by
 classical
 have hm:Measurable (D.piecewise f (fun _=>0)):=
  hf.measurable_piecewise continuousOn_const hD.measurableSet
 have heq:D∩{z | f z=t} =
   D∩(D.piecewise f (fun _=>0)) ⁻¹' {t}:=by
  ext z
  by_cases hz:z∈D <;> simp [hz]
 rw [heq]
 exact hD.measurableSet.inter (hm (measurableSet_singleton t))
lemma bjp {D:Set ℂ} (hD:IsOpen D) {f:ℂ->ℝ} (hf:ContinuousOn f D) (q:ℂ->ℝ≥0∞) (t:ℝ) :
 let wL (L:ℝ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∑' k:ℤ,L (t+(k:ℝ))
 let iu (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | f z=t},q z ∂(μH[1]:Measure ℂ)
 let u7 (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | (f z:UnitAddCircle)=(t:UnitAddCircle)},
   q z ∂(μH[1]:Measure ℂ)
 u7 D f q t =
   wL (iu D f q) t:=by
 intro wL iu u7
 unfold u7 wL iu
 rw [ZG]
 apply lintegral_iUnion (fun k:ℤ=>Xg hD hf (t+(k:ℝ)))
 intro i j hij
 apply Set.disjoint_left.mpr
 rintro z ⟨_,hzi⟩ ⟨_,hzj⟩
 change f z=t+(i:ℝ) at hzi
 change f z=t+(j:ℝ) at hzj
 apply hij
 exact_mod_cast (show (i:ℝ)=(j:ℝ) by linarith)
lemma akg (L:ℝ->ℝ≥0∞) (hL:AEMeasurable L volume) :
 let wL (L:ℝ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∑' k:ℤ,L (t+(k:ℝ))
 (∫⁻ t in Ico (0:ℝ) 1,wL L t) = ∫⁻ t,L t:=by
 intro wL
 have a2p: ∀ (L:ℝ->ℝ≥0∞) (hL:Measurable L),∫⁻ t in Ico (0:ℝ) 1,wL L t = ∫⁻ t,L t:=@a2p
 have US (k:ℤ) :
   ∀ᵐ t ∂volume,L (t+(k:ℝ))=hL.mk L (t+(k:ℝ)):=
  (measurePreserving_add_right volume (k:ℝ)).quasiMeasurePreserving.ae hL.ae_eq_mk
 have heq:wL L=ᵐ[volume.restrict (Ico (0:ℝ) 1)]
   wL (hL.mk L):=by
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr US)] with t ht
  exact tsum_congr ht
 rw [lintegral_congr_ae heq,a2p _ hL.measurable_mk,
  ← lintegral_congr_ae hL.ae_eq_mk]
lemma bju {D:Set ℂ} (hD:IsOpen D) {f:ℂ->ℝ} (hf:ContinuousOn f D) (q:ℂ->ℝ≥0∞) :
 let iu (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | f z=t},q z ∂(μH[1]:Measure ℂ)
 let u7 (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | (f z:UnitAddCircle)=(t:UnitAddCircle)},
   q z ∂(μH[1]:Measure ℂ)
 let sB (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞):Prop:=
  AEMeasurable (iu D f q) volume ∧
   (∫⁻ t,iu D f q t) =
    ∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖
 ∀ (aP:sB D f q),AEMeasurable (u7 D f q)
    (volume.restrict (Ico (0:ℝ) 1)) ∧
   (∫⁻ t in Ico (0:ℝ) 1,u7 D f q t) =
    ∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖:=by
 intro iu u7 sB aP
 let wL (L:ℝ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∑' k:ℤ,L (t+(k:ℝ))
 have heq:u7 D f q =
   wL (iu D f q):=
  funext (bjp hD hf q)
 rw [heq]
 constructor
 ·apply AEMeasurable.restrict
  exact AEMeasurable.tsum (fun k:ℤ=>aP.1.comp_quasiMeasurePreserving
   (measurePreserving_add_right volume (k:ℝ)).quasiMeasurePreserving)
 ·rw [akg _ aP.1,aP.2]
end J
section J
open scoped ENNReal
lemma azE (a b:ℝ≥0∞):a*b≤a ^ 2+b ^ 2:=by
 rcases le_total a b with h | h
 ·calc
  a*b≤b*b:=mul_le_mul' h le_rfl
  _≤a ^ 2+b ^ 2:=by rw [← pow_two];exact le_add_self
 ·calc
  a*b≤a*a:=mul_le_mul' le_rfl h
  _≤a ^ 2+b ^ 2:=by rw [← pow_two];exact le_self_add
lemma bjC {D:Set ℂ} {f:ℂ->ℝ} {q:ℂ->ℝ≥0∞} :
 let iu (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | f z=t},q z ∂(μH[1]:Measure ℂ)
 let sB (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞):Prop:=
  AEMeasurable (iu D f q) volume ∧
   (∫⁻ t,iu D f q t) =
    ∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖
 ∀ (aP:sB D f q) (hq:Measurable q) (hq2:(∫⁻ z in D,q z ^ 2) < ∞) (hf2:(∫⁻ z in D,(ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2) < ∞),(∫⁻ t,iu D f q t) < ∞:=by
 intro iu sB aP hq hq2 hf2
 rw [aP.2]
 have hb:(∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖) ≤
   (∫⁻ z in D,q z ^ 2) + ∫⁻ z in D,(ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2:=by
  calc
   _ ≤ ∫⁻ z in D,(q z ^ 2+(ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2):=
    lintegral_mono fun z=>azE _ _
   _=_:=lintegral_add_left (hq.pow_const 2) _
 exact hb.trans_lt (ENNReal.add_lt_top.mpr ⟨hq2,hf2⟩)
set_option maxHeartbeats 480000 in
lemma aGO :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 let iu (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | f z=t},q z ∂(μH[1]:Measure ℂ)
 let sB (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞):Prop:=
  AEMeasurable (iu D f q) volume ∧
   (∫⁻ t,iu D f q t) =
    ∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖
 let dk:Prop:=
  ∀ (D:Set ℂ),IsOpen D -> ∀ (f:ℂ->ℝ),ContDiffOn ℝ 1 f D →
   ∀ (q:ℂ->ℝ≥0∞),Measurable q-> sB D f q
 ∀ (aP:dk) (aD:bt) {D:Set ℂ} (hD:IsOpen D) {f:ℂ->ℝ} (hf:ContDiff ℝ (↑(⊤: ℕ∞)) f) (cH:HasCompactSupport f) (q:ℂ->ℝ≥0∞) (hq:Measurable q) (hq2:(∫⁻ z in D,q z ^ 2) < ∞) (hf2:(∫⁻ z in D,(ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2) < ∞) {a b:ℝ} (hab:a<b),∃ t∈Ioo a b,fb f t∧iu D f q t < ∞:=by
 intro fb bt iu sB dk aP aD D hD f hf cH q hq hq2 hf2 a b hab
 have hc:=aP D hD f (hf.of_le (by simp)).contDiffOn q hq
 have bj:=bjC hc hq hq2 hf2
 have aI:volume {t | iu D f q t = ∞}=0:=by
  have ha:=ae_lt_top' hc.1 bj.ne
  rw [ae_iff] at ha
  simpa only [not_lt,top_le_iff] using ha
 have qV:=aD f hf cH
 have dK:volume ((f '' {z | fderiv ℝ f z=0}) ∪
   {t | iu D f q t = ∞})=0:=measure_union_null qV aI
 have lT:0<volume (Ioo a b \ ((f '' {z | fderiv ℝ f z=0}) ∪
   {t | iu D f q t = ∞})):=by
  rw [measure_sdiff_null dK,Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
 obtain ⟨t,ht,cj⟩:=nonempty_of_measure_ne_zero lT.ne'
 refine ⟨t,ht,?_,?_⟩
 ·intro z hz hzero
  exact cj (Or.inl ⟨z,hzero,hz⟩)
 ·exact lt_top_iff_ne_top.mpr (fun ht=>cj (Or.inr ht))
lemma bfH {f:ℂ->ℝ}
  (hf:ContDiff ℝ (↑(⊤: ℕ∞)) f) (cH:HasCompactSupport f) :
  (∫⁻ z,(ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2) < ∞:=by
 have hd:Continuous (fderiv ℝ f):=(hf.fderiv_right (m:=(↑(⊤: ℕ∞))) (by simp)).continuous
 have dZ:Continuous (fun z => ‖fderiv ℝ f z‖ ^ 2):=hd.norm.pow 2
 have gJ:HasCompactSupport (fun z => ‖fderiv ℝ f z‖ ^ 2):=by
  apply cH.mono'
  intro z hz
  by_contra hzf
  have hd:=fderiv_of_notMem_tsupport ℝ hzf
  apply hz
  change ‖fderiv ℝ f z‖ ^ 2=0
  rw [hd]
  simp
 have hint:Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2):=
  dZ.integrable_of_hasCompactSupport gJ
 have bj:=(hasFiniteIntegral_iff_ofReal
  (Eventually.of_forall (fun z=> sq_nonneg ‖fderiv ℝ f z‖))).mp hint.hasFiniteIntegral
 simpa only [ENNReal.ofReal_pow (norm_nonneg _)] using bj
set_option maxHeartbeats 480000 in
lemma aCq :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 let iu (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | f z=t},q z ∂(μH[1]:Measure ℂ)
 let sB (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞):Prop:=
  AEMeasurable (iu D f q) volume ∧
   (∫⁻ t,iu D f q t) =
    ∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖
 let dk:Prop:=
  ∀ (D:Set ℂ),IsOpen D -> ∀ (f:ℂ->ℝ),ContDiffOn ℝ 1 f D →
   ∀ (q:ℂ->ℝ≥0∞),Measurable q-> sB D f q
 ∀ (aP:dk) (aD:bt) {A O:Set ℂ} (hA:IsCompact A) (hO:IsOpen O) (hAO:A⊆O) (q:ℂ->ℝ≥0∞) (hq:Measurable q) (hq2:(∫⁻ z,q z ^ 2) < ∞),∃ (f:ℂ->ℝ) (t:ℝ),ContDiff ℝ (↑(⊤: ℕ∞)) f∧HasCompactSupport f ∧
   tsupport f⊆O∧(∀ z,f z∈Icc 0 1)∧t∈Ioo 0 1 ∧
   IsOpen {z | t<f z}∧A⊆{z | t<f z} ∧
   IsCompact (closure {z | t<f z})∧closure {z | t<f z}⊆O ∧
   IsCompact {z | f z=t}∧fb f t ∧
   frontier {z | t<f z}⊆{z | f z=t} ∧
   iu univ f q t < ∞:=by
 intro fb bt iu sB dk aP aD A O hA hO hAO q hq hq2
 obtain ⟨f,hf,cH,gJ,eo,bK⟩:=K4 hA hO hAO
 obtain ⟨t,ht,iL,aH⟩:=aGO aP aD isOpen_univ
  hf cH q hq (by simpa only [Measure.restrict_univ] using hq2)
  (by simpa only [Measure.restrict_univ] using bfH hf cH)
  zero_lt_one
 have na:=abx (f:=f) ht.1
 refine ⟨f,t,hf,cH,gJ,eo,ht,isOpen_lt continuous_const hf.continuous,
  ?_,cH.of_isClosed_subset isClosed_closure na,na.trans gJ,
  ajB hf.continuous cH ht.1.ne',iL,?_,aH⟩
 ·intro z hz
  change t<f z
  rw [bK.self_of_nhdsSet z hz]
  exact ht.2
 ·intro z hz
  exact (frontier_lt_subset_eq continuous_const hf.continuous hz).symm
end J
namespace al
section J
open Finset Matrix
open scoped ContDiff Matrix.Norms.Elementwise
lemma afp (f:(ℝ × ℝ)->ℝ) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg: ∀ z,(g z).PosDef) (z:ℝ × ℝ) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 0≤cU f g z:=by
 intro cK gF cU
 exact KH _ (hg z)
lemma FN (f:(ℝ × ℝ)->ℝ) (z:ℝ × ℝ) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 cU f (fun z=>bT z • 1) z =
   (cK f z).1 ^ 2+(cK f z).2 ^ 2:=by
 intro cK gF bT cU
 have KG: ∀ (a b:ℝ),gF ![a,b] 1=a ^ 2+b ^ 2:=@KG
 have wV: ∀ (z:ℝ × ℝ),0<bT z:=@wV
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 have xq: ∀ (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)),gF v g=f5 (Matrix.vecMulVec v v) g:=@xq
 have Ir: ∀ (A:(Matrix (Fin 2) (Fin 2) ℝ)) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {c:ℝ} (hc:0<c),f5 A (c • g)=f5 A g:=@Ir
 unfold cU
 rw [xq,
  Ir _ Matrix.PosDef.one (wV z),
  ← xq,KG]
lemma acs {X:Type} [TopologicalSpace X] {D:Set X} {A g:X->(Matrix (Fin 2) (Fin 2) ℝ)} (hA:ContinuousOn A D) (hg:ContinuousOn g D) (hPD: ∀ x∈D,(g x).PosDef) :
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 ContinuousOn (fun x=>f5 (A x) (g x)) D:=by
 intro f5
 have hi:ContinuousOn (fun x=>(g x).det⁻¹) D:=
  (continuous_id.matrix_det.comp_continuousOn hg).inv₀
   (fun x hx=>(hPD x hx).det_pos.ne')
 have TF:ContinuousOn (fun x=>(g x).det⁻¹ • (g x).adjugate) D:=
  hi.smul (continuous_id.matrix_adjugate.comp_continuousOn hg)
 have hm:ContinuousOn (fun x=>((g x).det⁻¹ • (g x).adjugate)*A x) D:=
  TF.mul hA
 have ht:ContinuousOn (fun x=>Matrix.trace (((g x).det⁻¹ • (g x).adjugate)*A x)) D:=
  (continuous_id.matrix_trace:Continuous (Matrix.trace:(Matrix (Fin 2) (Fin 2) ℝ)->ℝ)).comp_continuousOn hm
 simpa only [f5,Matrix.inv_def,Ring.inverse_eq_inv,Pi.mul_def,Function.comp_apply,id_eq] using
  ht.mul (continuous_id.matrix_det.comp_continuousOn hg).sqrt
set_option maxHeartbeats 480000 in
lemma awS {Ω:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) {f:(ℝ × ℝ)->ℝ} (hf:ContDiffOn ℝ ∞ f Ω) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 ContinuousOn (cU f g) Ω:=by
 intro cK gF cU
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 have xq: ∀ (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)),gF v g=f5 (Matrix.vecMulVec v v) g:=@xq
 have acs: ∀ {X:Type} [TopologicalSpace X] {D:Set X} {A g:X->(Matrix (Fin 2) (Fin 2) ℝ)} (hA:ContinuousOn A D) (hg:ContinuousOn g D) (hPD: ∀ x∈D,(g x).PosDef),ContinuousOn (fun x=>f5 (A x) (g x)) D:=@acs
 have hx:ContinuousOn (fun z=>(cK f z).1) Ω:=
  (hf.fderiv_of_isOpen (m:=∞) hΩ (by simp)).continuousOn.clm_apply continuousOn_const
 have hy:ContinuousOn (fun z=>(cK f z).2) Ω:=
  (hf.fderiv_of_isOpen (m:=∞) hΩ (by simp)).continuousOn.clm_apply continuousOn_const
 have hv:ContinuousOn (fun z => ![(cK f z).1,(cK f z).2]) Ω:=by
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  ·exact hx
  ·exact hy
 have hA:ContinuousOn (fun z=>Matrix.vecMulVec
   ![(cK f z).1,(cK f z).2]
   ![(cK f z).1,(cK f z).2]) Ω:=by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (continuousOn_pi.mp hv i).mul (continuousOn_pi.mp hv j)
 change ContinuousOn (fun z=>gF
  ![(cK f z).1,(cK f z).2] (g z)) Ω
 simpa only [xq] using
  acs hA hg.continuousOn (fun z _=>hPD z)
lemma aYC {Ω Q:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsCompact Q) (j7:Q⊆Ω) {f:(ℝ × ℝ)->ℝ} (hf:ContDiffOn ℝ ∞ f Ω) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 IntegrableOn (cU f g) Q:=by
 intro cK gF cU
 exact ((awS hΩ hf hg hPD).mono j7).integrableOn_compact hQ
lemma ai2 {μ:Measure (ℝ × ℝ)} {f:(ℝ × ℝ)->ℝ} :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let cU (f:(ℝ × ℝ)->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(cK f z).1,(cK f z).2] (g z)
 ∀ (hf:MemLp (cK f) 2 μ),Integrable (cU f (fun z=>bT z • 1)) μ:=by
 intro cK gF bT cU hf
 have FN: ∀ (f:(ℝ × ℝ)->ℝ) (z:ℝ × ℝ),cU f (fun z=>bT z • 1) z=(cK f z).1 ^ 2+(cK f z).2 ^ 2:=@FN
 have hx:=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hf
 have hy:=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hf
 have hxx:MemLp (fun z=>(cK f z).1*(cK f z).1) 1 μ:=hx.mul hx
 have hyy:MemLp (fun z=>(cK f z).2*(cK f z).2) 1 μ:=hy.mul hy
 have hi:=(memLp_one_iff_integrable.mp hxx).add (memLp_one_iff_integrable.mp hyy)
 refine hi.congr (Eventually.of_forall fun z => ?_)
 simpa only [pow_two,Pi.add_apply] using (FN f z).symm
lemma a2W
  {X:Type} [MeasurableSpace X] {μ:Measure X}
  {Q G K E:Set X} (hQ:MeasurableSet Q) (hG:MeasurableSet G)
  (hK:MeasurableSet K) (hE:MeasurableSet E) (hEK:E⊆K)
  (aKT:Q∩K⊆G) {f u T:X->ℝ}
  (hf:IntegrableOn f Q μ) (hu:IntegrableOn u G μ)
  (hT:IntegrableOn T (Q \ K) μ) (hu0: ∀ x∈G,0≤u x)
  (d0: ∀ x∈Q∩K,f x=u x) (cI: ∀ x∈Q \ K,f x≤T x)
  {ε:ℝ} (hε:(∫ x in Q \ K,T x ∂μ)<ε) :
  (∫ x in Q \ E,f x ∂μ)<(∫ x in G \ E,u x ∂μ)+ε:=by
 have gl:(Q \ E) \ K=Q \ K:=by
  ext x
  constructor
  ·exact fun hx=>⟨hx.1.1,hx.2⟩
  ·exact fun hx=>⟨⟨hx.1,fun he=>hx.2 (hEK he)⟩,hx.2⟩
 have heq:(∫ x in (Q \ E)∩K,f x ∂μ) = ∫ x in (Q \ E)∩K,u x ∂μ:=
  setIntegral_congr_fun ((hQ.diff hE).inter hK)
   (fun x hx=>d0 x ⟨hx.1.1,hx.2⟩)
 have kP:=integral_inter_add_sdiff hK (hf.mono_set (s:=Q \ E) sdiff_subset)
 rw [gl,heq] at kP
 have ht:(∫ x in Q \ K,f x ∂μ)<ε:=
  (setIntegral_mono_on (hf.mono_set sdiff_subset) hT (hQ.diff hK) cI).trans_lt hε
 have hc:(∫ x in (Q \ E)∩K,u x ∂μ) ≤ ∫ x in G \ E,u x ∂μ:=
  setIntegral_mono_set (hu.mono_set sdiff_subset)
   ((ae_restrict_mem (hG.diff hE)).mono (fun x hx=>hu0 x hx.1))
   (Eventually.of_forall (fun x hx=>⟨aKT ⟨hx.1.1,hx.2⟩,hx.1.2⟩))
 linarith
end J
end al
section J
open scoped ENNReal
lemma MZ
  {A:Type} [MeasurableSpace A] {μ:Measure A} {f:A->ℝ} (hf:MemLp f 2 μ) :
  (∫x,f x ^ 2 ∂μ)=(eLpNorm f 2 μ).toReal ^ 2:=by
 calc
  _ = ∫x,inner ℝ (hf.toLp f x) (hf.toLp f x) ∂μ:=by
   apply integral_congr_ae
   filter_upwards [hf.coeFn_toLp] with x hx
   simp only [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  _=inner ℝ (hf.toLp f) (hf.toLp f):=(L2.inner_def _ _).symm
  _ = ‖hf.toLp f‖ ^ 2:=real_inner_self_eq_norm_sq _
  _=_:=by rw [Lp.norm_toLp]
end J
namespace al
section J
open Metric
open scoped ContDiff
lemma Y9 {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U:Set E} (hU:IsOpen U) {u:E->ℝ} (hu:ContDiffOn ℝ ∞ u U) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 bZ (fun x=>(u x:UnitAddCircle)) U:=by
 intro bZ
 intro x hx a ha
 have hux:=hu.contDiffAt (hU.mem_nhds hx)
 have eY: ¬ u x ≡ a [PMOD (1:ℝ)]:=AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr ha
 have hconst:=(eventuallyEq_toIcoDiv_nhds (by norm_num:(0:ℝ)<1) a eY).comp_tendsto
  hux.continuousAt
 have heq:(fun y=>(AddCircle.equivIco (1:ℝ) a (u y:UnitAddCircle):ℝ))
   =ᶠ[𝓝 x] (fun y=>u y - (toIcoDiv (by norm_num:(0:ℝ)<1) a (u x):ℝ)):=by
  filter_upwards [hconst] with y hy
  change toIcoDiv (by norm_num:(0:ℝ)<1) a (u y) =
   toIcoDiv (by norm_num:(0:ℝ)<1) a (u x) at hy
  change toIcoMod (by norm_num:(0:ℝ)<1) a (u y)=_
  simp only [toIcoMod,hy,zsmul_eq_mul,mul_one]
 exact (hux.sub contDiffAt_const).congr_of_eventuallyEq heq
end J
section J
open Metric
open scoped ContDiff Classical
lemma Fx
  {X:Type} [TopologicalSpace X] {U:Set X}
  [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
  (f:X->UnitAddCircle) (hf:ContinuousOn f U)
  {x₀:X} (xU:x₀∈U) (r₀:ℝ) (pk:(r₀:UnitAddCircle)=f x₀) :
  ∃ u:X->ℝ,ContinuousOn u U∧u x₀=r₀ ∧
   ∀ x∈U,(u x:UnitAddCircle)=f x:=by
 classical
 let f':C(U,UnitAddCircle):=⟨fun x=>f x,hf.domRestrict⟩
 obtain ⟨g,⟨hg₀,hg⟩,_⟩:=
  (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
   f' ⟨x₀,xU⟩ r₀ pk
 let u:X->ℝ:=fun x=> if hx:x∈U then g ⟨x,hx⟩ else 0
 refine ⟨u,?_,?_,?_⟩
 ·rw [continuousOn_iff_continuous_domRestrict]
  convert (postTransparency:=.instances) g.continuous using 1
  funext x
  change u x=g x
  simp only [u,dif_pos x.property]
 ·simpa only [u,dif_pos xU] using hg₀
 ·intro x hx
  have h:=congrFun hg (⟨x,hx⟩:U)
  change (g ⟨x,hx⟩:UnitAddCircle)=f x at h
  simpa only [u,dif_pos hx] using h
end J
section J
open Metric
lemma KW
  {X:Type} [TopologicalSpace X] {u v:X->ℝ} {x:X}
  (hu:ContinuousAt u x) (hv:ContinuousAt v x)
  (bd:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] fun y=>(v y:UnitAddCircle)) :
  ∃ m:ℤ,∀ᶠ y in 𝓝 x,u y=v y+(m:ℝ):=by
 obtain ⟨m,hm⟩:=(ll 1 (u x) (v x)).mp bd.self_of_nhds
 have eb: ∀ᶠ y in 𝓝 x,u y - v y∈ball (u x - v x) 1:=
  (hu.sub hv).eventually (ball_mem_nhds _ zero_lt_one)
 refine ⟨m,?_⟩
 filter_upwards [bd,eb] with y hy ff
 obtain ⟨n,hn⟩:=(ll 1 (u y) (v y)).mp hy
 have hmx:u x - v x=(m:ℝ):=by linarith [hm]
 have hny:u y - v y=(n:ℝ):=by linarith [hn]
 have ug: |(n:ℝ) - (m:ℝ)| < 1:=by
  simpa only [mem_ball,Real.dist_eq,hmx,hny] using ff
 have hlo:(-1:ℤ)<n - m:=by exact_mod_cast (abs_lt.mp ug).1
 have hhi:n - m<(1:ℤ):=by exact_mod_cast (abs_lt.mp ug).2
 have hnm:n=m:=by omega
 subst n
 simpa only [mul_one] using hn
lemma aeT
  {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v:E->ℝ} {x:E} (hu:ContinuousAt u x) (hv:ContinuousAt v x)
  (bd:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] fun y=>(v y:UnitAddCircle)) :
  fderiv ℝ u x=fderiv ℝ v x:=by
 obtain ⟨m,hm⟩:=KW hu hv bd
 have heq:u=ᶠ[𝓝 x] fun y=>v y+(m:ℝ):=hm
 rw [heq.fderiv_eq (𝕜:=ℝ),fderiv_add_const]
lemma WZ {P:ℝ->ℝ} (hP: ∀ x,P (x+1)=P x+1)
  (x:ℝ) (m:ℤ):P (x+(m:ℝ))=P x+(m:ℝ):=by
 have hp:Periodic (fun x=>P x - x) 1:=by
  intro y
  change P (y+1) - (y+1)=P y - y
  rw [hP]
  ring
 have hm:=hp.int_mul m x
 simp only [mul_one] at hm
 linarith
end J
section J
open scoped ContDiff
lemma zj (t:UnitAddCircle) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 (gu t:UnitAddCircle)=t:=by
 intro gu
 exact AddCircle.coe_equivIco
lemma nL {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X) :
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 (iH f a x:UnitAddCircle)=f x:=by
 intro iH
 exact AddCircle.coe_equivIco
lemma tV {X:Type} (f:X->UnitAddCircle) (x:X) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 f x≠(k0 f x:UnitAddCircle):=by
 intro gu k0
 intro heq
 let r:=gu (f x)
 let a:=k0 f x
 have hr:r∈Ico a (a+1):=by dsimp [r,a,k0];constructor <;> linarith
 have ha:a∈Ico a (a+1):=⟨le_rfl,by linarith⟩
 have h:(r:UnitAddCircle)=(a:UnitAddCircle):=
  (zj (f x)).trans heq
 have h':=(AddCircle.coe_eq_coe_iff_of_mem_Ico hr ha).mp h
 dsimp [r,a,k0] at h'
 linarith
lemma bfp {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {x:E} (hu:ContDiffAt ℝ ∞ u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f) :
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 ∀ a:ℝ,f x≠(a:UnitAddCircle)->ContDiffAt ℝ ∞ (iH f a) x:=by
 intro iH
 intro a ha
 have ha':(u x:UnitAddCircle)≠(a:UnitAddCircle):=by
  have hx:(u x:UnitAddCircle)=f x:=heq.self_of_nhds
  exact fun h=>ha (hx.symm.trans h)
 have eY: ¬ u x ≡ a [PMOD (1:ℝ)]:=
  AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr ha'
 have hconst:=(eventuallyEq_toIcoDiv_nhds (by norm_num:(0:ℝ)<1) a eY).comp_tendsto
  hu.continuousAt
 have mJ:iH f a=ᶠ[𝓝 x]
   (fun y=>u y - (toIcoDiv (by norm_num:(0:ℝ)<1) a (u x):ℝ)):=by
  filter_upwards [heq,hconst] with y hy hc
  change toIcoDiv (by norm_num:(0:ℝ)<1) a (u y) =
   toIcoDiv (by norm_num:(0:ℝ)<1) a (u x) at hc
  dsimp only [iH]
  rw [← hy]
  change toIcoMod (by norm_num:(0:ℝ)<1) a (u y)=_
  simp only [toIcoMod,hc,zsmul_eq_mul,mul_one]
 exact (hu.sub contDiffAt_const).congr_of_eventuallyEq mJ
lemma sh {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {U:Set E} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 bZ f U ↔ ∀ x∈U,∃ u:E->ℝ,
   ContDiffAt ℝ ∞ u x∧(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f:=by
 intro bZ
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 constructor
 ·intro hf x hx
  exact ⟨iH f (k0 f x),hf x hx _ (tV f x),
   Filter.Eventually.of_forall (nL f _)⟩
 ·intro hf x hx
  obtain ⟨u,hu,heq⟩:=hf x hx
  exact bfp hu heq
lemma bZ.continuousOn {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {U:Set E} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 ∀ (hf:bZ f U),ContinuousOn f U:=by
 intro bZ hf
 intro x hx
 obtain ⟨u,hu,heq⟩:=sh.mp hf x hx
 exact (((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp hu.continuousAt).congr
  heq).continuousWithinAt
lemma vg {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {x:E} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 bL f x=fderiv ℝ u x:=by
 intro gu iH k0 bL
 have hc:ContinuousAt (iH f (k0 f x)) x:=
  continuous_subtype_val.continuousAt.comp
   ((AddCircle.continuousAt_equivIco _ _ (tV f x)).comp hf)
 exact aeT hc hu (by
  filter_upwards [heq] with y hy
  exact (nL f _ y).trans hy.symm)
lemma Kh {f:(ℝ × ℝ)->UnitAddCircle} {u:(ℝ × ℝ)->ℝ} {x:ℝ × ℝ} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 a7 f x=cK u x:=by
 intro cK gu iH k0 bL a7
 have vg: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {x:E} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f),bL f x=fderiv ℝ u x:=@vg
 simp only [a7,vg hf hu heq,cK]
lemma BU {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) {P:ℝ->ℝ} (hP: ∀ r,P (r+1)=P r+1) {u:X->ℝ} {x:X} (hu:(u x:UnitAddCircle)=f x) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 pR f χ P x=(kH u χ P x:UnitAddCircle):=by
 intro kH gu pR
 obtain ⟨m,hm⟩:=(ll 1 (gu (f x)) (u x)).mp
  ((zj (f x)).trans hu.symm)
 have hr:gu (f x)=u x+(m:ℝ):=by simpa only [mul_one] using hm
 have hc:kH (fun y=>gu (f y)) χ P x =
   kH u χ P x+(m:ℝ):=by
  simp only [kH,hr,WZ hP]
  ring
 change (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)=_
 rw [hc]
 apply (ll 1 _ _).mpr
 exact ⟨m,by simp only [mul_one]⟩
lemma atU {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ) {x:X} (hx:χ x=0) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 pR f χ P x=f x:=by
 intro kH gu pR
 have zj: ∀ (t:UnitAddCircle),(gu t:UnitAddCircle)=t:=@zj
 simp only [pR,kH,hx,zero_mul,add_zero,zj]
set_option maxHeartbeats 480000 in
lemma bfv {f:(ℝ × ℝ)->UnitAddCircle} {U:Set (ℝ × ℝ)} :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 ∀ (hf:bZ f U) (χ:(ℝ × ℝ)->ℝ) (hχ:ContDiff ℝ ∞ χ) (N:ℕ) {δ:ℝ} (hδ:0<δ) (c5:δ<aY N/4) (θ:ℝ),bZ (pR f χ (b9 (aY N) δ θ)) U:=by
 intro kH kg b9 aY bZ gu pR hf χ hχ N δ hδ c5 θ
 have hP (r:ℝ):b9 (aY N) δ θ (r+1) =
   b9 (aY N) δ θ r+1:=by
  simpa only [aY,Nat.cast_succ] using
   Ei (Nat.succ_pos N) δ θ r
 apply sh.mpr
 intro x hx
 obtain ⟨u,hu,heq⟩:=sh.mp hf x hx
 refine ⟨kH u χ (b9 (aY N) δ θ),?_,?_⟩
 ·exact hu.add (hχ.contDiffAt.mul
   (((xk (ir N) hδ c5 θ).contDiffAt.comp x hu).sub hu))
 ·filter_upwards [heq] with y hy
  exact (BU f χ hP hy).symm
lemma H9
  {X:Type} [TopologicalSpace X] {u v:X->ℝ}
  (hu:Continuous u) (hv:Continuous v)
  (bd: ∀ x,(u x:UnitAddCircle)=(v x:UnitAddCircle)) :
  IsLocallyConstant (fun x=>u x - v x):=by
 apply (IsLocallyConstant.iff_eventually_eq _).mpr
 intro x
 obtain ⟨m,hm⟩:=KW (x:=x) hu.continuousAt hv.continuousAt
  (Filter.Eventually.of_forall bd)
 have hmx:=hm.self_of_nhds
 exact hm.mono (fun y hy=>by linarith)
lemma bcG (u v:C(unitInterval,ℝ))
  (bd: ∀ t,(u t:UnitAddCircle)=(v t:UnitAddCircle)) :
  u 1 - u 0=v 1 - v 0:=by
 have h:=IsLocallyConstant.apply_eq_of_preconnectedSpace
  (H9 u.continuous v.continuous bd) (1:unitInterval) 0
 linarith
lemma Ef (γ:C(unitInterval,UnitAddCircle)) (t:unitInterval) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 (jr γ t:UnitAddCircle)=γ t:=by
 intro gu jr
 exact congrFun ((AddCircle.isCoveringMap_coe (1:ℝ)).liftPath_lifts γ
  (gu (γ 0)) (zj (γ 0)).symm) t
lemma PQ (γ:C(unitInterval,UnitAddCircle)) (u:C(unitInterval,ℝ)) (hu: ∀ t,(u t:UnitAddCircle)=γ t) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let oc (γ:C(unitInterval,UnitAddCircle)):ℝ:=
  jr γ 1 - jr γ 0
 oc γ=u 1 - u 0:=by
 intro gu jr oc
 apply bcG
 intro t
 exact (Ef γ t).trans (hu t).symm
end J
set_option maxHeartbeats 480000 in
lemma aw5 {A:Type} [TopologicalSpace A] (γ:A->C(unitInterval,UnitAddCircle)) (hγ:Continuous γ) (a:A->ℝ) (ha:Continuous a) (bd: ∀ x,(a x:UnitAddCircle)=γ x 0) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let oc (γ:C(unitInterval,UnitAddCircle)):ℝ:=
  jr γ 1 - jr γ 0
 Continuous (fun x=>oc (γ x)):=by
 intro gu jr oc
 let H:C(unitInterval × A,UnitAddCircle):=
  ⟨fun p=>γ p.2 p.1,continuous_eval.comp ((hγ.comp continuous_snd).prodMk continuous_fst)⟩
 let L:=(AddCircle.isCoveringMap_coe (1:ℝ)).liftHomotopy H ⟨a,ha⟩ (fun x=>(bd x).symm)
 have PQ: ∀ (γ:C(unitInterval,UnitAddCircle)) (u:C(unitInterval,ℝ)) (hu: ∀ t,(u t:UnitAddCircle)=γ t),oc γ=u 1 - u 0:=@PQ
 have he (x:A):oc (γ x)=L (1,x) - a x:=by
  let u:C(unitInterval,ℝ):=L.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ x))
  have hu (t:unitInterval):(u t:UnitAddCircle)=γ x t:=
   congrFun ((AddCircle.isCoveringMap_coe (1:ℝ)).liftHomotopy_lifts H ⟨a,ha⟩
    (fun x=>(bd x).symm)) (t,x)
  rw [PQ (γ x) u hu]
  change L (1,x) - L (0,x)=_
  rw [show L (0,x)=a x from
   (AddCircle.isCoveringMap_coe (1:ℝ)).liftHomotopy_zero H ⟨a,ha⟩ (fun x=>(bd x).symm) x]
 exact ((L.continuous.comp (continuous_const.prodMk continuous_id)).sub ha).congr
  (fun x=>(he x).symm)
lemma KA :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let oc (γ:C(unitInterval,UnitAddCircle)):ℝ:=
  jr γ 1 - jr γ 0
 Continuous (oc:C(unitInterval,UnitAddCircle)->ℝ):=by
 intro gu jr oc
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 apply continuous_iff_continuousAt.mpr
 intro γ
 let a:=k0 (fun δ:C(unitInterval,UnitAddCircle)=>δ 0) γ
 let O:Set C(unitInterval,UnitAddCircle):={δ | δ 0≠(a:UnitAddCircle)}
 have hO:IsOpen O:=isClosed_singleton.isOpen_compl.preimage (continuous_eval_const 0)
 have hγ:γ∈O:=tV (fun δ:C(unitInterval,UnitAddCircle)=>δ 0) γ
 let u:O->ℝ:=fun δ=>(AddCircle.equivIco (1:ℝ) a (δ.val 0)).val
 have hu:Continuous u:=by
  apply continuous_iff_continuousAt.mpr
  intro δ
  have heval:ContinuousAt (fun ε:O=>ε.val (0:unitInterval)) δ:=
   ((continuous_eval_const (0:unitInterval)).comp continuous_subtype_val).continuousAt
  have sT:ContinuousAt
    (fun ε:O=>AddCircle.equivIco (1:ℝ) a (ε.val 0)) δ:=
   (AddCircle.continuousAt_equivIco (1:ℝ) a δ.property).comp
    (f:=fun ε:O=>ε.val 0) heval
  exact continuous_subtype_val.continuousAt.comp sT
 have mJ:ContinuousOn oc O:=by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact aw5 (fun δ:O=>δ.val) continuous_subtype_val u hu
   (fun _=>AddCircle.coe_equivIco)
 exact mJ.continuousAt (hO.mem_nhds hγ)
lemma avu (K:Set C(unitInterval,UnitAddCircle)) (hK:IsCompact K) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let oc (γ:C(unitInterval,UnitAddCircle)):ℝ:=
  jr γ 1 - jr γ 0
 ∃ M:ℝ,∀ γ∈K,|oc γ| ≤ M:=by
 intro gu jr oc
 obtain ⟨M,hM⟩:=(hK.image KA).isBounded.exists_norm_le
 exact ⟨M,fun γ hγ=>by simpa only [Real.norm_eq_abs] using hM _ (mem_image_of_mem _ hγ)⟩
lemma aw0 :
 let Ki (γ:C(unitInterval,UnitAddCircle)) (t:unitInterval) :
   C(unitInterval,UnitAddCircle):=
  γ.comp ⟨fun s=> s*t,continuous_id.mul continuous_const⟩
 Continuous (fun p:C(unitInterval,UnitAddCircle) × unitInterval =>
   Ki p.1 p.2):=by
 intro Ki
 apply ContinuousMap.continuous_of_continuous_uncurry
 exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
  (continuous_snd.mul (continuous_snd.comp continuous_fst)))
lemma abj (γ:C(unitInterval,UnitAddCircle)) (t:unitInterval) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let oc (γ:C(unitInterval,UnitAddCircle)):ℝ:=
  jr γ 1 - jr γ 0
 let Ki (γ:C(unitInterval,UnitAddCircle)) (t:unitInterval) :
   C(unitInterval,UnitAddCircle):=
  γ.comp ⟨fun s=> s*t,continuous_id.mul continuous_const⟩
 oc (Ki γ t) =
   jr γ t - jr γ 0:=by
 intro gu jr oc Ki
 let u:=(jr γ).comp
  (⟨fun s:unitInterval=> s*t,continuous_id.mul continuous_const⟩ :
   C(unitInterval,unitInterval))
 have Ef: ∀ (γ:C(unitInterval,UnitAddCircle)) (t:unitInterval),(jr γ t:UnitAddCircle)=γ t:=@Ef
 have PQ: ∀ (γ:C(unitInterval,UnitAddCircle)) (u:C(unitInterval,ℝ)) (hu: ∀ t,(u t:UnitAddCircle)=γ t),oc γ=u 1 - u 0:=@PQ
 rw [PQ (Ki γ t) u
  (fun s=>Ef γ (s*t))]
 simp only [u,ContinuousMap.comp_apply,ContinuousMap.coe_mk,one_mul,zero_mul]
lemma avv (K:Set C(unitInterval,UnitAddCircle)) (hK:IsCompact K) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 ∃ M:ℝ,∀ γ∈K,∀ t:unitInterval,|jr γ t| ≤ M:=by
 intro gu jr
 obtain ⟨M,hM⟩:=avu _
  ((hK.prod isCompact_univ).image aw0)
 refine ⟨M+1,fun γ hγ t => ?_⟩
 have hb: |jr γ t - jr γ 0| ≤ M:=by
  rw [← abj]
  exact hM _ ⟨(γ,t),⟨hγ,mem_univ _⟩,rfl⟩
 have bc:jr γ 0=gu (γ 0):=by
  exact (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath_zero _ _ _
 have hr:=(AddCircle.equivIco (1:ℝ) 0 (γ 0)).property
 have hs: |jr γ 0| ≤ 1:=by
  rw [bc]
  change |((AddCircle.equivIco (1:ℝ) 0 (γ 0)).val)| ≤ 1
  rw [abs_of_nonneg hr.1]
  simpa only [zero_add] using hr.2.le
 calc
  |jr γ t| =
    |(jr γ t - jr γ 0)+jr γ 0|:=by
     congr 1;ring
  _ ≤ |jr γ t - jr γ 0| + |jr γ 0|:=abs_add_le _ _
  _≤M+1:=add_le_add hb hs
end al
section J
open TopologicalSpace
open scoped ENNReal
variable {Ω X:Type} [MeasurableSpace Ω] [MeasurableSpace X]
 [TopologicalSpace Ω] [TopologicalSpace X]
 [BorelSpace Ω] [BorelSpace X]
 [SecondCountableTopology Ω] [SecondCountableTopology X]
 [PseudoMetrizableSpace Ω] [PseudoMetrizableSpace X]
omit [PseudoMetrizableSpace Ω] [PseudoMetrizableSpace X] in
lemma bbj {H:Set (Ω × X)} (hH:IsClosed H)
  (μ:ProbabilityMeasure Ω) (x:X) :
  ((μ.prod (diracProba x):ProbabilityMeasure (Ω × X)):Measure (Ω × X)) H =
   (μ:Measure Ω) {ω | (ω,x)∈H}:=by
 rw [ProbabilityMeasure.toMeasure_prod,Measure.prod_apply_symm hH.measurableSet]
 change (∫⁻ y,(μ:Measure Ω) ((fun ω=>(ω,y)) ⁻¹' H) ∂Measure.dirac x)=_
 rw [lintegral_dirac' _ (measurable_measure_prodMk_right hH.measurableSet)]
 rfl
lemma auy {H:Set (Ω × X)}
  (hH:IsClosed H) :
  UpperSemicontinuous (fun p:ProbabilityMeasure Ω × X =>
   (p.1:Measure Ω) {ω | (ω,p.2)∈H}):=by
 have hc:Continuous (fun p:ProbabilityMeasure Ω × X=>p.1.prod (diracProba p.2)):=
  ProbabilityMeasure.continuous_prod.comp
   (continuous_fst.prodMk (continuous_diracProba.comp continuous_snd))
 apply upperSemicontinuous_iff_limsup_le.mpr
 intro p
 simpa only [bbj hH] using
  ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hc.continuousAt hH
end J
section J
open TopologicalSpace
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma AW :
 let qf {X:Type} [MetricSpace X]:Set (C(unitInterval,X) × X):=
  {p | ∃ t:unitInterval,p.1 t=p.2}
 IsClosed (qf (X:=X)):=by
 intro qf
 let K:Set ((C(unitInterval,X) × X) × unitInterval):=
  {p | p.1.1 p.2=p.1.2}
 have hK:IsClosed K:=isClosed_eq
  (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  (continuous_snd.comp continuous_fst)
 have he:Prod.fst '' K=qf (X:=X):=by
  ext p
  constructor
  ·rintro ⟨⟨q,t⟩,ht,rfl⟩
   exact ⟨t,ht⟩
  ·rintro ⟨t,ht⟩
   exact ⟨(p,t),ht,rfl⟩
 rw [← he]
 exact isClosedMap_fst_of_compactSpace K hK
lemma pv (x:X) :
 IsClosed {γ:C(unitInterval,X) | ∃ t:unitInterval,γ t=x}:=by
 exact AW.preimage (continuous_id.prodMk continuous_const)
end J
section J
open TopologicalSpace
open scoped ENNReal
variable {X:Type} [MetricSpace X]
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma amr :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 UpperSemicontinuous (fun p:ProbabilityMeasure C(unitInterval,X) × X =>
   cp p.1 p.2):=by
 intro cp
 exact auy AW
lemma r3 (μ:ProbabilityMeasure C(unitInterval,X)) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 Measurable (cp μ):=by
 intro cp
 exact (amr.comp
  (continuous_const.prodMk continuous_id)).measurable
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
 [BorelSpace C(unitInterval,X)] in
lemma oM (μ:ProbabilityMeasure C(unitInterval,X)) (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 cp μ x≤1:=by
 intro cp
 exact prob_le_one
end J
namespace al
section J
open scoped ContDiff
lemma PP {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {U:Set E} (hU:IsOpen U) (hf:ContinuousOn f U) (hu:ContDiffOn ℝ ∞ u U) (bd: ∀ y∈U,(u y:UnitAddCircle)=f y) {x:E} (hx:x∈U) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 bL f=ᶠ[𝓝 x] fderiv ℝ u:=by
 intro gu iH k0 bL
 filter_upwards [hU.mem_nhds hx] with y hy
 apply vg (hf.continuousAt (hU.mem_nhds hy))
  (hu.continuousOn.continuousAt (hU.mem_nhds hy))
 filter_upwards [hU.mem_nhds hy] with z hz
 exact bd z hz
set_option maxHeartbeats 480000 in
lemma E5 {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {U:Set E} (hU:IsOpen U) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 ∀ (hf:bZ f U),ContDiffOn ℝ ∞ (bL f) U:=by
 intro bZ gu iH k0 bL hf
 have nL: ∀ {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X),(iH f a x:UnitAddCircle)=f x:=@nL
 have tV: ∀ {X:Type} (f:X->UnitAddCircle) (x:X),f x≠(k0 f x:UnitAddCircle):=@tV
 have PP: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {U:Set E} (hU:IsOpen U) (hf:ContinuousOn f U) (hu:ContDiffOn ℝ ∞ u U) (bd: ∀ y∈U,(u y:UnitAddCircle)=f y) {x:E} (hx:x∈U),bL f=ᶠ[𝓝 x] fderiv ℝ u:=@PP
 intro x hx
 let a:=k0 f x
 let V:=U∩f ⁻¹' ({(a:UnitAddCircle)}:Set UnitAddCircle)ᶜ
 have hV:IsOpen V:=(_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hf).isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
 have hxV:x∈V:=⟨hx,tV f x⟩
 have hu:ContDiffOn ℝ ∞ (iH f a) V:=by
  intro y hy
  exact (hf y hy.1 a hy.2).contDiffWithinAt
 have heq:=PP hV ((_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hf).mono inter_subset_left)
  hu (fun y _=>nL f a y) hxV
 exact (((hu.fderiv_of_isOpen (m:=∞) hV (by simp)).contDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
  heq).contDiffWithinAt
lemma Qm {f:(ℝ × ℝ)->UnitAddCircle} {U:Set (ℝ × ℝ)} (hU:IsOpen U) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 ∀ (hf:bZ f U),ContDiffOn ℝ ∞ (a7 f) U:=by
 intro bZ gu iH k0 bL a7 hf
 have hd:=E5 hU hf
 exact (hd.clm_apply contDiffOn_const).prodMk (hd.clm_apply contDiffOn_const)
lemma at6 {f:(ℝ × ℝ)->UnitAddCircle} {u:(ℝ × ℝ)->ℝ} {U:Set (ℝ × ℝ)} (hU:IsOpen U) (hf:ContinuousOn f U) (hu:ContDiffOn ℝ ∞ u U) (bd: ∀ y∈U,(u y:UnitAddCircle)=f y) {x:ℝ × ℝ} (hx:x∈U) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 a7 f=ᶠ[𝓝 x] cK u:=by
 intro cK gu iH k0 bL a7
 have PP: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {U:Set E} (hU:IsOpen U) (hf:ContinuousOn f U) (hu:ContDiffOn ℝ ∞ u U) (bd: ∀ y∈U,(u y:UnitAddCircle)=f y) {x:E} (hx:x∈U),bL f=ᶠ[𝓝 x] fderiv ℝ u:=@PP
 filter_upwards [PP hU hf hu bd hx] with y hy
 simp only [a7,hy,cK]
end J
set_option maxHeartbeats 480000 in
lemma atY {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {U:Set E} (hU:IsOpen U) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 ∀ (hf:bZ f U) {x:E} (hx:x∈U) (v w:E),(fderiv ℝ (fun y=>bL f y w) x) v =
   (fderiv ℝ (fun y=>bL f y v) x) w:=by
 intro bZ gu iH k0 bL hf x hx v w
 let a:=k0 f x
 let V:=U∩f ⁻¹' ({(a:UnitAddCircle)}:Set UnitAddCircle)ᶜ
 have nL: ∀ {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X),(iH f a x:UnitAddCircle)=f x:=@nL
 have tV: ∀ {X:Type} (f:X->UnitAddCircle) (x:X),f x≠(k0 f x:UnitAddCircle):=@tV
 have PP: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {U:Set E} (hU:IsOpen U) (hf:ContinuousOn f U) (hu:ContDiffOn ℝ (⊤: ℕ∞) u U) (bd: ∀ y∈U,(u y:UnitAddCircle)=f y) {x:E} (hx:x∈U),bL f=ᶠ[𝓝 x] fderiv ℝ u:=@PP
 have hV:IsOpen V:=(_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hf).isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
 have hxV:x∈V:=⟨hx,tV f x⟩
 have hu:ContDiffOn ℝ (⊤: ℕ∞) (iH f a) V:=by
  intro y hy
  exact (hf y hy.1 a hy.2).contDiffWithinAt
 have heq:=PP hV ((_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hf).mono inter_subset_left)
  hu (fun y _=>nL f a y) hxV
 have hp (z:E):(fun y=>bL f y z)=ᶠ[𝓝 x]
   (fun y=>(fderiv ℝ (iH f a) y) z):=
  heq.mono fun _ h=>congrArg (fun L:E →L[ℝ] ℝ=>L z) h
 rw [(hp w).fderiv_eq,(hp v).fderiv_eq]
 have ahQ:=hu.contDiffAt (hV.mem_nhds hxV)
 have hdu:DifferentiableAt ℝ (fderiv ℝ (iH f a)) x:=
  (ahQ.fderiv_right (m:=1) (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by norm_num)
 rw [fderiv_clm_apply hdu (differentiableAt_const w),
  fderiv_clm_apply hdu (differentiableAt_const v)]
 simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
 exact ahQ.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField];exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)) v w
lemma aa8 {f:ℂ->UnitAddCircle} {U:Set ℂ} (hU:IsOpen U) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 ∀ (hf:bZ f U) {z:ℂ} (hz:z∈U),(fderiv ℝ (fun x=>bL f x Complex.I) z) 1 =
   (fderiv ℝ (fun x=>bL f x 1) z) Complex.I:=by
 intro bZ gu iH k0 bL hf z hz
 exact atY hU hf hz 1 Complex.I
end al
section J
open Metric
open scoped ENNReal
lemma aod (center:ℂ) {r:ℝ} (hr:0≤r) :
  (volume (ball center r)).toReal=Real.pi*r ^ 2:=by
 rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
  ENNReal.toReal_ofReal hr]
 simp only [ENNReal.coe_toReal,NNReal.coe_real_pi]
 ring
end J
set_option maxHeartbeats 480000 in
lemma aqT (n:ℕ) (left right:Fin (n+1)->ℝ) :
  |right (Fin.last n) - left 0| ≤
   (∑ i,|right i - left i|) +
    ∑ i:Fin n,|left i.succ - right i.castSucc|:=by
 induction n with
 | zero=> simp
 | succ n ih =>
  have lx:=ih (fun i=>left i.castSucc) (fun i=>right i.castSucc)
  have aTL: |right (Fin.last (n+1)) - left 0| ≤
    |right (Fin.last (n+1)) - left (Fin.last (n+1))| +
    |left (Fin.last (n+1)) - right (Fin.last n).castSucc| +
    |right (Fin.last n).castSucc - left 0|:=by
   have heq:right (Fin.last (n+1)) - left 0 =
     (right (Fin.last (n+1)) - left (Fin.last (n+1))) +
     (left (Fin.last (n+1)) - right (Fin.last n).castSucc) +
     (right (Fin.last n).castSucc - left 0):=by ring
   rw [heq]
   exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc
   _ ≤ |right (Fin.last (n+1)) - left (Fin.last (n+1))| +
     |left (Fin.last (n+1)) - right (Fin.last n).castSucc| +
     ((∑ i:Fin (n+1),|right i.castSucc - left i.castSucc|) +
      ∑ i:Fin n,|left i.succ.castSucc - right i.castSucc.castSucc|):=
    aTL.trans (add_le_add le_rfl (by simpa only [Fin.castSucc_zero] using lx))
   _=_:=by
    rw [Fin.sum_univ_castSucc (fun i:Fin (n+2) => |right i - left i|),
     Fin.sum_univ_castSucc (fun i:Fin (n+1) => |left i.succ - right i.castSucc|)]
    simp only [Fin.castSucc_succ,Fin.succ_last]
    ring
lemma bi6 {f:ℝ->ℝ} {a b:ℝ}
  (hab:a≤b) (hf:AbsolutelyContinuousOnInterval f a b) :
  |f b - f a| ≤ ∫ x in a..b,|deriv f x|:=by
 rw [← hf.integral_deriv_eq_sub]
 simpa only [Real.norm_eq_abs] using
  (intervalIntegral.norm_integral_le_integral_norm (f:=deriv f) hab)
lemma a12
  (n:ℕ) (a b:Fin (n+1)->ℝ) (f:Fin (n+1)->ℝ->ℝ)
  (A:Fin n->ℝ) (hab: ∀ i,a i≤b i)
  (hf: ∀ i,AbsolutelyContinuousOnInterval (f i) (a i) (b i))
  (hzero:f 0 (a 0)=0) (bK:f (Fin.last n) (b (Fin.last n))=1)
  (TQ: ∀ i:Fin n,
   |f i.succ (a i.succ) - f i.castSucc (b i.castSucc)| ≤ A i) :
  1≤(∑ i,∫ x in a i..b i,|deriv (f i) x|) + ∑ i,A i:=by
 have Gm:=aqT n
  (fun i=>f i (a i)) (fun i=>f i (b i))
 rw [bK,hzero] at Gm
 norm_num only [sub_zero,abs_one] at Gm
 exact Gm.trans (add_le_add
  (Finset.sum_le_sum (fun i _=>bi6 (hab i) (hf i)))
  (Finset.sum_le_sum (fun i _=>TQ i)))
section J
open Metric
lemma Md (c:ℂ) {r y:ℝ} :
  (∃ x:ℝ,(⟨x,y⟩:ℂ)∈closedBall c r) ↔ y∈Icc (c.im - r) (c.im+r):=by
 constructor
 ·rintro ⟨x,hx⟩
  have hb: |y - c.im| ≤ r:=by
   have hx': ‖(⟨x,y⟩:ℂ) - c‖ ≤ r:=by
    simpa only [mem_closedBall,dist_eq_norm] using hx
   exact (Complex.abs_im_le_norm ((⟨x,y⟩:ℂ) - c)).trans hx'
  exact ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩
 ·intro hy
  refine ⟨c.re,?_⟩
  have heq:dist (⟨c.re,y⟩:ℂ) c = |y - c.im|:=by
   rw [dist_eq_norm,← Complex.abs_im_eq_norm.mpr (by simp)]
   rfl
  rw [mem_closedBall,heq]
  exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
lemma MY
  {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) (hr: ∀ i,0≤r i) :
  (∫ y:ℝ,∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y) =
   ∑ i,2*r i*A i:=by
 have hi (i:I):Integrable
   ((Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i)):=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
 rw [integral_finsetSum _ (fun i _=>hi i)]
 apply Finset.sum_congr rfl
 intro i _
 rw [integral_indicator_const _ measurableSet_Icc]
 simp only [smul_eq_mul,measureReal_def,Real.volume_Icc]
 rw [ENNReal.toReal_ofReal (by linarith [hr i])]
 ring
lemma Oj (c:ℂ) {r:ℝ} (hr:0≤r) :
  (volume (closedBall c r)).toReal=Real.pi*r ^ 2:=by
 simpa only [Complex.volume_closedBall,Complex.volume_ball] using aod c hr
lemma apI
  {I:Type} [Fintype I] (c:I->ℂ) (r:I->ℝ) {L:ℝ}
  (hr: ∀ i,0≤r i) (hL:0≤L)
  (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i)))
  (aq: ∀ i,closedBall (c i) (r i)⊆closedBall 0 L) :
  ∑ i,r i ^ 2≤L ^ 2:=by
 have hm:(∑' i,volume (closedBall (c i) (r i)))≤volume (closedBall (0:ℂ) L):=by
  rw [← measure_iUnion av (fun _=> measurableSet_closedBall)]
  exact measure_mono (iUnion_subset aq)
 have gd:=ENNReal.toReal_mono measure_closedBall_lt_top.ne hm
 rw [ENNReal.tsum_toReal_eq (fun _=> measure_closedBall_lt_top.ne),tsum_fintype] at gd
 simp_rw [Oj _ (hr _)] at gd
 rw [Oj 0 hL,← Finset.mul_sum] at gd
 exact (mul_le_mul_iff_right₀ Real.pi_pos).mp gd
lemma ami
  {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ) {L:ℝ}
  (hr: ∀ i,0≤r i) (hL:0≤L)
  (av:Pairwise (Disjoint on fun i=>closedBall (c i) (r i)))
  (aq: ∀ i,closedBall (c i) (r i)⊆closedBall 0 L) :
  (∫ y:ℝ,∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y) ≤
   2*L*Real.sqrt (∑ i,A i ^ 2):=by
 rw [MY c r A hr]
 have hs:Real.sqrt (∑ i,r i ^ 2)≤L:=by
  simpa only [Real.sqrt_sq hL] using Real.sqrt_le_sqrt
   (apI c r hr hL av aq)
 calc
  _=2 * ∑ i,r i*A i:=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   ring
  _≤2*(Real.sqrt (∑ i,r i ^ 2)*Real.sqrt (∑ i,A i ^ 2)):=
   mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ r A) (by norm_num)
  _≤2*(L*Real.sqrt (∑ i,A i ^ 2)):=
   mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by norm_num)
  _=_:=by ring
lemma ai7
  {X:Type} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
  {g:X->ℝ} (hg:MemLp g 2 μ) (a0:0≤ᵐ[μ] g) :
  (∫ x,g x ∂μ)≤Real.sqrt (μ.real univ)*Real.sqrt (∫ x,g x ^ 2 ∂μ):=by
 have h:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
  (f:=fun _:X=>(1:ℝ)) (g:=g)
  (Filter.Eventually.of_forall (fun _=>zero_le_one)) a0
  (memLp_const 1) (by simpa using hg)
 simpa only [one_mul,Real.rpow_two,one_pow,integral_const,smul_eq_mul,mul_one,
  Real.sqrt_eq_rpow] using h
lemma Wk {ρ:ℂ->ℝ} {L:ℝ} (hL:0≤L)
  (hρ:MemLp ρ 2 volume) (a0: ∀ z,0≤ρ z)
  (fA:support ρ⊆closedBall 0 L) :
  Integrable ρ∧(∫ z,ρ z) ≤
   Real.sqrt Real.pi*L*Real.sqrt (∫ z,ρ z ^ 2):=by
 let:IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) L)):=
  isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
 have hi:IntegrableOn ρ (closedBall 0 L):=
  (hρ.mono_measure Measure.restrict_le_self).integrable (by norm_num)
 have heq:(closedBall (0:ℂ) L).indicator ρ=ρ:=indicator_eq_self.mpr fA
 have aOC:(closedBall (0:ℂ) L).indicator (fun z=>ρ z ^ 2)=(fun z=>ρ z ^ 2):=by
  apply indicator_eq_self.mpr
  intro z hz
  exact fA (by simpa only [mem_support,ne_eq,pow_eq_zero_iff (by norm_num:2≠0)] using hz)
 refine ⟨(integrableOn_iff_integrable_of_support_subset fA).mp hi,?_⟩
 have h:=ai7 (μ:=volume.restrict (closedBall (0:ℂ) L))
  (hρ.mono_measure Measure.restrict_le_self)
  (Filter.Eventually.of_forall a0)
 rw [Measure.real,Measure.restrict_apply_univ,Oj 0 hL,
  Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq hL] at h
 rw [← integral_indicator measurableSet_closedBall,heq,
  ← integral_indicator measurableSet_closedBall,aOC] at h
 exact h
lemma aZd {ρ:ℂ->ℝ} (hρ:Integrable ρ) :
  Integrable (fun y:ℝ => ∫ x:ℝ,ρ ⟨x,y⟩) ∧
   (∫ y:ℝ,∫ x:ℝ,ρ ⟨x,y⟩) = ∫ z:ℂ,ρ z:=by
 have he:=(Complex.volume_preserving_equiv_real_prod.symm
  Complex.measurableEquivRealProd).integrable_comp hρ.aestronglyMeasurable
 have hp:Integrable (fun p:ℝ × ℝ=>ρ ⟨p.1,p.2⟩):=he.mpr hρ
 refine ⟨hp.integral_prod_right,?_⟩
 calc
  _ = ∫ p:ℝ × ℝ,ρ ⟨p.1,p.2⟩:=(integral_prod_symm _ hp).symm
  _=_:=(Complex.volume_preserving_equiv_real_prod.symm
   Complex.measurableEquivRealProd).integral_comp' ρ
set_option maxHeartbeats 480000 in
lemma ajd
  {I:Type} [Fintype I] (c:I->ℂ) (r A:I->ℝ)
  {ρ:ℂ->ℝ} {J:Set ℝ} {L:ℝ}
  (FZ:volume J ≠ ⊤)
  (hr: ∀ i,0≤r i) (hA: ∀ i,0≤A i) (hL:0≤L)
  (hρ:MemLp ρ 2 volume) (a0: ∀ z,0≤ρ z)
  (fA:support ρ⊆closedBall 0 L)
  (ee: ∀ᵐ y ∂volume.restrict J,1≤(∫ x:ℝ,ρ ⟨x,y⟩) +
   ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y) :
  (volume J).toReal≤Real.sqrt Real.pi*L*Real.sqrt (∫ z,ρ z ^ 2) +
   ∑ i,2*r i*A i:=by
 let:IsFiniteMeasure (volume.restrict J):=isFiniteMeasure_restrict.mpr FZ
 have agT:=Wk hL hρ a0 fA
 have Mq:=aZd agT.1
 let sn:ℝ->ℝ:=fun y =>
  ∑ i,(Icc ((c i).im - r i) ((c i).im+r i)).indicator (fun _=>A i) y
 have TO:Integrable sn:=by
  apply integrable_finsetSum
  intro i _
  exact (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
 have aTp: ∀ y,0≤(∫ x:ℝ,ρ ⟨x,y⟩)+sn y:=by
  intro y
  exact add_nonneg (integral_nonneg (fun _=>a0 _))
   (Finset.sum_nonneg (fun i _=> indicator_nonneg (fun _ _=>hA i) y))
 calc
  (volume J).toReal = ∫ _y in J,(1:ℝ):=by simp [measureReal_def]
  _ ≤ ∫ y in J,(∫ x:ℝ,ρ ⟨x,y⟩)+sn y:=
   integral_mono_ae (integrable_const _) (Mq.1.add TO).integrableOn ee
  _ ≤ ∫ y:ℝ,(∫ x:ℝ,ρ ⟨x,y⟩)+sn y:=
   setIntegral_le_integral (Mq.1.add TO) (Filter.Eventually.of_forall aTp)
  _=(∫ z,ρ z) + ∑ i,2*r i*A i:=by
   rw [integral_add Mq.1 TO,Mq.2]
   exact congrArg _ (MY c r A hr)
  _≤_:=add_le_add agT.2 le_rfl
lemma aY0
  {Ω:Set ℂ} (hΩ:MeasurableSet Ω) {R:ℝ} (hR:0≤R)
  (gy:Ω⊆closedBall 0 R)
  (A B:ℂ->ℂ →L[ℝ] ℝ) (hA:ContinuousOn A Ω) (hB:ContinuousOn B Ω)
  (hB2:MemLp B 2 (volume.restrict Ω))
  (hA1: ∀ z∈Ω,‖A z‖ ≤ 1) :
  |∫ z in Ω,A z 1*B z Complex.I - A z Complex.I*B z 1| ≤
   Real.sqrt Real.pi*R*Real.sqrt (∫ z in Ω,‖B z‖ ^ 2):=by
 let:IsFiniteMeasure (volume.restrict Ω):=
  isFiniteMeasure_restrict.mpr ((measure_mono gy).trans_lt measure_closedBall_lt_top).ne
 have bu:Integrable (fun z => ‖B z‖) (volume.restrict Ω):=
  hB2.norm.integrable (by norm_num)
 have dZ:ContinuousOn (fun z=>A z 1*B z Complex.I - A z Complex.I*B z 1) Ω:=
  ((hA.clm_apply continuousOn_const).mul (hB.clm_apply continuousOn_const)).sub
   ((hA.clm_apply continuousOn_const).mul (hB.clm_apply continuousOn_const))
 have hbound: ∀ᵐ z ∂(volume.restrict Ω),
   ‖A z 1*B z Complex.I - A z Complex.I*B z 1‖ ≤ ‖B z‖:=by
  filter_upwards [ae_restrict_mem hΩ] with z hz
  rw [Real.norm_eq_abs]
  exact (avS (A z) (B z)).trans
   ((mul_le_mul_of_nonneg_right (hA1 z hz) (norm_nonneg _)).trans_eq (one_mul _))
 have hi:=bu.mono' (dZ.aestronglyMeasurable hΩ) hbound
 have hm:Real.sqrt ((volume.restrict Ω).real univ)≤Real.sqrt Real.pi*R:=by
  have hm':(volume.restrict Ω).real univ≤Real.pi*R ^ 2:=by
   rw [Measure.real,Measure.restrict_apply_univ]
   exact (measureReal_mono gy measure_closedBall_lt_top.ne).trans_eq
    (Oj 0 hR)
  exact (Real.sqrt_le_sqrt hm').trans_eq (by rw [Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq hR])
 calc
  _ ≤ ∫ z in Ω,‖A z 1*B z Complex.I - A z Complex.I*B z 1‖:=by
   simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (fun z=>A z 1*B z Complex.I - A z Complex.I*B z 1)
  _ ≤ ∫ z in Ω,‖B z‖:=integral_mono_ae hi.norm bu hbound
  _≤Real.sqrt ((volume.restrict Ω).real univ) *
    Real.sqrt (∫ z in Ω,‖B z‖ ^ 2):=
   ai7 hB2.norm (Eventually.of_forall fun _=>norm_nonneg _)
  _≤_:=by gcongr
end J
namespace al
section J
open Matrix
lemma axV (v:Fin 2->ℝ) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {c:ℝ} (hc:0<c) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 gF v (c • g)=gF v g:=by
 intro gF
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 have xq: ∀ (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)),gF v g=f5 (Matrix.vecMulVec v v) g:=@xq
 have Ir: ∀ (A:(Matrix (Fin 2) (Fin 2) ℝ)) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {c:ℝ} (hc:0<c),f5 A (c • g)=f5 A g:=@Ir
 simp only [xq,Ir _ hg hc]
lemma axW (v:Fin 2->ℝ) (g B:(Matrix (Fin 2) (Fin 2) ℝ)) (hB:B.det≠0) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 gF (Bᵀ*ᵥ v) (Bᵀ*g*B) = |B.det| * gF v g:=by
 intro gF
 have et:IsUnit B.det:=isUnit_iff_ne_zero.mpr hB
 have aTW:IsUnit Bᵀ.det:=by simpa only [det_transpose] using et
 have aM5:(Bᵀ*g*B)⁻¹*Bᵀ=B⁻¹*g⁻¹:=by
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc,nonsing_inv_mul _ aTW,mul_one]
 have aSq:(Bᵀ*ᵥ v) ⬝ᵥ ((Bᵀ*g*B)⁻¹*ᵥ (Bᵀ*ᵥ v)) =
   v ⬝ᵥ (g⁻¹*ᵥ v):=by
  rw [mulVec_mulVec,aM5,← mulVec_mulVec]
  rw [dotProduct_comm,dotProduct_transpose_mulVec,
   mulVec_mulVec,mul_nonsing_inv _ et,one_mulVec]
 have iA:(Bᵀ*g*B).det=B.det ^ 2*g.det:=by
  rw [det_mul,det_mul,det_transpose]
  ring
 unfold gF
 rw [aSq,iA,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
 ring
lemma bbo {g B:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) (hB:B.det≠0) :
  (Bᵀ*g*B).PosDef:=by
 have et:IsUnit B:=B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hB)
 have hi:=Matrix.mulVec_injective_iff_isUnit.mpr et
 simpa only [conjTranspose_eq_transpose_of_trivial] using hg.conjTranspose_mul_mul_same hi
lemma QG (v:Fin 2->ℝ) {g B:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) (hB:B.det≠0) {c:ℝ} (hc:0<c) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 gF (Bᵀ*ᵥ v) (c • (Bᵀ*g*B)) = |B.det| * gF v g:=by
 intro gF
 have axV: ∀ (v:Fin 2->ℝ) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {c:ℝ} (hc:0<c),gF v (c • g)=gF v g:=@axV
 rw [axV _ (bbo hg hB) hc]
 exact axW v g B hB
lemma Fg (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 (mi A).det=A.det:=by
 intro mi
 exact LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) A.toLinearMap
lemma aY1 {s:Set (ℝ × ℝ)} (hs:MeasurableSet s) (f:(ℝ × ℝ)->(ℝ × ℝ)) (A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (hf: ∀ x∈s,HasFDerivWithinAt f (A x) s x) (hinj:InjOn f s) (iA: ∀ x∈s,(A x).det≠0) (v:(ℝ × ℝ)->Fin 2->ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (hPD: ∀ x∈s,(g (f x)).PosDef) (c:(ℝ × ℝ)->ℝ) (hc: ∀ x∈s,0<c x) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 (∫ y in f '' s,gF (v y) (g y)) =
   ∫ x in s,gF ((mi (A x))ᵀ*ᵥ v (f x))
    (c x • ((mi (A x))ᵀ*g (f x)*mi (A x))):=by
 intro gF mi
 have Fg: ∀ (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),(mi A).det=A.det:=@Fg
 refine (integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hinj
  (fun y=>gF (v y) (g y))).trans ?_
 apply setIntegral_congr_fun hs
 intro x hx
 simp only [smul_eq_mul]
 have hB:(mi (A x)).det≠0:=by
  simpa only [Fg] using iA x hx
 simpa only [Fg] using
  (QG (v (f x)) (hPD x hx) hB (hc x hx)).symm
end J
section J
open Matrix
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma BV {E H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {u:H->UnitAddCircle} {U:Set H} (hU:IsOpen U) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 ∀ (hu:bZ u U) {f:E->H} {x:E} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),bL (u∘f) x=(bL u (f x)).comp (fderiv ℝ f x):=by
 intro bZ gu iH k0 bL hu f x hf hfx
 let w:=iH u (k0 u (f x))
 have nL: ∀ {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X),(iH f a x:UnitAddCircle)=f x:=@nL
 have tV: ∀ {X:Type} (f:X->UnitAddCircle) (x:X),f x≠(k0 f x:UnitAddCircle):=@tV
 have vg: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {x:E} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f),bL f x=fderiv ℝ u x:=@vg
 have hw:ContDiffAt ℝ ∞ w (f x):=hu (f x) hfx _ (tV u (f x))
 have huc:ContinuousAt u (f x):=(_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hu).continuousAt (hU.mem_nhds hfx)
 have Gm:=(hw.differentiableAt (by simp)).hasFDerivAt.comp x hf.hasFDerivAt
 rw [vg (huc.comp hf.continuousAt) (hw.continuousAt.comp hf.continuousAt)
  (u:=w∘f) (Filter.Eventually.of_forall fun y=>nL u _ (f y))]
 exact Gm.fderiv
lemma ank (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 mi A = !![(A (1,0)).1,(A (0,1)).1;
   (A (1,0)).2,(A (0,1)).2]:=by
 intro mi
 ext i j
 fin_cases i <;> fin_cases j <;>
  simp [mi,LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,
   Module.Basis.finTwoProd_one,Module.Basis.coe_finTwoProd_repr]
lemma aoa (L:(ℝ × ℝ) →L[ℝ] ℝ) (z:ℝ × ℝ) :
  L z=z.1*L (1,0)+z.2*L (0,1):=by
 have hz:z=z.1 • (1,0)+z.2 • (0,1):=by ext <;> simp
 calc
  L z=L (z.1 • (1,0)+z.2 • (0,1)):=congrArg L hz
  _=_:=by rw [map_add,map_smul,map_smul];rfl
end J
end OMA.S_arxiv_2603_15098.al
end Work

namespace OMA.R_arxiv_2603_15098_R2_H4_R1
open Set Function OMA.S_arxiv_2603_15098
open scoped OnePoint
/-- 固定无穷远点的单射，将补集分支化为有限坐标中的闭圆盘或单点。 -/
def H1 : Prop :=
  (∀ γ : Circle → ℂ, Continuous γ → Injective γ →
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle, H (z : ℂ) = γ z) →
  (∀ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ),
    let K := fun i => closure (H i '' Metric.ball (0 : ℂ) 1)
    Pairwise (Disjoint on K) → ∀ e : Sphere ≃ₜ Sphere,
      ∃ V f, IsCircleDomain V ∧ IsConformalEquivalence f
        (e '' (⋃ i, ((↑) : ℂ → Sphere) '' K i)ᶜ) V) →
  ∀ G : Set Sphere, IsOpen G → IsConnected G → ∞ ∈ G →
    (∃ p ∈ Gᶜ, connectedComponentIn Gᶜ p ≠ {p}) →
    ∀ π : Sphere → Sphere, Continuous π → IsClosedMap π → Surjective π →
      (∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) →
      π ∞ = ∞ → ∞ ∈ π '' G → IsOpen (π '' G) →
      (∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val) → IsTotallyDisconnected (π '' G)ᶜ →
      ∃ f : Sphere → Sphere, IsConformalOn f G ∧ InjOn f G ∧ f ∞ = ∞ ∧
        ∀ p ∈ (f '' G)ᶜ, (∃ q, connectedComponentIn (f '' G)ᶜ p = {q}) ∨
        ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ ((↑) : ℂ → Sphere) '' Metric.closedBall c r =
        connectedComponentIn (f '' G)ᶜ p
/-- 单射共形映射在像上存在共形逆。 -/
def H2 : Prop :=
  ∀ (G : Set Sphere) (f : Sphere → Sphere), IsOpen G → IsConformalOn f G → InjOn f G →
    IsOpen (f '' G) ∧ IsConformalEquivalence f G (f '' G)

lemma round_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsRoundClosedDisk (((↑) : ℂ → Sphere) '' Metric.closedBall c r) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let M : Mobius := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(r : ℂ), c; 0, 1]
    (by simpa using hrc)
  refine ⟨M, ?_⟩
  have hball : Metric.closedBall c r =
      (fun z : ℂ => c + r • z) '' Metric.closedBall (0 : ℂ) 1 := by
    rw [← affinity_unitClosedBall hr.le c]
    change (fun z : ℂ => c + z) '' ((fun u : ℂ => r • u) '' Metric.closedBall 0 1) = _
    rw [image_image]
  rw [hball, image_image, image_image]
  congr 1
  funext z
  simp [OnePoint.smul_some_eq_ite, M, Complex.real_smul, add_comm, mul_comm]

theorem main : H1 → H2 → OMA.R_arxiv_2603_15098_R2.H4 := by
  intro hex hinv hs hfin G ho hc hi hn π hπ hcl hsur hr hfix hi' ho' he hd
  obtain ⟨f, hf, hj, _, hlim⟩ := hex hs hfin G ho hc hi hn π hπ hcl hsur hr hfix hi' ho' he hd
  obtain ⟨hopen, heq⟩ := hinv G f ho hf hj
  refine ⟨f '' G, f, ⟨hopen, hc.image f (fun z hz => (hf z hz).1.continuousWithinAt), ?_⟩, heq⟩
  intro p hp
  rcases hlim p hp with h | ⟨c, r, hr, he⟩
  · exact Or.inl h
  rw [← he]
  rcases hr.eq_or_lt with e | e
  · left
    exact ⟨(c : Sphere), by simp [← e]⟩
  · exact Or.inr (round_ball c e)
end OMA.R_arxiv_2603_15098_R2_H4_R1
