import OMAReductions.R_arxiv_2603_15098_R2_H4_R1
/-
根据 OpenAI 的 openai/math (0364b3e06d1c3b91010358658966a9ae79491f15) 中
OAI/Analysis/CircleDomains 的证明移植，合并模块，重新组织引理并适配 v4.33.1。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section Work
open Set Function Filter MeasureTheory
open scoped Topology
namespace OMA.S_arxiv_2603_15098.al
section J
open Matrix
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma abe {u:(ℝ × ℝ)->UnitAddCircle} {U:Set (ℝ × ℝ)} (hU:IsOpen U) :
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
 let mi (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)):(Matrix (Fin 2) (Fin 2) ℝ):=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
 ∀ (hu:bZ u U) {f:(ℝ × ℝ)->(ℝ × ℝ)} {x:ℝ × ℝ} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),![(a7 (u∘f) x).1,(a7 (u∘f) x).2] =
   (mi (fderiv ℝ f x))ᵀ*ᵥ
    ![(a7 u (f x)).1,(a7 u (f x)).2]:=by
 intro bZ gu iH k0 bL a7 mi hu f x hf hfx
 have ank: ∀ (A:(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),mi A = !![(A (1,0)).1,(A (0,1)).1;(A (1,0)).2,(A (0,1)).2]:=@ank
 have BV: ∀ {E H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {u:H->UnitAddCircle} {U:Set H} (hU:IsOpen U) (hu:bZ u U) {f:E->H} {x:E} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),bL (u∘f) x=(bL u (f x)).comp (fderiv ℝ f x):=@BV
 rw [ank]
 simp only [a7,BV hU hu hf hfx,ContinuousLinearMap.comp_apply]
 ext i
 fin_cases i
 ·simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
   aoa (bL u (f x)) (fderiv ℝ f x (1,0))
 ·simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
   aoa (bL u (f x)) (fderiv ℝ f x (0,1))
end J
section J
open scoped ENNReal ContDiff
lemma apd {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {U:Set E} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 ∀ (hf:bZ f U) (a:ℝ) {A:Set E} (hA:A⊆U) (bQ: ∀ x∈A,f x≠(a:UnitAddCircle)),ContDiffOn ℝ ∞ (iH f a) A:=by
 intro bZ iH hf a A hA bQ
 exact fun x hx=>(hf x (hA hx) a (bQ x hx)).contDiffWithinAt
lemma aHh {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {U:Set E} :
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
 ∀ (hf:bZ f U) (a:ℝ) {x:E} (hx:x∈U) (bQ:f x≠(a:UnitAddCircle)),fderiv ℝ (iH f a) x=bL f x:=by
 intro bZ gu iH k0 bL hf a x hx bQ
 have hb:=(hf x hx a bQ).continuousAt
 have hc:ContinuousAt f x:=by
  have hp:=(AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp hb
  change ContinuousAt (fun y=>(iH f a y:UnitAddCircle)) x at hp
  exact hp.congr (Eventually.of_forall (nL f a))
 exact (vg hc hb (Eventually.of_forall (nL f a))).symm
lemma aa6 {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {f:E->UnitAddCircle} {U A:Set E} :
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
 ∀ (hf:bZ f U) (a:ℝ) (hAm:MeasurableSet A) (hA:A⊆U) (bQ: ∀ x∈A,f x≠(a:UnitAddCircle)) (μ:Measure E),(∫⁻ x in A,ENNReal.ofReal ‖fderiv ℝ (iH f a) x‖ ^ 2 ∂μ) ≤
   ∫⁻ x in U,ENNReal.ofReal ‖bL f x‖ ^ 2 ∂μ:=by
 intro bZ gu iH k0 bL hf a hAm hA bQ μ
 calc
  _ = ∫⁻ x in A,ENNReal.ofReal ‖bL f x‖ ^ 2 ∂μ:=by
   apply setLIntegral_congr_fun hAm
   intro x hx
   dsimp only
   rw [aHh hf a (hA hx) (bQ x hx)]
  _≤_:=lintegral_mono_set hA
end J
section J
open scoped ContDiff ENNReal
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Qn {U:Set E} (hU:IsOpen U) {f:E->UnitAddCircle} :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 ∀ (hf:bZ f U) {u:E->ℝ} (hu:ContinuousOn u U) (bd: ∀ x∈U,(u x:UnitAddCircle)=f x),ContDiffOn ℝ ∞ u U:=by
 intro bZ hf u hu bd
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 intro x hx
 have hux:ContinuousAt u x:=(hu x hx).continuousAt (hU.mem_nhds hx)
 have hb:=hf x hx (k0 f x) (tV f x)
 have heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x]
   fun y=>(iH f (k0 f x) y:UnitAddCircle):=by
  filter_upwards [hU.mem_nhds hx] with y hy
  rw [bd y hy,nL]
 obtain ⟨m,hm⟩:=KW hux hb.continuousAt heq
 exact ((hb.add contDiffAt_const).congr_of_eventuallyEq hm).contDiffWithinAt
lemma aHi {U:Set E} (hU:IsOpen U) {f:E->UnitAddCircle} :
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
 ∀ (hf:bZ f U) {u:E->ℝ} (hu:ContinuousOn u U) (bd: ∀ x∈U,(u x:UnitAddCircle)=f x) {x:E} (hx:x∈U),fderiv ℝ u x=bL f x:=by
 intro bZ gu iH k0 bL hf u hu bd x hx
 have vg: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {x:E} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f),bL f x=fderiv ℝ u x:=@vg
 symm
 apply vg
  (((_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hf) x hx).continuousAt (hU.mem_nhds hx))
  ((hu x hx).continuousAt (hU.mem_nhds hx))
 filter_upwards [hU.mem_nhds hx] with y hy
 exact bd y hy
lemma bcF [MeasurableSpace E] {U A:Set E} (hA:IsOpen A) (hAU:A⊆U) {f:E->UnitAddCircle} :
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
 ∀ (hf:bZ f U) {u:E->ℝ} (hu:ContinuousOn u A) (bd: ∀ x∈A,(u x:UnitAddCircle)=f x) (μ:Measure E) (hAm:MeasurableSet A),(∫⁻ x in A,ENNReal.ofReal ‖fderiv ℝ u x‖ ^ 2 ∂μ) ≤
   ∫⁻ x in U,ENNReal.ofReal ‖bL f x‖ ^ 2 ∂μ:=by
 intro bZ gu iH k0 bL hf u hu bd μ hAm
 calc
  _ = ∫⁻ x in A,ENNReal.ofReal ‖bL f x‖ ^ 2 ∂μ:=by
   apply setLIntegral_congr_fun hAm
   intro x hx
   dsimp only
   rw [aHi hA (fun x hx=>hf x (hAU hx)) hu bd hx]
  _≤_:=lintegral_mono_set hAU
end J
end al
section J
open Metric al
set_option maxHeartbeats 480000 in
lemma zf {O:Set ℂ} (hO:IsOpen O) {u:ℂ->UnitAddCircle} :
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
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let fl (φ:ℂ->ℝ) (u:ℂ->UnitAddCircle) (γ:ℝ->ℂ):ℝ:=
  d3 (φ*fun z=>bL u z 1)
   (φ*fun z=>bL u z Complex.I) γ
 ∀ (hu:bZ u O) (φ:ℂ->ℝ) (γ:ℝ->ℂ) (hγ:Differentiable ℝ γ) (gp: ∀ t,γ t∈O) (v:ℝ->ℝ) (hv:Continuous v) (bd: ∀ t,(v t:UnitAddCircle)=u (γ t)),fl φ u γ = ∫ t in (0:ℝ)..1,φ (γ t)*deriv v t:=by
 intro bZ gu iH k0 bL d3 fl hu φ γ hγ gp v hv bd
 have vg: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {x:E} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f),bL f x=fderiv ℝ u x:=@vg
 have BV: ∀ {E H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {u:H->UnitAddCircle} {U:Set H} (hU:IsOpen U) (hu:bZ u U) {f:E->H} {x:E} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),bL (u∘f) x=(bL u (f x)).comp (fderiv ℝ f x):=@BV
 have hd (t:ℝ):deriv v t=bL u (γ t) (deriv γ t):=by
  have he:fderiv ℝ v t=bL (u∘γ) t:=by
   symm
   apply vg
    (((_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hu).continuousAt (hO.mem_nhds (gp t))).comp (hγ t).continuousAt)
    hv.continuousAt
   exact Eventually.of_forall bd
  rw [← fderiv_apply_one_eq_deriv,he,BV hO hu (hγ t) (gp t)]
  simp only [ContinuousLinearMap.comp_apply,fderiv_apply_one_eq_deriv]
 unfold fl d3
 apply intervalIntegral.integral_congr
 intro t _
 change (φ (γ t)*bL u (γ t) 1)*(deriv γ t).re +
  (φ (γ t)*bL u (γ t) Complex.I)*(deriv γ t).im =
  φ (γ t)*deriv v t
 conv_rhs=>rw [hd t,qH]
 ring
end J
section J
open al
open scoped ContDiff
lemma anI {P Q:ℂ->ℝ} {F:(ℝ × ℝ)->ℂ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) (hF:ContDiff ℝ ∞ F) (v:ℝ × ℝ) :
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 ContDiff ℝ ∞ (jc P Q F v):=by
 intro jc
 have hd:=(hF.fderiv_right (m:=∞) (by simp)).clm_apply
  (contDiff_const (c:=v))
 exact ((hP.comp hF).mul (Complex.reCLM.contDiff.comp hd)).add
  ((hQ.comp hF).mul (Complex.imCLM.contDiff.comp hd))
set_option maxHeartbeats 480000 in
lemma anJ {P Q:ℂ->ℝ} {F:(ℝ × ℝ)->ℂ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) (hF:ContDiff ℝ ∞ F) (x v w:ℝ × ℝ) :
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 (fderiv ℝ (jc P Q F v) x) w =
   (fderiv ℝ P (F x)) ((fderiv ℝ F x) w)*((fderiv ℝ F x) v).re +
   P (F x)*(((fderiv ℝ (fderiv ℝ F) x) w) v).re +
   ((fderiv ℝ Q (F x)) ((fderiv ℝ F x) w)*((fderiv ℝ F x) v).im +
   Q (F x)*(((fderiv ℝ (fderiv ℝ F) x) w) v).im):=by
 intro jc
 have hFd:DifferentiableAt ℝ F x:=hF.differentiable (by simp) x
 have hDF:DifferentiableAt ℝ (fderiv ℝ F) x:=
  (hF.contDiffAt.fderiv_right (m:=1) (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by norm_num)
 have hv:=hDF.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
 have hpr:=(hP.differentiable (by simp) (F x)).hasFDerivAt.comp x hFd.hasFDerivAt
 have hqr:=(hQ.differentiable (by simp) (F x)).hasFDerivAt.comp x hFd.hasFDerivAt
 have hre:=Complex.reCLM.hasFDerivAt.comp x hv
 have him:=Complex.imCLM.hasFDerivAt.comp x hv
 have hh:=(hpr.mul hre).add (hqr.mul him)
 change HasFDerivAt (fun y=>P (F y)*((fderiv ℝ F y) v).re +
  Q (F y)*((fderiv ℝ F y) v).im) _ x at hh
 change (fderiv ℝ (fun y=>P (F y)*((fderiv ℝ F y) v).re +
  Q (F y)*((fderiv ℝ F y) v).im) x) w=_
 rw [hh.fderiv]
 simp only [_root_.add_apply,_root_.smul_apply,
  ContinuousLinearMap.comp_apply,_root_.zero_apply,Function.comp_apply,
  ContinuousLinearMap.flip_apply,map_zero,zero_add,
  Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
 ring
lemma bbp {P Q:ℂ->ℝ} {F:(ℝ × ℝ)->ℂ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) (hF:ContDiff ℝ ∞ F) (x:ℝ × ℝ) :
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 (fderiv ℝ (jc P Q F (0,1)) x) (1,0) -
   (fderiv ℝ (jc P Q F (1,0)) x) (0,1) =
   ((((fderiv ℝ F x) (1,0)).re*((fderiv ℝ F x) (0,1)).im -
    ((fderiv ℝ F x) (1,0)).im*((fderiv ℝ F x) (0,1)).re) *
    ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I)):=by
 intro jc
 have anJ: ∀ {P Q:ℂ->ℝ} {F:(ℝ × ℝ)->ℂ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) (hF:ContDiff ℝ ∞ F) (x v w:ℝ × ℝ),(fderiv ℝ (jc P Q F v) x) w=(fderiv ℝ P (F x)) ((fderiv ℝ F x) w)*((fderiv ℝ F x) v).re+P (F x)*(((fderiv ℝ (fderiv ℝ F) x) w) v).re+((fderiv ℝ Q (F x)) ((fderiv ℝ F x) w)*((fderiv ℝ F x) v).im+Q (F x)*(((fderiv ℝ (fderiv ℝ F) x) w) v).im):=@anJ
 rw [anJ hP hQ hF,anJ hP hQ hF]
 have vX:=(hF.contDiffAt (x:=x)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField];exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)) (1,0) (0,1)
 rw [vX]
 rw [qH (fderiv ℝ P (F x)) ((fderiv ℝ F x) (1,0)),
  qH (fderiv ℝ P (F x)) ((fderiv ℝ F x) (0,1)),
  qH (fderiv ℝ Q (F x)) ((fderiv ℝ F x) (1,0)),
  qH (fderiv ℝ Q (F x)) ((fderiv ℝ F x) (0,1))]
 ring
end J
section J
open scoped ContDiff
lemma KI {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) :
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 ContDiff ℝ ∞ (cb γ):=by
 intro cb
 have hd:ContDiff ℝ ∞ (deriv γ):=(contDiff_infty_iff_deriv.mp hγ).2
 exact (hγ.comp contDiff_fst).add
  (contDiff_snd.smul (contDiff_const.mul (hd.comp contDiff_fst)))
lemma QH {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) (t:ℝ) (v:ℝ × ℝ) :
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 (fderiv ℝ (cb γ) (t,0)) v =
   v.1 • deriv γ t+v.2 • (Complex.I*deriv γ t):=by
 intro cb
 have hd:ContDiff ℝ ∞ (deriv γ):=(contDiff_infty_iff_deriv.mp hγ).2
 have aO8:HasFDerivAt (fun p:ℝ × ℝ=>p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t,0):=
  hasFDerivAt_fst
 have Vw:HasFDerivAt γ
   ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv γ t)) t:=
  (hγ.differentiable (by simp) t).hasDerivAt
 have h1:=Vw.comp (t,(0:ℝ)) aO8
 have hN:DifferentiableAt ℝ (fun p:ℝ × ℝ=>Complex.I*deriv γ p.1) (t,0):=
  (contDiff_const.mul (hd.comp contDiff_fst)).differentiable (by simp) (t,0)
 have h2:=(hasFDerivAt_snd (𝕜:=ℝ) (p:=(t,0))).smul hN.hasFDerivAt
 have h:=h1.add h2
 change HasFDerivAt (cb γ) _ (t,0) at h
 rw [h.fderiv]
 simp
lemma ax9 {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) (t:ℝ) :
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 ((fderiv ℝ (cb γ) (t,0)) (1,0)).re *
    ((fderiv ℝ (cb γ) (t,0)) (0,1)).im -
   ((fderiv ℝ (cb γ) (t,0)) (1,0)).im *
    ((fderiv ℝ (cb γ) (t,0)) (0,1)).re = ‖deriv γ t‖ ^ 2:=by
 intro cb
 have QH: ∀ {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) (t:ℝ) (v:ℝ × ℝ),(fderiv ℝ (cb γ) (t,0)) v=v.1 • deriv γ t+v.2 • (Complex.I*deriv γ t):=@QH
 simp only [QH hγ,one_smul,zero_smul,add_zero,zero_add,
  Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
  zero_mul,one_mul,zero_sub]
 rw [Complex.sq_norm,Complex.normSq_apply]
 ring
end J
lemma avX (k:ℂ) (v:ℝ × ℝ) :
 let Kt (k:ℂ):(ℝ × ℝ) →L[ℝ] ℂ:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight k +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I*k)
 Kt k v=v.1 • k+v.2 • (Complex.I*k):=by
 intro Kt
 exact rfl
lemma P9 (k:ℂ) (v:ℝ × ℝ) :
 let Kt (k:ℂ):(ℝ × ℝ) →L[ℝ] ℂ:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight k +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I*k)
 Kt k v=Complex.equivRealProdCLM.symm v*k:=by
 intro Kt
 have avX: ∀ (k:ℂ) (v:ℝ × ℝ),Kt k v=v.1 • k+v.2 • (Complex.I*k):=@avX
 rw [avX,Complex.equivRealProdCLM_symm_apply]
 simp only [Complex.real_smul]
 ring
lemma ab0 {k:ℂ} (hk:k≠0) :
 let Kt (k:ℂ):(ℝ × ℝ) →L[ℝ] ℂ:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight k +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I*k)
 Bijective (Kt k):=by
 intro Kt
 have P9: ∀ (k:ℂ) (v:ℝ × ℝ),Kt k v=Complex.equivRealProdCLM.symm v*k:=@P9
 constructor
 ·intro v w he
  rw [P9,P9] at he
  exact Complex.equivRealProdCLM.symm.injective (mul_right_cancel₀ hk he)
 ·intro w
  refine ⟨Complex.equivRealProdCLM (w/k),?_⟩
  rw [P9,ContinuousLinearEquiv.symm_apply_apply,div_mul_cancel₀ _ hk]
section J
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma aE5 {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) (t:ℝ) (ht:deriv γ t≠0) :
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 ∃ e:OpenPartialHomeomorph (ℝ × ℝ) ℂ,
   (t,0)∈e.source∧(∀ p,e p=cb γ p) ∧
   ContDiff ℝ ∞ e∧ContDiffAt ℝ ∞ e.symm (γ t):=by
 intro cb
 let Kt (k:ℂ):(ℝ × ℝ) →L[ℝ] ℂ:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight k +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I*k)
 let L:(ℝ × ℝ) ≃L[ℝ] ℂ:=
  ContinuousLinearEquiv.ofBijective (Kt (deriv γ t))
   (LinearMap.ker_eq_bot.mpr (ab0 ht).1)
   (LinearMap.range_eq_top.mpr (ab0 ht).2)
 have hc:=KI hγ
 have hdf:fderiv ℝ (cb γ) (t,0)=(L:(ℝ × ℝ) →L[ℝ] ℂ):=by
  apply ContinuousLinearMap.ext
  intro v
  exact QH hγ t v
 have hd:HasFDerivAt (cb γ) (L:(ℝ × ℝ) →L[ℝ] ℂ) (t,0):=by
  rw [← hdf]
  exact (hc.differentiable (by simp) (t,0)).hasFDerivAt
 let e:=hc.contDiffAt.toOpenPartialHomeomorph (cb γ) hd (by simp)
 have he: ∀ p,e p=cb γ p:=fun _=>rfl
 have hp:(t,0)∈e.source:=hc.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
 refine ⟨e,hp,he,hc,?_⟩
 have fL:e (t,0)=γ t:=by simp [he,cb]
 rw [← fL]
 apply e.contDiffAt_symm (e.map_source hp) (f₀':=L)
 ·change HasFDerivAt (cb γ) _ (e.symm (e (t,0)))
  rw [e.left_inv hp]
  exact hd
 ·change ContDiffAt ℝ ∞ (cb γ) (e.symm (e (t,0)))
  rw [e.left_inv hp]
  exact hc.contDiffAt
end J
lemma acb {S:Set ℂ} (hS:IsPreconnected S) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hd:Disjoint S (frontier (ag H))),S⊆ag H∨S⊆(closure (ag H))ᶜ:=by
 intro ag hd
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 apply hS.subset_or_subset (b2 H) isClosed_closure.isOpen_compl
 ·exact Set.disjoint_left.mpr (fun z hz hz'=>hz' (subset_closure hz))
 ·intro z hz
  by_cases v5:z∈ag H
  ·exact Or.inl v5
  ·right
   intro hzc
   apply Set.disjoint_left.mp hd hz
   rw [frontier,(b2 H).interior_eq]
   exact ⟨hzc,v5⟩
set_option maxHeartbeats 480000 in
lemma aj0 (H:ℂ ≃ₜ ℂ) {N S T:Set ℂ} {x:ℂ} (hN:IsOpen N) (hxN:x∈N) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hx:x∈frontier (ag H)) (hS:IsPreconnected S) (hT:IsPreconnected T) (hSf:Disjoint S (frontier (ag H))) (hTf:Disjoint T (frontier (ag H))) (ay:N⊆closure (S∪T)),(S⊆ag H∧T⊆(closure (ag H))ᶜ) ∨
   (T⊆ag H∧S⊆(closure (ag H))ᶜ):=by
 intro ag hx hS hT hSf hTf ay
 have uF: ∀ (H:ℂ ≃ₜ ℂ),interior (closure (ag H))=ag H:=@uF
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have acb: ∀ {S:Set ℂ} (hS:IsPreconnected S) (H:ℂ ≃ₜ ℂ) (hd:Disjoint S (frontier (ag H))),S⊆ag H∨S⊆(closure (ag H))ᶜ:=@acb
 have aUN:x∉ag H:=by
  intro hi
  exact hx.2 ((b2 H).interior_eq.symm ▸ hi)
 rcases acb hS H hSf with hSi | hSo <;>
  rcases acb hT H hTf with hTi | hTo
 ·have hc:N⊆closure (ag H):=
   ay.trans (closure_mono (union_subset hSi hTi))
  have hi:x∈interior (closure (ag H)):=
   mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hN.mem_nhds hxN) hc)
  rw [uF] at hi
  exact (aUN hi).elim
 ·exact Or.inl ⟨hSi,hTo⟩
 ·exact Or.inr ⟨hTi,hSo⟩
 ·have hc:N⊆(ag H)ᶜ:=by
   have hh:=ay.trans (closure_mono (union_subset hSo hTo))
   simpa only [closure_compl,uF] using hh
  obtain ⟨y,hyN,hyJ⟩:=mem_closure_iff.1 hx.1 N hN hxN
  exact (hc hyN hyJ).elim
lemma alV (H:ℂ ≃ₜ ℂ) (e:OpenPartialHomeomorph (ℝ × ℝ) ℂ) (U:Set ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (C5: ∀ z∈U,z∈frontier (ag H) ↔ (e.symm z).2=0) (t r:ℝ) (hr:0<r) (kJ:Ioo (t-r) (t+r) ×ˢ Ioo (-r) r⊆e.source) (hBU:e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r)⊆U) (ht:e (t,0)∈frontier (ag H)),(e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)⊆ag H ∧
   e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)⊆(closure (ag H))ᶜ) ∨
  (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)⊆ag H ∧
   e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)⊆(closure (ag H))ᶜ):=by
 intro ag C5 t r hr kJ hBU ht
 let B:=Ioo (t-r) (t+r) ×ˢ Ioo (-r) r
 let P:=Ioo (t-r) (t+r) ×ˢ Ioo 0 r
 let M:=Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0
 have hPB:P⊆B:=fun q hq=>⟨hq.1,⟨by linarith [hq.2.1],hq.2.2⟩⟩
 have hMB:M⊆B:=fun q hq=>⟨hq.1,⟨hq.2.1,by linarith [hq.2.2]⟩⟩
 have hN:IsOpen (e '' B):=
  e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) kJ
 have hP:IsPreconnected (e '' P):=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image e
   (e.continuousOn.mono (hPB.trans kJ))
 have hM:IsPreconnected (e '' M):=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image e
   (e.continuousOn.mono (hMB.trans kJ))
 have hPf:Disjoint (e '' P) (frontier (ag H)):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,hq,rfl⟩ hf
  have he:=(C5 (e q) (hBU ⟨q,hPB hq,rfl⟩)).mp hf
  rw [e.left_inv (kJ (hPB hq))] at he
  linarith [hq.2.1]
 have hMf:Disjoint (e '' M) (frontier (ag H)):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,hq,rfl⟩ hf
  have he:=(C5 (e q) (hBU ⟨q,hMB hq,rfl⟩)).mp hf
  rw [e.left_inv (kJ (hMB hq))] at he
  linarith [hq.2.2]
 have ay:e '' B⊆closure ((e '' P)∪(e '' M)):=by
  rintro _ ⟨q,hq,rfl⟩
  have hc:=e.continuousOn.continuousAt (e.open_source.mem_nhds (kJ hq))
  rcases le_total 0 q.2 with a0 | ng
  ·apply closure_mono subset_union_left
   apply mem_closure_image hc
   change q∈closure (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)
   rw [closure_prod_eq,closure_Ioo (by linarith:t-r≠t+r),
    closure_Ioo (by linarith:(0:ℝ)≠r)]
   exact ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨a0,hq.2.2.le⟩⟩
  ·apply closure_mono subset_union_right
   apply mem_closure_image hc
   change q∈closure (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)
   rw [closure_prod_eq,closure_Ioo (by linarith:t-r≠t+r),
    closure_Ioo (by linarith: -r≠(0:ℝ))]
   exact ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,ng⟩⟩
 apply aj0 H hN _ ht hP hM hPf hMf ay
 exact ⟨(t,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hr⟩⟩,rfl⟩
set_option maxHeartbeats 480000 in
lemma aka (H:ℂ ≃ₜ ℂ) (f:ℂ->ℝ) (t:ℝ) (e:OpenPartialHomeomorph ℂ (ℝ × ℝ)) (he: ∀ w,(e w).1=f w) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (a9:frontier (ag H)⊆{z | f z=t}) {x:ℂ} (hx:x∈frontier (ag H)) (hxe:x∈e.source) {r:ℝ} (hr:0<r) (kJ:Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)⊆e.target),(e.symm '' (Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r))⊆ag H ∧
   e.symm '' (Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r)) ⊆
    (closure (ag H))ᶜ) ∨
  (e.symm '' (Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r))⊆ag H ∧
   e.symm '' (Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)) ⊆
    (closure (ag H))ᶜ):=by
 intro ag a9 x hx hxe r hr kJ
 let B:=Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)
 let P:=Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)
 let M:=Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r)
 have hPB:P⊆B:=by
  intro q hq
  exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,hq.2⟩
 have hMB:M⊆B:=by
  intro q hq
  exact ⟨⟨hq.1.1,by linarith [hq.1.2]⟩,hq.2⟩
 have hx1:(e x).1=t:=(he x).trans (a9 hx)
 have hxB:e x∈B:=by
  exact ⟨⟨by rw [hx1];linarith,by rw [hx1];linarith⟩,
   ⟨by linarith,by linarith⟩⟩
 have hN:IsOpen (e.symm '' B):=
  e.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) kJ
 have hSP:IsPreconnected (e.symm '' P):=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image e.symm
   (e.continuousOn_symm.mono (hPB.trans kJ))
 have hSM:IsPreconnected (e.symm '' M):=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image e.symm
   (e.continuousOn_symm.mono (hMB.trans kJ))
 have hPf:Disjoint (e.symm '' P) (frontier (ag H)):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,hq,rfl⟩ hqf
  have SW:q.1=t:=by
   rw [← e.right_inv (kJ (hPB hq)),he]
   exact a9 hqf
  linarith [hq.1.1]
 have hMf:Disjoint (e.symm '' M) (frontier (ag H)):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,hq,rfl⟩ hqf
  have SW:q.1=t:=by
   rw [← e.right_inv (kJ (hMB hq)),he]
   exact a9 hqf
  linarith [hq.1.2]
 have ay:e.symm '' B⊆closure ((e.symm '' P)∪(e.symm '' M)):=by
  rintro _ ⟨q,hq,rfl⟩
  have dZ:=e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (kJ hq))
  rcases le_total t q.1 with aSn | aSj
  ·apply closure_mono subset_union_left
   apply mem_closure_image dZ
   change q∈closure (Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r))
   rw [closure_prod_eq,closure_Ioo (by linarith:t≠t+r),
    closure_Ioo (by linarith:(e x).2-r≠(e x).2+r)]
   exact ⟨⟨aSn,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩
  ·apply closure_mono subset_union_right
   apply mem_closure_image dZ
   change q∈closure (Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r))
   rw [closure_prod_eq,closure_Ioo (by linarith:t-r≠t),
    closure_Ioo (by linarith:(e x).2-r≠(e x).2+r)]
   exact ⟨⟨hq.1.1.le,aSj⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩
 exact aj0 H hN ⟨e x,hxB,e.left_inv hxe⟩ hx hSP hSM hPf hMf ay
section J
open Metric
lemma Q6
  (e:OpenPartialHomeomorph ℂ (ℝ × ℝ)) {x:ℂ} (hx:x∈e.source)
  {U:Set ℂ} (hU:IsOpen U) (hxU:x∈U) :
  ∃ r>0,Ioo ((e x).1-r) ((e x).1+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r) ⊆
   e.target∩e.symm ⁻¹' U:=by
 have hW:=e.isOpen_inter_preimage_symm hU
 have hxW:e x∈e.target∩e.symm ⁻¹' U:=
  ⟨e.map_source hx,by simpa only [mem_preimage,e.left_inv hx] using hxU⟩
 obtain ⟨r,hr,aq⟩:=Metric.isOpen_iff.mp hW _ hxW
 refine ⟨r,hr,?_⟩
 intro q hq
 apply aq
 rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
 constructor <;> rw [abs_lt] <;> constructor <;> linarith [hq.1.1,hq.1.2,hq.2.1,hq.2.2]
set_option maxHeartbeats 480000 in
lemma bc6 (H:ℂ ≃ₜ ℂ) {f:ℂ->ℝ} {t:ℝ} (hf:ContDiff ℝ (⊤: ℕ∞) f) :
 let fb (f:ℂ->ℝ) (t:ℝ):Prop:=
  ∀ z,f z=t->fderiv ℝ f z≠0
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ht:fb f t) (a9:frontier (ag H)⊆{z | f z=t}) {x:ℂ} (hx:x∈frontier (ag H)),∃ N:Set ℂ,IsOpen N∧x∈N ∧
   ((∀ y∈N,t<f y->y∈ag H) ∨
    (∀ y∈N,f y<t->y∈ag H)):=by
 intro fb ag ht a9 x hx
 obtain ⟨e,hxe,he,_,_⟩:=zE hf (ht x (a9 hx))
 obtain ⟨r,hr,kJ⟩:=Q6 e hxe isOpen_univ (mem_univ x)
 have hx1:(e x).1=t:=(he x).trans (a9 hx)
 rw [hx1] at kJ
 let B:=Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)
 let N:=e.symm '' B
 have hBt:B⊆e.target:=fun _ hy=>(kJ hy).1
 refine ⟨N,e.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hBt,
  ⟨e x,⟨⟨by rw [hx1];linarith,by rw [hx1];linarith⟩,
   ⟨by linarith,by linarith⟩⟩,e.left_inv hxe⟩,?_⟩
 rcases aka H f t e he a9 hx hxe hr hBt with hp | hm
 ·left
  rintro y ⟨q,hq,rfl⟩ hy
  apply hp.1
  refine ⟨q,⟨⟨?_,hq.1.2⟩,hq.2⟩,rfl⟩
  have heq:=congrArg Prod.fst (e.right_inv (hBt hq))
  rw [he] at heq
  linarith
 ·right
  rintro y ⟨q,hq,rfl⟩ hy
  apply hm.1
  refine ⟨q,⟨⟨hq.1.1,?_⟩,hq.2⟩,rfl⟩
  have heq:=congrArg Prod.fst (e.right_inv (hBt hq))
  rw [he] at heq
  linarith
end J
namespace al
section J
open Finset Metric
open scoped ContDiff Manifold Matrix.Norms.Elementwise
set_option maxHeartbeats 480000 in
lemma acq {Ω:Set (ℝ × ℝ)} {v:(ℝ × ℝ)->ℝ × ℝ} (hv:ContinuousOn v Ω) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ContinuousOn (cq v g) Ω:=by
 intro gF cq
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 have xq: ∀ (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)),gF v g=f5 (Matrix.vecMulVec v v) g:=@xq
 have acs: ∀ {X:Type} [TopologicalSpace X] {D:Set X} {A g:X->(Matrix (Fin 2) (Fin 2) ℝ)} (hA:ContinuousOn A D) (hg:ContinuousOn g D) (hPD: ∀ x∈D,(g x).PosDef),ContinuousOn (fun x=>f5 (A x) (g x)) D:=@acs
 have hw:ContinuousOn (fun z => ![(v z).1,(v z).2]) Ω:=by
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  ·exact hv.fst
  ·exact hv.snd
 have hA:ContinuousOn (fun z=>Matrix.vecMulVec ![(v z).1,(v z).2]
   ![(v z).1,(v z).2]) Ω:=by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (continuousOn_pi.mp hw i).mul (continuousOn_pi.mp hw j)
 change ContinuousOn (fun z=>gF ![(v z).1,(v z).2] (g z)) Ω
 simpa only [xq] using
  acs hA hg.continuousOn (fun z _=>hPD z)
lemma aY7 {Q K:Set (ℝ × ℝ)} (hQ:IsCompact Q) (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (hv: ∀ i,Continuous (v i)) (n:ℕ) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef) :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈range n,x i ^ 2) (∑ i∈range n,x i*y i)
   (∑ i∈range n,y i ^ 2)
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 let xA (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (n:ℕ) (z:ℝ × ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  kI (fun i=>(v i z).1) (fun i=>(v i z).2) n
 (∫ z in Q \ K,f5 (xA v n z) (g z)) =
   ∑ i∈range n,∫ z in Q \ K,cq (v i) g z:=by
 intro yI kI f5 gF cq xA
 have aI2: ∀ (x y:ℕ->ℝ) (n:ℕ) (g:(Matrix (Fin 2) (Fin 2) ℝ)),f5 (kI x y n) g = ∑ i∈range n,gF ![x i,y i] g:=@aI2
 simp only [xA,aI2]
 exact integral_finsetSum _ (fun i _ =>
  ((acq (hv i).continuousOn hg hPD).integrableOn_compact hQ).mono_set sdiff_subset)
set_option maxHeartbeats 480000 in
lemma aGd (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (n:ℕ) (hv: ∀ i,ContDiff ℝ ∞ (v i)) {Q K:Set (ℝ × ℝ)} (hQ:IsCompact Q) (hK:IsClosed K) {ε:ℝ} :
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let lK (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  ∑ j∈Finset.range n,∑ i∈Finset.range j,|x i*y j - x j*y i|
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈Finset.range n,x i ^ 2) (∑ i∈Finset.range n,x i*y i)
   (∑ i∈Finset.range n,y i ^ 2)
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let xA (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (n:ℕ) (z:ℝ × ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  kI (fun i=>(v i z).1) (fun i=>(v i z).2) n
 let Ct (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (n:ℕ) (z:ℝ × ℝ):ℝ:=
  lK (fun i=>(v i z).1) (fun i=>(v i z).2) n
 ∀ (hε:(∫ z in Q \ K,2*Ct v n z)<ε),∃ (R:ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)),0<R∧ContDiff ℝ ∞ g ∧
   (∀ z,(g z).PosDef) ∧
   (∀ᶠ z in 𝓝ˢ K,g z=bT z • 1) ∧
   (∀ z∉closedBall 0 R,g z=bT z • 1) ∧
   (∫ z in Q \ K,f5 (xA v n z) (g z))<ε:=by
 intro yI lK kI f5 bT xA Ct hε
 let pP (g:(Matrix (Fin 2) (Fin 2) ℝ)) (t:ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  (1 - t) • 1+t • g
 have BM: ∀ (g:(Matrix (Fin 2) (Fin 2) ℝ)),pP g 0=1:=@BM
 have JZ: ∀ (g:(Matrix (Fin 2) (Fin 2) ℝ)),pP g 1=g:=@JZ
 have J0: ∀ {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {t:ℝ} (ht:t∈Set.Icc 0 1),(pP g t).PosDef:=@J0
 have aeD: ∀ (x y:ℕ->(ℝ × ℝ)->ℝ) (n:ℕ) (hx: ∀ i,ContDiff ℝ ∞ (x i)) (hy: ∀ i,ContDiff ℝ ∞ (y i)) {K S U:Set (ℝ × ℝ)} (hK:IsCompact K) (hS:Bornology.IsBounded S) (hSm:MeasurableSet S) (hU:IsOpen U) (hKU:K⊆U) {ε:ℝ} (hε:(∫ z in S \ K,2*lK (fun i=>x i z) (fun i=>y i z) n)<ε),∃ (τ:ℝ) (N:Set (ℝ × ℝ)) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)),0<τ∧IsOpen N∧K⊆N∧N⊆U∧ContDiff ℝ ∞ g∧(∀ z,(g z).PosDef)∧(∀ᶠ z in 𝓝ˢ K,g z=1)∧(∀ z∉N,g z=kI (fun i=>x i z) (fun i=>y i z) n+τ • 1)∧(∫ z in S \ K,f5 (kI (fun i=>x i z) (fun i=>y i z) n) (g z))<ε:=@aeD
 have aaD: ∀ (t:ℝ),pP 1 t=1:=@aaD
 have Ir: ∀ (A:(Matrix (Fin 2) (Fin 2) ℝ)) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {c:ℝ} (hc:0<c),f5 A (c • g)=f5 A g:=@Ir
 have wV: ∀ (z:ℝ × ℝ),0<bT z:=@wV
 have acj:ContDiff ℝ ∞ bT:=@acj
 obtain ⟨R,hR,hQR⟩:=hQ.isBounded.exists_pos_norm_lt
 have hQB:Q⊆ball 0 R:=fun z hz=>by
  simpa only [mem_ball,dist_zero_right] using hQR z hz
 let L:=K∩closedBall 0 R
 have hL:IsCompact L:=(isCompact_closedBall (0:ℝ × ℝ) R).of_isClosed_subset
  (hK.inter isClosed_closedBall) inter_subset_right
 have gl:Q \ L=Q \ K:=by
  ext z
  constructor
  ·intro hz
   exact ⟨hz.1,fun hzK=>hz.2 ⟨hzK,ball_subset_closedBall (hQB hz.1)⟩⟩
  ·exact fun hz=>⟨hz.1,fun hzL=>hz.2 hzL.1⟩
 obtain ⟨τ,N,g₀,_,_,_,_,hg₀,Se,d0,_,aF⟩:=
  aeD (fun i z=>(v i z).1) (fun i z=>(v i z).2) n
   (fun i=>(hv i).fst) (fun i=>(hv i).snd) hL hQ.isBounded
   hQ.isClosed.measurableSet isOpen_univ (subset_univ _) (gl.symm ▸ hε)
 obtain ⟨ψ,hzero,bK,V8⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
  (𝓘(ℝ,ℝ × ℝ)) isOpen_ball.isClosed_compl hQ.isClosed
   (disjoint_compl_left_iff_subset.mpr hQB) (n:=(⊤: ℕ∞))
 have hψ:ContDiff ℝ ∞ (ψ:(ℝ × ℝ)->ℝ):=contMDiff_iff_contDiff.mp ψ.contMDiff
 let b:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ):=fun z=>pP (g₀ z) (ψ z)
 have hb:ContDiff ℝ ∞ b:=
  ((contDiff_const.sub hψ).smul contDiff_const).add (hψ.smul hg₀)
 have agb (z:ℝ × ℝ):(b z).PosDef:=J0 (Se z) (V8 z)
 have Tf {z:ℝ × ℝ} (hz:z∈Q):b z=g₀ z:=by
  dsimp only [b]
  rw [bK.self_of_nhdsSet z hz,JZ]
 have aMM: ∀ᶠ z in 𝓝ˢ K,b z=1:=by
  apply eventually_nhdsSet_iff_forall.mpr
  intro z hz
  by_cases hzB:z∈closedBall 0 R
  ·filter_upwards [d0.filter_mono (nhds_le_nhdsSet (show z∈L from ⟨hz,hzB⟩))]
    with w hw
   simp only [b,hw,aaD]
  ·have v7:z∈(ball 0 R)ᶜ:=fun hh=>hzB (ball_subset_closedBall hh)
   filter_upwards [hzero.filter_mono (nhds_le_nhdsSet v7)] with w hw
   simp only [b,hw,BM]
 refine ⟨R,fun z=>bT z • b z,hR,
  acj.smul hb,
  fun z=>(agb z).smul (wV z),?_,?_,?_⟩
 ·filter_upwards [aMM] with z hz
  rw [hz]
 ·intro z hz
  have v7:z∈(ball 0 R)ᶜ:=fun hh=>hz (ball_subset_closedBall hh)
  simp only [b,hzero.self_of_nhdsSet z v7,BM]
 ·rw [gl] at aF
  have heq:(∫ z in Q \ K,f5 (xA v n z)
    (bT z • b z)) =
    ∫ z in Q \ K,f5 (xA v n z) (g₀ z):=by
   apply setIntegral_congr_fun (hQ.isClosed.measurableSet.diff hK.measurableSet)
   intro z hz
   change f5 (xA v n z) (bT z • b z) =
    f5 (xA v n z) (g₀ z)
   rw [Ir _ (agb z) (wV z),Tf hz.1]
  exact heq.trans_lt aF
lemma aFX
  {Ω Q K M:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsCompact Q) (j7:Q⊆Ω)
  (hM:IsClosed M) (aV:frontier M⊆interior K)
  {v:(ℝ × ℝ)->ℝ × ℝ} (hv:ContDiffOn ℝ ∞ v (Ω∩interior M)) :
  ∃ V:(ℝ × ℝ)->ℝ × ℝ,ContDiff ℝ ∞ V ∧
   ∀ z∈Q \ K,V z=M.indicator v z:=by
 let A:=(Q∩(interior K)ᶜ)∩M
 have hA:IsClosed A:=(hQ.isClosed.inter isOpen_interior.isClosed_compl).inter hM
 have hAU:A⊆Ω∩interior M:=by
  intro z hz
  exact ⟨j7 hz.1.1,(mem_interior_iff_notMem_frontier hz.2).mpr
   (fun hb=>hz.1.2 (aV hb))⟩
 obtain ⟨vx,hvx,hex,hzx⟩:=Cr
  (hΩ.inter isOpen_interior) hA hAU hv.fst 0
 obtain ⟨vy,hvy,hey,hzy⟩:=Cr
  (hΩ.inter isOpen_interior) hA hAU hv.snd 0
 refine ⟨fun z=>(vx z,vy z),hvx.prodMk hvy,?_⟩
 intro z hz
 change (vx z,vy z)=M.indicator v z
 by_cases hzM:z∈M
 ·have hzA:z∈A:=⟨⟨hz.1,fun hi=>hz.2 (interior_subset hi)⟩,hzM⟩
  rw [indicator_of_mem hzM,hex.self_of_nhdsSet hzA,hey.self_of_nhdsSet hzA]
 ·have hzU:z∉Ω∩interior M:=fun h=>hzM (interior_subset h.2)
  simp only [indicator_of_notMem hzM,hzx z hzU,hzy z hzU,Prod.mk_zero_zero]
end J
section J
open Finset
open scoped ContDiff Matrix.Norms.Elementwise
lemma tW {f g:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hfg:f=ᶠ[𝓝 x] g) :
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
 a7 f x=a7 g x:=by
 intro gu iH k0 bL a7
 have hx:f x=g x:=hfg.self_of_nhds
 have bQ:k0 f x=k0 g x:=congrArg (fun t=>gu t - 1/2) hx
 have heq:iH f (k0 f x)=ᶠ[𝓝 x] iH g (k0 g x):=by
  filter_upwards [hfg] with y hy
  change (AddCircle.equivIco 1 (k0 f x) (f y):ℝ) =
   (AddCircle.equivIco 1 (k0 g x) (g y):ℝ)
  rw [hy]
  exact congrArg (fun a=>(AddCircle.equivIco 1 a (g y):ℝ)) bQ
 simp only [a7,bL,heq.fderiv_eq (𝕜:=ℝ)]
lemma aeU (v:(ℝ × ℝ)->ℝ × ℝ) (z:ℝ × ℝ) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 cq v (fun z=>bT z • 1) z=(v z).1 ^ 2+(v z).2 ^ 2:=by
 intro gF bT cq
 have KG: ∀ (a b:ℝ),gF ![a,b] 1=a ^ 2+b ^ 2:=@KG
 have wV: ∀ (z:ℝ × ℝ),0<bT z:=@wV
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 have xq: ∀ (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)),gF v g=f5 (Matrix.vecMulVec v v) g:=@xq
 have Ir: ∀ (A:(Matrix (Fin 2) (Fin 2) ℝ)) {g:(Matrix (Fin 2) (Fin 2) ℝ)} (hg:g.PosDef) {c:ℝ} (hc:0<c),f5 A (c • g)=f5 A g:=@Ir
 unfold cq
 rw [xq,
  Ir _ Matrix.PosDef.one (wV z),
  ← xq,KG]
lemma ai0 {μ:Measure (ℝ × ℝ)} {v:(ℝ × ℝ)->ℝ × ℝ} (hv:MemLp v 2 μ) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 Integrable (cq v (fun z=>bT z • 1)) μ:=by
 intro gF bT cq
 have aeU: ∀ (v:(ℝ × ℝ)->ℝ × ℝ) (z:ℝ × ℝ),cq v (fun z=>bT z • 1) z=(v z).1 ^ 2+(v z).2 ^ 2:=@aeU
 have hx:=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hv
 have hy:=(ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hv
 have hxx:MemLp (fun z=>(v z).1*(v z).1) 1 μ:=hx.mul hx
 have hyy:MemLp (fun z=>(v z).2*(v z).2) 1 μ:=hy.mul hy
 have hi:=(memLp_one_iff_integrable.mp hxx).add (memLp_one_iff_integrable.mp hyy)
 exact hi.congr (Eventually.of_forall fun z=>by
  simpa only [pow_two,Pi.add_apply] using (aeU v z).symm)
end J
end al
section J
open al
open scoped ContDiff
lemma abX (L:ℂ →L[ℝ] ℝ) :
  ‖L‖ ^ 2=(L 1) ^ 2+(L Complex.I) ^ 2:=by
 let a:=(L 1) ^ 2+(L Complex.I) ^ 2
 have ha:0≤a:=add_nonneg (sq_nonneg _) (sq_nonneg _)
 have hu: ‖L‖ ≤ Real.sqrt a:=by
  apply L.opNorm_le_bound (Real.sqrt_nonneg a)
  intro z
  rw [qH,Real.norm_eq_abs]
  have hz: ‖z‖ ^ 2=z.re ^ 2+z.im ^ 2:=by
   rw [Complex.sq_norm,Complex.normSq_apply]
   ring
  have hsq:(z.re*L 1+z.im*L Complex.I) ^ 2≤a * ‖z‖ ^ 2:=by
   dsimp only [a]
   rw [hz]
   nlinarith [sq_nonneg (z.re*L Complex.I - z.im*L 1)]
  have hs:(Real.sqrt a * ‖z‖) ^ 2=a * ‖z‖ ^ 2:=by
   rw [mul_pow,Real.sq_sqrt ha]
  nlinarith [sq_abs (z.re*L 1+z.im*L Complex.I),
   abs_nonneg (z.re*L 1+z.im*L Complex.I),
   mul_nonneg (Real.sqrt_nonneg a) (norm_nonneg z)]
 have hd:=abW L
 have aOl: ‖(L 1:ℂ)+(L Complex.I:ℂ)*Complex.I‖ ^ 2=a:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
   Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  dsimp only [a]
  ring
 have hlo:=pow_le_pow_left₀ (norm_nonneg _) hd 2
 have hhi:=pow_le_pow_left₀ (norm_nonneg L) hu 2
 rw [aOl] at hlo
 rw [Real.sq_sqrt ha] at hhi
 exact le_antisymm hhi hlo
set_option maxHeartbeats 480000 in
lemma aa9 {D:Set (ℝ × ℝ)} (hD:IsOpen D) {u:(ℝ × ℝ)->UnitAddCircle} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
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
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hu:bZ u D) {z:ℂ} (hz:Complex.equivRealProdCLM z∈D),‖bL (u∘Complex.equivRealProdCLM) z‖ ^ 2 =
   cq (a7 u) (fun _=>1) (Complex.equivRealProdCLM z):=by
 intro gF bZ gu iH k0 bL a7 cq hu z hz
 have KG: ∀ (a b:ℝ),gF ![a,b] 1=a ^ 2+b ^ 2:=@KG
 have abX: ∀ (L:ℂ →L[ℝ] ℝ),‖L‖ ^ 2=(L 1) ^ 2+(L Complex.I) ^ 2:=@abX
 have BV: ∀ {E H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {u:H->UnitAddCircle} {U:Set H} (hU:IsOpen U) (hu:bZ u U) {f:E->H} {x:E} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),bL (u∘f) x=(bL u (f x)).comp (fderiv ℝ f x):=@BV
 rw [abX,BV hD hu Complex.equivRealProdCLM.differentiableAt hz,
  Complex.equivRealProdCLM.fderiv]
 simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
  Complex.equivRealProdCLM_apply,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
  cq,a7,KG]
lemma aYY {D A:Set (ℝ × ℝ)} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D) {u:(ℝ × ℝ)->UnitAddCircle} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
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
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hu:bZ u D),(∫ z in Complex.equivRealProdCLM ⁻¹' A,
   ‖bL (u∘Complex.equivRealProdCLM) z‖ ^ 2) =
   ∫ x in A,cq (a7 u) (fun _=>1) x:=by
 intro gF bZ gu iH k0 bL a7 cq hu
 calc
  _ = ∫ z in Complex.equivRealProdCLM ⁻¹' A,
    cq (a7 u) (fun _=>1) (Complex.equivRealProdCLM z):=by
   apply setIntegral_congr_fun (hA.preimage Complex.equivRealProdCLM.continuous.measurable)
   intro z hz
   exact aa9 hD hu (hAD hz)
  _=_:=Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
   Complex.measurableEquivRealProd.measurableEmbedding _ A
set_option maxHeartbeats 480000 in
lemma a5p {D A:Set (ℝ × ℝ)} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D) {u:(ℝ × ℝ)->UnitAddCircle} :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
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
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 ∀ (hu:bZ u D) (hi:IntegrableOn (cq (a7 u) (fun _=>1)) A),MemLp (bL (u∘Complex.equivRealProdCLM)) 2
   (volume.restrict (Complex.equivRealProdCLM ⁻¹' A)):=by
 intro gF bZ gu iH k0 bL a7 cq hu hi
 have hmp:=Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
  Complex.measurableEquivRealProd.measurableEmbedding A
 have hcomp:IntegrableOn (fun z:ℂ=>cq (a7 u) (fun _=>1)
   (Complex.equivRealProdCLM z)) (Complex.equivRealProdCLM ⁻¹' A):=
  (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
 have hsm:bZ (u∘Complex.equivRealProdCLM) (Complex.equivRealProdCLM ⁻¹' D):=by
  intro z hz a ha
  exact (hu _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
 have hm:AEStronglyMeasurable (bL (u∘Complex.equivRealProdCLM))
   (volume.restrict (Complex.equivRealProdCLM ⁻¹' A)):=((E5 (hD.preimage Complex.equivRealProdCLM.continuous) hsm).continuousOn.mono
  (preimage_mono hAD)).aestronglyMeasurable (hA.preimage Complex.equivRealProdCLM.continuous.measurable)
 apply (memLp_two_iff_integrable_sq_norm hm).mpr
 apply hcomp.congr
 filter_upwards [ae_restrict_mem (hA.preimage Complex.equivRealProdCLM.continuous.measurable)] with z hz
 exact (aa9 hD hu (hAD hz)).symm
end J
lemma ab4 (B:ℂ →L[ℝ] ℂ) :
  B.det=(B 1).re*(B Complex.I).im - (B Complex.I).re*(B 1).im:=by
 rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
 simp only [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,
  ContinuousLinearMap.coe_coe,Matrix.cons_val_zero,Matrix.cons_val_one]
lemma a9Q (A:(ℝ × ℝ) →L[ℝ] ℂ) :
 let mh (A:(ℝ × ℝ) →L[ℝ] ℂ):ℝ:=
  (A (1,0)).re*(A (0,1)).im - (A (1,0)).im*(A (0,1)).re
 (A.comp (Complex.equivRealProdCLM:ℂ →L[ℝ] (ℝ × ℝ))).det =
   mh A:=by
 intro mh
 rw [ab4]
 change (A (1,0)).re*(A (0,1)).im - (A (0,1)).re*(A (1,0)).im=_
 unfold mh
 ring
lemma aZe {S:Set (ℝ × ℝ)} (hS:MeasurableSet S) {F:(ℝ × ℝ)->ℂ} {A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] ℂ)} (hF: ∀ p∈S,HasFDerivAt F (A p) p) (hi:InjOn F S) (q:ℂ->ℝ) :
 let mh (A:(ℝ × ℝ) →L[ℝ] ℂ):ℝ:=
  (A (1,0)).re*(A (0,1)).im - (A (1,0)).im*(A (0,1)).re
 (∫ z in F '' S,q z) =
   ∫ p in S,|mh (A p)| * q (F p):=by
 intro mh
 let e:=Complex.equivRealProdCLM
 let T:Set ℂ:=e ⁻¹' S
 let G:ℂ->ℂ:=F∘e
 have hT:MeasurableSet T:=hS.preimage e.continuous.measurable
 have hG: ∀ z∈T,HasFDerivWithinAt G ((A (e z)).comp (e:ℂ →L[ℝ] (ℝ × ℝ))) T z:=by
  intro z hz
  exact ((hF (e z) hz).comp z e.hasFDerivAt).hasFDerivWithinAt
 have hiG:InjOn G T:=by
  intro x hx y hy h
  exact e.injective (hi hx hy h)
 have dm:G '' T=F '' S:=by
  ext z
  constructor
  ·rintro ⟨x,hx,rfl⟩
   exact ⟨e x,hx,rfl⟩
  ·rintro ⟨p,hp,rfl⟩
   exact ⟨e.symm p,by simpa [T] using hp,by simp [G]⟩
 have hc:=integral_image_eq_integral_abs_det_fderiv_smul volume hT hG hiG q
 rw [dm] at hc
 dsimp only [e] at hc
 simp only [a9Q,smul_eq_mul] at hc
 have he:=Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
  Complex.measurableEquivRealProd.measurableEmbedding
  (fun p => |mh (A p)| * q (F p)) S
 exact hc.trans he
section J
open Metric
open scoped ContDiff
lemma axg {F:(ℝ × ℝ)->ℂ} (hF:ContDiff ℝ ∞ F) :
 let mh (A:(ℝ × ℝ) →L[ℝ] ℂ):ℝ:=
  (A (1,0)).re*(A (0,1)).im - (A (1,0)).im*(A (0,1)).re
 Continuous (fun p=> mh (fderiv ℝ F p)):=by
 intro mh
 have hd:=hF.continuous_fderiv (by simp)
 have h1:=hd.clm_apply (continuous_const (y:=(1,0)))
 have h2:=hd.clm_apply (continuous_const (y:=(0,1)))
 exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_im.comp h2)).sub
  ((Complex.continuous_im.comp h1).mul (Complex.continuous_re.comp h2))
end J
section J
open scoped ContDiff
lemma a8h {γ:ℝ->ℂ} {T:ℝ} (hγ:Periodic γ T) :
  Periodic (deriv γ) T:=by
 intro t
 rw [← deriv_comp_add_const]
 have h:(fun s=>γ (s+T))=γ:=funext hγ
 rw [h]
lemma am8 {γ:ℝ->ℂ} {P Q:ℂ->ℝ}
  (hγ:ContDiff ℝ ∞ γ) (hP:Continuous P) (hQ:Continuous Q) :
  Continuous (fun t=>P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im):=by
 have hd:=(contDiff_infty_iff_deriv.mp hγ).2.continuous
 exact ((hP.comp hγ.continuous).mul (Complex.continuous_re.comp hd)).add
  ((hQ.comp hγ.continuous).mul (Complex.continuous_im.comp hd))
lemma a9J {γ:ℝ->ℂ} (hγ:Periodic γ 1) (P Q:ℂ->ℝ) (t:ℝ) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 d3 P Q γ =
   ∫ s in (t-1/2)..(t+1/2),
    P (γ s)*(deriv γ s).re+Q (γ s)*(deriv γ s).im:=by
 intro d3
 have hd:=a8h hγ
 have hp:Periodic (fun s=>P (γ s)*(deriv γ s).re +
   Q (γ s)*(deriv γ s).im) 1:=by
  intro s
  dsimp only
  rw [hγ s,hd s]
 have h:=hp.intervalIntegral_add_eq 0 (t-1/2)
 simpa only [d3,zero_add,show t-1/2+1=t+1/2 by ring] using h
end J
lemma alU
  (e:OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r:ℝ)
  (hK:Icc (t-r,-r) (t+r,r)⊆e.source)
  {p:ℝ × ℝ} (hp:p∈Icc (t-r,-r) (t+r,r))
  (o9:p.1=t-r∨p.1=t+r∨p.2 = -r∨p.2=r) :
  e p∉e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r):=by
 rintro ⟨q,hq,heq⟩
 have hqK:q∈Icc (t-r,-r) (t+r,r):=
  ⟨⟨hq.1.1.le,hq.2.1.le⟩,⟨hq.1.2.le,hq.2.2.le⟩⟩
 have bke:q=p:=e.injOn (hK hqK) (hK hp) heq
 subst q
 rcases o9 with h | h | h | h
 ·exact (ne_of_gt hq.1.1) h
 ·exact (ne_of_lt hq.1.2) h
 ·exact (ne_of_gt hq.2.1) h
 ·exact (ne_of_lt hq.2.2) h
lemma a6A (H:ℂ ≃ₜ ℂ) (e:OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r:ℝ) (hr:0<r) (hK:Icc (t-r,-r) (t+r,r)⊆e.source) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hf: ∀ p∈Icc (t-r,-r) (t+r,r),
   e p∈frontier (ag H) ↔ p.2=0),(e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)⊆ag H ∧
   e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)⊆(closure (ag H))ᶜ) ∨
  (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)⊆ag H ∧
   e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)⊆(closure (ag H))ᶜ):=by
 intro ag hf
 have hB:Ioo (t-r) (t+r) ×ˢ Ioo (-r) r⊆Icc (t-r,-r) (t+r,r):=by
  rintro p ⟨hp,hq⟩
  exact ⟨⟨hp.1.le,hq.1.le⟩,⟨hp.2.le,hq.2.le⟩⟩
 apply alV H e (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r))
  ?_ t r hr (hB.trans hK) (subset_refl _) ?_
 ·rintro z ⟨p,hp,rfl⟩
  rw [e.left_inv (hK (hB hp))]
  exact hf p (hB hp)
 ·exact (hf (t,0) ⟨⟨by linarith,by linarith⟩,⟨by linarith,hr.le⟩⟩).mpr rfl
lemma a6E (H:ℂ ≃ₜ ℂ) (e:OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r:ℝ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hf: ∀ p∈Icc (t-r,-r) (t+r,r),
   e p∈frontier (ag H) ↔ p.2=0) (hp:e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)⊆ag H) (hn:e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)⊆(closure (ag H))ᶜ),ag H∩e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) =
   e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r):=by
 intro ag hf hp hn
 ext z
 constructor
 ·rintro ⟨hz,⟨p,hpB,rfl⟩⟩
  have a0:0<p.2:=by
   by_contra h
   rcases lt_or_eq_of_le (not_lt.mp h) with ng | hzero
   ·exact hn ⟨p,⟨hpB.1,⟨hpB.2.1,ng⟩⟩,rfl⟩ (subset_closure hz)
   ·have a5:=(hf p ⟨⟨hpB.1.1.le,hpB.2.1.le⟩,
     ⟨hpB.1.2.le,hpB.2.2.le⟩⟩).mpr hzero
    exact a5.2 ((b2 H).interior_eq.symm ▸ hz)
  exact ⟨p,⟨hpB.1,⟨a0,hpB.2.2⟩⟩,rfl⟩
 ·rintro ⟨p,hpP,rfl⟩
  exact ⟨hp ⟨p,hpP,rfl⟩,p,⟨hpP.1,⟨by linarith [hpP.2.1,hpP.2.2],hpP.2.2⟩⟩,rfl⟩
lemma a6B (H:ℂ ≃ₜ ℂ) (e:OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r:ℝ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hf: ∀ p∈Icc (t-r,-r) (t+r,r),
   e p∈frontier (ag H) ↔ p.2=0) (hp:e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)⊆ag H) (hn:e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)⊆(closure (ag H))ᶜ),ag H∩e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) =
   e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0):=by
 intro ag hf hp hn
 ext z
 constructor
 ·rintro ⟨hz,⟨p,hpB,rfl⟩⟩
  have a0:p.2<0:=by
   by_contra h
   rcases lt_or_eq_of_le (not_lt.mp h) with ng | hzero
   ·exact hn ⟨p,⟨hpB.1,⟨ng,hpB.2.2⟩⟩,rfl⟩ (subset_closure hz)
   ·have a5:=(hf p ⟨⟨hpB.1.1.le,hpB.2.1.le⟩,
     ⟨hpB.1.2.le,hpB.2.2.le⟩⟩).mpr hzero.symm
    exact a5.2 ((b2 H).interior_eq.symm ▸ hz)
  exact ⟨p,⟨hpB.1,⟨hpB.2.1,a0⟩⟩,rfl⟩
 ·rintro ⟨p,hpP,rfl⟩
  exact ⟨hp ⟨p,hpP,rfl⟩,p,⟨hpP.1,⟨hpP.2.1,by linarith [hpP.2.1,hpP.2.2]⟩⟩,rfl⟩
section J
open al
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma Wl {P Q:ℂ->ℝ} {F:(ℝ × ℝ)->ℂ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) (hF:ContDiff ℝ ∞ F) (a b:ℝ × ℝ) (hab:a≤b) :
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 (∫ x in Icc a b,
   ((((fderiv ℝ F x) (1,0)).re*((fderiv ℝ F x) (0,1)).im -
    ((fderiv ℝ F x) (1,0)).im*((fderiv ℝ F x) (0,1)).re) *
    ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I))) =
   ((∫ s in a.1..b.1,jc P Q F (1,0) (s,a.2)) +
    ∫ t in a.2..b.2,jc P Q F (0,1) (b.1,t)) -
   (∫ s in a.1..b.1,jc P Q F (1,0) (s,b.2)) -
    ∫ t in a.2..b.2,jc P Q F (0,1) (a.1,t):=by
 intro jc
 let A:=jc P Q F (1,0)
 let B:=jc P Q F (0,1)
 have hA:ContDiff ℝ ∞ A:=anI hP hQ hF _
 have hB:ContDiff ℝ ∞ B:=anI hP hQ hF _
 have jN:Continuous (fun x=>(fderiv ℝ B x) (1,0)+(fderiv ℝ (-A) x) (0,1)):=
  ((hB.continuous_fderiv (by simp)).clm_apply continuous_const).add
   (((hA.neg).continuous_fderiv (by simp)).clm_apply continuous_const)
 have hi:IntegrableOn (fun x=>(fderiv ℝ B x) (1,0) +
   (fderiv ℝ (-A) x) (0,1)) (Icc a b) volume:=
  jN.continuousOn.integrableOn_compact isCompact_Icc
 have he:=integral_divergence_prod_Icc_of_hasFDerivAt_of_le B (-A)
  (fderiv ℝ B) (fderiv ℝ (-A)) a b hab hB.continuous.continuousOn
  hA.neg.continuous.continuousOn
  (fun x _=>(hB.differentiable (by simp) x).hasFDerivAt)
  (fun x _=>(hA.neg.differentiable (by simp) x).hasFDerivAt) hi
 have S2 (x:ℝ × ℝ) :
   (fderiv ℝ B x) (1,0)+(fderiv ℝ (-A) x) (0,1) =
   ((((fderiv ℝ F x) (1,0)).re*((fderiv ℝ F x) (0,1)).im -
    ((fderiv ℝ F x) (1,0)).im*((fderiv ℝ F x) (0,1)).re) *
    ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I)):=by
  rw [fderiv_neg]
  change (fderiv ℝ B x) (1,0) - (fderiv ℝ A x) (0,1)=_
  exact bbp hP hQ hF x
 simp_rw [S2] at he
 simp only [Pi.neg_apply,intervalIntegral.integral_neg] at he
 change _=_ at he
 rw [he]
 ring
end J
section J
open scoped ContDiff
lemma alW {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) (P Q:ℂ->ℝ) (t:ℝ) :
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 jc P Q (cb γ) (1,0) (t,0) =
   P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im:=by
 intro jc cb
 have QH: ∀ {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) (t:ℝ) (v:ℝ × ℝ),(fderiv ℝ (cb γ) (t,0)) v=v.1 • deriv γ t+v.2 • (Complex.I*deriv γ t):=@QH
 simp only [jc,QH hγ,
  one_smul,zero_smul,add_zero,cb]
lemma Ed {P Q:ℂ->ℝ} {F:(ℝ × ℝ)->ℂ} {p v:ℝ × ℝ} (hP:P (F p)=0) (hQ:Q (F p)=0) :
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 jc P Q F v p=0:=by
 intro jc
 simp only [jc,hP,hQ,zero_mul,zero_add]
set_option maxHeartbeats 480000 in
lemma a6G {P Q:ℂ->ℝ} {γ:ℝ->ℂ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) (hγ:ContDiff ℝ ∞ γ) (a b R:ℝ) (hab:a≤b) (hR:0≤R) :
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 let mh (A:(ℝ × ℝ) →L[ℝ] ℂ):ℝ:=
  (A (1,0)).re*(A (0,1)).im - (A (1,0)).im*(A (0,1)).re
 ∀ (hl: ∀ y∈uIcc 0 R,P (cb γ (a,y))=0 ∧
   Q (cb γ (a,y))=0) (hr: ∀ y∈uIcc 0 R,P (cb γ (b,y))=0 ∧
   Q (cb γ (b,y))=0) (ht: ∀ x∈uIcc a b,P (cb γ (x,R))=0 ∧
   Q (cb γ (x,R))=0),(∫ p in Icc (a,0) (b,R),mh (fderiv ℝ (cb γ) p) *
   ((fderiv ℝ Q (cb γ p)) 1 -
    (fderiv ℝ P (cb γ p)) Complex.I)) =
   ∫ t in a..b,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im:=by
 intro cb mh hl hr ht
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 have hh:=Wl hP hQ
  (KI hγ) (a,0) (b,R) ⟨hab,hR⟩
 have Vl:(∫ y in 0..R,
   jc P Q (cb γ) (0,1) (b,y))=0:=by
  calc
   _ = ∫ _y in (0:ℝ)..R,(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro y hy
    exact Ed (hr y hy).1 (hr y hy).2
   _=0:=by simp
 have Vj:(∫ y in 0..R,
   jc P Q (cb γ) (0,1) (a,y))=0:=by
  calc
   _ = ∫ _y in (0:ℝ)..R,(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro y hy
    exact Ed (hl y hy).1 (hl y hy).2
   _=0:=by simp
 have aVJ:(∫ x in a..b,
   jc P Q (cb γ) (1,0) (x,R))=0:=by
  calc
   _ = ∫ _x in a..b,(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro x hx
    exact Ed (ht x hx).1 (ht x hx).2
   _=0:=by simp
 change (∫ p in Icc (a,0) (b,R),mh (fderiv ℝ (cb γ) p) *
  ((fderiv ℝ Q (cb γ p)) 1 -
   (fderiv ℝ P (cb γ p)) Complex.I))=_ at hh
 rw [Vl,Vj,aVJ,add_zero,sub_zero,sub_zero] at hh
 rw [hh]
 apply intervalIntegral.integral_congr
 intro t _
 exact alW hγ P Q t
lemma a6F {P Q:ℂ->ℝ} {γ:ℝ->ℂ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) (hγ:ContDiff ℝ ∞ γ) (a b R:ℝ) (hab:a≤b) (hR:0≤R) :
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 let mh (A:(ℝ × ℝ) →L[ℝ] ℂ):ℝ:=
  (A (1,0)).re*(A (0,1)).im - (A (1,0)).im*(A (0,1)).re
 ∀ (hl: ∀ y∈uIcc (-R) 0,P (cb γ (a,y))=0 ∧
   Q (cb γ (a,y))=0) (hr: ∀ y∈uIcc (-R) 0,P (cb γ (b,y))=0 ∧
   Q (cb γ (b,y))=0) (hb: ∀ x∈uIcc a b,P (cb γ (x,-R))=0 ∧
   Q (cb γ (x,-R))=0),(∫ p in Icc (a,-R) (b,0),mh (fderiv ℝ (cb γ) p) *
   ((fderiv ℝ Q (cb γ p)) 1 -
    (fderiv ℝ P (cb γ p)) Complex.I)) =
   -(∫ t in a..b,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im):=by
 intro cb mh hl hr hb
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 have hh:=Wl hP hQ
  (KI hγ) (a,-R) (b,0) ⟨hab,neg_nonpos.mpr hR⟩
 have Vl:(∫ y in (-R)..0,
   jc P Q (cb γ) (0,1) (b,y))=0:=by
  calc
   _ = ∫ _y in (-R)..(0:ℝ),(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro y hy
    exact Ed (hr y hy).1 (hr y hy).2
   _=0:=by simp
 have Vj:(∫ y in (-R)..0,
   jc P Q (cb γ) (0,1) (a,y))=0:=by
  calc
   _ = ∫ _y in (-R)..(0:ℝ),(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro y hy
    exact Ed (hl y hy).1 (hl y hy).2
   _=0:=by simp
 have aVp:(∫ x in a..b,
   jc P Q (cb γ) (1,0) (x,-R))=0:=by
  calc
   _ = ∫ _x in a..b,(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro x hx
    exact Ed (hb x hx).1 (hb x hx).2
   _=0:=by simp
 change (∫ p in Icc (a,-R) (b,0),mh (fderiv ℝ (cb γ) p) *
  ((fderiv ℝ Q (cb γ p)) 1 -
   (fderiv ℝ P (cb γ p)) Complex.I))=_ at hh
 rw [Vl,Vj,aVp,add_zero,zero_sub,sub_zero] at hh
 rw [hh]
 congr 1
 apply intervalIntegral.integral_congr
 intro t _
 exact alW hγ P Q t
set_option maxHeartbeats 480000 in
lemma ai9 {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) (a b c d:ℝ) :
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 let mh (A:(ℝ × ℝ) →L[ℝ] ℂ):ℝ:=
  (A (1,0)).re*(A (0,1)).im - (A (1,0)).im*(A (0,1)).re
 ∀ (hi:InjOn (cb γ) (Icc (a,c) (b,d))) (hj: ∀ p∈Icc (a,c) (b,d),
   0≤ mh (fderiv ℝ (cb γ) p)) (q:ℂ->ℝ),(∫ z in (cb γ) '' (Ioo a b ×ˢ Ioo c d),q z) =
   ∫ p in Icc (a,c) (b,d),
    mh (fderiv ℝ (cb γ) p)*q (cb γ p):=by
 intro cb mh hi hj q
 have KI: ∀ {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ),ContDiff ℝ ∞ (cb γ):=@KI
 have aZe: ∀ {S:Set (ℝ × ℝ)} (hS:MeasurableSet S) {F:(ℝ × ℝ)->ℂ} {A:(ℝ × ℝ)->((ℝ × ℝ) →L[ℝ] ℂ)} (hF: ∀ p∈S,HasFDerivAt F (A p) p) (hi:InjOn F S) (q:ℂ->ℝ),(∫ z in F '' S,q z) = ∫ p in S,|mh (A p)| * q (F p):=@aZe
 have aq:Ioo a b ×ˢ Ioo c d⊆Icc (a,c) (b,d):=by
  rintro p ⟨hp,hq⟩
  exact ⟨⟨hp.1.le,hq.1.le⟩,⟨hp.2.le,hq.2.le⟩⟩
 rw [aZe (measurableSet_Ioo.prod measurableSet_Ioo)
  (fun p _=>((KI hγ).differentiable (by simp) p).hasFDerivAt)
  (hi.mono aq)]
 calc
  _ = ∫ p in Ioo a b ×ˢ Ioo c d,
    mh (fderiv ℝ (cb γ) p)*q (cb γ p):=by
   apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
   intro p hp
   dsimp only
   rw [abs_of_nonneg (hj p (aq hp))]
  _=_:=by
   rw [← Icc_prod_Icc,Measure.volume_eq_prod]
   exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
lemma Ya {P Q:ℂ->ℝ} {N:Set ℂ}
  (hP:tsupport P⊆N) (hQ:tsupport Q⊆N) {z:ℂ} (hz:z∉N) :
  (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I=0:=by
 rw [fderiv_of_notMem_tsupport ℝ (fun h=>hz (hQ h)),
  fderiv_of_notMem_tsupport ℝ (fun h=>hz (hP h))]
 simp
end J
section J
open Metric Bornology
open scoped ContDiff Classical
set_option maxHeartbeats 480000 in
lemma a6D {H:ℂ ≃ₜ ℂ} {γ:ℝ->ℂ} (e:OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r:ℝ) (hr:0<r) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let cb (γ:ℝ->ℂ) (p:ℝ × ℝ):ℂ:=
  γ p.1+p.2 • (Complex.I*deriv γ p.1)
 ∀ (he: ∀ p,e p=cb γ p) (hK:Icc (t-r,-r) (t+r,r)⊆e.source) (hf: ∀ p∈Icc (t-r,-r) (t+r,r),
   e p∈frontier (ag H) ↔ p.2=0) (positive:Bool) (GK: ∃ δ>0,∀ ρ∈Ioo (0:ℝ) δ,
   if positive then
    cb γ (t,ρ)∈ag H ∧
     cb γ (t,-ρ)∈(closure (ag H))ᶜ
   else
    cb γ (t,-ρ)∈ag H ∧
     cb γ (t,ρ)∈(closure (ag H))ᶜ),if positive then
   e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)⊆ag H ∧
    e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)⊆(closure (ag H))ᶜ
  else
   e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)⊆ag H ∧
    e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)⊆(closure (ag H))ᶜ:=by
 intro ag cb he hK hf positive GK
 obtain ⟨δ,hδ,hg⟩:=GK
 obtain ⟨ρ,dC,hρ⟩:=exists_between (lt_min hr hδ)
 have VR:ρ<r:=hρ.trans_le (min_le_left _ _)
 have Dm:ρ<δ:=hρ.trans_le (min_le_right _ _)
 have CY:e (t,ρ)∈e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r):=
  ⟨(t,ρ),⟨⟨by linarith,by linarith⟩,⟨dC,VR⟩⟩,rfl⟩
 have L7:e (t,-ρ)∈e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0):=
  ⟨(t,-ρ),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
 rcases a6A H e t r hr hK hf with cr | cS
 ·cases positive
  ·have hx:=(hg ρ ⟨dC,Dm⟩).2
   exact False.elim (hx (subset_closure (he (t,ρ) ▸ cr.1 CY)))
  ·exact cr
 ·cases positive
  ·exact cS
  ·have hx:=(hg ρ ⟨dC,Dm⟩).1
   exact False.elim ((he (t,ρ) ▸ cS.2 CY) (subset_closure hx))
end J
section J
open scoped ContDiff
lemma ai5 {f:ℂ->ℝ}
  (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f) (v:ℂ) :
  (∫ z,(fderiv ℝ f z) v)=0:=by
 have hd:Continuous (fun z=>(fderiv ℝ f z) v):=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const
 have hi:Integrable (fun z=>(fderiv ℝ f z) v) volume:=hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
 have he:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  (μ:=volume) (f:=fun _:ℂ=>(1:ℝ)) (g:=f) (v:=v)
  (by
   simp only [fderiv_const_apply,zero_apply,zero_mul]
   exact integrable_zero _ _ _)
  (by simpa only [one_mul] using hi)
  (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hc)
  (fun _ _=>differentiableAt_const _)
  (fun z _=>hf.differentiable (by simp) z)
 simpa only [one_mul,fderiv_const_apply,zero_apply,zero_mul,integral_zero,neg_zero] using he
lemma aYZ {P Q:ℂ->ℝ}
  (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q)
  (hcP:HasCompactSupport P) (hcQ:HasCompactSupport Q) :
  (∫ z,(fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I)=0:=by
 have hiP:Integrable (fun z=>(fderiv ℝ P z) Complex.I) volume:=((hP.continuous_fderiv (by simp)).clm_apply
  (continuous_const (y:=Complex.I))).integrable_of_hasCompactSupport (hcP.fderiv_apply ℝ _)
 have hiQ:Integrable (fun z=>(fderiv ℝ Q z) 1) volume:=((hQ.continuous_fderiv (by simp)).clm_apply
  (continuous_const (y:=(1:ℂ)))).integrable_of_hasCompactSupport (hcQ.fderiv_apply ℝ _)
 rw [integral_sub hiQ hiP,ai5 hQ hcQ,
  ai5 hP hcP,sub_self]
end J
section J
open scoped ContDiff BigOperators
lemma a9K {ι:Type} [Fintype ι] {γ:ℝ->ℂ} (hγ:ContDiff ℝ ∞ γ) (A B:ι->ℂ->ℝ) (hA: ∀ i,Continuous (A i)) (hB: ∀ i,Continuous (B i)) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 d3 (fun z => ∑ i,A i z) (fun z => ∑ i,B i z) γ =
   ∑ i,d3 (A i) (B i) γ:=by
 intro d3
 unfold d3
 rw [← intervalIntegral.integral_finsetSum (fun i _ =>
  (am8 hγ (hA i) (hB i)).intervalIntegrable 0 1)]
 apply intervalIntegral.integral_congr
 intro t _
 simp only [Finset.sum_add_distrib,Finset.sum_mul]
lemma aZl {ι:Type} [Fintype ι] (H:ℂ ≃ₜ ℂ) (A B:ι->ℂ->ℝ) (hA: ∀ i,ContDiff ℝ ∞ (A i)) (hB: ∀ i,ContDiff ℝ ∞ (B i)) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 (∫ z in ag H,
   (fderiv ℝ (fun w => ∑ i,B i w) z) 1 -
    (fderiv ℝ (fun w => ∑ i,A i w) z) Complex.I) =
   ∑ i,∫ z in ag H,(fderiv ℝ (B i) z) 1 - (fderiv ℝ (A i) z) Complex.I:=by
 intro ag
 have hi (i:ι):IntegrableOn
   (fun z=>(fderiv ℝ (B i) z) 1 - (fderiv ℝ (A i) z) Complex.I) (ag H):=by
  have hc:=((hB i).continuous_fderiv (by simp)).clm_apply (continuous_const (y:=(1:ℂ)))
  have hd:=((hA i).continuous_fderiv (by simp)).clm_apply (continuous_const (y:=Complex.I))
  exact ((hc.sub hd).continuousOn.integrableOn_compact
   (fM H)).mono_set subset_closure
 rw [← integral_finsetSum Finset.univ (fun i _=>hi i)]
 apply setIntegral_congr_fun (b2 H).measurableSet
 intro z _
 dsimp only
 rw [fderiv_fun_sum (fun i _=>(hB i).differentiable (by simp) z),
  fderiv_fun_sum (fun i _=>(hA i).differentiable (by simp) z)]
 simp only [_root_.sum_apply,Finset.sum_sub_distrib]
end J
section J
open Metric Bornology
open scoped Manifold ContDiff BigOperators
lemma aCp {K:Set ℂ} (hK:IsCompact K)
  (U:K->Set ℂ) (hU: ∀ x,IsOpen (U x)) (hxU: ∀ x:K,(x:ℂ)∈U x)
  (hb: ∀ x,IsBounded (U x)) :
  ∃ (I:Finset K) (ρ:I->ℂ->ℝ),
   (∀ i,ContDiff ℝ ∞ (ρ i))∧(∀ i,HasCompactSupport (ρ i)) ∧
   (∀ i,tsupport (ρ i)⊆U i.val) ∧
   (∀ z∈K,∑ i,ρ i z=1):=by
 classical
 have ay:K ⊆ ⋃ x:K,U x:=by
  intro z hz
  exact mem_iUnion.mpr ⟨⟨z,hz⟩,hxU ⟨z,hz⟩⟩
 obtain ⟨I,hI⟩:=hK.elim_finite_subcover U hU ay
 have Aa:K ⊆ ⋃ i:I,U i.val:=by
  intro z hz
  obtain ⟨x,hx,hzx⟩:=mem_iUnion₂.mp (hI hz)
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,hzx⟩
 obtain ⟨p,hp⟩:=SmoothPartitionOfUnity.exists_isSubordinate
  (𝓘(ℝ,ℂ)) hK.isClosed (fun i:I=>U i.val) (fun i=>hU i.val) Aa
 refine ⟨I,fun i z=>p i z,?_,?_,hp,?_⟩
 ·intro i
  exact contMDiff_iff_contDiff.mp (p i).contMDiff
 ·intro i
  exact isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,(hb i.val).subset (hp i)⟩
 ·intro z hz
  simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hz
end J
section J
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma a2r (g:ℂ->ℝ≥0∞) (hg:Measurable g)
  {a b:ℝ} (ha:0≤a) :
  (∫⁻ z in {z:ℂ | a < ‖z‖ ∧ ‖z‖ < b},g z) =
   ∫⁻ r in Ioo a b,∫⁻ θ in Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal r*g (Complex.polarCoord.symm (r,θ)):=by
 let A:={z:ℂ | a < ‖z‖ ∧ ‖z‖ < b}
 let S:=Ioo a b
 let T:=Ioo (-Real.pi) Real.pi
 let f:ℝ × ℝ->ℝ≥0∞:=fun p=>ENNReal.ofReal p.1*g (Complex.polarCoord.symm p)
 have hA:MeasurableSet A:=(isOpen_lt continuous_const continuous_norm).measurableSet.inter
  (isOpen_lt continuous_norm continuous_const).measurableSet
 have hP:MeasurableSet polarCoord.target:=
  polarCoord.open_target.measurableSet
 have hf:Measurable f:=by
  apply Measurable.mul (ENNReal.measurable_ofReal.comp measurable_fst)
  apply hg.comp
  change Measurable (fun p:ℝ × ℝ=>Complex.polarCoord.symm p)
  simp_rw [Complex.polarCoord_symm_apply]
  fun_prop
 have ahg:=Complex.lintegral_comp_polarCoord_symm (A.indicator g)
 rw [lintegral_indicator hA] at ahg
 calc
  _ = ∫⁻ p in polarCoord.target,
    ENNReal.ofReal p.1*(A.indicator g) (Complex.polarCoord.symm p):=ahg.symm
  _ = ∫⁻ p,(S ×ˢ T).indicator f p:=by
   rw [← lintegral_indicator hP]
   apply lintegral_congr
   intro p
   by_cases hp:p∈polarCoord.target
   ·have hp0:0<p.1:=hp.1
    have bw:Complex.polarCoord.symm p∈A ↔ p.1∈S:=by
     simp only [A,S,mem_ofPred_eq,mem_Ioo,Complex.norm_polarCoord_symm,
      abs_of_pos hp0]
    by_cases hS:p.1∈S
    ·have hST:p∈S ×ˢ T:=⟨hS,hp.2⟩
     rw [indicator_of_mem hp,indicator_of_mem hST,indicator_of_mem (bw.mpr hS)]
    ·have hST:p∉S ×ˢ T:=fun h=>hS h.1
     rw [indicator_of_mem hp,indicator_of_notMem hST,
      indicator_of_notMem (fun h=>hS (bw.mp h)),mul_zero]
   ·have hST:p∉S ×ˢ T:=by
     rintro ⟨hS,hT⟩
     exact hp ⟨lt_of_le_of_lt ha hS.1,hT⟩
    rw [indicator_of_notMem hp,indicator_of_notMem hST]
  _ = ∫⁻ p in S ×ˢ T,f p:=lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo) f
  _=_:=setLIntegral_prod f hf.aemeasurable
end J
section J
open Metric Real
open scoped ENNReal
lemma ab3 (p:ℝ × ℝ) :
  Complex.polarCoord.symm p=circleMap 0 p.1 p.2:=by
 rw [Complex.polarCoord_symm_apply]
 apply Complex.ext <;> simp [circleMap_zero_re,circleMap_zero_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
lemma a2h (q:ℂ->ℝ≥0∞) (hq:Measurable q)
  {a b:ℝ} (ha:0≤a) :
  (∫⁻ z in {z:ℂ | a < ‖z‖ ∧ ‖z‖ < b},q z) =
   ∫⁻ r in Ioo a b,ENNReal.ofReal r *
    ∫⁻ θ in Ioo (-Real.pi) Real.pi,q (circleMap 0 r θ):=by
 rw [a2r q hq ha]
 apply lintegral_congr
 intro r
 rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 congr 1
 apply lintegral_congr
 intro θ
 rw [ab3]
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma aZm (q:ℂ->ℝ) (R:ℝ) :
  (∫ z in ball (0:ℂ) R,q z) =
   ∫ p in Icc (0,-Real.pi) (R,Real.pi),p.1*q (Complex.polarCoord.symm p):=by
 let A:=ball (0:ℂ) R
 let S:=Ioo (0:ℝ) R
 let T:=Ioo (-Real.pi) Real.pi
 let f:ℝ × ℝ->ℝ:=fun p=>p.1*q (Complex.polarCoord.symm p)
 have hP:MeasurableSet polarCoord.target:=polarCoord.open_target.measurableSet
 have hp:=Complex.integral_comp_polarCoord_symm (A.indicator q)
 rw [integral_indicator isOpen_ball.measurableSet] at hp
 calc
  _ = ∫ p in polarCoord.target,p.1*(A.indicator q) (Complex.polarCoord.symm p):=hp.symm
  _ = ∫ p,(S ×ˢ T).indicator f p:=by
   rw [← integral_indicator hP]
   apply integral_congr_ae
   filter_upwards [] with p
   by_cases hp:p∈polarCoord.target
   ·have hp0:0<p.1:=hp.1
    have bw:Complex.polarCoord.symm p∈A ↔ p.1∈S:=by
     simp only [A,S,mem_ball_zero_iff,mem_Ioo,Complex.norm_polarCoord_symm,
      abs_of_pos hp0,and_iff_right hp0]
    by_cases hS:p.1∈S
    ·have hST:p∈S ×ˢ T:=⟨hS,hp.2⟩
     rw [indicator_of_mem hp,indicator_of_mem hST,indicator_of_mem (bw.mpr hS)]
    ·have hST:p∉S ×ˢ T:=fun h=>hS h.1
     rw [indicator_of_mem hp,indicator_of_notMem hST,
      indicator_of_notMem (fun h=>hS (bw.mp h)),mul_zero]
   ·have hST:p∉S ×ˢ T:=fun h=>hp ⟨h.1.1,h.2⟩
    rw [indicator_of_notMem hp,indicator_of_notMem hST]
  _ = ∫ p in S ×ˢ T,f p:=integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)
  _=_:=by
   rw [← Icc_prod_Icc,Measure.volume_eq_prod]
   exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
end J
section J
open scoped ContDiff
lemma awD:ContDiff ℝ ∞ (fun p=>Complex.polarCoord.symm p):=by
 simp_rw [Complex.polarCoord_symm_apply]
 exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
  (((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_snd))).add
   ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)).mul (contDiff_const (c:=Complex.I))))
lemma E3 (p v:ℝ × ℝ) :
  (fderiv ℝ (fun x=>Complex.polarCoord.symm x) p) v =
   ((Real.cos p.2*v.1 - p.1*Real.sin p.2*v.2:ℝ):ℂ) +
   ((Real.sin p.2*v.1+p.1*Real.cos p.2*v.2:ℝ):ℂ)*Complex.I:=by
 have hd:=Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hasFDerivAt_polarCoord_symm p)
 change HasFDerivAt (fun x=>Complex.polarCoord.symm x) _ p at hd
 rw [hd.fderiv]
 simp [fderivPolarCoordSymm,Matrix.toLin_finTwoProd_toContinuousLinearMap,
  Complex.equivRealProdCLM_symm_apply,sub_eq_add_neg,mul_assoc]
lemma avU (p:ℝ × ℝ) :
  ((fderiv ℝ (fun x=>Complex.polarCoord.symm x) p) (1,0)).re *
    ((fderiv ℝ (fun x=>Complex.polarCoord.symm x) p) (0,1)).im -
   ((fderiv ℝ (fun x=>Complex.polarCoord.symm x) p) (1,0)).im *
    ((fderiv ℝ (fun x=>Complex.polarCoord.symm x) p) (0,1)).re=p.1:=by
 simp only [E3,Complex.add_re,Complex.add_im,Complex.ofReal_re,
  Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
  mul_zero,mul_one,mul_neg,sub_zero,zero_add,add_zero,zero_sub]
 linear_combination p.1*Real.sin_sq_add_cos_sq p.2
end J
section J
open Metric
lemma yx (R:ℝ) (hR:0<R) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let yw (R:ℝ) (hR:0<R):ℂ ≃ₜ ℂ:=
  Homeomorph.mulLeft₀ (R:ℂ) (by exact_mod_cast hR.ne')
 ag (yw R hR)=ball (0:ℂ) R:=by
 intro ag yw
 have hn: ‖(R:ℂ)‖ = R:=by simp [abs_of_pos hR]
 have hRc:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
 ext z
 constructor
 ·rintro ⟨w,hw,rfl⟩
  rw [mem_ball,dist_zero_right]
  change ‖(R:ℂ)*w‖ < R
  rw [norm_mul,hn]
  have hw': ‖w‖ < 1:=by simpa only [mem_ball,dist_zero_right] using hw
  nlinarith
 ·intro hz
  have hz': ‖z‖ < R:=by simpa only [mem_ball,dist_zero_right] using hz
  refine ⟨z/(R:ℂ),?_,?_⟩
  ·rw [mem_ball,dist_zero_right]
   change ‖z/(R:ℂ)‖ < 1
   rw [norm_div,hn]
   exact (div_lt_one hR).mpr hz'
  ·change (R:ℂ)*(z/(R:ℂ))=z
   exact mul_div_cancel₀ z hRc
lemma yM (R t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 HasDerivAt (aW 0 R)
   (circleMap 0 R (2*Real.pi*t)*Complex.I*(2*Real.pi)) t:=by
 intro aW
 change HasDerivAt (fun s:ℝ=>circleMap 0 R (2*Real.pi*s)) _ t
 convert (postTransparency:=.instances) (hasDerivAt_circleMap 0 R (2*Real.pi*t)).scomp t
  ((hasDerivAt_id t).const_mul (2*Real.pi)) using 1 <;>
  simp only [Function.comp_def,Complex.real_smul,Complex.ofReal_mul,
   Complex.ofReal_ofNat,mul_one]
 ring
end J
section J
open scoped ContDiff
lemma bbq (P Q:ℂ->ℝ) (R:ℝ) :
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 Periodic (fun θ=>jc P Q (fun p=>Complex.polarCoord.symm p) (0,1) (R,θ))
   (2*Real.pi):=by
 intro jc
 intro θ
 simp only [jc,E3]
 simp only [Complex.polarCoord_symm_apply,Real.cos_add_two_pi,Real.sin_add_two_pi]
lemma bbr (P Q:ℂ->ℝ) (θ:ℝ) :
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 jc P Q (fun p=>Complex.polarCoord.symm p) (0,1) (0,θ)=0:=by
 intro jc
 simp only [jc,E3]
 simp
set_option maxHeartbeats 480000 in
lemma a9H (P Q:ℂ->ℝ) (R:ℝ) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 d3 P Q (aW 0 R) =
   ∫ θ in (-Real.pi)..Real.pi,
    jc P Q (fun p=>Complex.polarCoord.symm p) (0,1) (R,θ):=by
 intro d3 aW jc
 let B:ℝ->ℝ:=fun θ =>
  jc P Q (fun p=>Complex.polarCoord.symm p) (0,1) (R,θ)
 have he:d3 P Q (aW 0 R) =
   ∫ t in (0:ℝ)..1,(2*Real.pi)*B (2*Real.pi*t):=by
  unfold d3
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(yM R t).deriv]
  dsimp only [B,jc]
  rw [E3,ab3]
  dsimp only [aW]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,
   Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
   circleMap_zero_re,circleMap_zero_im]
  rw [show (2:ℂ).re=2 from rfl,show (2:ℂ).im=0 from rfl]
  ring
 rw [he]
 have hn:(∫ t in (0:ℝ)..1,(2*Real.pi)*B (2*Real.pi*t)) =
   ∫ θ in (0:ℝ)..2*Real.pi,B θ:=by
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul,mul_zero,mul_one] using
   (intervalIntegral.smul_integral_comp_mul_left B (a:=(0:ℝ)) (b:=1) (2*Real.pi))
 rw [hn]
 have hp:=(bbq P Q R).intervalIntegral_add_eq (-Real.pi) 0
 have hbound: -Real.pi+2*Real.pi=Real.pi:=by ring
 simpa only [hbound,zero_add] using hp.symm
lemma bdW {P Q:ℂ->ℝ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) {R:ℝ} (hR:0<R) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 d3 P Q (aW 0 R) =
   ∫ z in Metric.ball (0:ℂ) R,(fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I:=by
 intro d3 aW
 let jc (P Q:ℂ->ℝ) (F:(ℝ × ℝ)->ℂ)
   (v:ℝ × ℝ) (x:ℝ × ℝ):ℝ:=
  P (F x)*((fderiv ℝ F x) v).re+Q (F x)*((fderiv ℝ F x) v).im
 have he:=Wl hP hQ awD
  (0,-Real.pi) (R,Real.pi) ⟨hR.le,by linarith [Real.pi_pos]⟩
 simp only [avU] at he
 rw [← a9H P Q R] at he
 simp_rw [bbr] at he
 simp only [intervalIntegral.integral_zero,sub_zero] at he
 have aSX :
   (∫ s in (0:ℝ)..R,
    jc P Q (fun p=>Complex.polarCoord.symm p) (1,0) (s,Real.pi)) =
   ∫ s in (0:ℝ)..R,
    jc P Q (fun p=>Complex.polarCoord.symm p) (1,0) (s,-Real.pi):=by
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  simp only [jc,E3]
  simp [Complex.polarCoord_symm_apply]
 rw [aSX,← aZm (fun z =>
  (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) R] at he
 linarith
end J
section J
open Metric
open scoped ContDiff
lemma aqz (c:ℂ) (R t:ℝ) :
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 aW c R t=c+aW 0 R t:=by
 intro aW
 simp only [aW,circleMap,zero_add]
lemma a9I (c:ℂ) (R:ℝ) (P Q:ℂ->ℝ) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 d3 P Q (aW c R) =
   d3 (fun z=>P (c+z)) (fun z=>Q (c+z)) (aW 0 R):=by
 intro d3 aW
 have aqz: ∀ (c:ℂ) (R t:ℝ),aW c R t=c+aW 0 R t:=@aqz
 have heq:aW c R=(fun t=>c+aW 0 R t):=
  funext (aqz c R)
 have hd (t:ℝ):deriv (aW c R) t=deriv (aW 0 R) t:=by
  rw [heq,deriv_const_add]
 unfold d3
 apply intervalIntegral.integral_congr
 intro t _
 dsimp only
 rw [aqz,hd]
lemma aZr (c:ℂ) (R:ℝ) (q:ℂ->ℝ) :
  (∫ z in ball c R,q z) = ∫ z in ball (0:ℂ) R,q (c+z):=by
 have hm:MeasurePreserving (fun z:ℂ=>c+z) volume volume:=
  measurePreserving_add_left volume c
 have he:MeasurableEmbedding (fun z:ℂ=>c+z):=
  (Homeomorph.addLeft c).measurableEmbedding
 have hb:(fun z:ℂ=>c+z) ⁻¹' ball c R=ball 0 R:=by
  ext z
  simp only [mem_preimage,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
 have h:=hm.setIntegral_preimage_emb he q (ball c R)
 rw [hb] at h
 exact h.symm
lemma zzbif {P Q:ℂ->ℝ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) (c:ℂ) {R:ℝ} (hR:0<R) :
 let d3 (P Q:ℂ->ℝ) (γ:ℝ->ℂ):ℝ:=
  ∫ t in (0:ℝ)..1,P (γ t)*(deriv γ t).re+Q (γ t)*(deriv γ t).im
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 d3 P Q (aW c R) =
   ∫ z in ball c R,(fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I:=by
 intro d3 aW
 have bdW: ∀ {P Q:ℂ->ℝ} (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q) {R:ℝ} (hR:0<R),d3 P Q (aW 0 R) = ∫ z in Metric.ball (0:ℂ) R,(fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I:=@bdW
 have a9I: ∀ (c:ℂ) (R:ℝ) (P Q:ℂ->ℝ),d3 P Q (aW c R)=d3 (fun z=>P (c+z)) (fun z=>Q (c+z)) (aW 0 R):=@a9I
 rw [a9I]
 have hPc:ContDiff ℝ ∞ (fun z=>P (c+z)):=hP.comp (contDiff_const.add contDiff_id)
 have hQc:ContDiff ℝ ∞ (fun z=>Q (c+z)):=hQ.comp (contDiff_const.add contDiff_id)
 rw [bdW hPc hQc hR,aZr c R
  (fun z=>(fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I)]
 apply setIntegral_congr_fun isOpen_ball.measurableSet
 intro z _
 dsimp only
 rw [fderiv_comp_add_left,fderiv_comp_add_left]
end J
section J
open Metric
lemma aZf (U:Set ℂ) (c:ℂ) (r:ℝ) (q:ℂ->ℝ) :
  (∫ z in U∩closedBall c r,q z) = ∫ z in U∩ball c r,q z:=by
 apply setIntegral_congr_set
 filter_upwards [(measure_eq_zero_iff_ae_notMem).mp (Measure.addHaar_sphere volume c r)] with z hz
 apply propext
 have hne:dist z c≠r:=hz
 change (z∈U∧dist z c≤r) ↔ (z∈U∧dist z c<r)
 exact and_congr_right (fun _=>⟨fun h=>lt_of_le_of_ne h hne,fun h=>h.le⟩)
end J
section J
open Metric
open scoped BigOperators
lemma aZb (H:ℂ ≃ₜ ℂ) {n:ℕ} (c:Fin n->ℂ) (r:Fin n->ℝ) (hd:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hin: ∀ i,closedBall (c i) (r i)⊆ag H) {q:ℂ->ℝ} (hq:Continuous q),(∫ z in ag H,q z) - ∑ i,∫ z in ball (c i) (r i),q z =
   ∫ z in ag H \ ⋃ i,closedBall (c i) (r i),q z:=by
 intro ag hin q hq
 have hj:IntegrableOn q (ag H):=
  (hq.continuousOn.integrableOn_compact (fM H)).mono_set subset_closure
 have hcb (i:Fin n):IntegrableOn q (closedBall (c i) (r i)):=hj.mono_set (hin i)
 have vQ (i:Fin n):(∫ z in closedBall (c i) (r i),q z) =
   ∫ z in ball (c i) (r i),q z:=by
  simpa only [univ_inter] using aZf univ (c i) (r i) q
 rw [setIntegral_sdiff (MeasurableSet.iUnion fun _=> isClosed_closedBall.measurableSet)
  hj (iUnion_subset hin),integral_iUnion_fintype
   (fun _=> isClosed_closedBall.measurableSet) hd hcb]
 simp_rw [vQ]
end J
section J
open Metric
lemma ae1 (H:ℂ ≃ₜ ℂ) {n:ℕ} (c:Fin n->ℂ) (r:Fin n->ℝ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 IsClosed (closure (ag H) \ ⋃ i,ball (c i) (r i)):=by
 intro ag
 exact isClosed_closure.sdiff (isOpen_iUnion fun _=> isOpen_ball)
lemma auj (H:ℂ ≃ₜ ℂ) {n:ℕ} (c:Fin n->ℂ) (r:Fin n->ℝ) (hr: ∀ i,0<r i) (hd:Pairwise (Disjoint on fun i=>closedBall (c i) (r i))) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let aW (c:ℂ) (r:ℝ) (t:ℝ):ℂ:=circleMap c r (2*Real.pi*t)
 ∀ (hin: ∀ i,closedBall (c i) (r i)⊆ag H) (i:Fin n) (t:ℝ),aW (c i) (r i) t∈closure (ag H) \ ⋃ j,ball (c j) (r j):=by
 intro ag aW hin i t
 have hs:aW (c i) (r i) t∈sphere (c i) (r i):=by
  simpa only [aW,abs_of_pos (hr i)] using
   circleMap_mem_sphere' (c i) (r i) (2*Real.pi*t)
 have hc:aW (c i) (r i) t∈closedBall (c i) (r i):=
  sphere_subset_closedBall hs
 refine ⟨subset_closure (hin i hc),?_⟩
 intro hm
 obtain ⟨j,hj⟩:=mem_iUnion.mp hm
 by_cases hij:i=j
 ·subst j
  have ff:dist (aW (c i) (r i) t) (c i)=r i:=hs
  exact (not_lt_of_ge ff.ge) hj
 ·exact Set.disjoint_left.mp (hd hij) hc (ball_subset_closedBall hj)
end J
section J
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma Lk (π:X->Y) (hπ:Continuous π)
  (U:Set X) (hU:IsOpen U) (ho:IsOpen (π '' U))
  (hc:IsClosed (π '' closure U)) (ja:π ⁻¹' (π '' U)=U) :
  frontier (π '' U)=π '' frontier U:=by
 have hcl:closure (π '' U)=π '' closure U:=by
  apply Subset.antisymm
  ·exact closure_minimal (image_mono subset_closure) hc
  ·exact image_closure_subset_closure_image hπ
 rw [ho.frontier_eq,hcl,hU.frontier_eq]
 ext y
 constructor
 ·rintro ⟨⟨x,hx,rfl⟩,hy⟩
  exact ⟨x,⟨hx,fun h=>hy ⟨x,h,rfl⟩⟩,rfl⟩
 ·rintro ⟨x,⟨hx,hxn⟩,rfl⟩
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  intro h
  exact hxn (ja ▸ h)
end J
section J
open scoped Classical
lemma akx (p:Sphere) :
 map (chartSymm p) (𝓝 (chart p p))=𝓝 p:=by
 let inversion:Sphere ≃ₜ Sphere:={
  toFun:=sphereInv
  invFun:=sphereInv
  left_inv:=CannonMobius.inv_involutive
  right_inv:=CannonMobius.inv_involutive
  continuous_toFun:=CannonMobius.continuous_inv
  continuous_invFun:=CannonMobius.continuous_inv}
 let gQ (p:Sphere):Sphere ≃ₜ Sphere:=
  if p=OnePoint.infty then inversion else Homeomorph.refl _
 have he:chartSymm p=fun z:ℂ=>gQ p (z:Sphere):=
  funext (xd p)
 rw [he]
 change map (gQ p∘((↑):ℂ->Sphere)) (𝓝 (chart p p))=_
 rw [← map_map,← OnePoint.nhds_coe_eq,(gQ p).map_nhds_eq]
 congr 1
 rw [← xd,mA]
end J
lemma M1
  {f:Sphere->Sphere} {G K:Set Sphere}
  (hc:ContinuousOn f G)
  (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S))
  (hG:IsOpen G) (hi:InjOn f G) (hKG:K⊆G) :
  interior (f '' K)=f '' interior K:=by
 apply Subset.antisymm
 ·intro y hy
  obtain ⟨x,hx,rfl⟩:=interior_subset hy
  have hO:IsOpen (G∩f ⁻¹' interior (f '' K)):=
   hc.isOpen_inter_preimage hG isOpen_interior
  have aq:G∩f ⁻¹' interior (f '' K)⊆K:=by
   rintro z ⟨hzG,hz⟩
   obtain ⟨w,hw,he⟩:=interior_subset hz
   exact (hi (hKG hw) hzG he) ▸ hw
  exact ⟨x,interior_maximal aq hO ⟨hKG hx,hy⟩,rfl⟩
 ·exact interior_maximal (image_mono interior_subset)
   (ho _ isOpen_interior (interior_subset.trans hKG))
lemma aIE
  {f:Sphere->Sphere} {G K:Set Sphere}
  (hc:ContinuousOn f G)
  (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S))
  (hG:IsOpen G) (hi:InjOn f G) (hK:IsCompact K) (hKG:K⊆G) :
  frontier (f '' K)=f '' frontier K:=by
 have hfc:IsClosed (f '' K):=(hK.image_of_continuousOn (hc.mono hKG)).isClosed
 rw [frontier,hfc.closure_eq,M1 hc ho hG hi hKG,
  frontier,hK.isClosed.closure_eq]
 exact ((hi.mono hKG).image_sdiff_subset interior_subset).symm
lemma auD
  {f:Sphere->Sphere} {G K:Set Sphere}
  (hf:ContinuousOn f G) (hK:IsCompact K) (hKG:K⊆G)
  (iL:closure (interior K)=K) :
  closure (f '' interior K)=f '' K:=by
 have hc:ContinuousOn f K:=hf.mono hKG
 apply Subset.antisymm
 ·exact closure_minimal (image_mono interior_subset) (hK.image_of_continuousOn hc).isClosed
 ·have hci:ContinuousOn f (closure (interior K)):=iL.symm ▸ hc
  simpa only [iL] using hci.image_closure
lemma biN {T:Set ℂ} (hT:IsPreconnected T) (AD: ¬ Bornology.IsBounded T) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (cv:Disjoint T (frontier (ag H))),T⊆(closure (ag H))ᶜ:=by
 intro ag cv
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have kP:T⊆ag H∨T⊆(closure (ag H))ᶜ:=by
  apply hT.subset_or_subset (b2 H) isClosed_closure.isOpen_compl
  ·exact Set.disjoint_left.mpr fun _ hx hy=>hy (subset_closure hx)
  ·intro z hz
   by_cases hi:z∈ag H
   ·exact Or.inl hi
   ·right
    intro hc
    exact Set.disjoint_left.mp cv hz (by
     rw [(b2 H).frontier_eq]
     exact ⟨hc,hi⟩)
 rcases kP with h | h
 ·exact (AD ((fM H).isBounded.subset
   (h.trans subset_closure))).elim
 ·exact h
set_option maxHeartbeats 480000 in
lemma bgj {I:Type} [Finite I] {A:Set Sphere} (iL:closure (interior A)=A) (a1:IsPreconnected (interior A)) (aL:OnePoint.infty∈interior A) (H:I->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (eC:Pairwise (fun i j=>Disjoint (frontier (ag (H i)))
   (frontier (ag (H j))))) (a5:frontier A = ⋃ i,((↑):ℂ->Sphere) '' frontier (ag (H i))),Pairwise (Disjoint on fun i=>closure (ag (H i))) ∧
   Aᶜ = ⋃ i,((↑):ℂ->Sphere) '' ag (H i):=by
 intro ag eC a5
 have ub:IsClosed A:=iL ▸ isClosed_closure
 let T:Set ℂ:=((↑):ℂ->Sphere) ⁻¹' interior A
 have hT:=zH a1 (by
  simpa only [interior_interior] using aL)
 have LW (i:I):((↑):ℂ->Sphere) '' frontier (ag (H i))⊆frontier A:=by
  rw [a5]
  exact subset_iUnion (fun j:I=>((↑):ℂ->Sphere) '' frontier (ag (H j))) i
 have aLe (i:I):T⊆(closure (ag (H i)))ᶜ:=by
  apply biN hT.1 hT.2 (H i)
  apply Set.disjoint_left.mpr
  intro z hz i1
  have hzf:=LW i (mem_image_of_mem _ i1)
  exact hzf.2 hz
 have RD (i:I):A⊆(((↑):ℂ->Sphere) '' ag (H i))ᶜ:=by
  rw [← iL]
  apply closure_minimal ?_ (OnePoint.isOpen_image_coe.mpr (b2 (H i))).isClosed_compl
  intro p hp ds
  obtain ⟨z,hz,rfl⟩:=ds
  exact aLe i hp (subset_closure hz)
 have hd:Pairwise (Disjoint on fun i=>closure (ag (H i))):=by
  intro i j hij
  rcases acT (H i) (H j) (eC hij) with hd | hn | hn
  ·exact hd
  ·obtain ⟨z,hz⟩:=(pw (H i)).nonempty
   have hzA:(z:Sphere)∈A:=by
    simpa only [ub.closure_eq] using frontier_subset_closure
     (LW i (mem_image_of_mem _ hz))
   exact (RD j hzA (mem_image_of_mem _ (hn (frontier_subset_closure hz)))).elim
  ·obtain ⟨z,hz⟩:=(pw (H j)).nonempty
   have hzA:(z:Sphere)∈A:=by
    simpa only [ub.closure_eq] using frontier_subset_closure
     (LW j (mem_image_of_mem _ hz))
   exact (RD i hzA (mem_image_of_mem _ (hn (frontier_subset_closure hz)))).elim
 let U:Set ℂ:=((↑):ℂ->Sphere) ⁻¹' Aᶜ
 have hUo:IsOpen U:=ub.isOpen_compl.preimage OnePoint.continuous_coe
 have hUb:Bornology.IsBounded U:=by
  have hc:=((OnePoint.isOpen_iff_of_mem aL).mp isOpen_interior).2
  apply hc.isBounded.subset
  intro z hz aVz
  exact hz (interior_subset aVz)
 have ahl:frontier U=((↑):ℂ->Sphere) ⁻¹' frontier A:=by
  change frontier (((↑):ℂ->Sphere) ⁻¹' Aᶜ)=_
  rw [← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
   OnePoint.continuous_coe,frontier_compl]
 have ay:frontier U ⊆ ⋃ i,closure (ag (H i)):=by
  intro z hz
  rw [ahl] at hz
  obtain ⟨i,hi⟩:=mem_iUnion.mp (a5 ▸ hz)
  have hzi:z∈frontier (ag (H i)):=OnePoint.coe_injective.mem_set_image.mp hi
  exact mem_iUnion.mpr ⟨i,frontier_subset_closure hzi⟩
 have ow (i:I):frontier (ag (H i))⊆frontier U:=by
  intro z hz
  rw [ahl]
  exact LW i (mem_image_of_mem _ hz)
 have aLi:=IN H hd hUo hUb ay ow
 refine ⟨hd,Subset.antisymm ?_ ?_⟩
 ·intro p hp
  cases p using OnePoint.rec with
  | infty=>exact (hp (interior_subset aL)).elim
  | coe z =>
   obtain ⟨i,hi⟩:=mem_iUnion.mp (aLi hp)
   exact mem_iUnion.mpr ⟨i,z,hi,rfl⟩
 ·intro p hp hpA
  obtain ⟨i,hi⟩:=mem_iUnion.mp hp
  exact RD i hpA hi
lemma B4
  {f:Sphere->Sphere} {z:ℂ}
  (hf:IsConformalAt f (z:Sphere)) (aH:f (z:Sphere)≠OnePoint.infty) :
  ContinuousAt (fun w:ℂ=>finiteCoord (f (w:Sphere))) z:=by
 obtain ⟨_,d,_,hd⟩:=hf
 have he:(fun w=>chart (f (z:Sphere)) (f (chartSymm (z:Sphere) w))) =
   (fun w:ℂ=>finiteCoord (f (w:Sphere))):=by
  funext w
  simp only [chart,aH,ite_false,vf]
 rw [he,sE] at hd
 exact hd.continuousAt
set_option maxHeartbeats 480000 in
lemma ad9 :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (d9:aG) {f:Sphere->Sphere} {G K:Set Sphere} (hG:IsOpen G) (hf:ContinuousOn f G) (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hi:InjOn f G) (hK:IsCompact K) (hKG:K⊆G) (iL:closure (interior K)=K) (a1:IsPreconnected (interior K)) (aL:OnePoint.infty∈interior K) (bq:f OnePoint.infty=OnePoint.infty) {I:Type} [Finite I] (γ:I->Circle->ℂ) (hγ: ∀ i,Continuous (γ i)) (Vz: ∀ i,Injective (γ i)) (VA:Pairwise (fun i j=>Disjoint (range (γ i)) (range (γ j)))) (a5:frontier K = ⋃ i,((↑):ℂ->Sphere) '' range (γ i)),∃ H:I->ℂ ≃ₜ ℂ,
   (∀ i,frontier (ag (H i)) =
    range (fun t=>finiteCoord (f ((γ i t:ℂ):Sphere)))) ∧
   Pairwise (Disjoint on fun i=>closure (ag (H i))) ∧
   (f '' K)ᶜ = ⋃ i,((↑):ℂ->Sphere) '' ag (H i):=by
 intro aG ag d9 f G K hG hf ho hi hK hKG iL a1 aL bq I _ γ hγ Vz VA a5
 have xX (i:I) (t:Circle):((γ i t:ℂ):Sphere)∈K:=by
  apply hK.isClosed.closure_eq ▸ frontier_subset_closure
  rw [a5]
  exact mem_iUnion.mpr ⟨i,γ i t,⟨t,rfl⟩,rfl⟩
 have L3:OnePoint.infty∈G:=hKG (interior_subset aL)
 have aH (i:I) (t:Circle):f ((γ i t:ℂ):Sphere)≠OnePoint.infty:=
  rF hi L3 bq (hKG (xX i t))
 let δ:I->Circle->ℂ:=fun i t=>finiteCoord (f ((γ i t:ℂ):Sphere))
 have rK (i:I) (t:Circle):(δ i t:Sphere)=f ((γ i t:ℂ):Sphere):=
  CannonMobius.od (aH i t)
 have hδ (i:I):Continuous (δ i):=by
  apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
  have he:((↑):ℂ->Sphere)∘δ i=f∘((↑):ℂ->Sphere)∘γ i:=
   funext (rK i)
  rw [he]
  exact hf.comp_continuous (OnePoint.continuous_coe.comp (hγ i))
   (fun t=>hKG (xX i t))
 have AO (i:I):Injective (δ i):=by
  intro x y hxy
  apply Vz i
  apply OnePoint.coe_injective
  apply hi (hKG (xX i x)) (hKG (xX i y))
  exact (rK i x).symm.trans ((congrArg ((↑):ℂ->Sphere) hxy).trans (rK i y))
 choose H hH using fun i=>d9 (δ i) (hδ i) (AO i)
 have Lz (i:I):frontier (ag (H i))=range (δ i):=
  sN (H i) (δ i) (hH i)
 have hHp:Pairwise (fun i j=>Disjoint (frontier (ag (H i)))
   (frontier (ag (H j)))):=by
  intro i j hij
  rw [Lz i,Lz j]
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx⟩ ⟨y,hy⟩
  have he:((γ i x:ℂ):Sphere)=((γ j y:ℂ):Sphere):=by
   apply hi (hKG (xX i x)) (hKG (xX j y))
   exact (rK i x).symm.trans
    ((congrArg ((↑):ℂ->Sphere) (hx.trans hy.symm)).trans (rK j y))
  exact Set.disjoint_left.mp (VA hij) ⟨x,rfl⟩ ⟨y,OnePoint.coe_injective he.symm⟩
 have aPT (i:I):f '' (((↑):ℂ->Sphere) '' range (γ i)) =
   ((↑):ℂ->Sphere) '' range (δ i):=by
  ext p
  constructor
  ·rintro ⟨_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩
   exact ⟨δ i t,⟨t,rfl⟩,rK i t⟩
  ·rintro ⟨_,⟨t,rfl⟩,rfl⟩
   exact ⟨((γ i t:ℂ):Sphere),⟨γ i t,⟨t,rfl⟩,rfl⟩,(rK i t).symm⟩
 have aTB:frontier (f '' K) =
   ⋃ i,((↑):ℂ->Sphere) '' frontier (ag (H i)):=by
  rw [aIE hf ho hG hi hK hKG,a5,image_iUnion]
  congr 1
  funext i
  rw [Lz i]
  exact aPT i
 have UM:=M1 hf ho hG hi hKG
 have aTE:closure (interior (f '' K))=f '' K:=by
  rw [UM]
  exact auD hf hK hKG iL
 have aTA:IsPreconnected (interior (f '' K)):=by
  rw [UM]
  exact a1.image f (hf.mono (interior_subset.trans hKG))
 have aTC:OnePoint.infty∈interior (f '' K):=by
  rw [UM]
  exact ⟨OnePoint.infty,aL,bq⟩
 obtain ⟨hd,he⟩:=bgj aTE aTA aTC H hHp aTB
 exact ⟨H,Lz,hd,he⟩
lemma anh
  {f:ℂ->ℂ} {G K:Set ℂ} (hc:ContinuousOn f G)
  (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hG:IsOpen G)
  (hi:InjOn f G) (hKG:K⊆G):interior (f '' K)=f '' interior K:=by
 apply Subset.antisymm
 ·intro y hy
  obtain ⟨x,hx,rfl⟩:=interior_subset hy
  have hO:IsOpen (G∩f ⁻¹' interior (f '' K)):=
   hc.isOpen_inter_preimage hG isOpen_interior
  have aq:G∩f ⁻¹' interior (f '' K)⊆K:=by
   rintro z ⟨hzG,hz⟩
   obtain ⟨w,hw,he⟩:=interior_subset hz
   exact (hi (hKG hw) hzG he) ▸ hw
  exact ⟨x,interior_maximal aq hO ⟨hKG hx,hy⟩,rfl⟩
 ·exact interior_maximal (image_mono interior_subset)
   (ho _ isOpen_interior (interior_subset.trans hKG))
lemma a91
  {f:ℂ->ℂ} {G K:Set ℂ} (hc:ContinuousOn f G)
  (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hG:IsOpen G)
  (hi:InjOn f G) (hK:IsCompact K) (hKG:K⊆G) :
  frontier (f '' K)=f '' frontier K:=by
 have hfc:IsClosed (f '' K):=(hK.image_of_continuousOn (hc.mono hKG)).isClosed
 rw [frontier,hfc.closure_eq,anh hc ho hG hi hKG,
  frontier,hK.isClosed.closure_eq]
 exact ((hi.mono hKG).image_sdiff_subset interior_subset).symm
lemma amd (H:ℂ ≃ₜ ℂ) {U:Set ℂ} (hU:IsOpen U) (hb:Bornology.IsBounded U) (hne:U.Nonempty) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hf:frontier U=frontier (ag H)),U=ag H:=by
 intro ag hf
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have aq:U⊆ag H:=by
  have ht:=IN (fun _:Unit=>H)
   (by intro i j hij;exact (hij (Subsingleton.elim _ _)).elim) hU hb
   (by simpa only [iUnion_const,hf] using frontier_subset_closure)
   (fun _=>hf.symm.subset)
  simpa only [iUnion_const] using ht
 apply Subset.antisymm aq
 apply (rY H).isPreconnected.subset_of_closure_inter_subset hU
 ·obtain ⟨z,hz⟩:=hne
  exact ⟨z,aq hz,hz⟩
 ·rintro z ⟨pl,hzH⟩
  by_contra hzU
  have hzF:z∈frontier U:=by
   rw [hU.frontier_eq]
   exact ⟨pl,hzU⟩
  rw [hf,(b2 H).frontier_eq] at hzF
  exact hzF.2 hzH
lemma a69 (H:ℂ ≃ₜ ℂ) {U:Set ℂ} (hU:IsOpen U) (hb:Bornology.IsBounded U) (hne:U.Nonempty) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hf:frontier U=frontier (ag H)),U=ag H:=by
 intro ag hf
 exact amd H hU hb hne hf
set_option maxHeartbeats 480000 in
lemma K1 :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ai:aG) {f:ℂ->ℂ} {G:Set ℂ} (hG:IsOpen G) (hc:ContinuousOn f G) (ho: ∀ S,IsOpen S->S⊆G->IsOpen (f '' S)) (hi:InjOn f G) (H:ℂ ≃ₜ ℂ) (hHG:closure (ag H)⊆G),∃ K:ℂ ≃ₜ ℂ,
   f '' ag H=ag K ∧
   f '' closure (ag H)=closure (ag K) ∧
   frontier (ag K)=f '' frontier (ag H):=by
 intro aG ag ai f G hG hc ho hi H hHG
 let γ:Circle->ℂ:=fun t=>H t
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have fM: ∀ (H:ℂ ≃ₜ ℂ),IsCompact (closure (ag H)):=@fM
 have uF: ∀ (H:ℂ ≃ₜ ℂ),interior (closure (ag H))=ag H:=@uF
 have l8: ∀ (H:ℂ ≃ₜ ℂ),frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=@l8
 have rY: ∀ (H:ℂ ≃ₜ ℂ),IsConnected (ag H):=@rY
 have sN: ∀ (H:ℂ ≃ₜ ℂ) (γ:Circle->ℂ) (hH: ∀ z:Circle,H (z:ℂ)=γ z),frontier (ag H)=range γ:=@sN
 have amd: ∀ (H:ℂ ≃ₜ ℂ) {U:Set ℂ} (hU:IsOpen U) (hb:Bornology.IsBounded U) (hne:U.Nonempty) (hf:frontier U=frontier (ag H)),U=ag H:=@amd
 have hγ:Continuous γ:=H.continuous.comp continuous_subtype_val
 have nV (t:Circle):γ t∈frontier (ag H):=by
  rw [l8]
  exact ⟨t,t.property,rfl⟩
 have rX (t:Circle):γ t∈G:=hHG (frontier_subset_closure (nV t))
 have hδ:Continuous (f∘γ):=hc.comp_continuous hγ rX
 have AO:Injective (f∘γ):=by
  intro s t he
  apply Subtype.ext
  apply H.injective
  exact hi (rX s) (rX t) he
 obtain ⟨K,hK⟩:=ai (f∘γ) hδ AO
 have eo:range γ=frontier (ag H):=by
  rw [l8]
  ext z
  constructor
  ·rintro ⟨t,rfl⟩
   exact ⟨t,t.property,rfl⟩
  ·rintro ⟨w,hw,rfl⟩
   exact ⟨⟨w,hw⟩,rfl⟩
 have a5:frontier (ag K)=f '' frontier (ag H):=by
  rw [sN K (f∘γ) hK,range_comp,eo]
 let P:=closure (ag H)
 have hPc:IsCompact P:=fM H
 have hPi:interior P=ag H:=uF H
 have aKQ:frontier P=frontier (ag H):=by
  simp only [frontier,P,closure_closure,uF,
   (b2 H).interior_eq]
 have aPP:interior (f '' P)=f '' ag H:=by
  rw [anh hc ho hG hi hHG,hPi]
 have fF:closure (f '' ag H)=f '' P:=by
  apply Subset.antisymm
  ·exact closure_minimal (image_mono subset_closure)
    (hPc.image_of_continuousOn (hc.mono hHG)).isClosed
  ·exact (hc.mono hHG).image_closure
 have aPS:frontier (f '' ag H)=frontier (ag K):=by
  rw [frontier,fF,(ho _ (b2 H) (subset_closure.trans hHG)).interior_eq]
  rw [← aPP]
  have he:=a91 hc ho hG hi hPc hHG
  rw [aKQ,← a5] at he
  simpa only [frontier,(hPc.image_of_continuousOn (hc.mono hHG)).isClosed.closure_eq] using he
 have dm:f '' ag H=ag K:=
  amd K (ho _ (b2 H) (subset_closure.trans hHG))
   ((hPc.image_of_continuousOn (hc.mono hHG)).isBounded.subset (image_mono subset_closure))
   ((rY H).nonempty.image f) aPS
 exact ⟨K,dm,by rw [← fF,dm],a5⟩
section J
open Metric
lemma Qp {S:Set Sphere}
  (hS:OnePoint.infty∉S):ContinuousOn finiteCoord S:=by
 apply OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr
 apply continuousOn_id.congr
 intro x hx
 change (finiteCoord x:Sphere)=x
 exact CannonMobius.od (fun h=>hS (h ▸ hx))
set_option maxHeartbeats 480000 in
lemma aea :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (ai:aG) (G:Set Sphere) (π:Sphere->Sphere) (hπ:Continuous π) (au:IsClosedMap π) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔ x=y ∨
   (x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H:ℂ ≃ₜ ℂ) (aV: ∀ z∈frontier (ag H),(z:Sphere)∈G) (aL:OnePoint.infty∉closure (π '' (((↑):ℂ->Sphere) '' ag H))),∃ K:ℂ ≃ₜ ℂ,
   π '' (((↑):ℂ->Sphere) '' ag H) =
    ((↑):ℂ->Sphere) '' ag K:=by
 intro aG ag ai G π hπ au ar hr H aV aL
 let W:=((↑):ℂ->Sphere) '' ag H
 let V:=π '' W
 have hW:IsOpen W:=OnePoint.isOpen_image_coe.mpr (b2 H)
 have hV:IsOpen V:=AX
  G π hπ au ar hr H aV
 have hWc:IsCompact (closure W):=by
  rw [qC]
  exact (fM H).image OnePoint.continuous_coe
 have ja:π ⁻¹' V=W:=tB
  G π ar hr H aV
 have a5:frontier V=π '' (((↑):ℂ->Sphere) '' frontier (ag H)):=by
  rw [Lk π hπ W hW hV (hWc.image hπ).isClosed ja,
   qQ]
 let c:Circle->Sphere:=fun t=>π ((H (t:ℂ):ℂ):Sphere)
 have hc:Continuous c:=hπ.comp (OnePoint.continuous_coe.comp
  (H.continuous.comp continuous_subtype_val))
 have eo:range c=frontier V:=by
  rw [a5,l8]
  ext x
  constructor
  ·rintro ⟨t,rfl⟩
   exact ⟨_,⟨_,⟨t,t.property,rfl⟩,rfl⟩,rfl⟩
  ·rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
   exact ⟨⟨z,hz⟩,rfl⟩
 have hcf (t:Circle):c t≠OnePoint.infty:=by
  intro he
  apply aL
  rw [← he]
  exact frontier_subset_closure (eo ▸ mem_range_self t)
 have hci:Injective c:=by
  intro s t he
  have hsG:((H (s:ℂ):ℂ):Sphere)∈G:=
   aV _ (by rw [l8];exact ⟨s,s.property,rfl⟩)
  rcases (hr _ _).mp he with h | h
  ·exact Subtype.ext (H.injective (OnePoint.coe_injective h))
  ·exact (h.1 hsG).elim
 let δ:Circle->ℂ:=finiteCoord∘c
 have hδ:Continuous δ:=
  (Qp aL).comp_continuous hc
   (fun t=>frontier_subset_closure (eo ▸ mem_range_self t))
 have VG:Injective δ:=by
  intro s t h
  apply hci
  have h':=congrArg ((↑):ℂ->Sphere) h
  change (finiteCoord (c s):Sphere)=(finiteCoord (c t):Sphere) at h'
  exact (CannonMobius.od (hcf s)).symm.trans
   (h'.trans (CannonMobius.od (hcf t)))
 obtain ⟨K,hK⟩:=ai δ hδ VG
 let A:Set ℂ:=((↑):ℂ->Sphere) ⁻¹' V
 have hAf:frontier A=range δ:=by
  rw [← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
   OnePoint.continuous_coe V,← eo]
  ext z
  constructor
  ·rintro ⟨t,ht⟩
   refine ⟨t,?_⟩
   change finiteCoord (c t)=z
   rw [ht,fP]
  ·rintro ⟨t,rfl⟩
   exact ⟨t,(CannonMobius.od (hcf t)).symm⟩
 have hAn:A.Nonempty:=by
  obtain ⟨z,hz⟩:=(rY H).nonempty
  have hx:π (z:Sphere)∈V:=⟨_,⟨z,hz,rfl⟩,rfl⟩
  have My:π (z:Sphere)≠OnePoint.infty:=fun h=>aL (h ▸ subset_closure hx)
  exact ⟨finiteCoord (π (z:Sphere)),(CannonMobius.od My).symm ▸ hx⟩
 have hAK:A=ag K:=a69 K
  (hV.preimage OnePoint.continuous_coe)
  ((oG isClosed_closure aL).isBounded.subset
   (preimage_mono subset_closure)) hAn
  (hAf.trans (sN K δ hK).symm)
 refine ⟨K,?_⟩
 change V=((↑):ℂ->Sphere) '' ag K
 rw [← hAK]
 apply Subset.antisymm
 ·intro x hx
  have My:x≠OnePoint.infty:=fun h=>aL (h ▸ subset_closure hx)
  exact ⟨finiteCoord x,(CannonMobius.od My).symm ▸ hx,
   CannonMobius.od My⟩
 ·exact image_preimage_subset _ _
end J
lemma a0F (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 IsConnected ((((↑):ℂ->Sphere) '' ag H)ᶜ):=by
 intro ag
 have heq:H.onePointCongr '' (((↑):ℂ->Sphere) '' Metric.ball (0:ℂ) 1) =
   ((↑):ℂ->Sphere) '' ag H:=by
  rw [image_image];unfold ag;rw [image_image]
  rfl
 rw [← heq,← H.onePointCongr.image_compl]
 exact (WE (0:ℂ) zero_lt_one).image _
  H.onePointCongr.continuous.continuousOn
lemma baA
  {X Y:Type} [TopologicalSpace X]
  (π:X->Y) (qZ: ∀ y,IsPreconnected (π ⁻¹' {y}))
  {U:Set X} (hU:IsOpen U)
  (fw: ∀ p∈frontier U,∀ q,π q=π p->q=p) :
  π ⁻¹' (π '' closure U)=closure U:=by
 have ja:=anu π qZ hU fw
 apply Set.Subset.antisymm
 ·rintro q ⟨p,hp,hpq⟩
  by_cases hpU:p∈U
  ·apply subset_closure
   rw [← ja]
   exact ⟨p,hpU,hpq⟩
  ·have Mf:p∈frontier U:=by
    rw [hU.frontier_eq]
    exact ⟨hp,hpU⟩
   have hqp:q=p:=fw p Mf q hpq.symm
   simpa only [hqp] using hp
 ·exact subset_preimage_image π (closure U)
lemma baz {Y:Type} (G:Set Sphere) (π:Sphere->Y) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ z∈frontier (ag H),(z:Sphere)∈G),π ⁻¹' (π '' (((↑):ℂ->Sphere) '' closure (ag H))) =
   ((↑):ℂ->Sphere) '' closure (ag H):=by
 intro ag aV
 have qC: ∀ (H:ℂ ≃ₜ ℂ),closure (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' closure (ag H):=@qC
 have qQ: ∀ (H:ℂ ≃ₜ ℂ),frontier (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' frontier (ag H):=@qQ
 rw [← qC]
 apply baA π
  (fun y=>(B2 G π ar hr y).isPreconnected)
  (OnePoint.isOpen_image_coe.mpr (b2 H))
 intro p hp q hqp
 rw [qQ] at hp
 obtain ⟨z,hz,rfl⟩:=hp
 rcases (hr (z:Sphere) q).mp hqp.symm with heq | ⟨tf,_⟩
 ·exact heq.symm
 ·exact (tf (aV z hz)).elim
lemma aYg {X Y:Type} (π:X->Y) (ar:Surjective π)
  {U:Set X} (ja:π ⁻¹' (π '' U)=U):π '' Uᶜ=(π '' U)ᶜ:=by
 ext y
 constructor
 ·rintro ⟨p,hp,rfl⟩ hy
  apply hp
  rw [← ja]
  exact hy
 ·intro hy
  obtain ⟨p,rfl⟩:=ar y
  refine ⟨p,?_,rfl⟩
  exact fun hp=>hy (mem_image_of_mem _ hp)
lemma a0B {Y:Type} [TopologicalSpace Y] (G:Set Sphere) (π:Sphere->Y) (hπ:Continuous π) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ z∈frontier (ag H),(z:Sphere)∈G),IsConnected (π '' (((↑):ℂ->Sphere) '' ag H))ᶜ:=by
 intro ag aV
 rw [← aYg π ar
  (tB G π ar hr H aV)]
 exact (a0F H).image π hπ.continuousOn
lemma am6 {Y:Type} (G:Set Sphere) (π:Sphere->Y) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ z∈frontier (ag H),(z:Sphere)∈G),(fun z:ℂ=>π (z:Sphere)) ⁻¹'
   (π '' (((↑):ℂ->Sphere) '' ag H))=ag H:=by
 intro ag aV
 change ((↑):ℂ->Sphere) ⁻¹' (π ⁻¹'
  (π '' (((↑):ℂ->Sphere) '' ag H)))=_
 rw [tB G π ar hr H aV,
  Set.preimage_image_eq _ OnePoint.coe_injective]
lemma PS {Y:Type} [TopologicalSpace Y] (π:Sphere->Y) (hπ:Continuous π) (au:IsClosedMap π) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 closure (π '' (((↑):ℂ->Sphere) '' ag H)) =
  π '' (((↑):ℂ->Sphere) '' closure (ag H)):=by
 intro ag
 have qC: ∀ (H:ℂ ≃ₜ ℂ),closure (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' closure (ag H):=@qC
 rw [au.closure_image_eq_of_continuous hπ,qC]
lemma We {Y:Type} [TopologicalSpace Y] (G:Set Sphere) (π:Sphere->Y) (hπ:Continuous π) (au:IsClosedMap π) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ z∈frontier (ag H),(z:Sphere)∈G),π OnePoint.infty∉closure (π '' (((↑):ℂ->Sphere) '' ag H)):=by
 intro ag aV
 rw [PS π hπ au H]
 intro h
 have bw:OnePoint.infty∈((↑):ℂ->Sphere) '' closure (ag H):=by
  rw [← baz
   G π ar hr H aV]
  exact h
 obtain ⟨z,_,hz⟩:=bw
 exact (OnePoint.coe_ne_infty z) hz
lemma aoy {X:Type} [TopologicalSpace X] (B:Set X) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 ∀ (Γ:b5 X),ej B Γ=Γ.1 ⁻¹' B \ ⋃ k,Ioo (c7 (Γ.2 k)) (dO (Γ.2 k)):=by
 intro y1 g2 bC c7 dO b5 Oq ej Γ
 ext t
 simp only [ej,Oq,mem_ofPred_eq,Set.mem_sdiff,
  mem_preimage,mem_iUnion,mem_Ioo,not_exists,not_and_or,not_lt]
section J
open Metric
variable {X Y:Type} [MetricSpace X] [TopologicalSpace Y]
omit [TopologicalSpace Y] in
set_option maxHeartbeats 480000 in
lemma bdw (B:Set X) (I:Set unitInterval) (R:Set (Y × X)) {P:Set X} (hP:IsClosed P) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let YY {X:Type} {Y:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval)
   (R:Set (Y × X)) (P:Set X) (r:ℝ):Set (b5 X × Y):=
  {q | ∃ t∈ej B q.1,t∈I∧(q.2,q.1.1 t)∈R ∧
   ∀ p∈P,r≤dist (q.1.1 t) p}
 let jD {X:Type} {Y:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) (R:Set (Y × X))
   (P:Set X):Set (b5 X × Y):=
  {q | ∃ t∈ej B q.1,t∈I∧(q.2,q.1.1 t)∈R∧q.1.1 t∉P}
 jD B I R P =
   ⋃ n:ℕ,YY B I R P (1/((n:ℝ)+1)):=by
 intro y1 g2 bC c7 dO b5 Oq ej YY jD
 ext q
 constructor
 ·rintro ⟨t,ht,hI,hR,hnot⟩
  obtain ⟨ε,hε,bV⟩:=isOpen_iff.mp hP.isOpen_compl (q.1.1 t) hnot
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt hε
  refine mem_iUnion.mpr ⟨n,t,ht,hI,hR,fun p hp=>hn.le.trans ?_⟩
  by_contra h
  have hd:dist p (q.1.1 t)<ε:=by simpa only [dist_comm] using not_le.mp h
  exact bV hd hp
 ·intro h
  obtain ⟨n,t,ht,hI,hR,aK⟩:=mem_iUnion.mp h
  refine ⟨t,ht,hI,hR,?_⟩
  intro hp
  have h:=aK _ hp
  rw [dist_self] at h
  have:(0:ℝ)<1/((n:ℝ)+1):=by positivity
  linarith
end J
section J
open scoped ENNReal
variable {Z Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω]
lemma bbe (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω) (cN:Measurable law) {E:Set Ω} (hE:MeasurableSet E) :
 let lg {Z:Type} {Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω] (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω)
   (cN:Measurable law):ProbabilityMeasure Ω:=
  ⟨(P:Measure Z).bind (fun z=>(law z:Measure Ω)),
   isProbabilityMeasure_bind
    (measurable_subtype_coe.comp cN).aemeasurable
    (Eventually.of_forall fun _=> inferInstance)⟩
 (lg P law cN:Measure Ω) E =
   ∫⁻ z,(law z:Measure Ω) E ∂(P:Measure Z):=by
 intro lg
 exact Measure.bind_apply hE (measurable_subtype_coe.comp cN).aemeasurable
end J
section J
open scoped ENNReal
variable {Z Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω]
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [BorelSpace C(unitInterval,X)] in
lemma mS (μ:ProbabilityMeasure C(unitInterval,X)) (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let cJ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ:=
  (cp μ x).toReal
 0≤cJ μ x:=by
 intro cp cJ
 exact ENNReal.toReal_nonneg
omit [BorelSpace C(unitInterval,X)] in
lemma NX (μ:ProbabilityMeasure C(unitInterval,X)) (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let cJ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ:=
  (cp μ x).toReal
 cJ μ x≤1:=by
 intro cp cJ
 simpa only [cJ,ENNReal.toReal_one] using ENNReal.toReal_mono (by simp:(1:ℝ≥0∞) ≠ ∞)
  (oM μ x)
lemma aln (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 Measurable (fun μ:ProbabilityMeasure C(unitInterval,X)=>cp μ x):=by
 intro cp
 exact (Measure.measurable_coe (pv x).measurableSet).comp
  measurable_subtype_coe
lemma MX (P:ProbabilityMeasure Z) {law:Z->ProbabilityMeasure C(unitInterval,X)} (cN:Measurable law) (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let cJ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ:=
  (cp μ x).toReal
 Integrable (fun z=>cJ (law z) x) (P:Measure Z):=by
 intro cp cJ
 apply Integrable.of_bound
  (((aln x).comp cN).ennreal_toReal.aestronglyMeasurable) 1
 exact Eventually.of_forall fun z=>by
  change ‖cJ (law z) x‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (mS _ _)]
  exact NX _ _
lemma a7J (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure C(unitInterval,X)) (cN:Measurable law) (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let lg {Z:Type} {Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω] (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω)
   (cN:Measurable law):ProbabilityMeasure Ω:=
  ⟨(P:Measure Z).bind (fun z=>(law z:Measure Ω)),
   isProbabilityMeasure_bind
    (measurable_subtype_coe.comp cN).aemeasurable
    (Eventually.of_forall fun _=> inferInstance)⟩
 cp (lg P law cN) x =
   ∫⁻ z,cp (law z) x ∂(P:Measure Z):=by
 intro cp lg
 exact bbe P law cN (pv x).measurableSet
lemma NY (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure C(unitInterval,X)) (cN:Measurable law) (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let lg {Z:Type} {Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω] (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω)
   (cN:Measurable law):ProbabilityMeasure Ω:=
  ⟨(P:Measure Z).bind (fun z=>(law z:Measure Ω)),
   isProbabilityMeasure_bind
    (measurable_subtype_coe.comp cN).aemeasurable
    (Eventually.of_forall fun _=> inferInstance)⟩
 let cJ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ:=
  (cp μ x).toReal
 cJ (lg P law cN) x =
   ∫ z,cJ (law z) x ∂(P:Measure Z):=by
 intro cp lg cJ
 have a7J (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure C(unitInterval,X)) (cN:Measurable law) (x:X):cp (lg P law cN) x = ∫⁻ z,cp (law z) x ∂(P:Measure Z):=a7J (P:=P) (law:=law) (cN:=cN) (x:=x)
 unfold cJ;rw [a7J P law cN]
 exact (integral_toReal ((aln x).comp cN).aemeasurable
  (Eventually.of_forall fun z=>lt_of_le_of_lt
   (oM (law z) x) (by simp))).symm
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma NZ :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let cJ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ:=
  (cp μ x).toReal
 UpperSemicontinuous (fun p:ProbabilityMeasure C(unitInterval,X) × X =>
   cJ p.1 p.2):=by
 intro cp cJ
 intro p c hc
 have aH:cp p.1 p.2 ≠ ∞:=
  ne_of_lt (lt_of_le_of_lt (oM _ _) (by simp))
 have he:=amr p (ENNReal.ofReal c)
  ((ENNReal.lt_ofReal_iff_toReal_lt aH).mpr hc)
 exact he.mono fun _ h=>ENNReal.toReal_lt_of_lt_ofReal h
end J
section J
open scoped ENNReal
lemma a0S {Z T:Type}
  [TopologicalSpace Z] [TopologicalSpace T] [CompactSpace T]
  {f:Z × T->ℝ} (hf:UpperSemicontinuous f) (C:ℝ) :
  IsOpen {z | ∀ t,f (z,t)<C}:=by
 have hc:IsClosed {p:Z × T | C≤f p}:=hf.isClosed_preimage C
 have hp:=isClosedMap_fst_of_compactSpace _ hc
 convert (postTransparency:=.instances) hp.isOpen_compl using 1
 ext z
 simp only [mem_compl_iff,mem_image,mem_ofPred_eq,Prod.exists,exists_and_right,
  exists_eq_right,not_exists,not_le]
lemma ZL {Z:Type} [TopologicalSpace Z]
  {f g:Z->ℝ} (hf:UpperSemicontinuous f) (hg:UpperSemicontinuous g)
  (hf0: ∀ z,0≤f z) (hg0: ∀ z,0≤g z) :
  UpperSemicontinuous (fun z=>f z*g z):=by
 intro z c hc
 have dZ:Continuous (fun δ:ℝ=>(f z+δ)*(g z+δ)):=by fun_prop
 have he: ∀ᶠ δ:ℝ in 𝓝 0,(f z+δ)*(g z+δ)<c:=by
  exact dZ.continuousAt.eventually (gt_mem_nhds (by simpa using hc))
 obtain ⟨r,hr,bV⟩:=Metric.eventually_nhds_iff.mp he
 have hr2:0<r/2:=half_pos hr
 have hm:(f z+r/2)*(g z+r/2)<c:=
  bV (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hr2] using half_lt_self hr)
 filter_upwards [hf z (f z+r/2) (by linarith),
  hg z (g z+r/2) (by linarith)] with y hyf hyg
 exact lt_of_le_of_lt
  (mul_le_mul hyf.le hyg.le (hg0 y) (by linarith [hf0 z])) hm
end J
lemma aZ7 {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
 let Pf (X:Type) (n:ℕ):=
  (Fin n->X) × (Fin n->Icc (0:ℝ) 1)
 let agR {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (Pf X n):=
  {p | (∑ i,(p.2 i:ℝ) ^ 2)≤1 ∧
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}
 IsClosed (agR (X:=X) n r):=by
 intro Pf agR
 have h1:IsClosed {p:Pf X n | (∑ i,(p.2 i:ℝ) ^ 2)≤1}:=
  isClosed_le (by dsimp only [Pf] <;> fun_prop) continuous_const
 have h2:IsClosed {p:Pf X n |
   ∀ i j,i≠j->r≤dist (p.1 i) (p.1 j)}:=by
  simp only [ofPred_forall]
  exact isClosed_iInter fun i=> isClosed_iInter fun j =>
   isClosed_iInter fun _=> isClosed_le continuous_const (by dsimp only [Pf] <;> fun_prop)
 exact h1.inter h2
section J
open scoped ENNReal
lemma Cp {X I:Type} [MetricSpace X] [Finite I]
  (x:I->X) (hx:Injective x) :
  ∃ m:ℕ,∀ i j,i≠j->1/((m:ℝ)+1)≤dist (x i) (x j):=by
 obtain ⟨c,hc,aK⟩:=(Set.finite_range x).relatively_discrete
 obtain ⟨a,ha,hac⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp hc
 have ha0:0<(a:ℝ):=by exact_mod_cast ha
 obtain ⟨m,hm⟩:=exists_nat_one_div_lt ha0
 refine ⟨m,fun i j hij=>hm.le.trans ?_⟩
 have hd:=hac.le.trans (aK (x i) (mem_range_self i) (x j) (mem_range_self j)
  (fun h=>hij (hx h)))
 rw [edist_dist] at hd
 have aOj:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
 simpa only [ENNReal.coe_toReal,ENNReal.toReal_ofReal dist_nonneg] using aOj
lemma a0l (n:ℕ) (r:ℝ) :
 let YZ (n:ℕ) (r:ℝ):Set (Fin n->unitInterval):=
  {t | ∀ i j,i≠j->r≤dist (t i) (t j)}
 IsClosed (YZ n r):=by
 intro YZ
 simp only [YZ,ofPred_forall]
 exact isClosed_iInter fun i=> isClosed_iInter fun j =>
  isClosed_iInter fun _=> isClosed_le continuous_const (by fun_prop)
lemma bjg {X:Type} [MetricSpace X] (n:ℕ) :
 let YZ (n:ℕ) (r:ℝ):Set (Fin n->unitInterval):=
  {t | ∀ i j,i≠j->r≤dist (t i) (t j)}
 let BE (n:ℕ) (r:ℝ):=YZ n r
 let Y1 {X:Type} [MetricSpace X] (n:ℕ) (r:ℝ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:BE n r,∀ i,q.1 (t.val i)=q.2}
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 Bz (X:=X) n =
   ⋃ m:ℕ,Y1 n (1/((m:ℝ)+1)):=by
 intro YZ BE Y1 Bz
 ext q
 constructor
 ·rintro ⟨t,ht,heq⟩
  obtain ⟨m,hm⟩:=Cp t ht
  exact mem_iUnion.mpr ⟨m,⟨⟨t,hm⟩,heq⟩⟩
 ·intro h
  obtain ⟨m,t,ht⟩:=mem_iUnion.mp h
  refine ⟨t.val,?_,ht⟩
  intro i j hij
  by_contra hne
  have hd:=t.property i j hne
  rw [hij,dist_self] at hd
  have hp:(0:ℝ)<1/((m:ℝ)+1):=by positivity
  linarith
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma aqE {γ:C(unitInterval,X)} {x:X} {n:ℕ} :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 ∀ (h:(γ,x)∈Bz n),(n:ℝ≥0∞)≤ mv γ x:=by
 intro Bz mv h
 classical
 calc
  (n:ℝ≥0∞)=(if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0):=
   (if_pos h).symm
  _≤ mv γ x:=le_iSup (fun k:ℕ =>
   if (γ,x)∈Bz k then (k:ℝ≥0∞) else 0) n
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma a67 {γ:C(unitInterval,X)} {x:X} (h: ∃ t,γ t=x) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 1≤ mv γ x:=by
 intro Bz mv
 obtain ⟨t,ht⟩:=h
 have h1:=aqE (γ:=γ) (x:=x) (n:=1)
  ⟨fun _=>t,fun _ _ _=>Subsingleton.elim _ _,fun _=>ht⟩
 simpa only [Nat.cast_one] using h1
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
lemma amq (μ:ProbabilityMeasure C(unitInterval,X)) (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let d2 {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  ∫⁻ γ,mv γ x ∂(μ:Measure C(unitInterval,X))
 cp μ x≤d2 μ x:=by
 intro cp Bz mv d2
 let H:Set C(unitInterval,X):={γ | ∃ t,γ t=x}
 calc
  cp μ x = ∫⁻ γ,H.indicator (fun _=>(1:ℝ≥0∞)) γ
    ∂(μ:Measure C(unitInterval,X)):=by
   rw [lintegral_indicator (pv x).measurableSet]
   simp only [lintegral_one,Measure.restrict_apply_univ]
   rfl
  _≤d2 μ x:=by
   apply lintegral_mono
   intro γ
   by_cases h:γ∈H
   ·simpa only [Set.indicator_of_mem h] using a67 h
   ·simp only [Set.indicator_of_notMem h]
    exact bot_le
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma O8 (γ:C(unitInterval,X)) (x:X) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 mv γ x = ∑' t:unitInterval,if γ t=x then (1:ℝ≥0∞) else 0:=by
 intro Bz mv
 classical
 apply le_antisymm
 ·unfold mv
  apply iSup_le
  intro n
  split
  ·rename_i hn
   obtain ⟨t,ht,heq⟩:=hn
   calc
    (n:ℝ≥0∞) = ∑' i:Fin n,if γ (t i)=x then (1:ℝ≥0∞) else 0:=by
     simp only [heq,ite_true,tsum_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    _ ≤ ∑' t:unitInterval,if γ t=x then (1:ℝ≥0∞) else 0:=
     ENNReal.tsum_comp_le_tsum_of_injective ht (fun t=> if γ t=x then 1 else 0)
  ·exact bot_le
 ·rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let E:=F.filter (fun t=>γ t=x)
  let e:Fin (Fintype.card E) ≃ E:=(Fintype.equivFin E).symm
  have ht:(γ,x)∈Bz (Fintype.card E):=by
   refine ⟨fun i=>(e i).val,Subtype.val_injective.comp e.injective,?_⟩
   intro i
   exact (Finset.mem_filter.mp (e i).property).2
  have hb:=aqE ht
  simpa only [Finset.sum_boole,Fintype.card_coe] using hb
end J
section J
open scoped ENNReal Classical
variable {Z:Type}
set_option maxHeartbeats 480000 in
lemma Zx (R:Set (Z × unitInterval)) (z:Z) :
 let u5 {Z:Type} (R:Set (Z × unitInterval)) (z:Z):ℝ≥0∞:=
  ∑' t:unitInterval,if (z,t)∈R then (1:ℝ≥0∞) else 0
 let Bw {Z:Type} (R:Set (Z × unitInterval)) (n:ℕ):Set Z:=
  {z | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,(z,t i)∈R}
 u5 R z = ⨆ n:ℕ,if z∈Bw R n then (n:ℝ≥0∞) else 0:=by
 intro u5 Bw
 apply le_antisymm
 ·unfold u5;rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let E:=F.filter (fun t=>(z,t)∈R)
  let e:Fin (Fintype.card E) ≃ E:=(Fintype.equivFin E).symm
  have ht:z∈Bw R (Fintype.card E):=by
   refine ⟨fun i=>(e i).val,Subtype.val_injective.comp e.injective,?_⟩
   intro i
   exact (Finset.mem_filter.mp (e i).property).2
  have hb:(Fintype.card E:ℝ≥0∞) ≤
    ⨆ n:ℕ,if z∈Bw R n then (n:ℝ≥0∞) else 0:=by
   exact (if_pos ht).symm.le.trans (le_iSup
    (fun n:ℕ=> if z∈Bw R n then (n:ℝ≥0∞) else 0) _)
  simpa only [Finset.sum_boole,Fintype.card_coe] using hb
 ·apply iSup_le
  intro n
  split
  ·rename_i hn
   obtain ⟨t,ht,hR⟩:=hn
   calc
    (n:ℝ≥0∞) = ∑' i:Fin n,if (z,t i)∈R then (1:ℝ≥0∞) else 0:=by
     simp only [hR,ite_true,tsum_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    _≤u5 R z:=ENNReal.tsum_comp_le_tsum_of_injective ht
     (fun t:unitInterval=> if (z,t)∈R then 1 else 0)
  ·exact bot_le
lemma bh4 (R:Set (Z × unitInterval)) (n:ℕ) :
 let YZ (n:ℕ) (r:ℝ):Set (Fin n->unitInterval):=
  {t | ∀ i j,i≠j->r≤dist (t i) (t j)}
 let BE (n:ℕ) (r:ℝ):=YZ n r
 let Bw {Z:Type} (R:Set (Z × unitInterval)) (n:ℕ):Set Z:=
  {z | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,(z,t i)∈R}
 let Y0 {Z:Type} (R:Set (Z × unitInterval)) (n:ℕ) (r:ℝ):Set Z:=
  {z | ∃ t:BE n r,∀ i,(z,t.val i)∈R}
 Bw R n = ⋃ m:ℕ,Y0 R n (1/((m:ℝ)+1)):=by
 intro YZ BE Bw Y0
 ext z
 constructor
 ·rintro ⟨t,ht,hR⟩
  obtain ⟨m,hm⟩:=Cp t ht
  exact mem_iUnion.mpr ⟨m,⟨⟨t,hm⟩,hR⟩⟩
 ·intro h
  obtain ⟨m,t,hR⟩:=mem_iUnion.mp h
  refine ⟨t.val,?_,hR⟩
  intro i j hij
  by_contra hne
  have hd:=t.property i j hne
  rw [hij,dist_self] at hd
  have hp:(0:ℝ)<1/((m:ℝ)+1):=by positivity
  linarith
end J
section J
open scoped ENNReal
variable {Ω Z:Type} [MeasurableSpace Ω] [MeasurableSpace Z]
lemma akj (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω) (cN:Measurable law) {f:Ω->ℝ≥0∞} (hf:Measurable f) :
 let lg {Z:Type} {Ω:Type} [MeasurableSpace Z] [MeasurableSpace Ω] (P:ProbabilityMeasure Z) (law:Z->ProbabilityMeasure Ω)
   (cN:Measurable law):ProbabilityMeasure Ω:=
  ⟨(P:Measure Z).bind (fun z=>(law z:Measure Ω)),
   isProbabilityMeasure_bind
    (measurable_subtype_coe.comp cN).aemeasurable
    (Eventually.of_forall fun _=> inferInstance)⟩
 ∫⁻ x,f x ∂(lg P law cN:Measure Ω) =
   ∫⁻ z,∫⁻ x,f x ∂(law z:Measure Ω) ∂(P:Measure Z):=by
 intro lg
 exact Measure.lintegral_bind (measurable_subtype_coe.comp cN).aemeasurable hf.aemeasurable
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma as6 (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 fW γ m = ∑' x,m x*mv γ x:=by
 intro Bz mv fW
 have O8 (γ:C(unitInterval,X)) (x:X):mv γ x = ∑' t:unitInterval,if γ t=x then (1:ℝ≥0∞) else 0:=O8 (γ:=γ) (x:=x)
 unfold fW;rw [← ENNReal.tsum_fiberwise (fun t=> m (γ t)) γ]
 apply tsum_congr
 intro x
 rw [O8,← ENNReal.tsum_mul_left,
  tsum_subtype (γ ⁻¹' {x}) (fun t:unitInterval=> m (γ t))]
 apply tsum_congr
 intro t
 by_cases h:γ t=x
 ·simp [h,Set.indicator]
 ·simp [h,Set.indicator]
lemma PF (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 fW γ m = ∑' x:Function.support m,m x*mv γ x:=by
 intro Bz mv fW
 have as6 (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):fW γ m = ∑' x,m x*mv γ x:=as6 (γ:=γ) (m:=m)
 rw [as6]
 symm
 apply tsum_subtype_eq_of_support_subset (f:=fun x:X=> m x*mv γ x)
 intro x hx
 contrapose! hx
 simp only [Function.mem_support] at hx ⊢
 simp [hx]
end J
section J
open scoped ENNReal Classical
lemma axP {X:Type} (P:Set X) {m:X->ℝ≥0∞} (hm:(Function.support m).Countable) :
 let ku {X:Type} (P:Set X) (m:X->ℝ≥0∞) (x:X):ℝ≥0∞:=
  if x∈P then 0 else m x
 (Function.support (ku P m)).Countable:=by
 intro ku
 apply hm.mono
 intro x hx
 simp only [Function.mem_support,ku] at hx ⊢
 by_contra h
 simp only [h,ite_self] at hx
 exact hx rfl
end J
lemma tR (a b t:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 (bs a b t:ℝ)=((b:ℝ) - a)*t+a:=by
 intro bs
 change (1 - (t:ℝ))*a+(t:ℝ)*b=_
 ring
lemma l3 (a b:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 bs a b ⊥ = a:=by
 intro bs
 exact Set.Icc.convexComb_zero a b
lemma kC (a b:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 bs a b ⊤ = b:=by
 intro bs
 exact Set.Icc.convexComb_one a b
lemma gP {a b:unitInterval} (hab:a<b) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 StrictMono (bs a b):=by
 intro bs
 have tR: ∀ (a b t:unitInterval),(bs a b t:ℝ)=((b:ℝ) - a)*t+a:=@tR
 intro s t hst
 change (bs a b s:ℝ)<(bs a b t:ℝ)
 simp only [tR]
 have h:=mul_lt_mul_of_pos_left
  (show (s:ℝ)<t from hst) (sub_pos.mpr (show (a:ℝ)<b from hab))
 linarith
lemma qw {a b:unitInterval} (hab:a≤b) (t:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 bs a b t∈Icc a b:=by
 intro bs
 have l3: ∀ (a b:unitInterval),bs a b ⊥ = a:=@l3
 have kC: ∀ (a b:unitInterval),bs a b ⊤ = b:=@kC
 have gP: ∀ {a b:unitInterval} (hab:a<b),StrictMono (bs a b):=@gP
 have dc:Monotone (bs a b):=by
  rcases hab.eq_or_lt with rfl | hlt
  ·intro s t _
   simp [bs,Set.Icc.convexComb_eq]
  ·exact (gP hlt).monotone
 constructor
 ·simpa only [l3] using dc (bot_le:(⊥: unitInterval)≤t)
 ·simpa only [kC] using dc (le_top:t≤(⊤: unitInterval))
lemma Bk (a b t:unitInterval) :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 (dG a b t:ℝ)=max 0 (min 1 (((t:ℝ) - a)/((b:ℝ) - a))):=by
 intro dG
 exact rfl
lemma Jd {a b:unitInterval} (hab:a<b) (t:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 dG a b (bs a b t)=t:=by
 intro bs dG
 apply Subtype.ext
 rw [Bk,tR]
 have he:(((b:ℝ) - a)*t+a - a)/((b:ℝ) - a)=t:=by
  field_simp [ne_of_gt (sub_pos.mpr (show (a:ℝ)<b from hab))]
  ring
 rw [he,min_eq_right t.property.2,max_eq_right t.property.1]
lemma rv {a b:unitInterval} (hab:a<b) {t:unitInterval} (ht:t∈Icc a b) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 bs a b (dG a b t)=t:=by
 intro bs dG
 have iJ:0<(b:ℝ) - a:=sub_pos.mpr hab
 have hzero:0≤((t:ℝ) - a)/((b:ℝ) - a):=
  div_nonneg (sub_nonneg.mpr ht.1) iJ.le
 have bK:((t:ℝ) - a)/((b:ℝ) - a)≤1:=by
  apply (div_le_one iJ).mpr
  exact sub_le_sub_right (show (t:ℝ)≤b from ht.2) _
 apply Subtype.ext
 rw [tR,Bk,min_eq_right bK,max_eq_right hzero]
 field_simp
 ring
lemma I7 {a b:unitInterval} (hab:a<b) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 range (bs a b)=Icc a b:=by
 intro bs
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 apply Subset.antisymm
 ·rintro t ⟨s,rfl⟩
  exact qw hab.le s
 ·intro t ht
  exact ⟨dG a b t,rv hab ht⟩
lemma YF {a b:unitInterval} (hab:a<b) (s t:unitInterval) (ht: ⊥ < t∧t < ⊤) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 dG a b s<t ↔ s<bs a b t:=by
 intro bs dG
 change (dG a b s:ℝ)<(t:ℝ) ↔ (s:ℝ)<bs a b t
 rw [Bk,max_lt_iff,tR]
 have ht0:(0:ℝ)<t:=ht.1
 have ht1:(t:ℝ)<1:=ht.2
 have hd:0<(b:ℝ) - a:=sub_pos.mpr hab
 rw [and_iff_right ht0,min_lt_iff,or_iff_right (not_lt.mpr ht1.le),div_lt_iff₀ hd]
 constructor <;> intro h <;> nlinarith
lemma WX {a b:unitInterval} (hab:a<b) (s t:unitInterval) (ht: ⊥ < t∧t < ⊤) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 t<dG a b s ↔ bs a b t< s:=by
 intro bs dG
 change (t:ℝ)<(dG a b s:ℝ) ↔ (bs a b t:ℝ)< s
 rw [Bk,lt_max_iff,tR]
 have ht0:(0:ℝ)<t:=ht.1
 have ht1:(t:ℝ)<1:=ht.2
 have hd:0<(b:ℝ) - a:=sub_pos.mpr hab
 rw [or_iff_right (not_lt.mpr ht0.le),lt_min_iff,and_iff_right ht1,lt_div_iff₀ hd]
 constructor <;> intro h <;> nlinarith
lemma ad3
  {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X))
  {U:Set X} (hU:IsOpen U) (bc:γ ⊥ ∉ closure U)
  (Hi:(range γ∩U).Nonempty) :
  ∃ a:unitInterval,γ a∈frontier U ∧ ∀ t≤a,γ t∉U:=by
 let T:Set unitInterval:=γ ⁻¹' closure U
 have hT:IsCompact T:=(isClosed_closure.preimage γ.continuous).isCompact
 have hne:T.Nonempty:=by
  obtain ⟨z,⟨t,rfl⟩,hz⟩:=Hi
  exact ⟨t,subset_closure hz⟩
 let a:=sInf T
 have ha:γ a∈closure U:=hT.sInf_mem hne
 have a0: ⊥ < a:=by
  apply bot_lt_iff_ne_bot.mpr
  intro he
  exact bc (he ▸ ha)
 have agg:MapsTo γ (Iio a) (closure U)ᶜ:=by
  intro t ht hm
  exact ht.not_ge (sInf_le (show t∈T from hm))
 have hcl:a∈closure (Iio a):=by
  rw [closure_Iio' ⟨⊥,a0⟩]
  exact (le_rfl:a≤a)
 have hnot:γ a∉U:=
  (closure_minimal (compl_subset_compl.mpr (subset_closure:U⊆closure U))
   hU.isClosed_compl) (agg.closure γ.continuous hcl)
 refine ⟨a,?_,?_⟩
 ·rw [hU.frontier_eq]
  exact ⟨ha,hnot⟩
 ·intro t ht
  rcases ht.eq_or_lt with rfl | hlt
  ·exact hnot
  ·exact fun hm=>agg hlt (subset_closure hm)
lemma ajT {X:Type} [TopologicalSpace X] {x y:X} (γ:Path x y) (U:Set X) (a:unitInterval) (ha: ∀ t≤a,γ t∉U) :
 JoinedIn (range γ \ U) x (γ a):=by
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 have h0:(0:unitInterval) = ⊥:=Subtype.ext rfl
 have h1:(1:unitInterval) = ⊤:=Subtype.ext rfl
 let α:Path x (γ a):={
  toFun:=γ∘bs ⊥ a
  continuous_toFun:=γ.continuous.comp (bs ⊥ a).continuous
  source':=by
   change γ (bs ⊥ a (0:unitInterval))=x
   rw [h0,l3,← h0,Path.source]
  target':=by
   change γ (bs ⊥ a (1:unitInterval))=γ a
   rw [h1,kC]}
 refine ⟨α,?_⟩
 intro t
 exact ⟨mem_range_self _,ha _ (qw bot_le t).2⟩
lemma aAO
  {X:Type} [TopologicalSpace X] {x y:X} (γ:Path x y)
  {U:Set X} (hU:IsOpen U) (hx:x∉closure U) (hy:y∉closure U)
  (aV:IsPathConnected (frontier U)) :
  ∃ δ:Path x y,range δ⊆(range γ \ U)∪frontier U:=by
 have h0:(0:unitInterval) = ⊥:=Subtype.ext rfl
 by_cases Hi:(range γ∩U).Nonempty
 ·obtain ⟨a,haf,ha⟩:=ad3 γ.toContinuousMap hU
   (by change γ ⊥ ∉ closure U;rw [← h0,Path.source];exact hx) Hi
  have aUe:(range γ.symm∩U).Nonempty:=by simpa only [Path.symm_range] using Hi
  obtain ⟨b,hbf,hb⟩:=ad3 γ.symm.toContinuousMap hU
   (by change γ.symm ⊥ ∉ closure U;rw [← h0,Path.source];exact hy) aUe
  have cr:JoinedIn ((range γ \ U)∪frontier U) x (γ a):=
   (ajT γ U a ha).mono subset_union_left
  have cS:JoinedIn ((range γ \ U)∪frontier U) y (γ.symm b):=by
   apply (ajT γ.symm U b hb).mono
   rw [Path.symm_range]
   exact subset_union_left
  have L6:JoinedIn ((range γ \ U)∪frontier U) (γ a) (γ.symm b):=
   (aV.joinedIn _ haf _ hbf).mono subset_union_right
  let h:=(cr.trans L6).trans cS.symm
  exact ⟨h.somePath,by rintro z ⟨t,rfl⟩;exact h.somePath_mem t⟩
 ·refine ⟨γ,?_⟩
  intro z hz
  exact Or.inl ⟨hz,fun hu=>Hi ⟨z,hz,hu⟩⟩
lemma aHy
  {X I:Type} [TopologicalSpace X] {x y:X} (γ:Path x y)
  (H:Set X) (U:I->Set X) (hU: ∀ i,IsOpen (U i))
  (hx: ∀ i,x∉closure (U i)) (hy: ∀ i,y∉closure (U i))
  (hb: ∀ i,IsPathConnected (frontier (U i)))
  (bR: ∀ i,Disjoint (frontier (U i)) H) (S:Finset I) :
  ∃ δ:Path x y,
   range δ⊆range γ∪(⋃ i∈S,frontier (U i)) ∧
   range δ∩H⊆(range γ∩H) \ (⋃ i∈S,U i):=by
 classical
 induction S using Finset.induction_on with
 | empty =>
  refine ⟨γ,?_,?_⟩ <;> simp
 | @insert i S hi ih =>
  obtain ⟨δ,hδ,wc⟩:=ih
  obtain ⟨ε,hε⟩:=aAO δ (hU i) (hx i) (hy i) (hb i)
  refine ⟨ε,?_,?_⟩
  ·intro z hz
   rcases hε hz with hz | hz
   ·rcases hδ hz.1 with hz | hz
    ·exact Or.inl hz
    ·right
     obtain ⟨j,hjS,hj⟩:=mem_iUnion₂.mp hz
     exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hjS,hj⟩
   ·exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,hz⟩)
  ·rintro z ⟨hz,hzH⟩
   rcases hε hz with hz | hz
   ·obtain ⟨Vk,aVn⟩:=wc ⟨hz.1,hzH⟩
    refine ⟨Vk,?_⟩
    intro v5
    obtain ⟨j,hjS,hj⟩:=mem_iUnion₂.mp v5
    rcases Finset.mem_insert.mp hjS with rfl | hjS
    ·exact hz.2 hj
    ·exact aVn (mem_iUnion₂.mpr ⟨j,hjS,hj⟩)
   ·exact False.elim (Set.disjoint_left.mp (bR i) hz hzH)
lemma aCi
  {X I:Type} [TopologicalSpace X] [Fintype I] {x y:X} (γ:Path x y)
  (H:Set X) (U:I->Set X) (hU: ∀ i,IsOpen (U i))
  (hx: ∀ i,x∉closure (U i)) (hy: ∀ i,y∉closure (U i))
  (hb: ∀ i,IsPathConnected (frontier (U i)))
  (bR: ∀ i,Disjoint (frontier (U i)) H)
  (ay:range γ∩H ⊆ ⋃ i,U i) :
  ∃ δ:Path x y,range δ⊆range γ∪(⋃ i,frontier (U i)) ∧
   Disjoint (range δ) H:=by
 classical
 obtain ⟨δ,hδ,wc⟩:=aHy γ H U hU hx hy hb bR Finset.univ
 refine ⟨δ,?_,Set.disjoint_left.mpr ?_⟩
 ·simpa only [Finset.mem_univ,iUnion_true] using hδ
 ·intro z hz hzH
  obtain ⟨Vk,hnot⟩:=wc ⟨hz,hzH⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp (ay Vk)
  exact hnot (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩)
lemma aEj
  {X:Type} [TopologicalSpace X] [T2Space X] {x y:X} (γ:Path x y)
  {H V:Set X} (hH:IsClosed H) (fB:range γ⊆V)
  (cd: ∀ z∈range γ∩H,∃ U:Set X,
   IsOpen U∧z∈U∧closure U⊆V∧x∉closure U∧y∉closure U ∧
    IsPathConnected (frontier U)∧Disjoint (frontier U) H) :
  ∃ δ:Path x y,range δ⊆V∧Disjoint (range δ) H:=by
 classical
 let K:=range γ∩H
 have hK:IsCompact K:=(isCompact_range γ.continuous).inter_right hH
 choose U hU hzU hUV hxU hyU hb hm using fun z:K=>cd z.val z.property
 have ay:K ⊆ ⋃ z:K,U z:=by
  intro z hz
  exact mem_iUnion.mpr ⟨⟨z,hz⟩,hzU ⟨z,hz⟩⟩
 obtain ⟨S,hS⟩:=hK.elim_finite_subcover U hU ay
 let W:S->Set X:=fun i=>U i.val
 have eE:range γ∩H ⊆ ⋃ i:S,W i:=by
  intro z hz
  obtain ⟨i,hiS,hzi⟩:=mem_iUnion₂.mp (hS hz)
  exact mem_iUnion.mpr ⟨⟨i,hiS⟩,hzi⟩
 obtain ⟨δ,hδ,hd⟩:=aCi γ H W
  (fun i=>hU i.val) (fun i=>hxU i.val) (fun i=>hyU i.val)
  (fun i=>hb i.val) (fun i=>hm i.val) eE
 refine ⟨δ,?_,hd⟩
 intro z hz
 rcases hδ hz with hz | hz
 ·exact fB hz
 ·obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  exact hUV i.val (frontier_subset_closure hi)
lemma avt
  {X:Type} [TopologicalSpace X] [T2Space X]
  {K:Set (X × ℝ)} (hK:IsCompact K) {C:Set X}
  (hC:IsPreconnected C)
  (hne: ∀ x∈C,{t:ℝ | (x,t)∈K}.Nonempty)
  (pg: ∀ x∈C,OrdConnected {t:ℝ | (x,t)∈K})
  {x y:X} (hx:x∈C) (hy:y∈C) {a b v:ℝ}
  (ha:(x,a)∈K) (hb:(y,b)∈K) (hav:a≤v) (hvb:v≤b) :
  ∃ z∈C,(z,v)∈K:=by
 let L:=Prod.fst '' (K∩{p:X × ℝ | p.2≤v})
 let R:=Prod.fst '' (K∩{p:X × ℝ | v≤p.2})
 have hL:IsClosed L:=
  ((hK.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst).isClosed
 have hR:IsClosed R:=
  ((hK.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst).isClosed
 have ay:C⊆L∪R:=by
  intro z hz
  obtain ⟨t,ht⟩:=hne z hz
  rcases le_total t v with h | h
  ·exact Or.inl ⟨(z,t),⟨ht,h⟩,rfl⟩
  ·exact Or.inr ⟨(z,t),⟨ht,h⟩,rfl⟩
 obtain ⟨z,hz,hzL,hzR⟩:=(isPreconnected_closed_iff.mp hC) L R hL hR ay
  ⟨x,hx,(x,a),⟨ha,hav⟩,rfl⟩ ⟨y,hy,(y,b),⟨hb,hvb⟩,rfl⟩
 obtain ⟨⟨z₁,u⟩,⟨hu,huv⟩,sY⟩:=hzL
 obtain ⟨⟨z₂,w⟩,⟨hw,hvw⟩,vF⟩:=hzR
 change z₁=z at sY
 change z₂=z at vF
 subst z₁
 subst z₂
 exact ⟨z,hz,(pg z hz).out hu hw ⟨huv,hvw⟩⟩
lemma aDY
  {X:Type} [TopologicalSpace X] [T2Space X]
  {K:Set (X × ℝ)} (hK:IsCompact K) {x:X} {W:Set ℝ}
  (hW:IsOpen W) (b7: ∀ t,(x,t)∈K->t∈W) :
  ∃ V:Set X,IsOpen V∧x∈V ∧ ∀ y∈V,∀ t,(y,t)∈K->t∈W:=by
 let F:=Prod.fst '' (K∩Prod.snd ⁻¹' Wᶜ)
 have hF:IsClosed F:=
  ((hK.inter_right (hW.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
 refine ⟨Fᶜ,hF.isOpen_compl,?_,?_⟩
 ·rintro ⟨⟨y,t⟩,⟨ht,hnot⟩,hy⟩
  change y=x at hy
  subst y
  exact hnot (b7 t ht)
 ·intro y hy t ht
  by_contra hnot
  exact hy ⟨(y,t),⟨ht,hnot⟩,rfl⟩
lemma aDG {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {D:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ z∈D,|f z| ≤ M) {x:X} {a:ℝ} :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 ∀ (ef: ∀ t,(x,t)∈c0 (cx D f)->t=a) {ε:ℝ} (hε:0<ε),∃ V:Set X,IsOpen V∧x∈V ∧
   ∀ y∈V,∀ t,(y,t)∈c0 (cx D f) →
    t∈Ioo (a - ε) (a+ε):=by
 intro cx c0 ef ε hε
 apply aDY
  (M6 (wt hM)) isOpen_Ioo
 intro t ht
 rw [ef t ht]
 constructor <;> linarith
section J
open Metric
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma a6W
  {X:Type} [MetricSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ:Measure X} [IsFiniteMeasure μ]
  [μ.OuterRegular] {F:Set X} (hF:μ F=0) (v:X->ℝ) {A:ℝ} (hA:0≤A)
  (g9: ∀ U:Set X,IsOpen U->IsConnected U →
   ∀ x∈F∩U,∀ y∈F∩U,|v x - v y| ≤ A*μ.real U) :
  volume (v '' F)=0:=by
 classical
 have hbound (O:Set X) (hFO:F⊆O) (hO:IsOpen O) :
   volume (v '' F)≤ENNReal.ofReal A*μ O:=by
  let C:Set (Set X):={U | ∃ x∈O,U=connectedComponentIn O x}
  have hC (U:Set X) (hU:U∈C):IsOpen U∧IsConnected U∧U⊆O:=by
   obtain ⟨x,hx,rfl⟩:=hU
   exact ⟨hO.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hx,
    connectedComponentIn_subset O x⟩
  have hd:C.PairwiseDisjoint id:=by
   rintro U ⟨x,hx,rfl⟩ V ⟨y,hy,rfl⟩ hne
   apply Set.disjoint_left.mpr
   intro z hzx hzy
   exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  have en:C.Countable:=hd.countable_of_nonempty_interior (fun U hU=>by
   change (interior U).Nonempty
   rw [(hC U hU).1.interior_eq]
   exact (hC U hU).2.1.nonempty)
  let:Countable C:=en.to_subtype
  have ay:v '' F ⊆ ⋃ U:C,v '' (F∩U.val):=by
   rintro _ ⟨x,hx,rfl⟩
   let U:C:=⟨connectedComponentIn O x,x,hFO hx,rfl⟩
   exact mem_iUnion.mpr ⟨U,x,⟨hx,mem_connectedComponentIn (hFO hx)⟩,rfl⟩
  have q4 (U:C):volume (v '' (F∩U.val))≤ENNReal.ofReal A*μ U.val:=by
   calc
    _≤ediam (v '' (F∩U.val)):=Real.volume_le_diam _
    _≤ENNReal.ofReal (A*μ.real U.val):=by
     apply Metric.ediam_le
     rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
     rw [edist_dist,Real.dist_eq]
     exact ENNReal.ofReal_le_ofReal (g9 U.val (hC _ U.property).1
      (hC _ U.property).2.1 x hx y hy)
    _=ENNReal.ofReal A*μ U.val:=by
     rw [ENNReal.ofReal_mul hA,ofReal_measureReal]
  have hdc:Pairwise (Disjoint on fun U:C=>U.val):=by
   intro U V hne
   exact hd U.property V.property (fun heq=>hne (Subtype.ext heq))
  have U0:(⋃ U:C,U.val)=O:=by
   apply Subset.antisymm
   ·exact iUnion_subset (fun U=>(hC _ U.property).2.2)
   ·intro x hx
    exact mem_iUnion.mpr ⟨⟨connectedComponentIn O x,x,hx,rfl⟩,
     mem_connectedComponentIn hx⟩
  calc
   volume (v '' F)≤volume (⋃ U:C,v '' (F∩U.val)):=measure_mono ay
   _ ≤ ∑' U:C,volume (v '' (F∩U.val)):=measure_iUnion_le _
   _ ≤ ∑' U:C,ENNReal.ofReal A*μ U.val:=ENNReal.tsum_le_tsum q4
   _=ENNReal.ofReal A * ∑' U:C,μ U.val:=ENNReal.tsum_mul_left
   _=ENNReal.ofReal A*μ O:=by
    rw [← measure_iUnion hdc (fun U=>(hC _ U.property).1.measurableSet),U0]
 have hzero:volume (v '' F)≤ENNReal.ofReal A*μ F:=by
  by_cases hAz:ENNReal.ofReal A=0
  ·simpa only [hAz,zero_mul] using hbound univ (subset_univ _) isOpen_univ
  ·rw [F.measure_eq_iInf_isOpen μ]
   simp_rw [ENNReal.mul_iInf_of_ne hAz ENNReal.ofReal_ne_top]
   exact le_iInf (fun U=>le_iInf (fun hFU=>le_iInf (fun hU=>hbound U hFU hU)))
 rw [hF,mul_zero] at hzero
 exact le_antisymm hzero bot_le
end J
section J
open Metric
set_option maxHeartbeats 480000 in
lemma al2
  {X:Type} [MetricSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ:Measure X} [IsFiniteMeasure μ]
  [μ.OuterRegular] {F V:Set X} (hV:IsOpen V) (hF:μ (F∩V)=0)
  (v:X->ℝ) {A:ℝ} (hA:0≤A)
  (g9: ∀ U:Set X,U⊆V->IsOpen U->IsConnected U →
   ∀ x∈F∩U,∀ y∈F∩U,|v x - v y| ≤ A*μ.real U) :
  volume (v '' (F∩V))=0:=by
 let ν:Measure V:=μ.comap Subtype.val
 let:LocallyConnectedSpace V:=hV.locallyConnectedSpace
 have iX:MeasurableEmbedding (Subtype.val:V->X):=
  MeasurableEmbedding.subtype_coe hV.measurableSet
 let:ν.OuterRegular:=Measure.OuterRegular.comap' μ continuous_subtype_val iX
 let Fv:Set V:=Subtype.val ⁻¹' F
 have dK:ν Fv=0:=by
  rw [show ν Fv=μ (Subtype.val '' Fv) from iX.comap_apply μ Fv]
  simpa only [Fv,Subtype.image_preimage_coe,inter_comm] using hF
 have aRD: ∀ U:Set V,IsOpen U->IsConnected U →
   ∀ x∈Fv∩U,∀ y∈Fv∩U,
    |v x.val - v y.val| ≤ A*ν.real U:=by
  intro U hU a1 x hx y hy
  have aq:Subtype.val '' U⊆V:=by
   rintro _ ⟨z,_,rfl⟩
   exact z.property
  have eU:IsOpen (Subtype.val '' U):=hV.isOpenMap_subtype_val U hU
  have vC:IsConnected (Subtype.val '' U):=
   a1.image Subtype.val continuous_subtype_val.continuousOn
  have hb:=g9 _ aq eU vC x.val
   ⟨hx.1,x,hx.2,rfl⟩ y.val ⟨hy.1,y,hy.2,rfl⟩
  have s5:ν.real U=μ.real (Subtype.val '' U):=by
   simp only [measureReal_def,ν,iX.comap_apply]
  rwa [s5]
 have hz:=a6W dK
  (fun x:V=>v x.val) hA aRD
 have dm:(fun x:V=>v x.val) '' Fv=v '' (F∩V):=by
  ext t
  constructor
  ·rintro ⟨x,hx,rfl⟩
   exact ⟨x.val,⟨hx,x.property⟩,rfl⟩
  ·rintro ⟨x,⟨hxF,hxV⟩,rfl⟩
   exact ⟨⟨x,hxV⟩,hxF,rfl⟩
 rwa [dm] at hz
end J
lemma al3 {X:Type} [MetricSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {μ:Measure X} [IsFiniteMeasure μ] [μ.OuterRegular] :
 let eV (X:Type) [TopologicalSpace X]:Prop:=
  ∀ U:Set X,IsOpen U->IsConnected U →
   ∀ x∈U,∀ y∈U,x≠y →
    ∃ γ:Path x y,Function.Injective γ∧Set.range γ⊆U
 ∀ (cA:eV X) {F V:Set X} (hV:IsOpen V) (hF:μ (F∩V)=0) (v:X->ℝ) {A:ℝ} (hA:0≤A) (ee: ∀ x∈F∩V,∀ y∈F∩V,
   ∀ γ:Path x y,Function.Injective γ->range γ⊆V →
    |v x - v y| ≤ A*μ.real (range γ)),volume (v '' (F∩V))=0:=by
 intro eV cA F V hV hF v A hA ee
 apply al2 hV hF v hA
 intro U hUV hU a1 x hx y hy
 by_cases hxy:x=y
 ·subst y
  simpa only [sub_self,abs_zero] using
   mul_nonneg hA (measureReal_nonneg (μ:=μ) (s:=U))
 obtain ⟨γ,hγ,aid⟩:=cA U hU a1 x hx.2 y hy.2 hxy
 exact (ee x ⟨hx.1,hUV hx.2⟩ y ⟨hy.1,hUV hy.2⟩ γ hγ
  (aid.trans hUV)).trans
   (mul_le_mul_of_nonneg_left (measureReal_mono aid) hA)
set_option maxHeartbeats 480000 in
lemma yO {A:Set ℝ} (hA:volume A=0) :
  volume (((↑):ℝ->AddCircle (1:ℝ)) '' A)=0:=by
 have q4 (a:ℝ) :
   volume (((↑):ℝ->AddCircle (1:ℝ)) '' (A∩Ioc a (a+1)))=0:=by
  let e:=AddCircle.measurableEquivIoc (1:ℝ) a
  let S:Set (Ioc a (a+1)):=Subtype.val ⁻¹' A
  have he:MeasurePreserving e volume (volume.comap Subtype.val):=
   AddCircle.measurePreserving_equivIoc (1:ℝ)
  have iM:e ⁻¹' S=((↑):ℝ->AddCircle (1:ℝ)) '' (A∩Ioc a (a+1)):=by
   ext y
   constructor
   ·intro hy
    refine ⟨(e y).val,⟨hy,(e y).property⟩,?_⟩
    exact AddCircle.coe_equivIoc
   ·rintro ⟨x,hx,rfl⟩
    change (AddCircle.equivIoc (1:ℝ) a (x:AddCircle (1:ℝ))).val∈A
    rw [AddCircle.equivIoc_coe_eq hx.2]
    exact hx.1
  rw [← iM,he.measure_preimage_equiv S,
   (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply]
  apply measure_mono_null _ hA
  rintro _ ⟨x,hx,rfl⟩
  exact hx
 have ay:((↑):ℝ->AddCircle (1:ℝ)) '' A ⊆
   ⋃ k:ℤ,((↑):ℝ->AddCircle (1:ℝ)) ''
    (A∩Ioc ((k:ℝ) - 1) ((k:ℝ) - 1+1)):=by
  rintro y ⟨x,hx,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨⌈x⌉,x,⟨hx,?_⟩,rfl⟩
  have hlo:=Int.ceil_lt_add_one x
  have hhi:=Int.le_ceil x
  constructor <;> linarith
 apply measure_mono_null ay
 exact measure_iUnion_null (fun k=>q4 ((k:ℝ) - 1))
lemma aad (P:UnitAddCircle->Prop)
  (hP: ∀ᵐ t:UnitAddCircle ∂volume,P t) (a:ℝ) :
  ∀ᵐ r:ℝ ∂volume.restrict (Ioc a (a+1)),P (r:UnitAddCircle):=
 (AddCircle.measurePreserving_mk (1:ℝ) a).quasiMeasurePreserving.ae hP
lemma ara (P:UnitAddCircle->Prop)
  (hP: ∀ᵐ(r:ℝ) ∂volume.restrict (Ico (0:ℝ) 1),P (r:UnitAddCircle)) :
  ∀ᵐ(t:UnitAddCircle) ∂volume,P t:=by
 rw [restrict_Ico_eq_restrict_Ioc] at hP
 have dK:volume ({r:ℝ | ¬P (r:UnitAddCircle)}∩Ioc 0 1)=0:=by
  simpa only [ae_iff,Measure.restrict_apply' measurableSet_Ioc] using hP
 have om:=yO dK
 rw [ae_iff]
 apply measure_mono_null _ om
 intro t ht
 let r:=AddCircle.equivIoc (1:ℝ) 0 t
 have hr:(r.val:UnitAddCircle)=t:=AddCircle.coe_equivIoc
 refine ⟨r.val,⟨?_,by simpa using r.property⟩,hr⟩
 change ¬P (r.val:UnitAddCircle)
 change ¬P t at ht
 rwa [hr]
section J
open scoped ENNReal
lemma aZH {I:Type} [Countable I]
  (S:Set ℝ) (T:I->Set ℝ) (a b:ℝ)
  (ay: ∀ᵐ t:ℝ ∂volume.restrict (Ioo a b),
   t∈S ∨ ∃ i,t∈T i) :
  ENNReal.ofReal (b - a)≤volume S + ∑' i,volume (T i):=by
 have aq: ∀ᵐ t:ℝ ∂volume,t∈Ioo a b->t∈S ∪ ⋃ i,T i:=by
  have h:=(ae_restrict_iff' measurableSet_Ioo).mp ay
  filter_upwards [h] with t ht vY
  rcases ht vY with hs | ⟨i,hi⟩
  ·exact Or.inl hs
  ·exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
 calc
  ENNReal.ofReal (b - a)=volume (Ioo a b):=(Real.volume_Ioo).symm
  _≤volume (S ∪ ⋃ i,T i):=measure_mono_ae aq
  _≤volume S+volume (⋃ i,T i):=measure_union_le _ _
  _≤volume S + ∑' i,volume (T i):=add_le_add le_rfl (measure_iUnion_le _)
lemma bcl {X:Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X] {D:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ z∈D,|f z| ≤ M) {x:X} (hx:x∈closure D) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 volume {t:ℝ | (x,t)∈c0 (cx D f)} =
   ENNReal.ofReal (limsup f (𝓝[D] x) - liminf f (𝓝[D] x)):=by
 intro cx c0
 rw [rd hM hx,Real.volume_Icc]
lemma ajk {X I:Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X] [Countable I] {D:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ z∈D,|f z| ≤ M) (s:I->X) (hs: ∀ i,s i∈closure D) (S:Set ℝ) (a b:ℝ) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 ∀ (ay: ∀ᵐ t:ℝ ∂volume.restrict (Ioo a b),
   t∈S ∨ ∃ i,(s i,t)∈c0 (cx D f)),ENNReal.ofReal (b - a)≤volume S +
   ∑' i,ENNReal.ofReal (limsup f (𝓝[D] (s i)) - liminf f (𝓝[D] (s i))):=by
 intro cx c0 ay
 have bcl: ∀ {X:Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X] {D:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ z∈D,|f z| ≤ M) {x:X} (hx:x∈closure D),volume {t:ℝ | (x,t)∈c0 (cx D f)}=ENNReal.ofReal (limsup f (𝓝[D] x) - liminf f (𝓝[D] x)):=@bcl
 have h:=aZH S
  (fun i=>{t | (s i,t)∈c0 (cx D f)}) a b ay
 simpa only [bcl hM (hs _)] using h
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma a71 (A:Set unitInterval) :
  LowerSemicontinuous (fun γ:C(unitInterval,X)=>eVariationOn γ A):=by
 unfold eVariationOn
 apply lowerSemicontinuous_iSup
 intro p
 apply Continuous.lowerSemicontinuous
 apply continuous_finsetSum
 intro i _
 exact (continuous_eval_const _).edist (continuous_eval_const _)
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma Nx (A:Set unitInterval) :
  Measurable (fun γ:C(unitInterval,X)=>eVariationOn γ A):=
 (a71 A).measurable
lemma ak5 :
  MeasurableSet {γ:C(unitInterval,X) | BoundedVariationOn γ univ}:=by
 change MeasurableSet {γ:C(unitInterval,X) | eVariationOn γ univ ≠ ∞}
 exact (Nx univ) (measurableSet_singleton ∞).compl
end J
section J
open scoped ENNReal
lemma a25:LocallyConnectedSpace unitInterval:=by
 apply locallyConnectedSpace_of_connected_bases
  (fun x r=>Metric.ball x r) (fun _ r=>0<r)
  (fun _=>Metric.nhds_basis_ball)
 intro x r _
 apply (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
 rw [Subtype.image_ball,Real.ball_eq_Ioo]
 exact (ordConnected_Ioo.inter ordConnected_Icc).isPreconnected
lemma amH
  (κ:Measure unitInterval) [IsFiniteMeasure κ] [κ.OuterRegular]
  {F V:Set unitInterval} (hV:IsOpen V) (hF:κ (F∩V)=0)
  (v:unitInterval->ℝ)
  (ee: ∀ r∈F∩V,∀ s∈F∩V,r≤ s->Icc r s⊆V →
   ENNReal.ofReal |v s - v r| ≤ κ (Icc r s)) :
  volume (v '' (F∩V))=0:=by
 let:LocallyConnectedSpace unitInterval:=a25
 apply al2 hV hF v (A:=1) zero_le_one
 intro U hUV _ a1 r hr s hs
 have pb: ∀ p∈F∩U,∀ q∈F∩U,p≤q →
   |v q - v p| ≤ κ.real U:=by
  intro p hp q hq hpq
  have hi:Icc p q⊆U:=a1.isPreconnected.ordConnected.out hp.2 hq.2
  have h:=ee p ⟨hp.1,hUV hp.2⟩ q ⟨hq.1,hUV hq.2⟩ hpq (hi.trans hUV)
  have gd:=(ENNReal.ofReal_le_iff_le_toReal (measure_ne_top κ (Icc p q))).mp h
  exact gd.trans (measureReal_mono hi)
 rw [one_mul]
 rcases le_total r s with h | h
 ·simpa only [abs_sub_comm] using pb r hr s hs h
 ·exact pb s hs r hr h
lemma PE {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) {S:Set unitInterval} (hS:MeasurableSet S) :
 let y9 {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) :
   Measure unitInterval:=
  Measure.sum (fun t=> m (γ t) • Measure.dirac t)
 y9 γ m S = ∑' t,m (γ t)*S.indicator 1 t:=by
 intro y9
 simp only [y9,Measure.sum_apply _ hS,Measure.smul_apply,
  smul_eq_mul,Measure.dirac_apply' _ hS]
lemma as5 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 let y9 {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) :
   Measure unitInterval:=
  Measure.sum (fun t=> m (γ t) • Measure.dirac t)
 y9 γ m univ=fW γ m:=by
 intro fW y9
 have PE: ∀ {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) {S:Set unitInterval} (hS:MeasurableSet S),y9 γ m S = ∑' t,m (γ t)*S.indicator 1 t:=@PE
 rw [PE γ m MeasurableSet.univ]
 simp only [indicator_univ,
  Pi.one_apply,mul_one,fW]
lemma bhg {X:Type} [MetricSpace X] (μ:Measure unitInterval) (g:unitInterval->ℝ≥0∞) (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 let y9 {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) :
   Measure unitInterval:=
  Measure.sum (fun t=> m (γ t) • Measure.dirac t)
 let wW {X:Type} (μ:Measure unitInterval) (g:unitInterval->ℝ≥0∞)
   (γ:unitInterval->X) (m:X->ℝ≥0∞):Measure unitInterval:=
  μ.withDensity g+y9 γ m
 wW μ g γ m univ=(∫⁻ t,g t ∂μ)+fW γ m:=by
 intro fW y9 wW
 have as5: ∀ {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞),y9 γ m univ=fW γ m:=@as5
 unfold wW;rw [Measure.add_apply,withDensity_apply _ MeasurableSet.univ,
  Measure.restrict_univ,as5]
lemma bhf {X:Type} (μ:Measure unitInterval) (g:unitInterval->ℝ≥0∞) (γ:unitInterval->X) (m:X->ℝ≥0∞) {F:Set unitInterval} (hF:MeasurableSet F) (hμ:μ F=0) (hm: ∀ t∈F,m (γ t)=0) :
 let y9 {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) :
   Measure unitInterval:=
  Measure.sum (fun t=> m (γ t) • Measure.dirac t)
 let wW {X:Type} (μ:Measure unitInterval) (g:unitInterval->ℝ≥0∞)
   (γ:unitInterval->X) (m:X->ℝ≥0∞):Measure unitInterval:=
  μ.withDensity g+y9 γ m
 wW μ g γ m F=0:=by
 intro y9 wW
 have PE: ∀ {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) {S:Set unitInterval} (hS:MeasurableSet S),y9 γ m S = ∑' t,m (γ t)*S.indicator 1 t:=@PE
 unfold wW;rw [Measure.add_apply,withDensity_apply _ hF,
  Measure.restrict_eq_zero.mpr hμ,lintegral_zero_measure,zero_add,
  PE γ m hF]
 apply ENNReal.tsum_eq_zero.mpr
 intro t
 by_cases ht:t∈F
 ·rw [hm t ht,zero_mul]
 ·simp only [indicator_of_notMem ht,mul_zero]
lemma aaK {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) {S:Set unitInterval} (hS:MeasurableSet S) {A:Set X} (hA:A⊆γ '' S) :
 let y9 {X:Type} (γ:unitInterval->X) (m:X->ℝ≥0∞) :
   Measure unitInterval:=
  Measure.sum (fun t=> m (γ t) • Measure.dirac t)
 (∑' x:A,m x.val)≤y9 γ m S:=by
 intro y9
 classical
 choose τ hτ hγ using fun x:A=>hA x.property
 have hinj:Function.Injective τ:=by
  intro x y hxy
  apply Subtype.ext
  exact (hγ x).symm.trans ((congrArg γ hxy).trans (hγ y))
 rw [PE γ m hS]
 calc
  (∑' x:A,m x.val) = ∑' x:A,m (γ (τ x))*S.indicator 1 (τ x):=by
   apply tsum_congr
   intro x
   simp only [hγ x,indicator_of_mem (hτ x),Pi.one_apply,mul_one]
  _≤_:=ENNReal.tsum_comp_le_tsum_of_injective hinj
   (fun t=> m (γ t)*S.indicator 1 t)
end J
lemma YG {a b:unitInterval} (hab:a<b) {t:unitInterval} (ht:t∈Ioo a b) :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 dG a b t∈Ioo (⊥: unitInterval) ⊤:=by
 intro dG
 have hf:=gP hab
 have he:=rv hab ⟨ht.1.le,ht.2.le⟩
 constructor
 ·apply hf.lt_iff_lt.mp
  rw [l3,he]
  exact ht.1
 ·apply hf.lt_iff_lt.mp
  rw [kC,he]
  exact ht.2
lemma arQ {a b:unitInterval} (hab:a<b) {t:unitInterval} (ht:t∈Ioo (⊥: unitInterval) ⊤) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 bs a b t∈Ioo a b:=by
 intro bs
 change a<bs a b t∧bs a b t<b
 simpa only [l3,kC] using
  And.intro (gP hab ht.1) (gP hab ht.2)
lemma aak {a b:unitInterval} (hab:a<b) (c d:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 bs a b '' Ioo (dG a b c) (dG a b d) =
   Ioo a b∩Ioo c d:=by
 intro bs dG
 ext x
 constructor
 ·rintro ⟨t,ht,rfl⟩
  have hti:t∈Ioo (⊥: unitInterval) ⊤:=
   ⟨lt_of_le_of_lt bot_le ht.1,lt_of_lt_of_le ht.2 le_top⟩
  exact ⟨arQ hab hti,
   (YF hab c t hti).mp ht.1,
   (WX hab d t hti).mp ht.2⟩
 ·rintro ⟨hx,iq⟩
  have hti:=YG hab hx
  have he:=rv hab ⟨hx.1.le,hx.2.le⟩
  refine ⟨dG a b x,?_,he⟩
  constructor
  ·apply (YF hab c _ hti).mpr
   rw [he]
   exact iq.1
  ·apply (WX hab d _ hti).mpr
   rw [he]
   exact iq.2
lemma anv {a b:unitInterval} (hab:a<b) (c d:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 dG a b ⁻¹' Icc c d∩Icc a b =
   Icc (bs a b c) (bs a b d):=by
 intro bs dG
 have gP: ∀ {a b:unitInterval} (hab:a<b),StrictMono (bs a b):=@gP
 have qw: ∀ {a b:unitInterval} (hab:a≤b) (t:unitInterval),bs a b t∈Icc a b:=@qw
 have rv: ∀ {a b:unitInterval} (hab:a<b) {t:unitInterval} (ht:t∈Icc a b),bs a b (dG a b t)=t:=@rv
 have hf:=gP hab
 ext t
 constructor
 ·rintro ⟨ht,aMd⟩
  have he:=rv hab aMd
  constructor
  ·simpa only [he] using hf.monotone ht.1
  ·simpa only [he] using hf.monotone ht.2
 ·intro ht
  have hct:=qw hab.le c
  have hdt:=qw hab.le d
  have vY:t∈Icc a b:=⟨hct.1.trans ht.1,ht.2.trans hdt.2⟩
  have he:=rv hab vY
  refine ⟨⟨?_,?_⟩,vY⟩
  ·apply hf.le_iff_le.mp
   rw [he]
   exact ht.1
  ·apply hf.le_iff_le.mp
   rw [he]
   exact ht.2
lemma a3m (μ:Measure unitInterval) {a b:unitInterval} (hab:a<b) (c d:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 ((μ.restrict (Icc a b)).map (dG a b)) (Icc c d) =
   μ (Icc (bs a b c) (bs a b d)):=by
 intro bs dG
 rw [Measure.map_apply (dG a b).continuous.measurable measurableSet_Icc,
  Measure.restrict_apply ((dG a b).continuous.measurable measurableSet_Icc),
  anv hab]
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma Qt :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let kA {X:Type} [MetricSpace X] (γ:cW X):StieltjesFunction unitInterval:={
  toFun t:=variationOnFromTo γ.val univ ⊥ t
  mono':=monotoneOn_univ.mp
   (variationOnFromTo.monotoneOn γ.property.locallyBoundedVariationOn (mem_univ _))
  right_continuous' _t:=γ.property.continuousWithinAt_variationOnFromTo_Ici
   γ.val.continuous.continuousAt.continuousWithinAt}
 ∀ (γ:cW X),Continuous (kA γ):=by
 intro cW kA γ
 apply continuous_iff_continuousAt.mpr
 intro t
 change ContinuousAt (variationOnFromTo γ.val univ ⊥) t
 rw [continuousAt_iff_continuous_left'_right']
 constructor
 ·simpa [ContinuousWithinAt] using variationOnFromTo.tendsto_left (mem_univ (⊥: unitInterval))
   (mem_univ t) γ.property.locallyBoundedVariationOn
   (γ.val.continuous.continuousWithinAt (x:=t) (s:=univ∩Iio t))
 ·exact (γ.property.continuousWithinAt_variationOnFromTo_Ici
   γ.val.continuous.continuousAt.continuousWithinAt).mono Ioi_subset_Ici_self
lemma IQ :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let kA {X:Type} [MetricSpace X] (γ:cW X):StieltjesFunction unitInterval:={
  toFun t:=variationOnFromTo γ.val univ ⊥ t
  mono':=monotoneOn_univ.mp
   (variationOnFromTo.monotoneOn γ.property.locallyBoundedVariationOn (mem_univ _))
  right_continuous' _t:=γ.property.continuousWithinAt_variationOnFromTo_Ici
   γ.val.continuous.continuousAt.continuousWithinAt}
 let cF {X:Type} [MetricSpace X] (γ:cW X):Measure unitInterval:=
  (kA γ).measure
 ∀ (γ:cW X) {a b:unitInterval} (hab:a≤b),cF γ (Ioc a b)=eVariationOn γ.val (Icc a b):=by
 intro cW kA cF γ a b hab
 unfold cF;rw [StieltjesFunction.measure_Ioc]
 change ENNReal.ofReal (variationOnFromTo γ.val univ ⊥ b -
  variationOnFromTo γ.val univ ⊥ a)=_
 rw [variationOnFromTo.sub_right γ.property.locallyBoundedVariationOn
  (mem_univ _) (mem_univ _) (mem_univ _),variationOnFromTo.eq_of_le _ _ hab,
  univ_inter,ENNReal.ofReal_toReal]
 exact γ.property.mono (subset_univ _)
end J
section J
open ProbabilityTheory
open scoped ENNReal
variable {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
lemma IR :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let kA {X:Type} [MetricSpace X] (γ:cW X):StieltjesFunction unitInterval:={
  toFun t:=variationOnFromTo γ.val univ ⊥ t
  mono':=monotoneOn_univ.mp
   (variationOnFromTo.monotoneOn γ.property.locallyBoundedVariationOn (mem_univ _))
  right_continuous' _t:=γ.property.continuousWithinAt_variationOnFromTo_Ici
   γ.val.continuous.continuousAt.continuousWithinAt}
 let cF {X:Type} [MetricSpace X] (γ:cW X):Measure unitInterval:=
  (kA γ).measure
 let fk {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (γ:cW X):Measure X:=
  (cF γ).map γ.val
 ∀ (γ:cW X) {s:Set X} (hs:MeasurableSet s),fk γ s=cF γ (γ.val ⁻¹' s):=by
 intro cW kA cF fk γ s hs
 exact Measure.map_apply γ.val.continuous.measurable hs
lemma Ij :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let kA {X:Type} [MetricSpace X] (γ:cW X):StieltjesFunction unitInterval:={
  toFun t:=variationOnFromTo γ.val univ ⊥ t
  mono':=monotoneOn_univ.mp
   (variationOnFromTo.monotoneOn γ.property.locallyBoundedVariationOn (mem_univ _))
  right_continuous' _t:=γ.property.continuousWithinAt_variationOnFromTo_Ici
   γ.val.continuous.continuousAt.continuousWithinAt}
 let cF {X:Type} [MetricSpace X] (γ:cW X):Measure unitInterval:=
  (kA γ).measure
 let fk {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (γ:cW X):Measure X:=
  (cF γ).map γ.val
 ∀ (γ:cW X) {g:X->ℝ≥0∞} (hg:Measurable g),∫⁻ x,g x ∂fk γ = ∫⁻ t,g (γ.val t) ∂cF γ:=by
 intro cW kA cF fk γ g hg
 exact lintegral_map hg γ.val.continuous.measurable
end J
section J
open scoped ENNReal
lemma IG (a b:unitInterval) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 Monotone (es a b):=by
 intro es
 exact monotone_const.max (monotone_const.min monotone_id)
lemma qm {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 Set.range (es a b)=Icc a b:=by
 intro es
 ext t
 constructor
 ·rintro ⟨s,rfl⟩
  exact ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
 ·intro ht
  exact ⟨t,by simp [es,min_eq_right ht.2,max_eq_right ht.1]⟩
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma O7 (γ:C(unitInterval,X)) {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 eVariationOn (γ.comp (es a b)) univ=eVariationOn γ (Icc a b):=by
 intro es
 have IG: ∀ (a b:unitInterval),Monotone (es a b):=@IG
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 change eVariationOn (γ∘es a b) univ=_
 rw [eVariationOn.comp_eq_of_monotoneOn γ (es a b)
  ((IG a b).monotoneOn univ),image_univ,qm hab]
set_option maxHeartbeats 480000 in
lemma a7T :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let kA {X:Type} [MetricSpace X] (γ:cW X):StieltjesFunction unitInterval:={
  toFun t:=variationOnFromTo γ.val univ ⊥ t
  mono':=monotoneOn_univ.mp
   (variationOnFromTo.monotoneOn γ.property.locallyBoundedVariationOn (mem_univ _))
  right_continuous' _t:=γ.property.continuousWithinAt_variationOnFromTo_Ici
   γ.val.continuous.continuousAt.continuousWithinAt}
 let cF {X:Type} [MetricSpace X] (γ:cW X):Measure unitInterval:=
  (kA γ).measure
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let vh {X:Type} [MetricSpace X] (γ:cW X) {a b:unitInterval} (hab:a≤b):cW X:=
  ⟨γ.val.comp (es a b),by
   change eVariationOn (γ.val.comp (es a b)) univ ≠ ∞
   rw [O7 γ.val hab]
   exact γ.property.mono (subset_univ _)⟩
 ∀ (γ:cW X) {a b s t:unitInterval} (hab:a≤b) (hst:s≤t),cF (vh γ hab) (Ioc s t) =
   cF γ (Ioc (es a b s) (es a b t)):=by
 intro cW kA cF es vh γ a b s t hab hst
 have IG: ∀ (a b:unitInterval),Monotone (es a b):=@IG
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 rw [IQ _ hst,
  IQ _ (IG a b hst)]
 change eVariationOn (γ.val∘es a b) (Icc s t)=_
 have h:=eVariationOn.comp_inter_Icc_eq_of_monotoneOn γ.val (es a b)
  ((IG a b).monotoneOn univ) (mem_univ s) (mem_univ t)
 rw [univ_inter,image_univ,qm hab] at h
 rw [h,inter_eq_right.mpr]
 intro u hu
 have hs:es a b s∈Icc a b:=by rw [← qm hab];exact mem_range_self s
 have ht:es a b t∈Icc a b:=by rw [← qm hab];exact mem_range_self t
 exact ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩
end J
section J
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma ajN {U:Set X} (hU:IsOpen U) (a b:unitInterval) :
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 IsOpen (dA U a b):=by
 intro dA
 exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU
lemma axe {G:Set Y} {U:Set X} (e:G ≃ₜ U) {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 Continuous (cZ e hab):=by
 intro es dA cZ
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 apply ContinuousMap.continuous_of_continuous_uncurry
 exact continuous_subtype_val.comp (e.symm.continuous.comp
  ((continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
   ((es a b).continuous.comp continuous_snd))).subtype_mk _))
lemma amT {G:Set Y} {U:Set X} (e:G ≃ₜ U) {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 ∀ (γ:dA U a b) (t:unitInterval),cZ e hab γ t∈G:=by
 intro es dA cZ γ t
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 exact (e.symm _).property
lemma D3 {G:Set Y} {U:Set X} (e:G ≃ₜ U) {a b c d:unitInterval} (hab:a≤b) (hcd:c≤d) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 ∀ (h₁:γ∈dA U a b) (h₂:γ∈dA U c d) {t:unitInterval} (UX:t∈Icc a b) (ahP:t∈Icc c d),cZ e hab ⟨γ,h₁⟩ t=cZ e hcd ⟨γ,h₂⟩ t:=by
 intro es dA cZ h₁ h₂ t UX ahP
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 simp only [cZ,ContinuousMap.coe_mk,es,
  min_eq_right UX.2,max_eq_right UX.1,
  min_eq_right ahP.2,max_eq_right ahP.1]
lemma D1 {G:Set Y} {U:Set X} (e:G ≃ₜ U) {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 ∀ (γ:dA U a b),(cZ e hab γ).comp (es a b)=cZ e hab γ:=by
 intro es dA cZ γ
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 apply ContinuousMap.ext
 intro t
 have ht:es a b t∈Icc a b:=by
  rw [← qm hab]
  exact mem_range_self t
 simp only [ContinuousMap.comp_apply,cZ,ContinuousMap.coe_mk]
 apply congrArg Subtype.val
 apply congrArg e.symm
 apply Subtype.ext
 apply congrArg γ.val
 change max a (min b (es a b t))=es a b t
 rw [min_eq_right ht.2,max_eq_right ht.1]
lemma a9f {G:Set Y} {U:Set X} (e:G ≃ₜ U) (π:Y->X) (hπ: ∀ y:G,π y=(e y).val) {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 ∀ (γ:dA U a b) (t:unitInterval),π (cZ e hab γ t)=γ.val (es a b t):=by
 intro es dA cZ γ t
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 change π (e.symm ⟨γ.val (es a b t),_⟩).val=_
 rw [hπ]
 simp
end J
section J
open scoped Classical
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
 [MeasurableSpace C(unitInterval,Y)] [BorelSpace C(unitInterval,Y)]
lemma alr {G:Set Y} {U:Set X} (e:G ≃ₜ U) (hU:IsOpen U) {a b:unitInterval} (hab:a≤b) (y₀:Y) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 Measurable (oU e hab y₀):=by
 intro es dA cZ oU
 classical
 exact (axe e hab).measurable.dite
  measurable_const (ajN hU a b).measurableSet
end J
lemma azk (n i:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 0≤pV n i:=by
 intro pV
 unfold pV
 positivity
lemma azj {n i:ℕ} (hi:i≤2 ^ n) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 pV n i≤1:=by
 intro pV
 unfold pV;rw [div_le_one (by positivity)]
 exact_mod_cast hi
lemma Cd (n:ℕ) {i j:ℕ} (hij:i≤j) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 pV n i≤pV n j:=by
 intro pV
 exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
lemma adf (n i:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 pV (n+1) (2*i)=pV n i:=by
 intro pV
 unfold pV
 push_cast
 rw [pow_succ]
 field_simp
lemma f6 (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 bU n i≤bG n i:=by
 intro pV zz bU bG
 exact Cd n (Nat.le_succ i.val)
lemma vk (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 bU (n+1) (ig n i)=bU n i:=by
 intro pV zz bU ig
 apply Subtype.ext
 exact adf n i.val
lemma vm (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 bG (n+1) (j6 n i)=bG n i:=by
 intro pV zz bG j6
 apply Subtype.ext
 change pV (n+1) (2*i.val+1+1)=pV n (i.val+1)
 rw [show 2*i.val+1+1=2*(i.val+1) by omega]
 exact adf n (i.val+1)
lemma rE (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 bG (n+1) (ig n i)=bU (n+1) (j6 n i):=by
 intro pV zz bU bG ig j6
 exact rfl
lemma xv (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 Icc (bU n i) (bG n i) =
   Icc (bU (n+1) (ig n i)) (bG (n+1) (ig n i)) ∪
   Icc (bU (n+1) (j6 n i)) (bG (n+1) (j6 n i)):=by
 intro pV zz bU bG ig j6
 have f6: ∀ (n:ℕ) (i:Fin (2 ^ n)),bU n i≤bG n i:=@f6
 have vk: ∀ (n:ℕ) (i:Fin (2 ^ n)),bU (n+1) (ig n i)=bU n i:=@vk
 have vm: ∀ (n:ℕ) (i:Fin (2 ^ n)),bG (n+1) (j6 n i)=bG n i:=@vm
 have rE: ∀ (n:ℕ) (i:Fin (2 ^ n)),bG (n+1) (ig n i)=bU (n+1) (j6 n i):=@rE
 have gI:bG (n+1) (ig n i)≤bG (n+1) (j6 n i):=by
  rw [rE]
  exact f6 _ _
 rw [← rE,Icc_union_Icc_eq_Icc (f6 _ _) gI,
  vk,vm]
lemma azh (n:ℕ) (i:Fin (2 ^ n)) :
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 let Fn (n:ℕ):Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n+1)):=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
 Fn n (i,0)=ig n i:=by
 intro ig Fn
 apply Fin.ext
 simp [Fn,ig,finProdFinEquiv]
lemma azg (n:ℕ) (i:Fin (2 ^ n)) :
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 let Fn (n:ℕ):Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n+1)):=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
 Fn n (i,1)=j6 n i:=by
 intro j6 Fn
 apply Fin.ext
 simp [Fn,j6,finProdFinEquiv,Nat.add_comm]
lemma ON {M:Type} [AddCommMonoid M] (n:ℕ) (f:Fin (2 ^ (n+1))->M) :
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 ∑ j,f j = ∑ i,(f (ig n i)+f (j6 n i)):=by
 intro ig j6
 let Fn (n:ℕ):Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n+1)):=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
 have azh: ∀ (n:ℕ) (i:Fin (2 ^ n)),Fn n (i,0)=ig n i:=@azh
 have azg: ∀ (n:ℕ) (i:Fin (2 ^ n)),Fn n (i,1)=j6 n i:=@azg
 rw [← (Fn n).sum_comp f,Fintype.sum_prod_type]
 simp only [Fin.sum_univ_two,azh,azg]
section J
variable {X:Type} [TopologicalSpace X]
lemma aju {H:ℕ->Set (UnitAddCircle × X)} (hH: ∀ i,IsClosed (H i)) :
 let WI {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)) :
   Set (ℕ × (UnitAddCircle × X)):={q | q.2∈H q.1}
 IsClosed (WI H):=by
 intro WI
 have heq:(WI H)ᶜ = ⋃ i:ℕ,{i} ×ˢ (H i)ᶜ:=by
  ext q
  simp [WI]
 rw [← isOpen_compl_iff,heq]
 exact isOpen_iUnion fun i=>(isOpen_discrete _).prod (hH i).isOpen_compl
lemma aZ0 {H:ℕ->Set (UnitAddCircle × X)} (hH: ∀ i,IsClosed (H i)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let BI {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (g2 × X):=
  {q | ∃ i:Fin (q.1.1+1),(q.1.2.2.1 i,q.2)∈H (q.1.2.1 i)}
 IsClosed (BI H):=by
 intro y1 g2 BI
 let A:Set (Σ n:ℕ,y1 n × X):=
  {q | ∃ i:Fin (q.1+1),(q.2.1.2.1 i,q.2.2)∈H (q.2.1.1 i)}
 have hA:IsClosed A:=by
  apply isClosed_sigma_iff.mpr
  intro n
  change IsClosed {q:y1 n × X |
   ∃ i:Fin (n+1),(q.1.2.1 i,q.2)∈H (q.1.1 i)}
  simp only [ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro i
  exact (aju hH).preimage
   (show Continuous (fun q:y1 n × X =>
    (q.1.1 i,(q.1.2.1 i,q.2))) from by dsimp only [y1] <;> fun_prop)
 exact hA.preimage (Homeomorph.sigmaProdDistrib (Y:=X)).continuous
end J
section J
open Metric
variable {X:Type} [MetricSpace X]
lemma aZ6 (b:X) (n:ℕ) :
 let QQ {X:Type} [MetricSpace X] (b:X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:unitInterval,(t:ℝ)≤1 - 1/((n:ℝ)+1)∧γ t=b}
 IsClosed (QQ b n):=by
 intro QQ
 let H:Set (C(unitInterval,X) × unitInterval):=
  {q | (q.2:ℝ)≤1 - 1/((n:ℝ)+1)∧q.1 q.2=b}
 have hH:IsClosed H:=
  (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter
   (isClosed_eq continuous_eval continuous_const)
 have heq:Prod.fst '' H=QQ b n:=by
  ext γ
  constructor
  ·rintro ⟨⟨γ,t⟩,ht,rfl⟩
   exact ⟨t,ht⟩
  ·rintro ⟨t,ht⟩
   exact ⟨(γ,t),ht,rfl⟩
 rw [← heq]
 exact isClosedMap_fst_of_compactSpace H hH
lemma aH3 (b:X) (γ:C(unitInterval,X)) :
 let QQ {X:Type} [MetricSpace X] (b:X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:unitInterval,(t:ℝ)≤1 - 1/((n:ℝ)+1)∧γ t=b}
 let EB {X:Type} [MetricSpace X] (b:X) (γ:C(unitInterval,X)):Prop:=
  γ ⊤ = b ∧ ∀ t:unitInterval,t < ⊤ -> γ t≠b
 EB b γ ↔ γ ⊤ = b ∧ ∀ n:ℕ,γ∉QQ b n:=by
 intro QQ EB
 constructor
 ·rintro ⟨he,fh⟩
  refine ⟨he,fun n hn => ?_⟩
  obtain ⟨t,ht,htb⟩:=hn
  apply fh t _ htb
  change (t:ℝ)<1
  have hp:(0:ℝ)<1/((n:ℝ)+1):=by positivity
  linarith
 ·rintro ⟨he,L9⟩
  refine ⟨he,fun t ht htb => ?_⟩
  have ht':(t:ℝ)<1:=ht
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt (sub_pos.mpr ht')
  exact L9 n ⟨t,by linarith,htb⟩
end J
section J
open Metric
variable {X:Type} [MetricSpace X]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma a4t (b:X) :
 let EB {X:Type} [MetricSpace X] (b:X) (γ:C(unitInterval,X)):Prop:=
  γ ⊤ = b ∧ ∀ t:unitInterval,t < ⊤ -> γ t≠b
 MeasurableSet {γ | EB b γ}:=by
 intro EB
 let QQ {X:Type} [MetricSpace X] (b:X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:unitInterval,(t:ℝ)≤1 - 1/((n:ℝ)+1)∧γ t=b}
 have aH3 (b:X) (γ:C(unitInterval,X)):EB b γ ↔ γ ⊤ = b ∧ ∀ n:ℕ,γ∉QQ b n:=aH3 (b:=b) (γ:=γ)
 simp only [aH3,ofPred_and,ofPred_forall]
 apply MeasurableSet.inter
 ·exact (isClosed_eq (continuous_eval_const ⊤) continuous_const).measurableSet
 ·exact MeasurableSet.iInter fun n=>(aZ6 b n).measurableSet.compl
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma uZ {γ:C(unitInterval,X)} (hγ:BoundedVariationOn γ univ) :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let kA {X:Type} [MetricSpace X] (γ:cW X):StieltjesFunction unitInterval:={
  toFun t:=variationOnFromTo γ.val univ ⊥ t
  mono':=monotoneOn_univ.mp
   (variationOnFromTo.monotoneOn γ.property.locallyBoundedVariationOn (mem_univ _))
  right_continuous' _t:=γ.property.continuousWithinAt_variationOnFromTo_Ici
   γ.val.continuous.continuousAt.continuousWithinAt}
 let cF {X:Type} [MetricSpace X] (γ:cW X):Measure unitInterval:=
  (kA γ).measure
 let fk {X:Type} [MetricSpace X] [MeasurableSpace X] (γ:cW X):Measure X:=
  (cF γ).map γ.val
 let ke {X:Type} [MetricSpace X] [MeasurableSpace X] (γ:C(unitInterval,X)):Measure X:=
  if h:BoundedVariationOn γ univ then fk ⟨γ,h⟩ else 0
 ke γ=fk ⟨γ,hγ⟩:=by
 intro cW kA cF fk ke
 simp only [ke,dif_pos hγ]
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [TopologicalSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
set_option maxHeartbeats 480000 in
lemma a8C (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) (n:ℕ) (i:Fin (2 ^ n)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 let r7 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑ i:Fin (2 ^ n),nY e y₀ n i γ
 let cB {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ⨆ n:ℕ,r7 e y₀ n γ
 nY e y₀ n i γ≤cB e y₀ γ:=by
 intro es dA cZ oU gg nY r7 cB
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 exact (Finset.single_le_sum (fun _ _=>bot_le) (Finset.mem_univ i)).trans
  (le_iSup (fun n=>r7 e y₀ n γ) n)
lemma qh (e:G ≃ₜ U) (y₀:Y) {γ:C(unitInterval,X)} :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 let r7 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑ i:Fin (2 ^ n),nY e y₀ n i γ
 let cB {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ⨆ n:ℕ,r7 e y₀ n γ
 ∀ (hγ:cB e y₀ γ < ∞) (n:ℕ) (i:Fin (2 ^ n)),BoundedVariationOn (gg e y₀ n i γ) univ:=by
 intro es dA cZ oU gg nY r7 cB hγ n i
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 exact ne_of_lt ((a8C e y₀ γ n i).trans_lt hγ)
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [TopologicalSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
 [MeasurableSpace C(unitInterval,Y)] [BorelSpace C(unitInterval,Y)]
set_option maxHeartbeats 480000 in
lemma a4U (e:G ≃ₜ U) (hU:IsOpen U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 Measurable (nY e y₀ n i):=by
 intro es dA cZ oU gg nY
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 exact (Nx univ).comp
  (alr e hU (f6 n i) y₀)
lemma a4T (e:G ≃ₜ U) (hU:IsOpen U) (y₀:Y) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 let r7 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑ i:Fin (2 ^ n),nY e y₀ n i γ
 let cB {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ⨆ n:ℕ,r7 e y₀ n γ
 Measurable (cB e y₀):=by
 intro es dA cZ oU gg nY r7 cB
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 apply Measurable.iSup
 intro n
 exact Finset.measurable_sum _ fun i _=>a4U e hU y₀ n i
set_option maxHeartbeats 480000 in
lemma A3 (e:G ≃ₜ U) (hU:IsOpen U) (y₀:Y) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 let r7 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑ i:Fin (2 ^ n),nY e y₀ n i γ
 let cB {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ⨆ n:ℕ,r7 e y₀ n γ
 MeasurableSet {γ:C(unitInterval,X) | cB e y₀ γ < ∞}:=by
 intro es dA cZ oU gg nY r7 cB
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 exact measurableSet_lt (a4T e hU y₀) measurable_const
end J
section J
open scoped ENNReal
lemma aqK (a b s t:unitInterval) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 Ioc (es a b s) (es a b t)=Ioc s t∩Ioc a b:=by
 intro es
 ext x
 simp only [es,ContinuousMap.coe_mk,mem_Ioc,mem_inter_iff,
  max_lt_iff,min_lt_iff,le_max_iff,le_min_iff]
 constructor
 ·rintro ⟨⟨hax,gI⟩,hu⟩
  have hbt:x≤b∧x≤t:=hu.resolve_left (not_le.mpr hax)
  have hs:s<x:=gI.resolve_left (not_lt.mpr hbt.1)
  exact ⟨⟨hs,hbt.2⟩,hax,hbt.1⟩
 ·rintro ⟨⟨hs,ht⟩,ha,hb⟩
  exact ⟨⟨ha,Or.inr hs⟩,Or.inr ⟨hb,ht⟩⟩
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [TopologicalSpace X] [MetricSpace Y]
 [MeasurableSpace Y] [BorelSpace Y] {G:Set Y} {U:Set X}
omit [MeasurableSpace Y] [BorelSpace Y] in
set_option maxHeartbeats 480000 in
lemma lZ (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n)) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 ∀ (hγ:γ∈dA U (bU n i) (bG n i)),gg e y₀ n i γ=cZ e (f6 n i) ⟨γ,hγ⟩:=by
 intro es dA cZ oU pV zz bU bG gg hγ
 classical
 exact dif_pos hγ
end J
section J
open scoped ENNReal
variable {X Y:Type} [TopologicalSpace X] [MetricSpace Y]
 [MeasurableSpace Y] [BorelSpace Y] {G:Set Y} {U:Set X}
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma N5 (e:G ≃ₜ U) {a b c d:unitInterval} (hab:a≤b) (hcd:c≤d) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 ∀ (h₁:γ∈dA U a b) (h₂:γ∈dA U c d) (ha:a=c) (hb:b=d),cZ e hab ⟨γ,h₁⟩=cZ e hcd ⟨γ,h₂⟩:=by
 intro es dA cZ h₁ h₂ ha hb
 cases ha
 cases hb
 rfl
end J
section J
open scoped ENNReal
lemma bix (f:ℕ->ℕ->ℝ≥0∞) (hf:Monotone f) :
  (∑' i,⨆ n,f n i) = ⨆ n,∑' i,f n i:=by
 simpa only [lintegral_count] using
  (lintegral_iSup (μ:=Measure.count) (fun _=> measurable_of_countable _) hf)
end J
section J
open scoped ENNReal
variable {Y:Type} [MeasurableSpace Y]
lemma aYl (μ:ℕ->Measure Y) (hμ:Monotone μ)
  {f:ℕ->Set Y} (hf: ∀ i,MeasurableSet (f i)) (hd:Pairwise (Disjoint on f)) :
  (⨆ n,μ n (⋃ i,f i)) = ∑' i,⨆ n,μ n (f i):=by
 simp_rw [measure_iUnion hd hf]
 symm
 exact bix (fun n i=>μ n (f i)) (fun n m h i=>hμ h (f i))
lemma Wa (μ:ℕ->Measure Y) (hμ:Monotone μ) {s:Set Y} (hs:MeasurableSet s) :
 let MT {Y:Type} [MeasurableSpace Y] (μ:ℕ->Measure Y) (hμ:Monotone μ):Measure Y:=
  Measure.ofMeasurable (fun s _ => ⨆ n,μ n s) (by simp)
   (fun _ hf hd=>aYl μ hμ hf hd)
 MT μ hμ s = ⨆ n,μ n s:=by
 intro MT
 exact Measure.ofMeasurable_apply s hs
lemma a4N {Z:Type} [MeasurableSpace Z] (μ:Z->ℕ->Measure Y) (hμ: ∀ z,Monotone (μ z)) (ft: ∀ n,Measurable (fun z=>μ z n)) :
 let MT {Y:Type} [MeasurableSpace Y] (μ:ℕ->Measure Y) (hμ:Monotone μ):Measure Y:=
  Measure.ofMeasurable (fun s _ => ⨆ n,μ n s) (by simp)
   (fun _ hf hd=>aYl μ hμ hf hd)
 Measurable (fun z=>MT (μ z) (hμ z)):=by
 intro MT
 have Wa (μ:ℕ->Measure Y) (hμ:Monotone μ) {s:Set Y} (hs:MeasurableSet s):MT μ hμ s = ⨆ n,μ n s:=Wa (μ:=μ) (hμ:=hμ) (s:=s) (hs:=hs)
 apply Measure.measurable_of_measurable_coe
 intro s hs
 simp_rw [Wa _ _ hs]
 exact Measurable.iSup fun n=>(Measure.measurable_coe hs).comp (ft n)
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma wQ {γ:C(unitInterval,X)} (hγ:BoundedVariationOn γ univ) :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let kA {X:Type} [MetricSpace X] (γ:cW X):StieltjesFunction unitInterval:={
  toFun t:=variationOnFromTo γ.val univ ⊥ t
  mono':=monotoneOn_univ.mp
   (variationOnFromTo.monotoneOn γ.property.locallyBoundedVariationOn (mem_univ _))
  right_continuous' _t:=γ.property.continuousWithinAt_variationOnFromTo_Ici
   γ.val.continuous.continuousAt.continuousWithinAt}
 let cF {X:Type} [MetricSpace X] (γ:cW X):Measure unitInterval:=
  (kA γ).measure
 let iE {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):Measure unitInterval:=
  if h:BoundedVariationOn γ univ then cF ⟨γ,h⟩ else 0
 iE γ=cF ⟨γ,hγ⟩:=by
 intro cW kA cF iE
 simp only [iE,dif_pos hγ]
end J
lemma a5T (n:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let vl (n i:ℕ):unitInterval:=
  zz n ⟨min i (2 ^ n),Nat.lt_succ_of_le (min_le_right _ _)⟩
 Monotone (vl n):=by
 intro pV zz vl
 intro i j hij
 exact Cd n (min_le_min_right _ hij)
lemma KR (n:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let vl (n i:ℕ):unitInterval:=
  zz n ⟨min i (2 ^ n),Nat.lt_succ_of_le (min_le_right _ _)⟩
 vl n 0 = ⊥:=by
 intro pV zz vl
 apply Subtype.ext
 simp [vl,zz,pV]
lemma KO (n:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let vl (n i:ℕ):unitInterval:=
  zz n ⟨min i (2 ^ n),Nat.lt_succ_of_le (min_le_right _ _)⟩
 vl n (2 ^ n) = ⊤:=by
 intro pV zz vl
 apply Subtype.ext
 simp [vl,zz,pV]
lemma KP (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let vl (n i:ℕ):unitInterval:=
  zz n ⟨min i (2 ^ n),Nat.lt_succ_of_le (min_le_right _ _)⟩
 vl n i=bU n i:=by
 intro pV zz bU vl
 apply Subtype.ext
 simp [vl,bU,zz]
lemma KQ (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let vl (n i:ℕ):unitInterval:=
  zz n ⟨min i (2 ^ n),Nat.lt_succ_of_le (min_le_right _ _)⟩
 vl n (i.val+1)=bG n i:=by
 intro pV zz bG vl
 apply Subtype.ext
 simp [vl,bG,zz]
lemma apF {Y:Type} [PseudoEMetricSpace Y] (ρ:unitInterval->Y) (n:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∑ i:Fin (2 ^ n),eVariationOn ρ (Icc (bU n i) (bG n i)) =
   eVariationOn ρ univ:=by
 intro pV zz bU bG
 have h:=eVariationOn.sum' ρ (a5T n) (n:=2 ^ n)
 rw [KR,KO,Icc_bot_top] at h
 rw [← h,← Fin.sum_univ_eq_sum_range]
 apply Finset.sum_congr rfl
 intro i _
 rw [KP,KQ]
lemma Fm (n:ℕ) (i:Fin (2 ^ n)) {s t:unitInterval} :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∀ (hs:s∈Icc (bU n i) (bG n i)) (ht:t∈Icc (bU n i) (bG n i)),dist s t≤1/(2:ℝ) ^ n:=by
 intro pV zz bU bG hs ht
 change |(s:ℝ) - (t:ℝ)| ≤ _
 have hlen:(bG n i:ℝ) - (bU n i:ℝ)=1/(2:ℝ) ^ n:=by
  change ((i.val+1:ℕ):ℝ)/(2:ℝ) ^ n - (i.val:ℝ)/(2:ℝ) ^ n=_
  push_cast
  ring
 change (bU n i:ℝ)≤(s:ℝ)∧(s:ℝ)≤(bG n i:ℝ) at hs
 change (bU n i:ℝ)≤(t:ℝ)∧(t:ℝ)≤(bG n i:ℝ) at ht
 rw [abs_le]
 constructor <;> linarith
lemma adW {V:Set unitInterval} (hV:IsOpen V) {a b:unitInterval} (hab:Icc a b⊆V) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∃ n:ℕ,∀ i:Fin (2 ^ n),
   (Icc (bU n i) (bG n i)∩Icc a b).Nonempty →
   Icc (bU n i) (bG n i)⊆V:=by
 intro pV zz bU bG
 obtain ⟨δ,hδ,aq⟩:=isCompact_Icc.exists_thickening_subset_open hV hab
 have br:Tendsto (fun n:ℕ=>1/(2:ℝ) ^ n) atTop (𝓝 0):=by
  have hp:Tendsto (fun n:ℕ=>(2:ℝ) ^ n) atTop atTop:=
   tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hh:=(tendsto_inv_atTop_zero:Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0)).comp hp
  convert (postTransparency:=.instances) hh using 1
  funext n
  simp only [Function.comp_apply,one_div]
 obtain ⟨n,hn⟩:=((tendsto_order.1 br).2 δ hδ).exists
 refine ⟨n,fun i hi t ht=>aq ?_⟩
 obtain ⟨s,hs,hsi⟩:=hi
 exact Metric.mem_thickening_iff.mpr ⟨s,hsi,(Fm n i ht hs).trans_lt hn⟩
section J
open scoped ENNReal
lemma ap4 {a b c d:unitInterval} (hi:(Icc a b∩Icc c d).Nonempty) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 MapsTo (es a b) (Icc c d) (Icc c d):=by
 intro es
 obtain ⟨p,hp,hpc⟩:=hi
 intro t ht
 change c≤ max a (min b t)∧max a (min b t)≤d
 exact ⟨le_max_of_le_right (le_min (hpc.1.trans hp.2) ht.1),
  max_le (hp.1.trans hpc.2) ((min_le_right _ _).trans ht.2)⟩
lemma ap3 {a b c d:unitInterval} (hab:a≤b) (hcd:c≤d) (hi: ¬ (Icc a b∩Icc c d).Nonempty) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 (EqOn (es a b) (fun _=>a) (Icc c d)) ∨
  (EqOn (es a b) (fun _=>b) (Icc c d)):=by
 intro es
 have aK:b<c∨d<a:=by
  rw [Icc_inter_Icc,nonempty_Icc] at hi
  by_contra h
  push Not at h
  exact hi (max_le (le_min hab h.2) (le_min h.1 hcd))
 rcases aK with h | h
 ·right
  intro t ht
  change max a (min b t)=b
  rw [min_eq_left (h.le.trans ht.1),max_eq_right hab]
 ·left
  intro t ht
  change max a (min b t)=a
  exact max_eq_left ((min_le_right _ _).trans (ht.2.trans h.le))
end J
section J
open scoped ENNReal
variable {X Y:Type} [TopologicalSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
lemma a9a (e:G ≃ₜ U) {a b c d:unitInterval} (hab:a≤b) (hcd:c≤d) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 ∀ (h₁:γ∈dA U a b) (h₂:γ∈dA U c d) (hi:(Icc a b∩Icc c d).Nonempty),EqOn (cZ e hab ⟨γ,h₁⟩)
   ((cZ e hcd ⟨γ,h₂⟩)∘es a b) (Icc c d):=by
 intro es dA cZ h₁ h₂ hi
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 intro t ht
 have SS:es a b t∈Icc a b:=by
  rw [← qm hab]
  exact mem_range_self t
 have bq:=congrArg (fun f:C(unitInterval,Y)=>f t)
  (D1 e hab ⟨γ,h₁⟩)
 exact bq.symm.trans (D3 e hab hcd γ h₁ h₂ SS
  (ap4 hi ht))
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [TopologicalSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
set_option maxHeartbeats 480000 in
lemma a9j (e:G ≃ₜ U) {a b:unitInterval} (hab:a≤b) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 ∀ (hγ:γ∈dA U a b) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n)) (cj:(Icc (bU n i) (bG n i)∩Icc a b).Nonempty →
   γ∈dA U (bU n i) (bG n i)),eVariationOn (cZ e hab ⟨γ,hγ⟩)
   (Icc (bU n i) (bG n i))≤nY e y₀ n i γ:=by
 intro es dA cZ oU pV zz bU bG gg nY hγ y₀ n i cj
 have IG: ∀ (a b:unitInterval),Monotone (es a b):=@IG
 have f6: ∀ (n:ℕ) (i:Fin (2 ^ n)),bU n i≤bG n i:=@f6
 have ap4: ∀ {a b c d:unitInterval} (hi:(Icc a b∩Icc c d).Nonempty),MapsTo (es a b) (Icc c d) (Icc c d):=@ap4
 have ap3: ∀ {a b c d:unitInterval} (hab:a≤b) (hcd:c≤d) (hi: ¬ (Icc a b∩Icc c d).Nonempty),(EqOn (es a b) (fun _=>a) (Icc c d))∨(EqOn (es a b) (fun _=>b) (Icc c d)):=@ap3
 have lZ (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n)) (γ:C(unitInterval,X)) (hγ:γ∈dA U (bU n i) (bG n i)):gg e y₀ n i γ=cZ e (f6 n i) ⟨γ,hγ⟩:=lZ (e:=e) (y₀:=y₀) (n:=n) (i:=i) (γ:=γ) (hγ:=hγ)
 by_cases hi:(Icc a b∩Icc (bU n i) (bG n i)).Nonempty
 ·have hg:=cj (by rwa [inter_comm])
  unfold nY;rw [lZ e y₀ n i γ hg,
   eVariationOn.congr (a9a e hab (f6 n i) γ hγ hg hi)]
  exact (eVariationOn.comp_le_of_monotoneOn _ (es a b)
   ((IG a b).monotoneOn _) (ap4 hi)).trans
   (eVariationOn.mono _ (subset_univ _))
 ·have hf: ∀ t,cZ e hab ⟨γ,hγ⟩ t =
    cZ e hab ⟨γ,hγ⟩ (es a b t):=by
   intro t
   exact (congrArg (fun f:C(unitInterval,Y)=>f t)
    (D1 e hab ⟨γ,hγ⟩)).symm
  have hc:=ap3 hab (f6 n i) hi
  have hz:eVariationOn (cZ e hab ⟨γ,hγ⟩)
    (Icc (bU n i) (bG n i))=0:=by
   apply (eVariationOn.eq_zero_iff _).mpr
   rcases hc with hc | hc <;> intro s hs t ht <;> rw [hf s,hf t,hc hs,hc ht,edist_self]
  rw [hz]
  exact bot_le
lemma a9c (e:G ≃ₜ U) (hU:IsOpen U) {a b:unitInterval} (hab:a≤b) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 let r7 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑ i:Fin (2 ^ n),nY e y₀ n i γ
 let cB {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ⨆ n:ℕ,r7 e y₀ n γ
 ∀ (hγ:γ∈dA U a b) (y₀:Y),eVariationOn (cZ e hab ⟨γ,hγ⟩) univ≤cB e y₀ γ:=by
 intro es dA cZ oU gg nY r7 cB hγ y₀
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 obtain ⟨n,hn⟩:=adW (hU.preimage γ.continuous) hγ
 rw [← apF _ n]
 exact (Finset.sum_le_sum fun i _=>a9j e hab γ hγ y₀ n i
  (fun hi=>hn i hi)).trans (le_iSup (fun n=>r7 e y₀ n γ) n)
set_option maxHeartbeats 480000 in
lemma D4 (e:G ≃ₜ U) (hU:IsOpen U) {a b:unitInterval} (hab:a≤b) (γ:C(unitInterval,X)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let nY {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):ℝ≥0∞:=
  eVariationOn (gg e y₀ n i γ) univ
 let r7 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑ i:Fin (2 ^ n),nY e y₀ n i γ
 let cB {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ⨆ n:ℕ,r7 e y₀ n γ
 ∀ (hγ:γ∈dA U a b) (y₀:Y) (bj:cB e y₀ γ < ∞),BoundedVariationOn (cZ e hab ⟨γ,hγ⟩) univ:=by
 intro es dA cZ oU gg nY r7 cB hγ y₀ bj
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 exact ne_of_lt ((a9c e hU hab γ hγ y₀).trans_lt bj)
end J
lemma aoD (μ:Measure unitInterval) [NullSingletonClass μ]
  {a b c:unitInterval} (hab:a≤b) (hbc:b≤c) :
  μ.restrict (Icc a c)=μ.restrict (Icc a b)+μ.restrict (Icc b c):=by
 have hd:AEDisjoint μ (Icc a b) (Icc b c):=by
  rw [AEDisjoint,Icc_inter_Icc_eq_singleton hab hbc]
  exact measure_singleton b
 rw [← Icc_union_Icc_eq_Icc hab hbc]
 exact Measure.restrict_union₀ hd measurableSet_Icc.nullMeasurableSet
set_option maxHeartbeats 480000 in
lemma OO (μ:Measure unitInterval) [NullSingletonClass μ] (n:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∑ i:Fin (2 ^ n),μ.restrict (Icc (bU n i) (bG n i))=μ:=by
 intro pV zz bU bG
 have f6: ∀ (n:ℕ) (i:Fin (2 ^ n)),bU n i≤bG n i:=@f6
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 let vl (n i:ℕ):unitInterval:=
  zz n ⟨min i (2 ^ n),Nat.lt_succ_of_le (min_le_right _ _)⟩
 have vk: ∀ (n:ℕ) (i:Fin (2 ^ n)),bU (n+1) (ig n i)=bU n i:=@vk
 have vm: ∀ (n:ℕ) (i:Fin (2 ^ n)),bG (n+1) (j6 n i)=bG n i:=@vm
 have rE: ∀ (n:ℕ) (i:Fin (2 ^ n)),bG (n+1) (ig n i)=bU (n+1) (j6 n i):=@rE
 have ON: ∀ {M:Type} [AddCommMonoid M] (n:ℕ) (f:Fin (2 ^ (n+1))->M),∑ j,f j = ∑ i,(f (ig n i)+f (j6 n i)):=@ON
 have KR: ∀ (n:ℕ),vl n 0 = ⊥:=@KR
 have KO: ∀ (n:ℕ),vl n (2 ^ n) = ⊤:=@KO
 have KP: ∀ (n:ℕ) (i:Fin (2 ^ n)),vl n i=bU n i:=@KP
 have KQ: ∀ (n:ℕ) (i:Fin (2 ^ n)),vl n (i.val+1)=bG n i:=@KQ
 induction n with
 | zero =>
  change (∑ i:Fin 1,μ.restrict (Icc (bU 0 i) (bG 0 i)))=μ
  rw [Fin.sum_univ_one]
  have hl:bU 0 0 = ⊥:=(KP 0 0).symm.trans (KR 0)
  have hr:bG 0 0 = ⊤:=(KQ 0 0).symm.trans (KO 0)
  rw [hl,hr,Icc_bot_top,Measure.restrict_univ]
 | succ n ih =>
  rw [ON]
  convert (postTransparency:=.instances) ih using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← rE,← aoD μ (f6 _ _)]
  ·rw [vk,vm]
  ·rw [rE]
   exact f6 _ _
lemma az2 {V:Set unitInterval} (hV:IsOpen V) {a b:unitInterval} (hab:Icc a b⊆V) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∀ᶠ n:ℕ in atTop,∀ i:Fin (2 ^ n),
   (Icc (bU n i) (bG n i)∩Icc a b).Nonempty →
   Icc (bU n i) (bG n i)⊆V:=by
 intro pV zz bU bG
 obtain ⟨δ,hδ,aq⟩:=isCompact_Icc.exists_thickening_subset_open hV hab
 have hp:Tendsto (fun n:ℕ=>(2:ℝ) ^ n) atTop atTop:=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 have br:Tendsto (fun n:ℕ=>1/(2:ℝ) ^ n) atTop (𝓝 0):=by
  convert (postTransparency:=.instances) (tendsto_inv_atTop_zero:Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0)).comp hp using 1
  funext n
  simp only [Function.comp_apply,one_div]
 filter_upwards [(tendsto_order.1 br).2 δ hδ] with n hn i hi t ht
 obtain ⟨s,hs,hsi⟩:=hi
 exact aq (Metric.mem_thickening_iff.mpr
  ⟨s,hsi,(Fm n i ht hs).trans_lt hn⟩)
section J
open scoped ENNReal Classical
variable {X Y:Type} [TopologicalSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
lemma D5 (e:G ≃ₜ U) (y₀:Y) {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 ∀ (γ:dA U a b) {t:unitInterval} (ht:t∈Icc a b),c1 e y₀ (γ.val t)=cZ e hab γ t:=by
 intro es dA cZ c1 γ t ht
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 simp only [c1,dif_pos (γ.property ht),cZ,
  ContinuousMap.coe_mk,es,min_eq_right ht.2,max_eq_right ht.1]
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [TopologicalSpace X] [MetricSpace Y]
 {G:Set Y} {U:Set X}
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
lemma A4 (e:G ≃ₜ U) (hU:IsOpen U) (y₀:Y) :
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 Measurable (c1 e y₀):=by
 intro c1
 exact (continuous_subtype_val.comp e.symm.continuous).measurable.dite
  measurable_const hU.measurableSet
end J
lemma Q1 (n:ℕ) (t:unitInterval) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∃ i:Fin (2 ^ n),t∈Icc (bU n i) (bG n i):=by
 intro pV zz bU bG
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 induction n with
 | zero =>
  refine ⟨0,?_⟩
  have hl:bU 0 0 = ⊥:=(KP 0 0).symm.trans (KR 0)
  have hr:bG 0 0 = ⊤:=(KQ 0 0).symm.trans (KO 0)
  rw [hl,hr,Icc_bot_top]
  exact mem_univ t
 | succ n ih =>
  obtain ⟨i,hi⟩:=ih
  rw [xv] at hi
  rcases hi with hi | hi
  ·exact ⟨ig n i,hi⟩
  ·exact ⟨j6 n i,hi⟩
lemma V9 {V:Set unitInterval} (hV:IsOpen V) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let Pe (V:Set unitInterval):=
  {p:(Σ n:ℕ,Fin (2 ^ n)) // Icc (bU p.1 p.2) (bG p.1 p.2)⊆V}
 let aYB {V:Set unitInterval} (p:Pe V):Set unitInterval:=
  Icc (bU p.val.1 p.val.2) (bG p.val.1 p.val.2)
 (⋃ p:Pe V,aYB p)=V:=by
 intro pV zz bU bG Pe aYB
 apply Subset.antisymm
 ·exact iUnion_subset fun p=>p.property
 ·intro t ht
  obtain ⟨n,hn⟩:=adW hV (a:=t) (b:=t) (by simpa)
  obtain ⟨i,hi⟩:=Q1 n t
  have cj:=hn i ⟨t,hi,by simp⟩
  exact mem_iUnion.mpr ⟨⟨⟨n,i⟩,cj⟩,hi⟩
section J
open scoped ENNReal
lemma a5l {V:Set unitInterval} (hV:IsOpen V) (μ ν:Measure unitInterval) (hμ:μ Vᶜ=0) (hν:ν Vᶜ=0) (cd: ∀ a b:unitInterval,a≤b->Icc a b⊆V →
   μ.restrict (Icc a b)=ν.restrict (Icc a b)) :
 μ=ν:=by
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let Pe (V:Set unitInterval):=
  {p:(Σ n:ℕ,Fin (2 ^ n)) // Icc (bU p.1 p.2) (bG p.1 p.2)⊆V}
 have hm:μ.restrict V=μ:=Measure.restrict_eq_self_of_ae_mem (by
  rw [ae_iff];exact hμ)
 have hn:ν.restrict V=ν:=Measure.restrict_eq_self_of_ae_mem (by
  rw [ae_iff];exact hν)
 rw [← hm,← hn,← V9 hV]
 apply Measure.restrict_iUnion_congr.mpr
 intro p
 exact cd _ _ (f6 p.val.1 p.val.2) p.property
end J
section J
open Metric
variable {X:Type} [MetricSpace X]
lemma a0i {C:Set X} (hC:IsClosed C) (K:Set X) (r:ℝ) :
 let YW {X:Type} [MetricSpace X] (C K:Set X) (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ t:unitInterval,γ t∈C ∧ ∀ p∈K,r≤dist (γ t) p}
 IsClosed (YW C K r):=by
 intro YW
 let S:Set (C(unitInterval,X) × unitInterval):=
  {q | q.1 q.2∈C ∧ ∀ p∈K,r≤dist (q.1 q.2) p}
 have hS:IsClosed S:=by
  refine (hC.preimage continuous_eval).inter ?_
  change IsClosed {q:C(unitInterval,X) × unitInterval |
   ∀ p∈K,r≤dist (q.1 q.2) p}
  simp only [ofPred_forall]
  exact isClosed_iInter fun p=> isClosed_iInter fun _ =>
   isClosed_le continuous_const (continuous_eval.dist continuous_const)
 have heq:Prod.fst '' S=YW C K r:=by
  ext γ
  constructor
  ·rintro ⟨⟨γ,t⟩,ht,rfl⟩
   exact ⟨t,ht⟩
  ·rintro ⟨t,ht⟩
   exact ⟨(γ,t),ht,rfl⟩
 rw [← heq]
 exact isClosedMap_fst_of_compactSpace S hS
lemma aIQ {C K:Set X} (hK:IsClosed K) (γ:C(unitInterval,X)) :
 let YW {X:Type} [MetricSpace X] (C K:Set X) (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ t:unitInterval,γ t∈C ∧ ∀ p∈K,r≤dist (γ t) p}
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 n5 C K γ ↔ ∀ n:ℕ,γ∉YW C K (1/((n:ℝ)+1)):=by
 intro YW n5
 constructor
 ·intro h n ⟨t,ht,aK⟩
  have hz:=aK (γ t) (h t ht)
  rw [dist_self] at hz
  have hp:(0:ℝ)<1/((n:ℝ)+1):=by positivity
  linarith
 ·intro h t ht
  by_contra hn
  obtain ⟨ε,hε,bV⟩:=isOpen_iff.mp hK.isOpen_compl (γ t) hn
  obtain ⟨n,hne⟩:=exists_nat_one_div_lt hε
  apply h n
  refine ⟨t,ht,fun p hp=>hne.le.trans ?_⟩
  by_contra ff
  have hd:dist p (γ t)<ε:=by simpa only [dist_comm] using not_le.mp ff
  exact bV hd hp
end J
section J
open Metric
variable {X:Type} [MetricSpace X]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma a4u {C K:Set X} (hC:IsClosed C) (hK:IsClosed K) :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 MeasurableSet {γ | n5 C K γ}:=by
 intro n5
 let YW {X:Type} [MetricSpace X] (C K:Set X) (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ t:unitInterval,γ t∈C ∧ ∀ p∈K,r≤dist (γ t) p}
 have aIQ {C K:Set X} (hK:IsClosed K) (γ:C(unitInterval,X)):n5 C K γ ↔ ∀ n:ℕ,γ∉YW C K (1/((n:ℝ)+1)):=aIQ (C:=C) (K:=K) (hK:=hK) (γ:=γ)
 simp only [aIQ hK,ofPred_forall]
 exact MeasurableSet.iInter fun n =>
  (a0i hC K (1/((n:ℝ)+1))).measurableSet.compl
lemma ak0 {C K:ℕ->Set X} (hC: ∀ n,IsClosed (C n)) (hK: ∀ n,IsClosed (K n)) :
 let n5 {X:Type} [MetricSpace X] (C K:Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ t:unitInterval,γ t∈C->γ t∈K
 let jG {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (C K:ℕ->Set X) (γ:C(unitInterval,X)):Prop:=
  ∀ n,n5 (C n) (K n) γ
 MeasurableSet {γ | jG C K γ}:=by
 intro n5 jG
 simp only [jG,ofPred_forall]
 exact MeasurableSet.iInter fun n=>a4u (hC n) (hK n)
end J
section J
open TopologicalSpace Topology
open scoped ENNReal
lemma Y7 (k:ℕ) :
 let jY (k:ℕ):ℝ≥0∞:=(2⁻¹:ℝ≥0∞) ^ k
 0<jY k:=by
 intro jY
 unfold jY
 exact bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (by norm_num))
lemma ZD :
 let jY (k:ℕ):ℝ≥0∞:=(2⁻¹:ℝ≥0∞) ^ k
 ∑' k,jY k=2:=by
 intro jY
 exact ENNReal.tsum_geometric_two
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma HX (H:ℕ->Set (UnitAddCircle × X)) (T: ∀ n:ℕ,(Fin (n+1)->ℕ)->Set (Fin (n+1)->UnitAddCircle)) (γ:C(unitInterval,X)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let BI {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (g2 × X):=
  {q | ∃ i:Fin (q.1.1+1),(q.1.2.2.1 i,q.2)∈H (q.1.2.1 i)}
 let qs {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (bC × X):=
  {q | match q.1 with
   | Sum.inl _=>True
   | Sum.inr t=>(t,q.2)∈BI H}
 let mo {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (C(unitInterval,X) × bC):=
  {q | ∀ t:unitInterval,c7 q.2<t->t<dO q.2->(q.2,q.1 t)∈qs H}
 let uR {X:Type} [TopologicalSpace X] [T2Space X]:Set (C(unitInterval,X) × bC):=
  {q | ∃ s t:unitInterval,
   c7 q.2< s∧s<dO q.2 ∧
   c7 q.2<t∧t<dO q.2∧q.1 s≠q.1 t}
 let n3 {X:Type} [TopologicalSpace X] [T2Space X]:Set (C(unitInterval,X) × bC):=
  (Prod.snd ⁻¹' Set.range (Sum.inl:Unit->bC))∪uR
 let aiX (n:ℕ) (l:Fin (n+1)->ℕ)
   (p:(Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval):bC:=
  Sum.inr ⟨n,l,p⟩
 let l0 (N: ∀ n:ℕ,(Fin (n+1)->ℕ)->Set (Fin (n+1)->UnitAddCircle)) :
   Set bC:=
  ⋃ n,⋃ l,aiX n l '' (N n l ×ˢ (univ:Set (unitInterval × unitInterval)))
 let nm:bC:=Sum.inl ()
 (γ,nm)∈n3∧(γ,nm)∈mo H ∧
   nm∉l0 T:=by
 intro y1 g2 bC c7 dO BI qs mo uR n3 aiX l0 nm
 refine ⟨Or.inl ⟨(),rfl⟩,?_,?_⟩
 ·intro t cr _
  exact False.elim (not_lt_of_ge le_top cr)
 ·intro h
  obtain ⟨n,hn⟩:=mem_iUnion.mp h
  obtain ⟨l,hl⟩:=mem_iUnion.mp hn
  obtain ⟨p,_,heq⟩:=hl
  unfold aiX nm at heq;cases heq
end J
section J
open scoped ENNReal Classical
variable {X Z:Type} [MetricSpace X] [MeasurableSpace Z]
omit [MeasurableSpace Z] in
lemma aow (B:Set X) (R:Set (Z × X)) (P:Set X) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let jD {X:Type} {Y:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) (R:Set (Y × X))
   (P:Set X):Set (b5 X × Y):=
  {q | ∃ t∈ej B q.1,t∈I∧(q.2,q.1.1 t)∈R∧q.1.1 t∉P}
 ∀ (Γ:b5 X) {I J:Set unitInterval} (hIJ:I⊆J),{z | (Γ,z)∈jD B I R P} ⊆
   {z | (Γ,z)∈jD B J R P}:=by
 intro y1 g2 bC c7 dO b5 Oq ej jD Γ I J hIJ
 rintro z ⟨t,ht,hI,hR,hP⟩
 exact ⟨t,ht,hIJ hI,hR,hP⟩
omit [MeasurableSpace Z] in
lemma bdy {ι:Type} (B:Set X) (R:Set (Z × X)) (P:Set X) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let jD {X:Type} {Y:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) (R:Set (Y × X))
   (P:Set X):Set (b5 X × Y):=
  {q | ∃ t∈ej B q.1,t∈I∧(q.2,q.1.1 t)∈R∧q.1.1 t∉P}
 ∀ (Γ:b5 X) (I:ι->Set unitInterval),{z | (Γ,z)∈jD B (⋃ i,I i) R P} =
   ⋃ i,{z | (Γ,z)∈jD B (I i) R P}:=by
 intro y1 g2 bC c7 dO b5 Oq ej jD Γ I
 ext z
 constructor
 ·rintro ⟨t,ht,hI,hR,hP⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp hI
  exact mem_iUnion.mpr ⟨i,t,ht,hi,hR,hP⟩
 ·intro h
  obtain ⟨i,t,ht,hi,hR,hP⟩:=mem_iUnion.mp h
  exact ⟨t,ht,mem_iUnion.mpr ⟨i,hi⟩,hR,hP⟩
omit [MeasurableSpace Z] in
lemma bdz (B:Set X) (R:Set (Z × X)) (P:Set X) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let jD {X:Type} {Y:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) (R:Set (Y × X))
   (P:Set X):Set (b5 X × Y):=
  {q | ∃ t∈ej B q.1,t∈I∧(q.2,q.1.1 t)∈R∧q.1.1 t∉P}
 ∀ (Γ:b5 X) (I J:Set unitInterval),{z | (Γ,z)∈jD B (I∪J) R P} =
   {z | (Γ,z)∈jD B I R P} ∪
   {z | (Γ,z)∈jD B J R P}:=by
 intro y1 g2 bC c7 dO b5 Oq ej jD Γ I J
 ext z
 constructor
 ·rintro ⟨t,ht,hi | hj,hR,hp⟩
  ·exact Or.inl ⟨t,ht,hi,hR,hp⟩
  ·exact Or.inr ⟨t,ht,hj,hR,hp⟩
 ·rintro (⟨t,ht,hi,hR,hp⟩ | ⟨t,ht,hj,hR,hp⟩)
  ·exact ⟨t,ht,Or.inl hi,hR,hp⟩
  ·exact ⟨t,ht,Or.inr hj,hR,hp⟩
end J
section J
open scoped ENNReal Classical
variable {T X Z:Type}
lemma Bv (γ:T->X) (A:Set T) (m:X->ℝ≥0∞) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ A m = ∑' t,if t∈A then m (γ t) else 0:=by
 intro d5
 exact tsum_subtype A (fun t=> m (γ t))
lemma bh1 {ι:Type} (R:Set (Z × X)) (γ:T->X) (A:ι->Set T) :
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 lE R γ (⋃ i,A i) = ⋃ i,lE R γ (A i):=by
 intro lE
 ext z
 simp only [lE,mem_ofPred_eq,mem_iUnion]
 constructor
 ·rintro ⟨t,⟨i,hi⟩,ht⟩
  exact ⟨i,t,hi,ht⟩
 ·rintro ⟨i,t,hi,ht⟩
  exact ⟨t,⟨i,hi⟩,ht⟩
lemma OW (γ:T->X) (m:X->ℝ≥0∞) {A C:Set T} (h:A⊆C) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ A m≤d5 γ C m:=by
 intro d5
 exact ENNReal.tsum_mono_subtype (fun t=> m (γ t)) h
lemma Zy {ι:Type} (γ:T->X) (m:X->ℝ≥0∞) (A:ι->Set T) (hA:Pairwise (Disjoint on A)) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ (⋃ i,A i) m = ∑' i,d5 γ (A i) m:=by
 intro d5
 exact ENNReal.tsum_biUnion (f:=fun t=> m (γ t)) (fun i _ j _ hij=>hA hij)
end J
section J
open scoped ENNReal Classical
variable {T X Z:Type}
variable [MeasurableSpace Z]
lemma axK (R:Set (Z × X)) (γ:T->X) (A:Set T) (ν:Measure Z) (m:X->ℝ≥0∞) (aO: ∀ x,ν {z | (z,x)∈R}≤ m x) (hA:(γ '' A).Countable) :
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 ν (lE R γ A)≤d5 γ A m:=by
 intro lE d5
 let:Countable (γ '' A):=hA.to_subtype
 have he:lE R γ A = ⋃ x:γ '' A,{z | (z,x.val)∈R}:=by
  ext z
  constructor
  ·rintro ⟨t,ht,hr⟩
   exact mem_iUnion.mpr ⟨⟨γ t,⟨t,ht,rfl⟩⟩,hr⟩
  ·intro hz
   obtain ⟨x,hx⟩:=mem_iUnion.mp hz
   obtain ⟨t,ht,he⟩:=x.property
   exact ⟨t,ht,he ▸ hx⟩
 let f:A->γ '' A:=fun t=>⟨γ t,⟨t,t.property,rfl⟩⟩
 have hf:Surjective f:=by
  intro x
  obtain ⟨t,ht,he⟩:=x.property
  exact ⟨⟨t,ht⟩,Subtype.ext he⟩
 calc
  ν (lE R γ A) ≤ ∑' x:γ '' A,ν {z | (z,x.val)∈R}:=by
   rw [he]
   exact measure_iUnion_le _
  _ ≤ ∑' x:γ '' A,m x:=ENNReal.tsum_le_tsum fun x=>aO x
  _≤d5 γ A m:=ENNReal.tsum_le_tsum_comp_of_surjective hf (fun x=> m x)
lemma acE (R:Set (Z × X)) (P:Set X) (γ:T->X) (A:Set T) (ν:Measure Z) (m:X->ℝ≥0∞) (aO: ∀ x,ν {z | (z,x)∈R}≤ m x) (hA:(γ '' A).Countable) :
 let ku {X:Type} (P:Set X) (m:X->ℝ≥0∞) (x:X):ℝ≥0∞:=
  if x∈P then 0 else m x
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 ν (lE {q | q∈R∧q.2∉P} γ A)≤d5 γ A (ku P m):=by
 intro ku lE d5
 apply axK _ γ A ν _ _ hA
 intro x
 by_cases hx:x∈P
 ·simp [ku,hx]
 ·simpa [ku,hx] using aO x
end J
section J
open scoped ENNReal Classical
variable {T X Z:Type}
lemma ap7 (R:Set (Z × X)) (γ:T->X) (A C:Set T) :
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 lE R γ (A∪C)=lE R γ A∪lE R γ C:=by
 intro lE
 ext z
 constructor
 ·rintro ⟨t,ht | ht,hr⟩
  ·exact Or.inl ⟨t,ht,hr⟩
  ·exact Or.inr ⟨t,ht,hr⟩
 ·rintro (⟨t,ht,hr⟩ | ⟨t,ht,hr⟩)
  ·exact ⟨t,Or.inl ht,hr⟩
  ·exact ⟨t,Or.inr ht,hr⟩
lemma Jx (γ:T->X) (m:X->ℝ≥0∞) {A C:Set T} (eK:Disjoint A C) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ (A∪C) m=d5 γ A m+d5 γ C m:=by
 intro d5
 have Bv (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):d5 γ A m = ∑' t,if t∈A then m (γ t) else 0:=Bv (γ:=γ) (A:=A) (m:=m)
 simp only [Bv]
 rw [← ENNReal.tsum_add]
 apply tsum_congr
 intro t
 by_cases ha:t∈A
 ·have hc:t∉C:=fun hc=>disjoint_left.mp eK ha hc
  simp [ha,hc]
 ·simp [ha]
end J
section J
open scoped ENNReal Classical
variable {T X Z:Type}
variable [MeasurableSpace Z]
set_option maxHeartbeats 480000 in
lemma bhZ {ι:Type} [Countable ι] (R:Set (Z × X)) (P:Set X) (γ:T->X) (A A₀:Set T) (C:ι->Set T) (ν:Measure Z) (m:X->ℝ≥0∞) (aO: ∀ x,ν {z | (z,x)∈R}≤ m x) (ay:A=A₀ ∪ ⋃ i,C i) (eK:Pairwise (Disjoint on C)) (aOe:Disjoint A₀ (⋃ i,C i)) (en:(γ '' A₀).Countable) :
 let ku {X:Type} (P:Set X) (m:X->ℝ≥0∞) (x:X):ℝ≥0∞:=
  if x∈P then 0 else m x
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 ∀ (hbound: ∀ i,ν (lE {q | q∈R∧q.2∉P} γ (C i)) ≤
   d5 γ (C i) (ku P m)),ν (lE {q | q∈R∧q.2∉P} γ A) ≤
   d5 γ A (ku P m):=by
 intro ku lE d5 hbound
 have Zy {ι:Type} (γ:T->X) (m:X->ℝ≥0∞) (A:ι->Set T) (hA:Pairwise (Disjoint on A)):d5 γ (⋃ i,A i) m = ∑' i,d5 γ (A i) m:=Zy (ι:=ι) (γ:=γ) (m:=m) (A:=A) (hA:=hA)
 have bh1 {ι:Type} (R:Set (Z × X)) (γ:T->X) (A:ι->Set T):lE R γ (⋃ i,A i) = ⋃ i,lE R γ (A i):=bh1 (ι:=ι) (R:=R) (γ:=γ) (A:=A)
 have ap7 (R:Set (Z × X)) (γ:T->X) (A C:Set T):lE R γ (A∪C)=lE R γ A∪lE R γ C:=ap7 (R:=R) (γ:=γ) (A:=A) (C:=C)
 have Jx (γ:T->X) (m:X->ℝ≥0∞) {A C:Set T} (eK:Disjoint A C):d5 γ (A∪C) m=d5 γ A m+d5 γ C m:=Jx (γ:=γ) (m:=m) (A:=A) (C:=C) (eK:=eK)
 rw [ay,ap7,Jx γ _ aOe,
  bh1,Zy γ _ C eK]
 exact (measure_union_le _ _).trans (add_le_add
  (acE R P γ A₀ ν m aO en)
  ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hbound)))
end J
section J
open scoped ENNReal Classical
variable {T X Z:Type}
variable [MeasurableSpace Z]
variable [MetricSpace X]
omit [MeasurableSpace Z] in
lemma Oo (B:Set X) (I:Set unitInterval) (R:Set (Z × X)) (P:Set X) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let jD {X:Type} {Y:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) (R:Set (Y × X))
   (P:Set X):Set (b5 X × Y):=
  {q | ∃ t∈ej B q.1,t∈I∧(q.2,q.1.1 t)∈R∧q.1.1 t∉P}
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 ∀ (Γ:b5 X),{z | (Γ,z)∈jD B I R P} =
   lE {q | q∈R∧q.2∉P} Γ.1 (ej B Γ∩I):=by
 intro y1 g2 bC c7 dO b5 Oq ej jD lE Γ
 ext z
 constructor
 ·rintro ⟨t,ht,hi,hr,hp⟩
  exact ⟨t,⟨ht,hi⟩,hr,hp⟩
 ·rintro ⟨t,⟨ht,hi⟩,hr,hp⟩
  exact ⟨t,ht,hi,hr,hp⟩
end J
section J
open scoped Classical
lemma y3 (N: ∀ n:ℕ,(Fin (n+1)->ℕ)->Set (Fin (n+1)->UnitAddCircle)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let aiX (n:ℕ) (l:Fin (n+1)->ℕ)
   (p:(Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval):bC:=
  Sum.inr ⟨n,l,p⟩
 let l0 (N: ∀ n:ℕ,(Fin (n+1)->ℕ)->Set (Fin (n+1)->UnitAddCircle)) :
   Set bC:=
  ⋃ n,⋃ l,aiX n l '' (N n l ×ˢ (univ:Set (unitInterval × unitInterval)))
 ∀ (q:g2),(Sum.inr q:bC)∈l0 N ↔ q.2.2.1∈N q.1 q.2.1:=by
 intro y1 g2 bC aiX l0 q
 constructor
 ·intro h
  obtain ⟨n,hn⟩:=mem_iUnion.mp h
  obtain ⟨l,p,hp,he⟩:=mem_iUnion.mp hn
  have hq:(⟨n,l,p⟩:g2)=q:=Sum.inr.inj he
  cases hq
  exact hp.1
 ·intro h
  exact mem_iUnion.mpr ⟨q.1,mem_iUnion.mpr ⟨q.2.1,q.2.2,⟨h,mem_univ _⟩,rfl⟩⟩
end J
section J
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma bg4 (μ:Measure unitInterval) [NullSingletonClass μ] (f:unitInterval->unitInterval) (hf:Monotone f) (n:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∑ i:Fin (2 ^ n),μ.restrict (Icc (f (bU n i)) (f (bG n i))) =
   μ.restrict (Icc (f ⊥) (f ⊤)):=by
 intro pV zz bU bG
 have f6: ∀ (n:ℕ) (i:Fin (2 ^ n)),bU n i≤bG n i:=@f6
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 let vl (n i:ℕ):unitInterval:=
  zz n ⟨min i (2 ^ n),Nat.lt_succ_of_le (min_le_right _ _)⟩
 have vk: ∀ (n:ℕ) (i:Fin (2 ^ n)),bU (n+1) (ig n i)=bU n i:=@vk
 have vm: ∀ (n:ℕ) (i:Fin (2 ^ n)),bG (n+1) (j6 n i)=bG n i:=@vm
 have rE: ∀ (n:ℕ) (i:Fin (2 ^ n)),bG (n+1) (ig n i)=bU (n+1) (j6 n i):=@rE
 have ON: ∀ {M:Type} [AddCommMonoid M] (n:ℕ) (f:Fin (2 ^ (n+1))->M),∑ j,f j = ∑ i,(f (ig n i)+f (j6 n i)):=@ON
 have KR: ∀ (n:ℕ),vl n 0 = ⊥:=@KR
 have KO: ∀ (n:ℕ),vl n (2 ^ n) = ⊤:=@KO
 have KP: ∀ (n:ℕ) (i:Fin (2 ^ n)),vl n i=bU n i:=@KP
 have KQ: ∀ (n:ℕ) (i:Fin (2 ^ n)),vl n (i.val+1)=bG n i:=@KQ
 induction n with
 | zero =>
  change (∑ i:Fin 1,μ.restrict (Icc (f (bU 0 i)) (f (bG 0 i))))=_
  rw [Fin.sum_univ_one]
  have hl:bU 0 0 = ⊥:=(KP 0 0).symm.trans (KR 0)
  have hr:bG 0 0 = ⊤:=(KQ 0 0).symm.trans (KO 0)
  rw [hl,hr]
 | succ n ih =>
  rw [ON]
  convert (postTransparency:=.instances) ih using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← rE,← aoD μ (hf (f6 _ _))]
  ·rw [vk,vm]
  ·rw [rE]
   exact hf (f6 _ _)
lemma apG (μ:Measure unitInterval) [NullSingletonClass μ] (f:unitInterval->unitInterval) (hf:Monotone f) (n:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∑ i:Fin (2 ^ n),μ (Icc (f (bU n i)) (f (bG n i))) =
   μ (Icc (f ⊥) (f ⊤)):=by
 intro pV zz bU bG
 have h:=congrArg (fun ν:Measure unitInterval=>ν univ) (bg4 μ f hf n)
 simpa only [Measure.coe_finsetSum,Finset.sum_apply,Measure.restrict_apply_univ] using h
end J
section J
open scoped ENNReal Classical
lemma aai {a b:unitInterval} (hab:a<b) (c d t:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 bs a b (es c d t) =
   es (bs a b c) (bs a b d) (bs a b t):=by
 intro bs es
 change bs a b (max c (min d t)) =
  max (bs a b c) (min (bs a b d) (bs a b t))
 rw [(gP hab).monotone.map_max,
  (gP hab).monotone.map_min]
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X}
lemma Bc {a b:unitInterval} (hab:a<b) (γ:C(unitInterval,X)) {c d:unitInterval} :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let fo {X:Type} [MetricSpace X] (a b:unitInterval) (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp (bs a b)
 ∀ (hγ:fo a b γ∈dA U c d),γ∈dA U (bs a b c) (bs a b d):=by
 intro bs dA fo hγ
 intro t ht
 have he:=(bs a b).continuous.image_Icc_of_strictMono
  (gP hab) (a:=c) (b:=d)
 rw [← he] at ht
 obtain ⟨s,hs,rfl⟩:=ht
 exact hγ hs
set_option maxHeartbeats 480000 in
lemma amS (e:G ≃ₜ U) {a b:unitInterval} (hab:a<b) (γ:C(unitInterval,X)) {c d:unitInterval} (hcd:c≤d) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let fo {X:Type} [MetricSpace X] (a b:unitInterval) (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp (bs a b)
 ∀ (hγ:fo a b γ∈dA U c d),cZ e hcd ⟨fo a b γ,hγ⟩ =
   (cZ e ((gP hab).monotone hcd)
    ⟨γ,Bc hab γ hγ⟩).comp (bs a b):=by
 intro bs es dA cZ fo hγ
 apply ContinuousMap.ext
 intro t
 change (e.symm ⟨γ (bs a b (es c d t)),_⟩).val =
  (e.symm ⟨γ (es (bs a b c) (bs a b d)
   (bs a b t)),_⟩).val
 apply congrArg Subtype.val
 apply congrArg e.symm
 apply Subtype.ext
 exact congrArg γ (aai hab c d t)
end J
lemma Ws {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) {a b:unitInterval} (hab:a<b) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let fo {X:Type} [MetricSpace X] (a b:unitInterval) (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp (bs a b)
 let Wr {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (a b:unitInterval) :
   Path (γ a) (γ b):={
  toContinuousMap:=fo a b γ
  source':=by
   have h0:(0:unitInterval) = ⊥:=Subtype.ext rfl
   change γ (bs a b 0)=γ a
   rw [h0,l3]
  target':=by
   have h1:(1:unitInterval) = ⊤:=Subtype.ext rfl
   change γ (bs a b 1)=γ b
   rw [h1,kC]}
 range (Wr γ a b)=γ '' Icc a b:=by
 intro bs fo Wr
 change range (γ∘bs a b)=_
 rw [range_comp,I7 hab]
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma a0j {H:Set X} (hH:IsClosed H) (n:ℕ) (r:ℝ) :
 let YX {X:Type} [MetricSpace X] (H:Set X) (n:ℕ) (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,
   (∀ i j,i≠j->r≤dist (γ (t i)) (γ (t j))) ∧ ∀ i,γ (t i)∈H}
 IsClosed (YX H n r):=by
 intro YX
 let E:Set (C(unitInterval,X) × (Fin n->unitInterval)):=
  {p | (∀ i j,i≠j->r≤dist (p.1 (p.2 i)) (p.1 (p.2 j))) ∧
   ∀ i,p.1 (p.2 i)∈H}
 have he (i:Fin n):Continuous (fun p:C(unitInterval,X) × (Fin n->unitInterval) =>
   p.1 (p.2 i)):=continuous_eval.comp
  (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
 have hE:IsClosed E:=by
  have aK:IsClosed {p:C(unitInterval,X) × (Fin n->unitInterval) |
    ∀ i j,i≠j->r≤dist (p.1 (p.2 i)) (p.1 (p.2 j))}:=by
   simp only [ofPred_forall]
   exact isClosed_iInter fun i=> isClosed_iInter fun j=> isClosed_iInter fun _ =>
    isClosed_le continuous_const ((he i).dist (he j))
  have bw:IsClosed {p:C(unitInterval,X) × (Fin n->unitInterval) |
    ∀ i,p.1 (p.2 i)∈H}:=by
   simp only [ofPred_forall]
   exact isClosed_iInter fun i=>hH.preimage (he i)
  exact aK.inter bw
 have hp:Prod.fst '' E=YX H n r:=by
  ext γ
  constructor
  ·rintro ⟨⟨_,t⟩,ht,rfl⟩
   exact ⟨t,ht⟩
  ·rintro ⟨t,ht⟩
   exact ⟨(γ,t),ht,rfl⟩
 rw [← hp]
 exact isClosedMap_fst_of_compactSpace E hE
lemma aYf (H:Set X) (n:ℕ) :
 let tk {X:Type} [MetricSpace X] (H:Set X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,Injective (γ∘t) ∧ ∀ i,γ (t i)∈H}
 let YX {X:Type} [MetricSpace X] (H:Set X) (n:ℕ) (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,
   (∀ i j,i≠j->r≤dist (γ (t i)) (γ (t j))) ∧ ∀ i,γ (t i)∈H}
 tk H n = ⋃ m:ℕ,YX H n (1/((m:ℝ)+1)):=by
 intro tk YX
 ext γ
 constructor
 ·rintro ⟨t,ht,hH⟩
  obtain ⟨m,hm⟩:=Cp (γ∘t) ht
  exact mem_iUnion.mpr ⟨m,t,hm,hH⟩
 ·intro h
  obtain ⟨m,t,ht,hH⟩:=mem_iUnion.mp h
  refine ⟨t,?_,hH⟩
  intro i j he
  by_contra hij
  have hd:=ht i j hij
  change γ (t i)=γ (t j) at he
  rw [he,dist_self] at hd
  have:(0:ℝ)<1/((m:ℝ)+1):=by positivity
  linarith
set_option maxHeartbeats 480000 in
lemma Bb (H:Set X) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let tk {X:Type} [MetricSpace X] (H:Set X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,Injective (γ∘t) ∧ ∀ i,γ (t i)∈H}
 aX H γ = ⨆ n:ℕ,
   if γ∈tk H n then (n:ℝ≥0∞) else 0:=by
 intro aX tk
 apply le_antisymm
 ·unfold aX;rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let E:=F.filter (fun x=>x∈range γ∩H)
  let e:Fin (Fintype.card E) ≃ E:=(Fintype.equivFin E).symm
  have hE (i:Fin (Fintype.card E)):(e i).val∈range γ∩H:=
   (Finset.mem_filter.mp (e i).property).2
  choose t ht using fun i=>(hE i).1
  have he:γ∈tk H (Fintype.card E):=by
   refine ⟨t,?_,fun i=>(ht i).symm ▸ (hE i).2⟩
   intro i j hij
   apply e.injective
   apply Subtype.ext
   exact (ht i).symm.trans (hij.trans (ht j))
  have hn:(Fintype.card E:ℝ≥0∞) ≤ ⨆ n:ℕ,
    if γ∈tk H n then (n:ℝ≥0∞) else 0:=by
   exact (if_pos he).symm.le.trans (le_iSup
    (fun n:ℕ=> if γ∈tk H n then (n:ℝ≥0∞) else 0) _)
  simpa only [Finset.sum_boole,Fintype.card_coe] using hn
 ·apply iSup_le
  intro n
  split
  ·rename_i hn
   obtain ⟨t,ht,hH⟩:=hn
   have hm (i:Fin n):γ (t i)∈range γ∩H:=⟨mem_range_self _,hH i⟩
   calc
    (n:ℝ≥0∞) = ∑' i:Fin n,
      if γ (t i)∈range γ∩H then (1:ℝ≥0∞) else 0:=by
     simp only [hm,ite_true,tsum_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    _≤aX H γ:=ENNReal.tsum_comp_le_tsum_of_injective ht
     (fun x=> if x∈range γ∩H then (1:ℝ≥0∞) else 0)
  ·exact bot_le
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma ts {H:Set X} (hH:IsClosed H) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 Measurable (aX H):=by
 intro aX
 let tk {X:Type} [MetricSpace X] (H:Set X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,Injective (γ∘t) ∧ ∀ i,γ (t i)∈H}
 let YX {X:Type} [MetricSpace X] (H:Set X) (n:ℕ) (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,
   (∀ i j,i≠j->r≤dist (γ (t i)) (γ (t j))) ∧ ∀ i,γ (t i)∈H}
 have aYf (H:Set X) (n:ℕ):tk H n = ⋃ m:ℕ,YX H n (1/((m:ℝ)+1)):=aYf (H:=H) (n:=n)
 have Bb (H:Set X) (γ:C(unitInterval,X)):aX H γ = ⨆ n:ℕ,if γ∈tk H n then (n:ℝ≥0∞) else 0:=Bb (H:=H) (γ:=γ)
 change Measurable (fun γ=>aX H γ)
 simp_rw [Bb]
 apply Measurable.iSup
 intro n
 apply measurable_const.piecewise _ measurable_const
 rw [aYf]
 exact MeasurableSet.iUnion fun m =>
  (a0j hH n (1/((m:ℝ)+1))).measurableSet
end J
section J
open scoped ENNReal NNReal Classical
lemma atn (A:Set ℂ) :
  (∑' z:ℂ,if z∈A then (1:ℝ≥0∞) else 0)≤(μH[0]:Measure ℂ) A:=by
 classical
 rw [ENNReal.tsum_eq_iSup_sum]
 apply iSup_le
 intro F
 let E:=F.filter (fun z=>z∈A)
 calc
  (∑ z∈F,if z∈A then (1:ℝ≥0∞) else 0) =
    ∑ z∈E,(μH[0]:Measure ℂ) {z}:=by
   simp only [E,Finset.sum_filter,Measure.hausdorffMeasure_zero_singleton]
  _=(μH[0]:Measure ℂ) E:=sum_measure_singleton
  _≤(μH[0]:Measure ℂ) A:=measure_mono (fun z hz=>(Finset.mem_filter.mp hz).2)
end J
section J
variable {X:Type} [MetricSpace X]
lemma a0c (r:ℝ) :
 let N2 {X:Type} [MetricSpace X] (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ s t:unitInterval,r≤dist s t∧γ s=γ t}
 IsClosed (N2 (X:=X) r):=by
 intro N2
 let K:Set (C(unitInterval,X) × (unitInterval × unitInterval)):=
  {p | r≤dist p.2.1 p.2.2∧p.1 p.2.1=p.1 p.2.2}
 have hK:IsClosed K:=
  (isClosed_le continuous_const
   ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))).inter
   (isClosed_eq
    (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
 have he:Prod.fst '' K=N2 (X:=X) r:=by
  ext γ
  constructor
  ·rintro ⟨⟨δ,s,t⟩,h,rfl⟩
   exact ⟨s,t,h⟩
  ·rintro ⟨s,t,h⟩
   exact ⟨(γ,s,t),h,rfl⟩
 rw [← he]
 exact isClosedMap_fst_of_compactSpace K hK
lemma aYx (γ:C(unitInterval,X)) :
 let N2 {X:Type} [MetricSpace X] (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ s t:unitInterval,r≤dist s t∧γ s=γ t}
 Injective γ ↔ ∀ n:ℕ,γ∉N2 (1/((n:ℝ)+1)):=by
 intro N2
 constructor
 ·intro h n ⟨s,t,hst,he⟩
  rw [h he,dist_self] at hst
  have hp:(0:ℝ)<1/((n:ℝ)+1):=by positivity
  exact hp.not_ge hst
 ·intro h s t he
  by_contra hn
  have hd:0<dist s t:=dist_pos.mpr hn
  obtain ⟨n,hn⟩:=(tendsto_one_div_add_atTop_nhds_zero_nat.eventually
   (gt_mem_nhds hd)).exists
  exact h n ⟨s,t,hn.le,he⟩
end J
section J
variable {X:Type} [MetricSpace X]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma ak2 :
 MeasurableSet {γ:C(unitInterval,X) | Injective γ}:=by
 let N2 {X:Type} [MetricSpace X] (r:ℝ):Set C(unitInterval,X):=
  {γ | ∃ s t:unitInterval,r≤dist s t∧γ s=γ t}
 have he:{γ:C(unitInterval,X) | Injective γ} =
   ⋂ n:ℕ,(N2 (1/((n:ℝ)+1)))ᶜ:=by
  ext γ
  simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff,
   aYx,N2]
 rw [he]
 exact MeasurableSet.iInter fun n=>(a0c _).measurableSet.compl
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma a0b :
 IsClosed {p:C(unitInterval,X) × C(unitInterval,X) | range p.2⊆range p.1}:=by
 let qf {X:Type} [MetricSpace X]:Set (C(unitInterval,X) × X):=
  {p | ∃ t:unitInterval,p.1 t=p.2}
 have he:{p:C(unitInterval,X) × C(unitInterval,X) | range p.2⊆range p.1} =
   ⋂ t:unitInterval,{p | (p.1,p.2 t)∈qf}:=by
  ext p
  simp only [mem_ofPred_eq,mem_iInter,range_subset_iff,qf,mem_range]
 rw [he]
 exact isClosed_iInter fun t=>AW.preimage
  (continuous_fst.prodMk ((continuous_eval_const t).comp continuous_snd))
end J
section J
variable {X:Type} [TopologicalSpace X]
lemma afd (γ:C(unitInterval,X)) (V:Set X) {t:unitInterval} (ht:γ t∉V) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 dB γ V≤t:=by
 intro dB
 exact sInf_le ht
lemma DO (γ:C(unitInterval,X)) (V:Set X) {t:unitInterval} :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 ∀ (ht:t<dB γ V),γ t∈V:=by
 intro dB ht
 by_contra hn
 exact ht.not_ge (afd γ V hn)
lemma FE (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) (bg:γ ⊤ ∉ V) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 γ (dB γ V)∉V:=by
 intro dB
 exact (hV.isClosed_compl.preimage γ.continuous).isCompact.sInf_mem ⟨⊤,bg⟩
lemma Lh (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) (bc:γ ⊥ ∈ V) (bg:γ ⊤ ∉ V) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 ⊥ < dB γ V:=by
 intro dB
 apply bot_lt_iff_ne_bot.mpr
 intro he
 exact FE γ hV bg (show γ (dB γ V)∈V by rw [he];exact bc)
lemma sM (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) (bc:γ ⊥ ∈ V) (bg:γ ⊤ ∉ V) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 γ (dB γ V)∈frontier V:=by
 intro dB
 have a0:=Lh γ hV bc bg
 have hcl:dB γ V∈closure (Iio (dB γ V)):=by
  rw [closure_Iio' ⟨⊥,a0⟩]
  exact (le_rfl:dB γ V≤dB γ V)
 have bn:MapsTo γ (Iio (dB γ V)) V:=fun _ ht=>DO γ V ht
 rw [frontier,hV.interior_eq]
 exact ⟨bn.closure γ.continuous hcl,FE γ hV bg⟩
lemma Lg (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) (bc:γ ⊥ ∈ V) (bg:γ ⊤ ∉ V) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 MapsTo γ (Iic (dB γ V)) (closure V):=by
 intro dB
 intro t ht
 change t≤dB γ V at ht
 rcases ht.eq_or_lt with rfl | hlt
 ·exact frontier_subset_closure (sM γ hV bc bg)
 ·exact subset_closure (DO γ V hlt)
lemma afe (γ:C(unitInterval,X)) {V W:Set X} (hW:IsOpen W) (hVW:V⊆W) (bg:γ ⊤ ∉ W) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 dB γ V≤dB γ W:=by
 intro dB
 apply afd
 exact fun h=>FE γ hW bg (hVW h)
lemma aff (γ:C(unitInterval,X)) {V W:Set X} (hV:IsOpen V) (hW:IsOpen W) (hVW:closure V⊆W) (bc:γ ⊥ ∈ V) (bg:γ ⊤ ∉ W) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 dB γ V<dB γ W:=by
 intro dB
 have aq:V⊆W:=subset_closure.trans hVW
 have aUc:γ ⊤ ∉ V:=fun h=>bg (aq h)
 apply lt_of_le_of_ne (afe γ hW aq bg)
 intro he
 have hv:=hVW (frontier_subset_closure (sM γ hV bc aUc))
 rw [he] at hv
 exact FE γ hW bg hv
end J
section J
variable {X:Type} [MetricSpace X]
lemma se (γ:C(unitInterval,X)) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 fH γ ⊥ = γ ⊤:=by
 intro fH
 apply congrArg γ
 apply Subtype.ext
 change (1:ℝ) - 0=1
 norm_num
lemma sb (γ:C(unitInterval,X)) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 fH γ ⊤ = γ ⊥:=by
 intro fH
 apply congrArg γ
 apply Subtype.ext
 change (1:ℝ) - 1=0
 norm_num
lemma tl (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) (bc:γ ⊥ ∉ V) (bg:γ ⊤ ∈ V) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 γ (ct γ V)∈frontier V:=by
 intro fH dB ct
 exact sM (fH γ) hV
  ((se γ).symm ▸ bg) ((sb γ).symm ▸ bc)
lemma WL (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) (bc:γ ⊥ ∉ V) (bg:γ ⊤ ∈ V) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 MapsTo γ (Ici (ct γ V)) (closure V):=by
 intro fH dB ct
 intro t ht
 have hle:unitInterval.symm t≤dB (fH γ) V:=
  unitInterval.symm_le_comm.mpr ht
 have hm:=Lg (fH γ) hV
  ((se γ).symm ▸ bg) ((sb γ).symm ▸ bc) hle
 change γ (unitInterval.symm (unitInterval.symm t))∈closure V at hm
 simpa only [unitInterval.symm_symm] using hm
lemma a1u (γ:C(unitInterval,X)) {V W:Set X} (hV:IsOpen V) (hW:IsOpen W) (hVW:closure V⊆W) (bc:γ ⊥ ∉ W) (bg:γ ⊤ ∈ V) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 ct γ W<ct γ V:=by
 intro fH dB ct
 exact unitInterval.symm_lt_symm.mpr
  (aff (fH γ) hV hW hVW
   ((se γ).symm ▸ bg) ((sb γ).symm ▸ bc))
lemma aH8 (γ:C(unitInterval,X)) {V W:Set X} (hV:IsOpen V) (hW:IsOpen W) (eK:Disjoint (closure V) (closure W)) (bc:γ ⊥ ∈ V) (bg:γ ⊤ ∈ W) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 dB γ V<ct γ W:=by
 intro fH dB ct
 have q8:γ ⊥ ∉ W:=by
  intro h
  exact disjoint_left.mp eK (subset_closure bc) (subset_closure h)
 have qX:γ ⊤ ∉ V:=by
  intro h
  exact disjoint_left.mp eK (subset_closure h) (subset_closure bg)
 by_contra hn
 exact disjoint_left.mp eK
  (frontier_subset_closure (sM γ hV bc qX))
  (WL γ hW q8 bg (le_of_not_gt hn))
lemma aH9 (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) (hex: ∃ t,γ t∉V) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 γ (dB γ V)∉V:=by
 intro dB
 exact (hV.isClosed_compl.preimage γ.continuous).isCompact.sInf_mem hex
lemma a3i (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) {t:unitInterval} (ht:t < ⊤) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 t<dB γ V ↔ MapsTo γ (Iic t) V:=by
 intro dB
 constructor
 ·intro h s hs
  exact DO γ V (hs.trans_lt h)
 ·intro h
  by_contra hn
  have hle:dB γ V≤t:=le_of_not_gt hn
  by_cases hex: ∃ s,γ s∉V
  ·exact aH9 γ hV hex (h hle)
  ·have he:{s | γ s∉V} = ∅:=not_nonempty_iff_eq_empty.mp hex
   have oy:dB γ V = ⊤:=by unfold dB;rw [he,sInf_empty]
   exact ht.not_ge (oy ▸ hle)
end J
section J
variable {X:Type} [MetricSpace X]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma a4L (V:Set X) (hV:IsOpen V) :
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 Measurable (fun γ:C(unitInterval,X)=>dB γ V):=by
 intro dB
 apply measurable_of_Ioi
 intro t
 by_cases ht:t = ⊤
 ·subst t
  simp
 ·have he:(fun γ:C(unitInterval,X)=>dB γ V) ⁻¹' Ioi t =
    {γ:C(unitInterval,X) | MapsTo γ (Iic t) V}:=by
   ext γ
   exact a3i γ hV (lt_top_iff_ne_top.mpr ht)
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isClosed_Iic.isCompact hV).measurableSet
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma axi :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 Continuous (fH (X:=X)):=by
 intro fH
 exact ContinuousMap.continuous_precomp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
lemma ali (V:Set X) (hV:IsOpen V) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 Measurable (fun γ:C(unitInterval,X)=>ct γ V):=by
 intro fH dB ct
 exact unitInterval.continuous_symm.measurable.comp
  ((a4L V hV).comp axi.measurable)
lemma Iy (V:Set X) (hV:IsOpen V) [MeasurableSpace X] [BorelSpace X] :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 Measurable (fun γ:C(unitInterval,X)=>γ (ct γ V)):=by
 intro fH dB ct
 exact continuous_eval.measurable.comp (measurable_id.prodMk (ali V hV))
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma a5u (γ:C(unitInterval,X)) (V:Set X) {t:unitInterval} :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 ∀ (ht:ct γ V<t),γ t∈V:=by
 intro fH dB ct ht
 have hlt:unitInterval.symm t<dB (fH γ) V:=
  unitInterval.symm_lt_comm.mpr ht
 have hm:=DO (fH γ) V hlt
 simpa only [fH,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
  unitInterval.symm_symm] using hm
end J
section J
variable {X:Type} [MetricSpace X]
lemma axl :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let u3 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (a:unitInterval):C(unitInterval,X):=
  γ.comp (bs a ⊤)
 Continuous (fun p:C(unitInterval,X) × unitInterval=>u3 p.1 p.2):=by
 intro bs u3
 have ht:Continuous (fun p:unitInterval × unitInterval=>bs p.1 ⊤ p.2):=by
  apply Continuous.subtype_mk
  change Continuous (fun p:unitInterval × unitInterval =>
   (1 - (p.2:ℝ))*(p.1:ℝ)+(p.2:ℝ)*1)
  fun_prop
 apply ContinuousMap.continuous_of_continuous_uncurry
 exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
  (ht.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
end J
section J
variable {X:Type} [MetricSpace X]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma a4P (V:Set X) (hV:IsOpen V) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let u3 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (a:unitInterval):C(unitInterval,X):=
  γ.comp (bs a ⊤)
 Measurable (fun γ:C(unitInterval,X)=>u3 γ (ct γ V)):=by
 intro bs fH dB ct u3
 exact axl.measurable.comp (measurable_id.prodMk (ali V hV))
end J
section J
variable {X:Type} [MetricSpace X]
variable [SecondCountableTopology X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma a4B :
 let Ej {X:Type} [MetricSpace X]:Set (C(unitInterval,X) × C(unitInterval,X)):=
  {p | Injective p.2∧p.2 ⊥ = p.1 ⊥ ∧ p.2 ⊤ = p.1 ⊤ ∧ range p.2⊆range p.1}
 MeasurableSet (Ej (X:=X)):=by
 intro Ej
 have hs:IsClosed {p:C(unitInterval,X) × C(unitInterval,X) | p.2 ⊥ = p.1 ⊥}:=
  isClosed_eq ((continuous_eval_const ⊥).comp continuous_snd)
   ((continuous_eval_const ⊥).comp continuous_fst)
 have ht:IsClosed {p:C(unitInterval,X) × C(unitInterval,X) | p.2 ⊤ = p.1 ⊤}:=
  isClosed_eq ((continuous_eval_const ⊤).comp continuous_snd)
   ((continuous_eval_const ⊤).comp continuous_fst)
 exact (ak2.preimage measurable_snd).inter
  (hs.measurableSet.inter (ht.measurableSet.inter a0b.measurableSet))
end J
lemma a24:LocallyConnectedSpace unitInterval:=by
 apply locallyConnectedSpace_iff_connected_subsets.mpr
 intro x U hU
 obtain ⟨r,hr,aq⟩:=Metric.mem_nhds_iff.mp hU
 refine ⟨Metric.ball x r,Metric.ball_mem_nhds x hr,?_,aq⟩
 apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
 have he:Subtype.val '' Metric.ball x r =
   Icc (0:ℝ) 1∩Metric.ball x.val r:=by
  ext y
  constructor
  ·rintro ⟨z,hz,rfl⟩
   exact ⟨z.property,hz⟩
  ·rintro ⟨hy,hd⟩
   exact ⟨⟨y,hy⟩,hd,rfl⟩
 rw [he]
 exact (convex_Icc (0:ℝ) 1 |>.inter (convex_ball x.val r)).isPreconnected
set_option maxHeartbeats 480000 in
lemma aFw :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let eV (X:Type) [TopologicalSpace X]:Prop:=
  ∀ U:Set X,IsOpen U->IsConnected U →
   ∀ x∈U,∀ y∈U,x≠y →
    ∃ γ:Path x y,Function.Injective γ∧Set.range γ⊆U
 ∀ (cA: ∀ C:Set Sphere,IsCompact C->LocallyConnectedSpace C →
   eV C) (γ:C(unitInterval,Sphere)) (hne:γ ⊥ ≠ γ ⊤),∃ α:C(unitInterval,Sphere),Injective α∧α ⊥ = γ ⊥ ∧ α ⊤ = γ ⊤ ∧
   range α⊆range γ:=by
 intro gMet
 intro eV cA γ hne
 let f:unitInterval->range γ:=fun t=>⟨γ t,mem_range_self t⟩
 have hf:Continuous f:=γ.continuous.subtype_mk _
 have ar:Surjective f:=by
  rintro ⟨x,t,rfl⟩
  exact ⟨t,rfl⟩
 let:LocallyConnectedSpace unitInterval:=a24
 let:LocallyConnectedSpace (range γ):=
  (Topology.IsQuotientMap.of_surjective_continuous ar hf).isCoinducing.locallyConnectedSpace
 have hc:IsCompact (range γ):=isCompact_range γ.continuous
 let:ConnectedSpace (range γ):=Subtype.connectedSpace (isConnected_range γ.continuous)
 have a1:IsConnected (univ:Set (range γ)):=
  isConnected_univ
 have Ao:f ⊥ ≠ f ⊤:=fun h=>hne (congrArg Subtype.val h)
 obtain ⟨a,ha,_⟩:=cA (range γ) hc inferInstance univ isOpen_univ a1
  (f ⊥) (by trivial) (f ⊤) (by trivial) Ao
 refine ⟨⟨fun t=>(a t).val,continuous_subtype_val.comp a.continuous⟩,
  Subtype.val_injective.comp ha,congrArg Subtype.val a.source,
  congrArg Subtype.val a.target,?_⟩
 rintro _ ⟨t,rfl⟩
 exact (a t).property
section J
variable {X:Type} [MetricSpace X]
lemma M7 (γ:C(unitInterval,X)) (V:Set X) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 IsCompact (ld γ V):=by
 intro fH dB ct ld
 exact isClosed_Ici.isCompact.image γ.continuous
lemma ajH (γ:C(unitInterval,X)) (V:Set X) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 IsConnected (ld γ V):=by
 intro fH dB ct ld
 exact (isConnected_Ici (a:=ct γ V)).image γ γ.continuous.continuousOn
lemma a1t (γ:C(unitInterval,X)) (V:Set X) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 γ (ct γ V)∈ld γ V:=by
 intro fH dB ct ld
 exact ⟨_,mem_Ici.mpr le_rfl,rfl⟩
lemma adl (γ:C(unitInterval,X)) (V:Set X) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 γ ⊤ ∈ ld γ V:=by
 intro fH dB ct ld
 exact ⟨_,mem_Ici.mpr le_top,rfl⟩
lemma aj4 (γ:C(unitInterval,X)) {V:Set X} (hV:IsOpen V) (bc:γ ⊥ ∉ V) (bg:γ ⊤ ∈ V) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 ld γ V⊆closure V:=by
 intro fH dB ct ld
 rintro x ⟨t,ht,rfl⟩
 exact WL γ hV bc bg ht
lemma Ni (γ:C(unitInterval,X)) (V:Set X) {x:X} :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 ∀ (hx:x∈ld γ V) (hxV:x∉V),x=γ (ct γ V):=by
 intro fH dB ct ld hx hxV
 obtain ⟨t,ht,rfl⟩:=hx
 have he:t=ct γ V:=by
  apply le_antisymm _ ht
  by_contra hn
  exact hxV (a5u γ V (lt_of_not_ge hn))
 rw [he]
lemma ajI (γ δ:C(unitInterval,X)) (V:Set X) (bg:γ ⊤ = δ ⊤) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 IsConnected (ld γ V∪ld δ V):=by
 intro fH dB ct ld
 apply IsConnected.union
 ·exact ⟨γ ⊤,adl γ V,bg.symm ▸ adl δ V⟩
 ·exact ajH γ V
 ·exact ajH δ V
end J
section J
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
set_option maxHeartbeats 480000 in
lemma aDv :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let eV (X:Type) [TopologicalSpace X]:Prop:=
  ∀ U:Set X,IsOpen U->IsConnected U →
   ∀ x∈U,∀ y∈U,x≠y →
    ∃ γ:Path x y,Function.Injective γ∧Set.range γ⊆U
 let n4 [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]:Prop:=
  ∀ (μ:ProbabilityMeasure C(unitInterval,Sphere))
   (R:Set (C(unitInterval,Sphere) × C(unitInterval,Sphere))),
   MeasurableSet R->(∀ γ,∃ α,(γ,α)∈R) →
   ∃ f:C(unitInterval,Sphere)->C(unitInterval,Sphere),
    NullMeasurable f (μ:Measure C(unitInterval,Sphere)) ∧ ∀ γ,(γ,f γ)∈R
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let u3 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (a:unitInterval):C(unitInterval,X):=
  γ.comp (bs a ⊤)
 let Ej {X:Type} [MetricSpace X]:Set (C(unitInterval,X) × C(unitInterval,X)):=
  {p | Injective p.2∧p.2 ⊥ = p.1 ⊥ ∧ p.2 ⊤ = p.1 ⊤ ∧ range p.2⊆range p.1}
 ∀ (h7:n4) (cA: ∀ C:Set Sphere,IsCompact C->LocallyConnectedSpace C →
   eV C) (μ:ProbabilityMeasure C(unitInterval,Sphere)) (V:Set Sphere) (hV:IsOpen V),∃ f:C(unitInterval,Sphere)->C(unitInterval,Sphere),AEMeasurable f (μ:Measure _) ∧
   ∀ γ,γ ⊥ ∉ V->γ ⊤ ∈ V →
    (u3 γ (ct γ V),f γ)∈Ej:=by
 intro gMet gBorel gBor
 intro bs eV n4 fH dB ct u3 Ej h7 cA μ V hV
 have l3: ∀ (a b:unitInterval),bs a b ⊥ = a:=@l3
 have kC: ∀ (a b:unitInterval),bs a b ⊤ = b:=@kC
 have aFw: ∀ (cA: ∀ C:Set Sphere,IsCompact C->LocallyConnectedSpace C->eV C) (γ:C(unitInterval,Sphere)) (hne:γ ⊥ ≠ γ ⊤),∃ α:C(unitInterval,Sphere),Injective α∧α ⊥ = γ ⊥ ∧ α ⊤ = γ ⊤ ∧ range α⊆range γ:=@aFw
 let δ (γ:C(unitInterval,Sphere)):=u3 γ (ct γ V)
 have hδ:Measurable δ:=a4P V hV
 let R:Set (C(unitInterval,Sphere) × C(unitInterval,Sphere)):=
  {p | (δ p.1) ⊥ = (δ p.1) ⊤}∪{p | (δ p.1,p.2)∈Ej}
 have hR:MeasurableSet R:=by
  apply MeasurableSet.union
  ·exact measurableSet_eq_fun
    ((continuous_eval_const ⊥).measurable.comp (hδ.comp measurable_fst))
    ((continuous_eval_const ⊤).measurable.comp (hδ.comp measurable_fst))
  ·exact a4B.preimage
    ((hδ.comp measurable_fst).prodMk measurable_snd)
 have vK (γ:C(unitInterval,Sphere)): ∃ α,(γ,α)∈R:=by
  by_cases he:δ γ ⊥ = δ γ ⊤
  ·exact ⟨γ,Or.inl he⟩
  ·obtain ⟨α,ha,h0,h1,hr⟩:=aFw cA (δ γ) he
   exact ⟨α,Or.inr ⟨ha,h0,h1,hr⟩⟩
 obtain ⟨f,hfm,hf⟩:=h7 μ R hR vK
 refine ⟨f,hfm.aemeasurable,?_⟩
 intro γ bc bg
 rcases hf γ with he | he
 ·have a5:=tl γ hV bc bg
  change δ γ ⊥ = δ γ ⊤ at he
  have he':γ (ct γ V)=γ ⊤:=by
   simpa only [δ,u3,ContinuousMap.comp_apply,
    l3,kC] using he
  exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV)
   (he' ▸ a5) bg).elim
 ·exact he
omit [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)] in
set_option maxHeartbeats 480000 in
lemma OV :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {f:C(unitInterval,Sphere)->C(unitInterval,Sphere)} {V:Set Sphere} (hV:IsOpen V),
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let u3 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (a:unitInterval):C(unitInterval,X):=
  γ.comp (bs a ⊤)
 let Ej {X:Type} [MetricSpace X]:Set (C(unitInterval,X) × C(unitInterval,X)):=
  {p | Injective p.2∧p.2 ⊥ = p.1 ⊥ ∧ p.2 ⊤ = p.1 ⊤ ∧ range p.2⊆range p.1}
 let ld {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):Set X:=
  γ '' Ici (ct γ V)
 ∀ (hf: ∀ γ,γ ⊥ ∉ V->γ ⊤ ∈ V →
   (u3 γ (ct γ V),f γ)∈Ej) (γ:C(unitInterval,Sphere)) (bc:γ ⊥ ∉ V) (bg:γ ⊤ ∈ V),Injective (f γ)∧(f γ) ⊥ = γ (ct γ V)∧(f γ) ⊤ = γ ⊤ ∧
   range (f γ)⊆ld γ V∧(f γ) ⊥ ∈ frontier V ∧
   ∀ t∈Ioo (⊥: unitInterval) ⊤,(f γ) t∈V \ {γ ⊤}:=by
 intro gMet f V hV
 intro bs fH dB ct u3 Ej ld hf γ bc bg
 have l3: ∀ (a b:unitInterval),bs a b ⊥ = a:=@l3
 have kC: ∀ (a b:unitInterval),bs a b ⊤ = b:=@kC
 have qw: ∀ {a b:unitInterval} (hab:a≤b) (t:unitInterval),bs a b t∈Icc a b:=@qw
 obtain ⟨hinj,h0,h1,aq⟩:=hf γ bc bg
 have h0':(f γ) ⊥ = γ (ct γ V):=by
  simpa only [u3,ContinuousMap.comp_apply,l3] using h0
 have h1':(f γ) ⊤ = γ ⊤:=by
  simpa only [u3,ContinuousMap.comp_apply,kC] using h1
 have cI:range (f γ)⊆ld γ V:=by
  intro x hx
  obtain ⟨t,rfl⟩:=aq hx
  exact ⟨bs (ct γ V) ⊤ t,
   (qw le_top t).1,rfl⟩
 refine ⟨hinj,h0',h1',cI,?_,?_⟩
 ·simpa only [h0'] using tl γ hV bc bg
 ·intro t ht
  constructor
  ·by_contra hn
   have he:=Ni γ V (cI (mem_range_self t)) hn
   exact ht.1.ne' (hinj (he.trans h0'.symm))
  ·intro he
   exact ht.2.ne (hinj (he.trans h1'.symm))
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
 [SecondCountableTopology X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma a1s (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V) (x:X) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let rZ {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V):ProbabilityMeasure X:=
  μ.map (Iy V hV).aemeasurable
 (rZ μ V hV:Measure X) {x}≤cp μ x:=by
 intro cp rZ
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 unfold rZ;rw [ProbabilityMeasure.map_apply' μ
  (Iy V hV).aemeasurable (measurableSet_singleton x)]
 apply measure_mono
 intro γ hγ
 exact ⟨ct γ V,hγ⟩
omit [SecondCountableTopology X] in
lemma aj3 (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V) (bg: ∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),γ ⊥ ∉ V∧γ ⊤ ∈ V) :
 let rZ {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V):ProbabilityMeasure X:=
  μ.map (Iy V hV).aemeasurable
 (rZ μ V hV:Measure X) (frontier V)ᶜ=0:=by
 intro rZ
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 unfold rZ;rw [ProbabilityMeasure.map_apply' μ
  (Iy V hV).aemeasurable isClosed_frontier.measurableSet.compl]
 apply measure_mono_null (t:={γ | ¬ (γ ⊥ ∉ V∧γ ⊤ ∈ V)})
 ·intro γ hγ k7
  exact hγ (tl γ hV k7.1 k7.2)
 ·exact ae_iff.mp bg
lemma a1r (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V) (bg: ∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),γ ⊥ ∉ V∧γ ⊤ ∈ V) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let rZ {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (V:Set X) (hV:IsOpen V):ProbabilityMeasure X:=
  μ.map (Iy V hV).aemeasurable
 ∀ (cv: ∀ x∈frontier V,cp μ x=0),NullSingletonClass (rZ μ V hV:Measure X):=by
 intro cp rZ cv
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 constructor
 intro x
 by_cases hx:x∈frontier V
 ·exact le_antisymm ((a1s μ V hV x).trans_eq (cv x hx)) bot_le
 ·exact measure_mono_null (singleton_subset_iff.mpr hx)
   (aj3 μ V hV bg)
end J
section J
open scoped ENNReal
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
lemma a4x (V:Set Sphere) (hV:IsOpen V) (T:Set unitInterval) (hT:IsOpen T) :
 MeasurableSet {α:C(unitInterval,Sphere) | MapsTo α T V}:=by
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let Pe (V:Set unitInterval):=
  {p:(Σ n:ℕ,Fin (2 ^ n)) // Icc (bU p.1 p.2) (bG p.1 p.2)⊆V}
 have he:{α:C(unitInterval,Sphere) | MapsTo α T V} =
   ⋂ p:Pe T,dA V
    (bU p.val.1 p.val.2) (bG p.val.1 p.val.2):=by
  ext α
  simp only [mem_iInter,mem_ofPred_eq]
  constructor
  ·intro h p
   exact h.mono_left p.property
  ·intro h t ht
   obtain ⟨p,hp⟩:=mem_iUnion.mp ((V9 hT).symm ▸ ht)
   exact h p hp
 rw [he]
 exact MeasurableSet.iInter fun p=>(ajN hV _ _).measurableSet
lemma Xh :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (V:Set Sphere) (hV:IsOpen V) (b:Sphere),
 let mU (V:Set Sphere) (b:Sphere):Set C(unitInterval,Sphere):=
  {α | Injective α∧α ⊥ ∈ frontier V∧α ⊤ = b ∧
   MapsTo α (Ioo ⊥ ⊤) V}
 MeasurableSet (mU V b):=by
 intro gMet gBorel gBor V hV b
 intro mU
 exact ak2.inter
  (((continuous_eval_const ⊥).measurable isClosed_frontier.measurableSet).inter
   ((measurableSet_eq_fun (continuous_eval_const ⊤).measurable measurable_const).inter
    (a4x V hV (Ioo ⊥ ⊤) isOpen_Ioo)))
set_option maxHeartbeats 480000 in
lemma bhQ :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ (μ:ProbabilityMeasure C(unitInterval,Sphere)) (V:Set Sphere) (hV:IsOpen V) (b:Sphere) (f:C(unitInterval,Sphere)->C(unitInterval,Sphere)) (hfm:AEMeasurable f (μ:Measure C(unitInterval,Sphere))),
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 let dB {X:Type} [TopologicalSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  sInf {t | γ t∉V}
 let ct {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (V:Set X):unitInterval:=
  unitInterval.symm (dB (fH γ) V)
 let u3 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (a:unitInterval):C(unitInterval,X):=
  γ.comp (bs a ⊤)
 let Ej {X:Type} [MetricSpace X]:Set (C(unitInterval,X) × C(unitInterval,X)):=
  {p | Injective p.2∧p.2 ⊥ = p.1 ⊥ ∧ p.2 ⊤ = p.1 ⊤ ∧ range p.2⊆range p.1}
 let mU (V:Set Sphere) (b:Sphere):Set C(unitInterval,Sphere):=
  {α | Injective α∧α ⊥ ∈ frontier V∧α ⊤ = b ∧
   MapsTo α (Ioo ⊥ ⊤) V}
 ∀ (hf: ∀ γ,γ ⊥ ∉ V->γ ⊤ ∈ V →
   (u3 γ (ct γ V),f γ)∈Ej) (k7: ∀ᵐ γ ∂(μ:Measure C(unitInterval,Sphere)),
   γ ⊥ ∉ V∧γ ⊤ ∈ V∧γ ⊤ = b),∀ᵐ α:C(unitInterval,Sphere) ∂(μ.map hfm:Measure C(unitInterval,Sphere)),
   α∈mU V b:=by
 intro gMet μ V hV b f hfm
 intro bs fH dB ct u3 Ej mU hf k7
 rw [ProbabilityMeasure.toMeasure_map]
 apply (ae_map_iff hfm (Xh V hV b)).mpr
 filter_upwards [k7] with γ hγ
 obtain ⟨hi,h0,h1,hs,a5,aP6⟩:=
  OV hV hf γ hγ.1 hγ.2.1
 exact ⟨hi,a5,h1.trans hγ.2.2,fun t ht=>(aP6 t ht).1⟩
end J
section J
open ProbabilityTheory
open scoped ENNReal
variable {Ω:Type} [MeasurableSpace Ω]
lemma bdN (μ:ProbabilityMeasure Ω) (K:Set Ω) (hK:(1/2:ℝ≥0∞)≤(μ:Measure Ω) K) :
 let YL {Ω:Type} [MeasurableSpace Ω] (μ:ProbabilityMeasure Ω) (K:Set Ω)
   (hK:(μ:Measure Ω) K≠0):ProbabilityMeasure Ω:=
  ⟨cond (μ:Measure Ω) K,cond_isProbabilityMeasure hK⟩
 (YL μ K (ne_of_gt ((by norm_num:(0:ℝ≥0∞)<1/2).trans_le hK)):Measure Ω) ≤
   (2:ℝ≥0∞) • (μ:Measure Ω):=by
 intro YL
 apply Measure.le_iff.mpr
 intro S hS
 change cond (μ:Measure Ω) K S≤_
 rw [cond_apply' hS,Measure.smul_apply,smul_eq_mul]
 apply mul_le_mul' ?_ (measure_mono inter_subset_right)
 have hi:=ENNReal.inv_le_inv.mpr hK
 norm_num at hi ⊢
 exact hi
lemma bdM (μ:ProbabilityMeasure Ω) (K:Set Ω) (hK:(μ:Measure Ω) K≠0) (hm:MeasurableSet K) :
 let YL {Ω:Type} [MeasurableSpace Ω] (μ:ProbabilityMeasure Ω) (K:Set Ω)
   (hK:(μ:Measure Ω) K≠0):ProbabilityMeasure Ω:=
  ⟨cond (μ:Measure Ω) K,cond_isProbabilityMeasure hK⟩
 ∀ᵐ x ∂(YL μ K hK:Measure Ω),x∈K:=by
 intro YL
 exact ae_cond_mem hm
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma amw (H:Set X) {α γ:C(unitInterval,X)} (h:range α⊆range γ) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX H α≤aX H γ:=by
 intro aX
 unfold aX
 apply ENNReal.tsum_le_tsum
 intro x
 by_cases hx:x∈range α∩H
 ·have hy:x∈range γ∩H:=⟨h hx.1,hx.2⟩
  simp only [hx,hy,ite_true,le_refl]
 ·simp only [hx,ite_false,zero_le]
set_option maxHeartbeats 480000 in
lemma a7N (H:Set X) (γ:C(unitInterval,X)) :
 let u5 {Z:Type} (R:Set (Z × unitInterval)) (z:Z):ℝ≥0∞:=
  ∑' t:unitInterval,if (z,t)∈R then (1:ℝ≥0∞) else 0
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX H γ≤u5 {p:C(unitInterval,X) × unitInterval | p.1 p.2∈H} γ:=by
 intro u5 aX
 let Bw {Z:Type} (R:Set (Z × unitInterval)) (n:ℕ):Set Z:=
  {z | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,(z,t i)∈R}
 let tk {X:Type} [MetricSpace X] (H:Set X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,Injective (γ∘t) ∧ ∀ i,γ (t i)∈H}
 have Zx: ∀ {Z:Type} (R:Set (Z × unitInterval)) (z:Z),u5 R z = ⨆ n:ℕ,if z∈Bw R n then (n:ℝ≥0∞) else 0:=@Zx
 have Bb (H:Set X) (γ:C(unitInterval,X)):aX H γ = ⨆ n:ℕ,if γ∈tk H n then (n:ℝ≥0∞) else 0:=Bb (H:=H) (γ:=γ)
 rw [Bb]
 apply iSup_le
 intro n
 split
 ·rename_i hn
  obtain ⟨t,ht,hH⟩:=hn
  have hti:Injective t:=fun i j hij=>ht (congrArg γ hij)
  rw [Zx]
  exact (if_pos (show γ∈Bw
   {p:C(unitInterval,X) × unitInterval | p.1 p.2∈H} n from ⟨t,hti,hH⟩)).symm.le.trans
    (le_iSup (fun k:ℕ=> if γ∈Bw
     {p:C(unitInterval,X) × unitInterval | p.1 p.2∈H} k then (k:ℝ≥0∞) else 0) n)
 ·exact bot_le
lemma a7L (H:Set X) (γ:C(unitInterval,X)) (hγ:Injective γ) :
 let u5 {Z:Type} (R:Set (Z × unitInterval)) (z:Z):ℝ≥0∞:=
  ∑' t:unitInterval,if (z,t)∈R then (1:ℝ≥0∞) else 0
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX H γ=u5 {p:C(unitInterval,X) × unitInterval | p.1 p.2∈H} γ:=by
 intro u5 aX
 let tk {X:Type} [MetricSpace X] (H:Set X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,Injective (γ∘t) ∧ ∀ i,γ (t i)∈H}
 apply le_antisymm (a7N H γ)
 rw [Zx]
 apply iSup_le
 intro n
 split
 ·rename_i hn
  obtain ⟨t,ht,hH⟩:=hn
  rw [Bb]
  exact (if_pos (show γ∈tk H n from ⟨t,hγ.comp ht,hH⟩)).symm.le.trans
   (le_iSup (fun k:ℕ=> if γ∈tk H k then (k:ℝ≥0∞) else 0) n)
 ·exact bot_le
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
variable [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma akU (μ η:ProbabilityMeasure C(unitInterval,X)) (f:C(unitInterval,X)->C(unitInterval,X)) (hf:AEMeasurable f (μ:Measure C(unitInterval,X))) (hs: ∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),range (f γ)⊆range γ) (hη:(η:Measure C(unitInterval,X))≤(2:ℝ≥0∞) • (μ.map hf:Measure C(unitInterval,X))) {H:Set X} (hH:IsClosed H) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 (∫⁻ α,aX H α ∂(η:Measure C(unitInterval,X))) ≤
   2 * ∫⁻ γ,aX H γ ∂(μ:Measure C(unitInterval,X)):=by
 intro aX
 calc
  _ ≤ ∫⁻ α,aX H α ∂((2:ℝ≥0∞) • (μ.map hf:Measure C(unitInterval,X))):=
   lintegral_mono' hη le_rfl
  _=2 * ∫⁻ γ,aX H (f γ) ∂(μ:Measure C(unitInterval,X)):=by
   rw [lintegral_smul_measure,ProbabilityMeasure.toMeasure_map,
    lintegral_map' (ts hH).aemeasurable hf]
   rfl
  _≤_:=mul_le_mul' le_rfl (lintegral_mono_ae (hs.mono fun _ h=>amw H h))
lemma aHO (μ η:ProbabilityMeasure C(unitInterval,X)) (f:C(unitInterval,X)->C(unitInterval,X)) (hf:AEMeasurable f (μ:Measure C(unitInterval,X))) (hs: ∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),range (f γ)⊆range γ) (hη:(η:Measure C(unitInterval,X))≤(2:ℝ≥0∞) • (μ.map hf:Measure C(unitInterval,X))) {H:Set X} (hH:IsClosed H) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 ∀ (bj:(∫⁻ γ,aX H γ ∂(μ:Measure C(unitInterval,X))) < ∞),(∫⁻ α,aX H α ∂(η:Measure C(unitInterval,X))) < ∞:=by
 intro aX bj
 exact (akU μ η f hf hs hη hH).trans_lt
  (ENNReal.mul_lt_top (by norm_num) bj)
end J
section J
open scoped ENNReal NNReal Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma amt (π:ℂ->X) (A:Set ℂ) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX (π '' A) γ≤(μH[0]:Measure ℂ) (A∩π ⁻¹' range γ):=by
 intro aX
 let tk {X:Type} [MetricSpace X] (H:Set X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,Injective (γ∘t) ∧ ∀ i,γ (t i)∈H}
 have Bb (H:Set X) (γ:C(unitInterval,X)):aX H γ = ⨆ n:ℕ,if γ∈tk H n then (n:ℝ≥0∞) else 0:=Bb (H:=H) (γ:=γ)
 rw [Bb]
 apply iSup_le
 intro n
 split
 ·rename_i hn
  obtain ⟨t,ht,hA⟩:=hn
  choose z hz he using hA
  have aVy:Injective z:=by
   intro i j hij
   apply ht
   change γ (t i)=γ (t j)
   rw [← he i,← he j,hij]
  have bw (i:Fin n):z i∈A∩π ⁻¹' range γ:=
   ⟨hz i,⟨t i,(he i).symm⟩⟩
  calc
   (n:ℝ≥0∞) = ∑' i:Fin n,
     if z i∈A∩π ⁻¹' range γ then (1:ℝ≥0∞) else 0:=by simp [bw]
   _ ≤ ∑' w:ℂ,if w∈A∩π ⁻¹' range γ then (1:ℝ≥0∞) else 0:=
    by
     simpa [mem_inter_iff] using ENNReal.tsum_comp_le_tsum_of_injective aVy
      (fun w:ℂ=> if w∈A∩π ⁻¹' range γ then (1:ℝ≥0∞) else 0)
   _≤_:=by
    simpa [mem_inter_iff] using
     atn (A∩π ⁻¹' range γ)
 ·exact bot_le
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma avs :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let eM:Prop:=
  ∀ (A:Set ℂ),MeasurableSet A->(μH[1]:Measure ℂ) A < ∞ →
   ∀ (L:ℝ≥0) (f:ℂ->ℝ),LipschitzWith L f →
    AEMeasurable (fun y=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) volume ∧
    (∫⁻ y,(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) ≤
     (L:ℝ≥0∞)*(μH[1]:Measure ℂ) A
 ∀ (aP:eM) (π:ℂ->X) (hπ:Continuous π) {A:Set ℂ} (hA:IsCompact A) (γ:C(unitInterval,X)) (L:ℝ≥0) (f:ℂ->ℝ) (hf:LipschitzWith L f) (bj:(μH[1]:Measure ℂ) (A∩π ⁻¹' range γ) < ∞),(∫⁻ y,aX (π '' (A∩f ⁻¹' {y})) γ) ≤
   (L:ℝ≥0∞)*(μH[1]:Measure ℂ) (A∩π ⁻¹' range γ):=by
 intro aX eM aP π hπ A hA γ L f hf bj
 let E:=A∩π ⁻¹' range γ
 have hE:IsCompact E:=hA.inter_right ((isCompact_range γ.continuous).isClosed.preimage hπ)
 apply (lintegral_mono (fun y =>
  amt π (A∩f ⁻¹' {y}) γ)).trans
 convert (postTransparency:=.instances) (aP E hE.measurableSet bj L f hf).2 using 1
 congr 1
 funext y
 congr 1
 ext z
 simp only [E,mem_inter_iff,mem_preimage]
 tauto
end J
section J
open Metric
open scoped ENNReal
lemma beR
  {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (f:unitInterval->X) {s:Set unitInterval} (hs:OrdConnected s)
  (hf:ContinuousOn f s) {a b:unitInterval} (ha:a∈s) (hb:b∈s)
  (hab:a≤b):edist (f b) (f a)≤(μH[1]:Measure X) (f '' Ioc a b):=by
 let:NullSingletonClass (μH[1]:Measure X):=
  Measure.nullSingletonClass_hausdorff X (by norm_num)
 have aq:Icc a b⊆s:=hs.out ha hb
 have hc:IsPreconnected (f '' Icc a b):=
  isPreconnected_Icc.image f (hf.mono aq)
 have hd:=ac7 hc
  (mem_image_of_mem f (left_mem_Icc.mpr hab))
  (mem_image_of_mem f (right_mem_Icc.mpr hab))
 rw [edist_dist]
 apply hd.trans
 have hi:f '' Icc a b⊆insert (f a) (f '' Ioc a b):=by
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h | h
  ·exact Or.inl (congrArg f h.symm)
  ·exact Or.inr ⟨t,⟨h,ht.2⟩,rfl⟩
 calc
  _≤(μH[1]:Measure X) (insert (f a) (f '' Ioc a b)):=measure_mono hi
  _≤(μH[1]:Measure X) {f a}+(μH[1]:Measure X) (f '' Ioc a b):=
   measure_union_le _ _
  _=_:=by rw [measure_singleton,zero_add]
set_option maxHeartbeats 480000 in
lemma aoY
  {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (f:unitInterval->X) {s:Set unitInterval} (hs:OrdConnected s)
  (hf:ContinuousOn f s) (hinj:InjOn f s) :
  eVariationOn f s≤(μH[1]:Measure X) (f '' s):=by
 apply iSup_le
 rintro ⟨n,u,hu,hus⟩
 let A:ℕ->Set X:=fun i=>f '' Ioc (u i) (u (i+1))
 have hA (i:ℕ):MeasurableSet (A i):=by
  have aq:Icc (u i) (u (i+1))⊆s:=hs.out (hus i) (hus (i+1))
  have cH:IsCompact (f '' Icc (u i) (u (i+1))):=
   isCompact_Icc.image_of_continuousOn (hf.mono aq)
  have he:A i=f '' Icc (u i) (u (i+1)) \ {f (u i)}:=by
   ext x
   constructor
   ·rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,Ioc_subset_Icc_self ht,rfl⟩,?_⟩
    intro heq
    exact ht.1.ne' (hinj (aq (Ioc_subset_Icc_self ht)) (hus i) heq)
   ·rintro ⟨⟨t,ht,rfl⟩,hne⟩
    refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,ht.2⟩,rfl⟩
    intro heq
    exact hne (congrArg f heq.symm)
  rw [he]
  exact cH.isClosed.measurableSet.diff (measurableSet_singleton _)
 have eK:Pairwise (Disjoint on A):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨v,hv,heq⟩
  have hts:t∈s:=hs.out (hus i) (hus (i+1)) (Ioc_subset_Icc_self ht)
  have hvs:v∈s:=hs.out (hus j) (hus (j+1)) (Ioc_subset_Icc_self hv)
  have htv:t=v:=hinj hts hvs heq.symm
  rcases lt_or_gt_of_ne hij with hij | hji
  ·exact (not_lt_of_ge (ht.2.trans (hu (Nat.succ_le_of_lt hij)))) (htv ▸ hv.1)
  ·exact (not_lt_of_ge (hv.2.trans (hu (Nat.succ_le_of_lt hji)))) (htv.symm ▸ ht.1)
 calc
  _ ≤ ∑ i∈Finset.range n,(μH[1]:Measure X) (A i):=by
   apply Finset.sum_le_sum
   intro i _
   exact beR f hs hf (hus i) (hus (i+1))
    (hu (Nat.le_succ i))
  _=(μH[1]:Measure X) (⋃ i∈Finset.range n,A i):=by
   rw [measure_biUnion_finset (fun i _ j _ hij=>eK hij) (fun i _=>hA i)]
  _≤(μH[1]:Measure X) (f '' s):=by
   apply measure_mono
   intro x hx
   obtain ⟨i,_,t,ht,rfl⟩:=mem_iUnion₂.mp hx
   exact ⟨t,hs.out (hus i) (hus (i+1)) (Ioc_subset_Icc_self ht),rfl⟩
lemma aFC {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) {ε:ℝ} (hε:0<ε) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∃ n:ℕ,∀ i:Fin (2 ^ n),
   ediam (γ '' Icc (bU n i) (bG n i))≤ENNReal.ofReal ε:=by
 intro pV zz bU bG
 obtain ⟨δ,hδ,hd⟩:=Metric.uniformContinuous_iff.mp
  (CompactSpace.uniformContinuous_of_continuous γ.continuous) ε hε
 have hp:Tendsto (fun n:ℕ=>(2:ℝ) ^ n) atTop atTop:=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 have hz:Tendsto (fun n:ℕ=>1/(2:ℝ) ^ n) atTop (𝓝 0):=by
  simpa only [one_div,Function.comp_def] using
   (tendsto_inv_atTop_zero.comp hp)
 obtain ⟨n,hn⟩:=((tendsto_order.mp hz).2 δ hδ).exists
 refine ⟨n,fun i=>ediam_le ?_⟩
 rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
 rw [edist_dist]
 exact ENNReal.ofReal_le_ofReal (hd ((Fm n i hs ht).trans_lt hn)).le
set_option maxHeartbeats 480000 in
lemma amG {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (γ:C(unitInterval,X)) :
 (μH[1]:Measure X) (range γ)≤eVariationOn γ univ:=by
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let r:ℕ->ℝ:=fun n=>1/((n:ℝ)+1)
 have hr: ∀ n,0<r n:=fun n=>by dsimp [r];positivity
 choose k hk using fun n=>aFC γ (hr n)
 let A: ∀ n:ℕ,Fin (2 ^ k n)->Set X:=
  fun n i=>γ '' Icc (bU (k n) i) (bG (k n) i)
 have ay (n:ℕ):range γ ⊆ ⋃ i,A n i:=by
  rintro _ ⟨t,rfl⟩
  obtain ⟨i,hi⟩:=Q1 (k n) t
  exact mem_iUnion.mpr ⟨i,t,hi,rfl⟩
 have G5:Tendsto (fun n=>ENNReal.ofReal (r n)) atTop (𝓝 0):=by
  simpa only [r,ENNReal.ofReal_zero,Function.comp_def] using
   ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    tendsto_one_div_add_atTop_nhds_zero_nat
 apply (Measure.hausdorffMeasure_le_liminf_sum 1 (range γ)
  (fun n=>ENNReal.ofReal (r n)) G5 A
  (Eventually.of_forall hk) (Eventually.of_forall ay)).trans
 apply liminf_le_of_frequently_le'
 apply Filter.Eventually.frequently
 filter_upwards [] with n
 simp only [ENNReal.rpow_one]
 calc
  ∑ i,ediam (A n i) ≤
    ∑ i:Fin (2 ^ k n),eVariationOn γ (Icc (bU (k n) i) (bG (k n) i)):=by
   apply Finset.sum_le_sum
   intro i _
   apply ediam_le
   rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
   exact eVariationOn.edist_le γ hs ht
  _=_:=apF γ (k n)
lemma az3 {K V:Set unitInterval} (hK:IsCompact K) (hV:IsOpen V) (hKV:K⊆V) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∀ᶠ n:ℕ in atTop,∀ i:Fin (2 ^ n),
   (Icc (bU n i) (bG n i)∩K).Nonempty →
   Icc (bU n i) (bG n i)⊆V:=by
 intro pV zz bU bG
 obtain ⟨δ,hδ,hd⟩:=hK.exists_thickening_subset_open hV hKV
 have hp:Tendsto (fun n:ℕ=>(2:ℝ) ^ n) atTop atTop:=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 have hz:Tendsto (fun n:ℕ=>1/(2:ℝ) ^ n) atTop (𝓝 0):=by
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hp
 filter_upwards [(tendsto_order.mp hz).2 δ hδ] with n hn i hi t ht
 obtain ⟨s,hs,hsK⟩:=hi
 exact hd (mem_thickening_iff.mpr ⟨s,hsK,(Fm n i ht hs).trans_lt hn⟩)
lemma aFD {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) {ε:ℝ} (hε:0<ε) (N:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 ∃ n:ℕ,N≤n ∧ ∀ i:Fin (2 ^ n),
   ediam (γ '' Icc (bU n i) (bG n i))≤ENNReal.ofReal ε:=by
 intro pV zz bU bG
 obtain ⟨δ,hδ,hd⟩:=Metric.uniformContinuous_iff.mp
  (CompactSpace.uniformContinuous_of_continuous γ.continuous) ε hε
 have hp:Tendsto (fun n:ℕ=>(2:ℝ) ^ n) atTop atTop:=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 have hz:Tendsto (fun n:ℕ=>1/(2:ℝ) ^ n) atTop (𝓝 0):=by
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hp
 obtain ⟨n,hn,hN⟩:=(((tendsto_order.mp hz).2 δ hδ).and (eventually_ge_atTop N)).exists
 refine ⟨n,hN,fun i=>ediam_le ?_⟩
 rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
 rw [edist_dist]
 exact ENNReal.ofReal_le_ofReal (hd ((Fm n i hs ht).trans_lt hn)).le
end J
section J
open scoped ENNReal
lemma asm {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (γ:C(unitInterval,X)) {a b:unitInterval} (hab:a≤b) (hinj:InjOn γ (Icc a b)) :
 eVariationOn γ (Icc a b)=(μH[1]:Measure X) (γ '' Icc a b):=by
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 apply le_antisymm
 ·exact aoY γ ordConnected_Icc γ.continuous.continuousOn hinj
 ·have h:=amG (γ.comp (es a b))
  rw [O7 γ hab] at h
  convert (postTransparency:=.instances) h using 1
  congr 1
  rw [ContinuousMap.coe_comp,range_comp,qm hab]
lemma aoW
  {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {V:Set unitInterval} (f:unitInterval->X) (hf:ContinuousOn f V) (hinj:InjOn f V)
  {a b:unitInterval} (hab:a≤b) (aq:Icc a b⊆V) :
  MeasurableSet (f '' Ioc a b):=by
 have cH:IsCompact (f '' Icc a b):=
  isCompact_Icc.image_of_continuousOn (hf.mono aq)
 have he:f '' Ioc a b=f '' Icc a b \ {f a}:=by
  ext x
  constructor
  ·rintro ⟨t,ht,rfl⟩
   refine ⟨⟨t,Ioc_subset_Icc_self ht,rfl⟩,?_⟩
   intro heq
   exact ht.1.ne' (hinj (aq (Ioc_subset_Icc_self ht))
    (aq (left_mem_Icc.mpr hab)) heq)
  ·rintro ⟨⟨t,ht,rfl⟩,hne⟩
   refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,ht.2⟩,rfl⟩
   intro heq
   exact hne (congrArg f heq.symm)
 rw [he]
 exact cH.isClosed.measurableSet.diff (measurableSet_singleton _)
lemma beZ
  {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {V:Set unitInterval} (f:unitInterval->X) (hf:ContinuousOn f V) (hinj:InjOn f V)
  {a b:unitInterval} (_hab:a≤b) (aq:Icc a b⊆V) :
  eVariationOn f (Icc a b)≤(μH[1]:Measure X) (f '' Ioc a b):=by
 let:NullSingletonClass (μH[1]:Measure X):=
  Measure.nullSingletonClass_hausdorff X (by norm_num)
 have hi:f '' Icc a b⊆{f a}∪(f '' Ioc a b):=by
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h | h
  ·exact Or.inl (congrArg f h.symm)
  ·exact Or.inr ⟨t,⟨h,ht.2⟩,rfl⟩
 calc
  _≤(μH[1]:Measure X) (f '' Icc a b):=
   aoY f ordConnected_Icc (hf.mono aq) (hinj.mono aq)
  _≤(μH[1]:Measure X) ({f a}∪(f '' Ioc a b)):=measure_mono hi
  _≤(μH[1]:Measure X) {f a}+(μH[1]:Measure X) (f '' Ioc a b):=measure_union_le _ _
  _=_:=by rw [measure_singleton,zero_add]
lemma bg3 {ι X:Type} [Fintype ι]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {V:Set unitInterval} (f:unitInterval->X) (hf:ContinuousOn f V) (hinj:InjOn f V)
  (a b:ι->unitInterval) (hab: ∀ i,a i≤b i)
  (aq: ∀ i,Icc (a i) (b i)⊆V)
  (eK:Pairwise (fun i j=>Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)))) :
  (∑ i,eVariationOn f (Icc (a i) (b i)))≤(μH[1]:Measure X) (f '' V):=by
 have TG:Pairwise (fun i j=>Disjoint
   (f '' Ioc (a i) (b i)) (f '' Ioc (a j) (b j))):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,heq⟩
  have hts:=hinj (aq i (Ioc_subset_Icc_self ht)) (aq j (Ioc_subset_Icc_self hs)) heq.symm
  exact Set.disjoint_left.mp (eK hij) ht (hts.symm ▸ hs)
 calc
  _ ≤ ∑ i,(μH[1]:Measure X) (f '' Ioc (a i) (b i)):=
   Finset.sum_le_sum (fun i _=>beZ f hf hinj (hab i) (aq i))
  _=(μH[1]:Measure X) (⋃ i,f '' Ioc (a i) (b i)):=by
   rw [measure_iUnion TG (fun i=>aoW f hf hinj (hab i) (aq i)),
    tsum_fintype]
  _≤_:=measure_mono (iUnion_subset fun i=> image_mono (Ioc_subset_Icc_self.trans (aq i)))
end J
section J
open scoped ENNReal Classical
set_option maxHeartbeats 480000 in
lemma a7t {Y:Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {V:Set unitInterval} (f:unitInterval->Y) (hf:ContinuousOn f V) (hinj:InjOn f V) (n:ℕ) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 (∑ i:Fin (2 ^ n),if Icc (bU n i) (bG n i)⊆V then
   eVariationOn f (Icc (bU n i) (bG n i)) else 0) ≤
   (μH[1]:Measure Y) (f '' V):=by
 intro pV zz bU bG
 let J:={i:Fin (2 ^ n) | Icc (bU n i) (bG n i)⊆V}
 have eK:Pairwise (fun i j:J=>Disjoint
   (Ioc (bU n i.val) (bG n i.val))
   (Ioc (bU n j.val) (bG n j.val))):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t ht hs
  have hne:i.val≠j.val:=fun h=>hij (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  ·have aK:bG n i.val≤bU n j.val:=
    Cd n (Nat.succ_le_of_lt h)
   exact (not_lt_of_ge (ht.2.trans aK)) hs.1
  ·have aK:bG n j.val≤bU n i.val:=
    Cd n (Nat.succ_le_of_lt h)
   exact (not_lt_of_ge (hs.2.trans aK)) ht.1
 have h:=bg3 f hf hinj
  (fun i:J=>bU n i.val) (fun i:J=>bG n i.val)
  (fun i=>f6 n i.val) (fun i=> i.property) eK
 have he:(∑ i:J,eVariationOn f (Icc (bU n i.val) (bG n i.val))) =
   ∑ i:Fin (2 ^ n),if Icc (bU n i) (bG n i)⊆V then
    eVariationOn f (Icc (bU n i) (bG n i)) else 0:=by
  simpa only [tsum_fintype,J,Set.indicator_apply,Set.mem_ofPred_eq] using
   tsum_subtype J (fun i=>eVariationOn f (Icc (bU n i) (bG n i)))
 rwa [he] at h
lemma am0 {X Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) :
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 ContinuousOn (c1 e y₀∘γ) (γ ⁻¹' U):=by
 intro c1
 apply continuousOn_iff_continuous_domRestrict.mpr
 have h:Continuous (fun t:γ ⁻¹' U=>(e.symm ⟨γ t.val,t.property⟩).val):=
  continuous_subtype_val.comp (e.symm.continuous.comp
   ((γ.continuous.comp continuous_subtype_val).subtype_mk _))
 apply h.congr
 intro t
 change (e.symm ⟨γ t.val,t.property⟩).val=c1 e y₀ (γ t.val)
 unfold c1;rw [dif_pos (show γ t.val∈U from t.property)]
lemma X5 {X Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) (hγ:Injective γ) :
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 InjOn (c1 e y₀∘γ) (γ ⁻¹' U):=by
 intro c1
 intro s hs t ht heq
 change γ s∈U at hs
 change γ t∈U at ht
 apply hγ
 simp only [Function.comp_apply,c1,dif_pos hs,dif_pos ht] at heq
 have aq:e.symm ⟨γ s,hs⟩=e.symm ⟨γ t,ht⟩:=Subtype.ext heq
 exact congrArg Subtype.val (e.symm.injective aq)
set_option maxHeartbeats 480000 in
lemma a9i {X Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 ∀ (hγ:γ∈dA U a b),eVariationOn (cZ e hab ⟨γ,hγ⟩) univ =
   eVariationOn (c1 e y₀∘γ) (Icc a b):=by
 intro es dA cZ c1 hγ
 have IG: ∀ (a b:unitInterval),Monotone (es a b):=@IG
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 have he:(cZ e hab ⟨γ,hγ⟩:unitInterval->Y) =
   (c1 e y₀∘γ)∘es a b:=by
  funext t
  have ht:es a b t∈Icc a b:=by
   rw [← qm hab]
   exact mem_range_self t
  simp only [Function.comp_apply,cZ,ContinuousMap.coe_mk,
   c1,dif_pos (hγ ht)]
 rw [he,eVariationOn.comp_eq_of_monotoneOn _ _
  ((IG a b).monotoneOn univ),image_univ,qm hab]
end J
section J
open scoped ENNReal
variable {S T X Z:Type}
lemma ap5 (R:Set (Z × X)) (γ:T->X) (f:S->T) (A:Set S) :
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 lE R γ (f '' A)=lE R (γ∘f) A:=by
 intro lE
 ext z
 constructor
 ·rintro ⟨t,⟨s,hs,rfl⟩,hr⟩
  exact ⟨s,hs,hr⟩
 ·rintro ⟨s,hs,hr⟩
  exact ⟨f s,⟨s,hs,rfl⟩,hr⟩
lemma Jw (γ:T->X) (f:S->T) (hf:Injective f) (A:Set S) (m:X->ℝ≥0∞) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ (f '' A) m=d5 (γ∘f) A m:=by
 intro d5
 exact ((Equiv.Set.image f A hf).tsum_eq (fun t=> m (γ t))).symm
lemma aiN (f:S->T) (A:Set T) (I:Set S) :
  f '' (f ⁻¹' A∩I)=A∩f '' I:=by
 ext t
 constructor
 ·rintro ⟨s,⟨hs,hi⟩,rfl⟩
  exact ⟨hs,s,hi,rfl⟩
 ·rintro ⟨ht,s,hi,rfl⟩
  exact ⟨s,⟨ht,hi⟩,rfl⟩
lemma ap6 (R:Set (Z × X)) (γ:T->X) (f:S->T) (A:Set T) (I:Set S) :
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 lE R γ (A∩f '' I)=lE R (γ∘f) (f ⁻¹' A∩I):=by
 intro lE
 have ap5 (R:Set (Z × X)) (γ:T->X) (f:S->T) (A:Set S):lE R γ (f '' A)=lE R (γ∘f) A:=ap5 (R:=R) (γ:=γ) (f:=f) (A:=A)
 rw [← aiN,ap5]
lemma ap9 (γ:T->X) (f:S->T) (hf:Injective f) (A:Set T) (I:Set S) (m:X->ℝ≥0∞) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ (A∩f '' I) m=d5 (γ∘f) (f ⁻¹' A∩I) m:=by
 intro d5
 have Jw (γ:T->X) (f:S->T) (hf:Injective f) (A:Set S) (m:X->ℝ≥0∞):d5 γ (f '' A) m=d5 (γ∘f) A m:=Jw (γ:=γ) (f:=f) (hf:=hf) (A:=A) (m:=m)
 rw [← aiN,Jw γ f hf]
end J
section J
open scoped ENNReal
lemma aiO (a b:unitInterval) :
  unitInterval.symm '' Icc a b=Icc (unitInterval.symm b) (unitInterval.symm a):=by
 ext t
 constructor
 ·rintro ⟨s,hs,rfl⟩
  exact ⟨unitInterval.symm_le_symm.mpr hs.2,unitInterval.symm_le_symm.mpr hs.1⟩
 ·intro ht
  refine ⟨unitInterval.symm t,?_,unitInterval.symm_symm t⟩
  exact ⟨unitInterval.le_symm_comm.mpr ht.2,unitInterval.symm_le_comm.mpr ht.1⟩
end J
section J
open scoped ENNReal Classical
lemma bhd {a b:unitInterval} (hab:a≤b) (t:unitInterval) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 unitInterval.symm (es a b t) =
   es (unitInterval.symm b) (unitInterval.symm a) (unitInterval.symm t):=by
 intro es
 change unitInterval.symm (max a (min b t)) =
  max (unitInterval.symm b) (min (unitInterval.symm a) (unitInterval.symm t))
 rw [unitInterval.strictAnti_symm.antitone.map_max,
  unitInterval.strictAnti_symm.antitone.map_min,min_max_distrib_left,
  min_eq_right (unitInterval.symm_le_symm.mpr hab)]
lemma OQ (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 unitInterval.symm (bU n i)=bG n i.rev:=by
 intro pV zz bU bG
 have hs:i.val+(i.rev.val+1)=2 ^ n:=by
  rw [Fin.val_rev]
  omega
 have hr:(i.val:ℝ)+((i.rev.val+1:ℕ):ℝ)=(2:ℝ) ^ n:=by
  exact_mod_cast hs
 apply Subtype.ext
 change 1 - (i.val:ℝ)/(2:ℝ) ^ n=((i.rev.val+1:ℕ):ℝ)/(2:ℝ) ^ n
 field_simp
 linarith
lemma Zr (n:ℕ) (i:Fin (2 ^ n)) :
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 unitInterval.symm (bG n i)=bU n i.rev:=by
 intro pV zz bU bG
 have h:=congrArg unitInterval.symm (OQ n i.rev)
 simpa only [Fin.rev_rev,unitInterval.symm_symm] using h.symm
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X}
lemma amI (γ:C(unitInterval,X)) (a b:unitInterval) :
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 fH γ∈dA U a b ↔
   γ∈dA U (unitInterval.symm b) (unitInterval.symm a):=by
 intro dA fH
 constructor
 ·intro h t ht
  have hs:unitInterval.symm t∈Icc a b:=
   ⟨unitInterval.le_symm_comm.mpr ht.2,unitInterval.symm_le_comm.mpr ht.1⟩
  simpa only [fH,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
   unitInterval.symm_symm] using h hs
 ·intro h t ht
  exact h ⟨unitInterval.symm_le_symm.mpr ht.2,unitInterval.symm_le_symm.mpr ht.1⟩
lemma ZO {Z:Type} [MetricSpace Z] (γ:C(unitInterval,Z)) :
 let fH {X:Type} [MetricSpace X] (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
 eVariationOn (fH γ) univ=eVariationOn γ univ:=by
 intro fH
 change eVariationOn (γ∘unitInterval.symm) univ=_
 rw [eVariationOn.comp_eq_of_antitoneOn γ unitInterval.symm
  (unitInterval.strictAnti_symm.antitone.antitoneOn _),image_univ,
  unitInterval.symm_bijective.surjective.range_eq]
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma baC (a b:unitInterval) :
  unitInterval.symm ⁻¹' Icc a b=Icc (unitInterval.symm b) (unitInterval.symm a):=by
 ext s
 simp only [mem_preimage,mem_Icc,unitInterval.le_symm_comm,unitInterval.symm_le_comm,
  and_comm]
end J
section J
open scoped ENNReal
lemma aFO (μ:Measure unitInterval) [IsFiniteMeasure μ]
  [NullSingletonClass μ] (r:unitInterval) {ε:ℝ≥0∞} (hε:0<ε) :
  ∃ δ:ℝ,0<δ ∧ ∀ s t:unitInterval,dist s r<δ->dist t r<δ →
   μ (Icc (min s t) (max s t))<ε:=by
 obtain ⟨V,hrV,hV,aW0⟩:=Set.exists_isOpen_lt_of_lt (μ:=μ) {r} ε (by simpa using hε)
 obtain ⟨δ,hδ,bV⟩:=Metric.mem_nhds_iff.mp (hV.mem_nhds (hrV (mem_singleton r)))
 refine ⟨δ,hδ,fun s t hs ht=>(measure_mono ?_).trans_lt aW0⟩
 intro u hu
 apply bV
 change |(u:ℝ) - r| < δ
 change |(s:ℝ) - r| < δ at hs
 change |(t:ℝ) - r| < δ at ht
 rw [abs_lt] at hs ht ⊢
 have hlo:(r:ℝ) - δ< min (s:ℝ) t:=lt_min (by linarith [hs.1]) (by linarith [ht.1])
 have hhi:max (s:ℝ) t<(r:ℝ)+δ:=max_lt (by linarith [hs.2]) (by linarith [ht.2])
 change min (s:ℝ) t≤(u:ℝ)∧(u:ℝ)≤ max (s:ℝ) t at hu
 constructor <;> linarith
lemma asl {X:Type} [MeasurableSpace X]
  (μ:Measure X) [NullSingletonClass μ] (f:unitInterval->X) (a b:unitInterval) :
  f '' Icc a b=ᵐ[μ] f '' Ioc a b:=by
 filter_upwards [μ.ae_ne (f a)] with x hx
 apply propext
 constructor
 ·rintro ⟨t,ht,rfl⟩
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,ht.2⟩,rfl⟩
  intro heq
  exact hx (congrArg f heq.symm)
 ·rintro ⟨t,ht,rfl⟩
  exact ⟨t,Ioc_subset_Icc_self ht,rfl⟩
lemma bg2 {ι X:Type} [Fintype ι]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ:Measure X) [NullSingletonClass μ]
  {V:Set unitInterval} (f:unitInterval->X) (hf:ContinuousOn f V) (hinj:InjOn f V)
  (a b:ι->unitInterval) (hab: ∀ i,a i≤b i)
  (aq: ∀ i,Icc (a i) (b i)⊆V)
  (eK:Pairwise (fun i j=>Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)))) :
  (∑ i,μ.restrict (f '' Icc (a i) (b i)))≤μ.restrict (f '' V):=by
 have TG:Pairwise (fun i j=>Disjoint
   (f '' Ioc (a i) (b i)) (f '' Ioc (a j) (b j))):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,heq⟩
  have hts:=hinj (aq i (Ioc_subset_Icc_self ht)) (aq j (Ioc_subset_Icc_self hs)) heq.symm
  exact Set.disjoint_left.mp (eK hij) ht (hts.symm ▸ hs)
 calc
  _ = ∑ i,μ.restrict (f '' Ioc (a i) (b i)):=by
   apply Finset.sum_congr rfl
   intro i _
   exact Measure.restrict_congr_set (asl μ f (a i) (b i))
  _=μ.restrict (⋃ i,f '' Ioc (a i) (b i)):=by
   rw [Measure.restrict_iUnion TG
    (fun i=>aoW f hf hinj (hab i) (aq i)),
    Measure.sum_fintype]
  _≤_:=Measure.restrict_mono
   (iUnion_subset fun i=> image_mono (Ioc_subset_Icc_self.trans (aq i))) le_rfl
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 [MeasurableSpace Y] [BorelSpace Y] {G:Set Y} {U:Set X}
omit [MeasurableSpace Y] [BorelSpace Y] in
set_option maxHeartbeats 480000 in
lemma a9g (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) {a b:unitInterval} (hab:a≤b) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 ∀ (hγ:γ∈dA U a b),range (cZ e hab ⟨γ,hγ⟩) =
   (c1 e y₀∘γ) '' Icc a b:=by
 intro es dA cZ c1 hγ
 have qm: ∀ {a b:unitInterval} (hab:a≤b),Set.range (es a b)=Icc a b:=@qm
 have he:(cZ e hab ⟨γ,hγ⟩:unitInterval->Y) =
   (c1 e y₀∘γ)∘es a b:=by
  funext t
  have ht:es a b t∈Icc a b:=by
   rw [← qm hab]
   exact mem_range_self t
  exact ((congrArg (fun f:C(unitInterval,Y)=>f t)
   (D1 e hab ⟨γ,hγ⟩)).symm).trans
    (D5 e y₀ hab ⟨γ,hγ⟩ ht).symm
 rw [he,range_comp,qm hab]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma a8X (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) (n:ℕ) :
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 let IW {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) (n:ℕ):Set Y:=
  ⋃ i:Fin (2 ^ n),if γ∈dA U (bU n i) (bG n i)
   then (c1 e y₀∘γ) '' Icc (bU n i) (bG n i) else ∅
 IW e y₀ γ n⊆(c1 e y₀∘γ) '' (γ ⁻¹' U):=by
 intro dA pV zz bU bG c1 IW
 intro y hy
 obtain ⟨i,hi⟩:=mem_iUnion.mp hy
 split_ifs at hi with cj
 ·exact image_mono cj hi
 ·exact False.elim hi
omit [MeasurableSpace Y] [BorelSpace Y] in
set_option maxHeartbeats 480000 in
lemma a5V (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) :
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 let IW {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) (n:ℕ):Set Y:=
  ⋃ i:Fin (2 ^ n),if γ∈dA U (bU n i) (bG n i)
   then (c1 e y₀∘γ) '' Icc (bU n i) (bG n i) else ∅
 Monotone (IW e y₀ γ):=by
 intro dA pV zz bU bG c1 IW
 let ig (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val,by rw [pow_succ];omega⟩
 let j6 (n:ℕ) (i:Fin (2 ^ n)):Fin (2 ^ (n+1)):=
  ⟨2*i.val+1,by rw [pow_succ];omega⟩
 have xv: ∀ (n:ℕ) (i:Fin (2 ^ n)),Icc (bU n i) (bG n i)=Icc (bU (n+1) (ig n i)) (bG (n+1) (ig n i))∪Icc (bU (n+1) (j6 n i)) (bG (n+1) (j6 n i)):=@xv
 apply monotone_nat_of_le_succ
 intro n y hy
 obtain ⟨i,hi⟩:=mem_iUnion.mp hy
 split_ifs at hi with cj
 ·obtain ⟨t,ht,rfl⟩:=hi
  rw [xv] at ht
  rcases ht with ht | ht
  ·apply mem_iUnion.mpr
   refine ⟨ig n i,?_⟩
   have hc:γ∈dA U (bU (n+1) (ig n i))
     (bG (n+1) (ig n i)):=by
    apply cj.mono_left
    rw [xv n i]
    exact subset_union_left
   simp only [if_pos hc]
   exact ⟨t,ht,rfl⟩
  ·apply mem_iUnion.mpr
   refine ⟨j6 n i,?_⟩
   have hc:γ∈dA U (bU (n+1) (j6 n i))
     (bG (n+1) (j6 n i)):=by
    apply cj.mono_left
    rw [xv n i]
    exact subset_union_right
   simp only [if_pos hc]
   exact ⟨t,ht,rfl⟩
 ·exact False.elim hi
omit [MeasurableSpace Y] [BorelSpace Y] in
set_option maxHeartbeats 480000 in
lemma aYd (e:G ≃ₜ U) (hU:IsOpen U) (y₀:Y) (γ:C(unitInterval,X)) :
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 let IW {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (γ:C(unitInterval,X)) (n:ℕ):Set Y:=
  ⋃ i:Fin (2 ^ n),if γ∈dA U (bU n i) (bG n i)
   then (c1 e y₀∘γ) '' Icc (bU n i) (bG n i) else ∅
 (⋃ n,IW e y₀ γ n)=(c1 e y₀∘γ) '' (γ ⁻¹' U):=by
 intro dA pV zz bU bG c1 IW
 let Pe (V:Set unitInterval):=
  {p:(Σ n:ℕ,Fin (2 ^ n)) // Icc (bU p.1 p.2) (bG p.1 p.2)⊆V}
 let aYB {V:Set unitInterval} (p:Pe V):Set unitInterval:=
  Icc (bU p.val.1 p.val.2) (bG p.val.1 p.val.2)
 have V9: ∀ {V:Set unitInterval} (hV:IsOpen V),(⋃ p:Pe V,aYB p)=V:=@V9
 apply Subset.antisymm (iUnion_subset (a8X e y₀ γ))
 rintro _ ⟨t,ht,rfl⟩
 obtain ⟨p,hp⟩:=mem_iUnion.mp ((V9 (hU.preimage γ.continuous)).symm ▸ ht)
 apply mem_iUnion.mpr
 refine ⟨p.val.1,mem_iUnion.mpr ⟨p.val.2,?_⟩⟩
 have hg:γ∈dA U (bU p.val.1 p.val.2) (bG p.val.1 p.val.2):=p.property
 rw [if_pos hg]
 exact ⟨t,hp,rfl⟩
end J
section J
open scoped ENNReal NNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 [MeasurableSpace Y] [BorelSpace Y] {G:Set Y} {U:Set X}
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma am1 (e:G ≃ₜ U) (y₀:Y) (π:Y->X) (he: ∀ y:G,(e y).val=π y.val) (φ:ℂ->Y) {A:Set ℂ} (hA:MapsTo φ A G) (γ:C(unitInterval,X)) :
 let c1 {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (x:X):Y:=
  if h:x∈U then (e.symm ⟨x,h⟩).val else y₀
 φ '' (A∩(π∘φ) ⁻¹' range γ) ⊆
   (c1 e y₀∘γ) '' (γ ⁻¹' U):=by
 intro c1
 rintro _ ⟨z,hz,rfl⟩
 obtain ⟨t,ht⟩:=hz.2
 have hez:=he ⟨φ z,hA hz.1⟩
 have htu:γ t∈U:=by
  rw [ht]
  change π (φ z)∈U
  rw [← hez]
  exact (e ⟨φ z,hA hz.1⟩).property
 refine ⟨t,htu,?_⟩
 change c1 e y₀ (γ t)=φ z
 unfold c1;rw [dif_pos htu]
 have heq:(⟨γ t,htu⟩:U)=e ⟨φ z,hA hz.1⟩:=
  Subtype.ext (ht.trans hez.symm)
 rw [heq,e.symm_apply_apply]
end J
section J
open Metric
open scoped NNReal
set_option maxHeartbeats 480000 in
lemma aC1
  {D:Set ℂ} (hD:IsOpen D) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D)
  {ε:ℝ} (hε:0<ε) {x:ℂ} (hx:x∈D) :
  ∃ U:Set ℂ,∃ L:ℝ≥0,IsOpen U∧x∈U∧U⊆D ∧
   LipschitzOnWith L f U ∧ ∀ z∈U,(L:ℝ) ≤ ‖fderiv ℝ f z‖ + ε:=by
 have hdf:=(hf.continuousOn_fderiv_of_isOpen hD (by norm_num)).continuousAt
  (hD.mem_nhds hx)
 have eb:{z | ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε/2}∈𝓝 x:=by
  have hc:ContinuousAt (fun z => ‖fderiv ℝ f z - fderiv ℝ f x‖) x:=
   (hdf.sub continuousAt_const).norm
  exact hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using half_pos hε))
 obtain ⟨r,hr,bV⟩:=Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hx) eb)
 let L:ℝ≥0:=⟨‖fderiv ℝ f x‖ + ε/2,by positivity⟩
 refine ⟨ball x r,L,isOpen_ball,mem_ball_self hr,fun z hz=>(bV hz).1,?_,?_⟩
 ·apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
   (fun z hz=>(hf.differentiableOn (by norm_num) z (bV hz).1).differentiableAt
    (hD.mem_nhds (bV hz).1)) ?_ (convex_ball x r)
  intro z hz
  change ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f x‖ + ε/2
  have hn:=norm_sub_norm_le (fderiv ℝ f z) (fderiv ℝ f x)
  have iW: ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε/2:=(bV hz).2
  linarith
 ·intro z hz
  change ‖fderiv ℝ f x‖ + ε/2 ≤ ‖fderiv ℝ f z‖ + ε
  have hn:=norm_sub_norm_le (fderiv ℝ f x) (fderiv ℝ f z)
  rw [norm_sub_rev] at hn
  have iW: ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε/2:=(bV hz).2
  linarith
lemma KZ
  {D:Set ℂ} (hD:IsOpen D) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D)
  {ε:ℝ} (hε:0<ε) :
  ∃ U:ℕ->Set ℂ,∃ L:ℕ->ℝ≥0,
   (∀ n,IsOpen (U n))∧D ⊆ ⋃ n,U n ∧
   (∀ n,U n⊆D)∧(∀ n,LipschitzOnWith (L n) f (U n)) ∧
   ∀ n z,z∈U n->(L n:ℝ) ≤ ‖fderiv ℝ f z‖ + ε:=by
 classical
 rcases D.eq_empty_or_nonempty with rfl | hne
 ·refine ⟨fun _ => ∅,fun _=>0,fun _=> isOpen_empty,empty_subset _,
   fun _=>empty_subset _,fun _ => ?_,?_⟩
  ·intro z hz
   exact hz.elim
  ·simp
 let:Nonempty D:=hne.to_subtype
 choose U L hU hxU hUD i7 hbound using
  fun x:D=>aC1 hD hf hε x.property
 have ay:D ⊆ ⋃ x:D,U x:=by
  intro x hx
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
 obtain ⟨q,hq⟩:=(IsLindelof.of_coe:IsLindelof D).indexed_countable_subcover U hU ay
 exact ⟨fun n=>U (q n),fun n=>L (q n),fun n=>hU (q n),hq,
  fun n=>hUD (q n),fun n=> i7 (q n),fun n=>hbound (q n)⟩
end J
section J
open scoped ENNReal NNReal
lemma acN :
 let eM:Prop:=
  ∀ (A:Set ℂ),MeasurableSet A->(μH[1]:Measure ℂ) A < ∞ →
   ∀ (L:ℝ≥0) (f:ℂ->ℝ),LipschitzWith L f →
    AEMeasurable (fun y=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) volume ∧
    (∫⁻ y,(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) ≤
     (L:ℝ≥0∞)*(μH[1]:Measure ℂ) A
 ∀ (aP:eM) {A:Set ℂ} (hA:MeasurableSet A) (bj:(μH[1]:Measure ℂ) A < ∞) {f:ℂ->ℝ} {L:ℝ≥0} (hf:LipschitzOnWith L f A),AEMeasurable (fun t=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) volume ∧
   (∫⁻ t,(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) ≤
    (L:ℝ≥0∞)*(μH[1]:Measure ℂ) A:=by
 intro eM aP A hA bj f L hf
 obtain ⟨g,hg,he⟩:=hf.extend_real
 have uv (t:ℝ):A∩f ⁻¹' {t}=A∩g ⁻¹' {t}:=by
  ext z
  simp only [mem_inter_iff,mem_preimage,mem_singleton_iff]
  exact and_congr_right (fun hz=>by rw [he hz])
 simpa only [uv] using aP A hA bj L g hg
set_option maxHeartbeats 480000 in
lemma bfK :
 let eM:Prop:=
  ∀ (A:Set ℂ),MeasurableSet A->(μH[1]:Measure ℂ) A < ∞ →
   ∀ (L:ℝ≥0) (f:ℂ->ℝ),LipschitzWith L f →
    AEMeasurable (fun y=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) volume ∧
    (∫⁻ y,(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) ≤
     (L:ℝ≥0∞)*(μH[1]:Measure ℂ) A
 ∀ (aP:eM) {D A:Set ℂ} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D) (bj:(μH[1]:Measure ℂ) A < ∞) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D) {ε:ℝ} (hε:0<ε),(∫⁻ t,(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) ≤
   ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
    ∂(μH[1]:Measure ℂ):=by
 intro eM aP D A hD hA hAD bj f hf ε hε
 obtain ⟨U,L,hU,ay,_,i7,hbound⟩:=KZ hD hf hε
 let E:ℕ->Set ℂ:=fun n=>A∩disjointed U n
 have hE (n:ℕ):MeasurableSet (E n):=
  hA.inter (MeasurableSet.disjointed (fun n=>(hU n).measurableSet) n)
 have hEU (n:ℕ):E n⊆U n:=fun z hz=>disjointed_subset U n hz.2
 have hEA (n:ℕ):E n⊆A:=inter_subset_left
 have av:Pairwise (Disjoint on E):=by
  intro i j hij
  exact (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
 have hEq:(⋃ n,E n)=A:=by
  ext z
  simp only [E,← inter_iUnion,iUnion_disjointed,mem_inter_iff]
  exact ⟨And.left,fun hz=>⟨hz,ay (hAD hz)⟩⟩
 have ahb (n:ℕ):=acN aP (hE n)
  ((measure_mono (hEA n)).trans_lt bj) ((i7 n).mono (hEU n))
 have en (t:ℝ):(μH[0]:Measure ℂ) (A∩f ⁻¹' {t}) ≤
   ∑' n,(μH[0]:Measure ℂ) (E n∩f ⁻¹' {t}):=by
  rw [← hEq,iUnion_inter]
  exact measure_iUnion_le _
 calc
  (∫⁻ t,(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) ≤
    ∫⁻ t,∑' n,(μH[0]:Measure ℂ) (E n∩f ⁻¹' {t}):=lintegral_mono en
  _ = ∑' n,∫⁻ t,(μH[0]:Measure ℂ) (E n∩f ⁻¹' {t}):=
   lintegral_tsum (fun n=>(ahb n).1)
  _ ≤ ∑' n,(L n:ℝ≥0∞)*(μH[1]:Measure ℂ) (E n):=
   ENNReal.tsum_le_tsum (fun n=>(ahb n).2)
  _ ≤ ∑' n,∫⁻ z in E n,ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
    ∂(μH[1]:Measure ℂ):=by
   apply ENNReal.tsum_le_tsum
   intro n
   rw [← setLIntegral_const]
   apply setLIntegral_mono' (hE n)
   intro z hz
   rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_add (norm_nonneg _) hε.le]
   exact ENNReal.ofReal_le_ofReal (hbound n z (hEU n hz))
  _ = ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
    ∂(μH[1]:Measure ℂ):=by
   rw [← lintegral_iUnion hE av,hEq]
lemma bfL :
 let eM:Prop:=
  ∀ (A:Set ℂ),MeasurableSet A->(μH[1]:Measure ℂ) A < ∞ →
   ∀ (L:ℝ≥0) (f:ℂ->ℝ),LipschitzWith L f →
    AEMeasurable (fun y=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) volume ∧
    (∫⁻ y,(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) ≤
     (L:ℝ≥0∞)*(μH[1]:Measure ℂ) A
 ∀ (aP:eM) {D A:Set ℂ} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D) (bj:(μH[1]:Measure ℂ) A < ∞) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D),(∫⁻ t,(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) ≤
   ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1]:Measure ℂ):=by
 intro eM aP D A hD hA hAD bj f hf
 have hbound (n:ℕ):=bfK aP hD hA hAD bj hf
  (show 0<1/((n:ℝ)+1) by positivity)
 simp only [lintegral_add_right _ measurable_const,setLIntegral_const] at hbound
 have ht:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0):=by
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
 have hp:=ENNReal.Tendsto.mul_const ht (Or.inr bj.ne)
 have g5:=(tendsto_const_nhds (x:=
  ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1]:Measure ℂ))).add hp
 simp only [zero_mul,add_zero] at g5
 exact ge_of_tendsto g5 (Eventually.of_forall hbound)
set_option maxHeartbeats 480000 in
lemma bfM
  {D A:Set ℂ} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D)
  {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D) {ε:ℝ} (hε:0<ε) :
  volume (f '' A) ≤
   ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
    ∂(μH[1]:Measure ℂ):=by
 obtain ⟨U,L,hU,ay,_,i7,hbound⟩:=KZ hD hf hε
 let E:ℕ->Set ℂ:=fun n=>A∩disjointed U n
 have hE (n:ℕ):MeasurableSet (E n):=
  hA.inter (MeasurableSet.disjointed (fun n=>(hU n).measurableSet) n)
 have hEU (n:ℕ):E n⊆U n:=fun z hz=>disjointed_subset U n hz.2
 have av:Pairwise (Disjoint on E):=by
  intro i j hij
  exact (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
 have hEq:(⋃ n,E n)=A:=by
  ext z
  simp only [E,← inter_iUnion,iUnion_disjointed,mem_inter_iff]
  exact ⟨And.left,fun hz=>⟨hz,ay (hAD hz)⟩⟩
 calc
  volume (f '' A)=volume (⋃ n,f '' E n):=by rw [← image_iUnion,hEq]
  _ ≤ ∑' n,volume (f '' E n):=measure_iUnion_le _
  _ ≤ ∑' n,(L n:ℝ≥0∞)*(μH[1]:Measure ℂ) (E n):=by
   apply ENNReal.tsum_le_tsum
   intro n
   have h:=((i7 n).mono (hEU n)).hausdorffMeasure_image_le (d:=1) (by norm_num)
   simpa only [hausdorffMeasure_real,ENNReal.rpow_one] using h
  _ ≤ ∑' n,∫⁻ z in E n,ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
    ∂(μH[1]:Measure ℂ):=by
   apply ENNReal.tsum_le_tsum
   intro n
   rw [← setLIntegral_const]
   apply setLIntegral_mono' (hE n)
   intro z hz
   rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_add (norm_nonneg _) hε.le]
   exact ENNReal.ofReal_le_ofReal (hbound n z (hEU n hz))
  _ = ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
    ∂(μH[1]:Measure ℂ):=by
   rw [← lintegral_iUnion hE av,hEq]
lemma bfN
  {D A:Set ℂ} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D)
  (bj:(μH[1]:Measure ℂ) A < ∞)
  {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D) :
  volume (f '' A) ≤
   ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1]:Measure ℂ):=by
 have hbound (n:ℕ):=bfM hD hA hAD hf
  (show 0<1/((n:ℝ)+1) by positivity)
 simp only [lintegral_add_right _ measurable_const,setLIntegral_const] at hbound
 have ht:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0):=by
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
 have hp:=ENNReal.Tendsto.mul_const ht (Or.inr bj.ne)
 have g5:=(tendsto_const_nhds (x:=
  ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1]:Measure ℂ))).add hp
 simp only [zero_mul,add_zero] at g5
 exact ge_of_tendsto g5 (Eventually.of_forall hbound)
set_option maxHeartbeats 480000 in
lemma arM :
 let eM:Prop:=
  ∀ (A:Set ℂ),MeasurableSet A->(μH[1]:Measure ℂ) A < ∞ →
   ∀ (L:ℝ≥0) (f:ℂ->ℝ),LipschitzWith L f →
    AEMeasurable (fun y=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) volume ∧
    (∫⁻ y,(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) ≤
     (L:ℝ≥0∞)*(μH[1]:Measure ℂ) A
 ∀ (aP:eM) {D A:Set ℂ} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D) (bj:(μH[1]:Measure ℂ) A < ∞) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D),AEMeasurable (fun t=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) volume:=by
 intro eM aP D A hD hA hAD bj f hf
 have acN: ∀ (aP:eM) {A:Set ℂ} (hA:MeasurableSet A) (bj:(μH[1]:Measure ℂ) A < ∞) {f:ℂ->ℝ} {L:ℝ≥0} (hf:LipschitzOnWith L f A),AEMeasurable (fun t=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) volume∧(∫⁻ t,(μH[0]:Measure ℂ) (A∩f ⁻¹' {t}))≤(L:ℝ≥0∞)*(μH[1]:Measure ℂ) A:=@acN
 obtain ⟨U,L,hU,ay,_,i7,_⟩:=KZ hD hf zero_lt_one
 let E:ℕ->Set ℂ:=fun n=>A∩disjointed U n
 have hE (n:ℕ):MeasurableSet (E n):=
  hA.inter (MeasurableSet.disjointed (fun n=>(hU n).measurableSet) n)
 have hEU (n:ℕ):E n⊆U n:=fun z hz=>disjointed_subset U n hz.2
 have hEA (n:ℕ):E n⊆A:=inter_subset_left
 have av:Pairwise (Disjoint on E):=by
  intro i j hij
  exact (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
 have hEq:(⋃ n,E n)=A:=by
  ext z
  simp only [E,← inter_iUnion,iUnion_disjointed,mem_inter_iff]
  exact ⟨And.left,fun hz=>⟨hz,ay (hAD hz)⟩⟩
 have hm (n:ℕ):=(acN aP (hE n)
  ((measure_mono (hEA n)).trans_lt bj) ((i7 n).mono (hEU n))).1
 have a9 (n:ℕ) (t:ℝ):MeasurableSet (E n∩f ⁻¹' {t}):=by
  obtain ⟨g,hg,he⟩:=((i7 n).mono (hEU n)).extend_real
  have heq:E n∩f ⁻¹' {t}=E n∩g ⁻¹' {t}:=by
   ext z
   simp only [mem_inter_iff,mem_preimage,mem_singleton_iff]
   exact and_congr_right (fun hz=>by rw [he hz])
  rw [heq]
  exact (hE n).inter (hg.continuous.measurable (measurableSet_singleton t))
 have heq:(fun t=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) =
   (fun t => ∑' n,(μH[0]:Measure ℂ) (E n∩f ⁻¹' {t})):=by
  funext t
  rw [← hEq,iUnion_inter]
  apply measure_iUnion
  ·intro i j hij
   exact (av hij).mono inter_subset_left inter_subset_left
  ·exact fun n=>a9 n t
 rw [heq]
 exact AEMeasurable.tsum hm
lemma bfO :
 let eM:Prop:=
  ∀ (A:Set ℂ),MeasurableSet A->(μH[1]:Measure ℂ) A < ∞ →
   ∀ (L:ℝ≥0) (f:ℂ->ℝ),LipschitzWith L f →
    AEMeasurable (fun y=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) volume ∧
    (∫⁻ y,(μH[0]:Measure ℂ) (A∩f ⁻¹' {y})) ≤
     (L:ℝ≥0∞)*(μH[1]:Measure ℂ) A
 ∀ (aP:eM) {D A:Set ℂ} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D) (bj:(μH[1]:Measure ℂ) A < ∞) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D),(∫⁻ t in Ico (0:ℝ) 1,
   (μH[0]:Measure ℂ) (A∩{z | (f z:UnitAddCircle)=(t:UnitAddCircle)})) ≤
   ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1]:Measure ℂ):=by
 intro eM aP D A hD hA hAD bj f hf
 let wL (L:ℝ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∑' k:ℤ,L (t+(k:ℝ))
 let L:ℝ->ℝ≥0∞:=fun t=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})
 have akg: ∀ (L:ℝ->ℝ≥0∞) (hL:AEMeasurable L volume),(∫⁻ t in Ico (0:ℝ) 1,wL L t) = ∫⁻ t,L t:=@akg
 have bfL: ∀ (aP:eM) {D A:Set ℂ} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D) (bj:(μH[1]:Measure ℂ) A < ∞) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D),(∫⁻ t,(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) ≤ ∫⁻ z in A,ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1]:Measure ℂ):=@bfL
 have arM: ∀ (aP:eM) {D A:Set ℂ} (hD:IsOpen D) (hA:MeasurableSet A) (hAD:A⊆D) (bj:(μH[1]:Measure ℂ) A < ∞) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D),AEMeasurable (fun t=>(μH[0]:Measure ℂ) (A∩f ⁻¹' {t})) volume:=@arM
 have hm:AEMeasurable L volume:=arM aP hD hA hAD bj hf
 have aO (t:ℝ) :
   (μH[0]:Measure ℂ) (A∩{z | (f z:UnitAddCircle)=(t:UnitAddCircle)}) ≤
    wL L t:=by
  rw [ZG]
  exact measure_iUnion_le _
 exact (lintegral_mono aO).trans
  ((akg L hm).le.trans
   (bfL aP hD hA hAD bj hf))
end J
section J
open Metric
open scoped NNReal
lemma ach :
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 ContDiff ℝ (↑(⊤: ℕ∞)) (fun z:ℂ=>(ez (z:Sphere):cM)):=by
 intro ez cM
 classical
 have kM (W:Submodule ℝ cM) (e:ℂ ≃L[ℝ] W) :
   ContDiff ℝ (↑(⊤: ℕ∞)) (fun z=>(e z:cM)):=
  W.subtypeL.contDiff.comp e.contDiff
 simp only [ez,onePointEquivSphereOfFinrankEq,Homeomorph.trans_apply,
  Homeomorph.onePointCongr_apply,OnePoint.map_some,onePointHyperplaneHomeoUnitSphere,
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
 change ContDiff ℝ (↑(⊤: ℕ∞)) (stereoInvFunAux _∘_)
 apply contDiff_stereoInvFunAux.comp
 exact kM _ _
lemma ae8 :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {K:Set ℂ} (hK:IsCompact K),
 ∃ L:ℝ≥0,LipschitzOnWith L ((↑):ℂ->Sphere) K:=by
 intro gMet K hK
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 obtain ⟨R,_,hKR⟩:=hK.isBounded.exists_pos_norm_lt
 let F:ℂ->cM:=fun z=>ez (z:Sphere)
 have hF:ContDiff ℝ (↑(⊤: ℕ∞)) F:=ach
 have hd:Continuous (fun z => ‖fderiv ℝ F z‖₊):=
  (hF.continuous_fderiv (by simp)).nnnorm
 obtain ⟨L,hL⟩:=(isCompact_closedBall (0:ℂ) R).bddAbove_image hd.continuousOn
 have i7:LipschitzOnWith L F (closedBall (0:ℂ) R):=
  Convex.lipschitzOnWith_of_nnnorm_fderiv_le
   (fun _ _=>(hF.differentiable (by simp)).differentiableAt)
   (fun z hz=>hL ⟨z,hz,rfl⟩) (convex_closedBall _ _)
 refine ⟨L,?_⟩
 intro z hz w hw
 apply i7
 ·simpa only [mem_closedBall,dist_zero_right] using (hKR z hz).le
 ·simpa only [mem_closedBall,dist_zero_right] using (hKR w hw).le
lemma a2a :
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (v:cM) (hv: ‖v‖ = 1) (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z:ℂ),∃ (L:ℝ≥0) (W:Set cM),W∈𝓝 (stereoInvFunAux v (A z:cM)) ∧
   ∀ w:ℂ,stereoInvFunAux v (A w:cM)∈W →
    dist w z≤L*dist (stereoInvFunAux v (A w:cM))
     (stereoInvFunAux v (A z:cM)):=by
 intro cM v hv A z
 let F:ℂ->cM:=fun w=> stereoInvFunAux v (A w:cM)
 let g:cM->ℂ:=fun x=>A.symm (stereoToFun v x)
 have cr (w:ℂ):g (F w)=w:=by
  change A.symm (stereoToFun v (stereoInvFun hv (A w)))=w
  rw [stereo_right_inv,A.symm_apply_apply]
 have hx: ‖F z‖ = 1:=mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv (A z).property)
 have GW:innerSL ℝ v (F z)≠1:=by
  intro h
  have he:v=F z:=(inner_eq_one_iff_of_norm_eq_one hv hx).mp h
  exact stereoInvFun_ne_north_pole hv (A z) (Subtype.ext he.symm)
 have eU:IsOpen {x:cM | innerSL ℝ v x≠1}:=
  (isClosed_eq (innerSL ℝ v).continuous continuous_const).isOpen_compl
 have hg:ContDiffAt ℝ 1 g (F z):=
  A.symm.contDiff.contDiffAt.comp (F z)
   ((contDiffOn_stereoToFun (n:=1)).contDiffAt (eU.mem_nhds GW))
 obtain ⟨L,W,hW,hL⟩:=hg.exists_lipschitzOnWith
 refine ⟨L,W,hW,fun w hw => ?_⟩
 simpa only [cr] using hL.dist_le_mul (F w) hw (F z) (mem_of_mem_nhds hW)
lemma aHX (z:ℂ) :
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∃ (L:ℝ≥0) (W:Set cM),
   W∈𝓝 (ez (z:Sphere):cM) ∧
   ∀ w:ℂ,(ez (w:Sphere):cM)∈W →
    dist w z≤L*dist (ez (w:Sphere):cM)
     (ez (z:Sphere):cM):=by
 intro ez cM
 classical
 simp only [ez,onePointEquivSphereOfFinrankEq,Homeomorph.trans_apply,
  Homeomorph.onePointCongr_apply,OnePoint.map_some,onePointHyperplaneHomeoUnitSphere,
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
 apply a2a
 simp
end J
section J
open scoped ENNReal
lemma bgk (z:ℂ) :
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 0<jF z:=by
 intro jF
 unfold jF
 positivity
lemma Qw :
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 Continuous jF:=by
 intro jF
 unfold jF
 exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
  (fun z=>by positivity)
lemma aYP :
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 Integrable jF:=by
 intro jF
 have h:Integrable (fun z:ℂ=>((1:ℝ) + ‖z‖^2) ^ (-(4:ℝ)/2)):=
  integrable_rpow_neg_one_add_norm_sq (by norm_num)
 apply (h.const_mul 4).congr
 filter_upwards with z
 have he: -(4:ℝ)/2 = -(2:ℝ):=by norm_num
 rw [he,Real.rpow_neg (by positivity),Real.rpow_two]
 rfl
lemma yb :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∫⁻x,g x ∂aR =
   ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=by
 intro gBorel gBor g hg
 intro jF aR
 unfold aR;rw [lintegral_map hg OnePoint.continuous_coe.measurable]
 exact lintegral_withDensity_eq_lintegral_mul _
  Qw.measurable.ennreal_ofReal
  (hg.comp OnePoint.continuous_coe.measurable)
lemma ang {K:Set ℂ} (hK:IsCompact K) (g:ℂ->ℝ≥0∞) :
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 ∀ (aF:(∫⁻z,ENNReal.ofReal (jF z)*g z ^ 2) < ∞),(∫⁻z in K,g z ^ 2) < ∞:=by
 intro jF aF
 rcases K.eq_empty_or_nonempty with rfl | hne
 ·simp
 obtain ⟨z₀,AF,lv⟩:=hK.exists_isMinOn hne Qw.continuousOn
 let c:=ENNReal.ofReal (jF z₀)
 have hc:c≠0:=(ENNReal.ofReal_pos.mpr (bgk z₀)).ne'
 have aNh (z:ℂ) (hz:z∈K):c≤ENNReal.ofReal (jF z):=
  ENNReal.ofReal_le_ofReal (lv hz)
 have hbound:c*(∫⁻z in K,g z ^ 2) < ∞:=by
  rw [← lintegral_const_mul' c _ (by exact ENNReal.ofReal_ne_top)]
  apply lt_of_le_of_lt _ aF
  calc
   (∫⁻z in K,c*g z ^ 2) ≤
     ∫⁻z in K,ENNReal.ofReal (jF z)*g z ^ 2:=by
    apply setLIntegral_mono' hK.measurableSet
    intro z hz
    exact mul_le_mul' (aNh z hz) le_rfl
   _ ≤ ∫⁻z,ENNReal.ofReal (jF z)*g z ^ 2:=
    lintegral_mono' Measure.restrict_le_self le_rfl
 by_contra h
 have heq:(∫⁻z in K,g z ^ 2) = ∞:=top_unique (not_lt.mp h)
 simp [heq,ENNReal.mul_top hc] at hbound
lemma N8 :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (π:Sphere->Sphere) (hπ:Continuous π) {O:Set Sphere} (aU:π OnePoint.infty∉closure O) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (aF:(∫⁻x,g x ^ 2 ∂aR) < ∞),(∫⁻z in (fun z:ℂ=>π (z:Sphere)) ⁻¹' O,g (z:Sphere) ^ 2) < ∞:=by
 intro gBorel gBor π hπ O aU g hg
 intro jF aR aF
 have yb: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),∫⁻x,g x ∂aR = ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=@yb
 have ang: ∀ {K:Set ℂ} (hK:IsCompact K) (g:ℂ->ℝ≥0∞) (aF:(∫⁻z,ENNReal.ofReal (jF z)*g z ^ 2) < ∞),(∫⁻z in K,g z ^ 2) < ∞:=@ang
 have hK:IsCompact (((↑):ℂ->Sphere) ⁻¹' (π ⁻¹' closure O)):=
  oG (isClosed_closure.preimage hπ) aU
 have he:=ang hK (fun z=>g (z:Sphere))
 rw [yb _ (hg.pow_const 2)] at aF
 exact (lintegral_mono_set (preimage_mono subset_closure)).trans_lt (he aF)
end J
section J
open Metric
open scoped ENNReal NNReal
lemma bgm :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (p:Sphere),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 aR {p}=0:=by
 intro gMet gBorel gBor p
 intro jF aR
 unfold aR;rw [Measure.map_apply OnePoint.continuous_coe.measurable
  (measurableSet_singleton p)]
 cases p using OnePoint.rec with
 | infty=> simp
 | coe z =>
  have he:((↑):ℂ->Sphere) ⁻¹' {(z:Sphere)}={z}:=by
   ext w
   simp
  rw [he]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton z)
lemma OI (z:ℂ) :
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 jF z≤4:=by
 intro jF
 unfold jF;rw [div_le_iff₀ (by positivity)]
 nlinarith [sq_nonneg ‖z‖,sq_nonneg (‖z‖ ^ 2)]
set_option maxHeartbeats 480000 in
lemma aFN :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (z:ℂ),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∃ (R:ℝ),0<R ∧ ∃ K:ℝ≥0∞,K ≠ ∞ ∧
   ∀ r:ℝ≥0,(r:ℝ)<R →
    aR (ball (z:Sphere) r)≤K*(r:ℝ≥0∞) ^ 2:=by
 intro gMet gBorel gBor z
 intro jF aR
 have OI: ∀ (z:ℂ),jF z≤4:=@OI
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 obtain ⟨L,W,hW,hL⟩:=aHX z
 have hc:Continuous (fun p:Sphere=>(ez p:cM)):=
  continuous_subtype_val.comp ez.continuous
 obtain ⟨R,hR,hRW⟩:=Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hW)
 let K:ℝ≥0∞:=4*(↑(L+1):ℝ≥0∞) ^ 2*NNReal.pi
 refine ⟨R,hR,K,by dsimp [K];finiteness,?_⟩
 intro r hr
 let A:Set ℂ:=((↑):ℂ->Sphere) ⁻¹' ball (z:Sphere) r
 have hAB:A⊆closedBall z ((L+1:ℝ≥0)*r):=by
  intro w hw
  have hwR:(w:Sphere)∈ball (z:Sphere) R:=
   (ball_subset_ball hr.le) hw
  have hb:=hL w (hRW hwR)
  have hd:dist (w:Sphere) (z:Sphere)<r:=hw
  change dist w z≤(L+1:ℝ≥0)*r
  calc
   dist w z≤L*dist (w:Sphere) (z:Sphere):=hb
   _≤L*r:=mul_le_mul_of_nonneg_left hd.le L.coe_nonneg
   _≤(L+1:ℝ≥0)*r:=
    mul_le_mul_of_nonneg_right (by simp) r.coe_nonneg
 unfold aR;rw [Measure.map_apply OnePoint.continuous_coe.measurable measurableSet_ball,
  withDensity_apply _ (OnePoint.continuous_coe.measurable measurableSet_ball)]
 calc
  _ ≤ ∫⁻ _ in A,(4:ℝ≥0∞):=by
   apply lintegral_mono
   intro w
   exact (ENNReal.ofReal_le_ofReal (OI w)).trans_eq (by norm_num)
  _=4*volume A:=by simp
  _≤4*volume (closedBall z ((L+1:ℝ≥0)*r)):=
   mul_le_mul' le_rfl (measure_mono hAB)
  _=K*(r:ℝ≥0∞) ^ 2:=by
   rw [Complex.volume_closedBall]
   rw [show ENNReal.ofReal ((L+1:ℝ≥0)*r) =
    (↑(L+1):ℝ≥0∞) * ↑r from by
     rw [← NNReal.coe_mul,ENNReal.ofReal_coe_nnreal,ENNReal.coe_mul],mul_pow]
   dsimp [K]
   ring
end J
section J
open Metric
open scoped NNReal
lemma a2b :
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∀ (v:cM) (hv: ‖v‖ = 1) (A:ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z:ℂ),∃ (L:ℝ≥0) (W:Set cM),
   W∈𝓝 (stereoInvFunAux v (A z:cM)) ∧
   ∀ w u:ℂ,stereoInvFunAux v (A w:cM)∈W →
    stereoInvFunAux v (A u:cM)∈W →
    dist w u≤L*dist (stereoInvFunAux v (A w:cM))
     (stereoInvFunAux v (A u:cM)):=by
 intro cM v hv A z
 let F:ℂ->cM:=fun w=> stereoInvFunAux v (A w:cM)
 let g:cM->ℂ:=fun x=>A.symm (stereoToFun v x)
 have cr (w:ℂ):g (F w)=w:=by
  change A.symm (stereoToFun v (stereoInvFun hv (A w)))=w
  rw [stereo_right_inv,A.symm_apply_apply]
 have hx: ‖F z‖ = 1:=mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv (A z).property)
 have GW:innerSL ℝ v (F z)≠1:=by
  intro h
  have he:v=F z:=(inner_eq_one_iff_of_norm_eq_one hv hx).mp h
  exact stereoInvFun_ne_north_pole hv (A z) (Subtype.ext he.symm)
 have eU:IsOpen {x:cM | innerSL ℝ v x≠1}:=
  (isClosed_eq (innerSL ℝ v).continuous continuous_const).isOpen_compl
 have hg:ContDiffAt ℝ 1 g (F z):=
  A.symm.contDiff.contDiffAt.comp (F z)
   ((contDiffOn_stereoToFun (n:=1)).contDiffAt (eU.mem_nhds GW))
 obtain ⟨L,W,hW,hL⟩:=hg.exists_lipschitzOnWith
 refine ⟨L,W,hW,fun w u hw hu => ?_⟩
 simpa only [cr] using hL.dist_le_mul (F w) hw (F u) hu
lemma ae7 (z:ℂ) :
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 ∃ (L:ℝ≥0) (W:Set cM),
   W∈𝓝 (ez (z:Sphere):cM) ∧
   ∀ w u:ℂ,(ez (w:Sphere):cM)∈W →
    (ez (u:Sphere):cM)∈W →
    dist w u≤L*dist (ez (w:Sphere):cM)
     (ez (u:Sphere):cM):=by
 intro ez cM
 classical
 simp only [ez,onePointEquivSphereOfFinrankEq,Homeomorph.trans_apply,
  Homeomorph.onePointCongr_apply,OnePoint.map_some,onePointHyperplaneHomeoUnitSphere,
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
 apply a2b
 simp
lemma aGa :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ (z:ℂ),
 ∃ (B:ℝ≥0) (V:Set ℂ),IsOpen V∧z∈V ∧
   LipschitzOnWith B finiteCoord (((↑):ℂ->Sphere) '' V):=by
 intro gMet z
 let ez :
   Sphere ≃ₜ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1:=
  onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)
 let cM:=EuclideanSpace ℝ (Fin 3)
 obtain ⟨B,W,hW,hB⟩:=ae7 z
 have hc:Continuous (fun w:ℂ=>(ez (w:Sphere):cM)):=
  continuous_subtype_val.comp (ez.continuous.comp OnePoint.continuous_coe)
 obtain ⟨V,hVW,hV,hzV⟩:=_root_.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hW)
 refine ⟨B,V,hV,hzV,LipschitzOnWith.of_dist_le_mul ?_⟩
 rintro _ ⟨w,hw,rfl⟩ _ ⟨u,hu,rfl⟩
 change dist w u≤(B:ℝ) *
  dist (ez (w:Sphere):cM) (ez (u:Sphere):cM)
 exact hB w u (hVW hw) (hVW hu)
lemma aeY :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {A:Set ℂ} (hA:IsCompact A),
 ∃ B:ℝ≥0,LipschitzOnWith B finiteCoord (((↑):ℂ->Sphere) '' A):=by
 intro gMet A hA
 apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hA.image OnePoint.continuous_coe)
 rintro _ ⟨z,hz,rfl⟩
 obtain ⟨B,V,hV,hzV,hBV⟩:=aGa z
 refine ⟨B,((↑):ℂ->Sphere) '' V,mem_nhdsWithin_of_mem_nhds ?_,hBV⟩
 exact (OnePoint.isOpenEmbedding_coe.isOpenMap V hV).mem_nhds ⟨z,hzV,rfl⟩
end J
section J
open scoped ENNReal NNReal Classical
lemma bgl :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ {A:Set ℂ} (hA:MeasurableSet A) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 (∫⁻ p in ((↑):ℂ->Sphere) '' A,g p ∂aR) =
   ∫⁻ z in A,ENNReal.ofReal (jF z)*g (z:Sphere):=by
 intro gBorel gBor A hA g hg
 intro jF aR
 have yb: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),∫⁻x,g x ∂aR = ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=@yb
 have hm:MeasurableSet (((↑):ℂ->Sphere) '' A):=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hA
 rw [← lintegral_indicator hm,yb _ (hg.indicator hm),
  ← lintegral_indicator hA]
 apply lintegral_congr
 intro z
 by_cases hz:z∈A <;> simp [hz]
lemma A5 :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) {g:Sphere->ℝ≥0∞} (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 Measurable (gL B g):=by
 intro gBorel gBor B g hg
 intro jF gL
 exact (measurable_const.mul Qw.measurable.ennreal_ofReal).mul
  (hg.comp OnePoint.continuous_coe.measurable)
set_option maxHeartbeats 480000 in
lemma ao3 :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 (∫⁻ z,gL B g z ^ 2) ≤
   (4*(B:ℝ≥0∞) ^ 2) * ∫⁻ p,g p ^ 2 ∂aR:=by
 intro gBorel gBor B g hg
 intro jF aR gL
 have yb: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),∫⁻x,g x ∂aR = ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=@yb
 have OI: ∀ (z:ℂ),jF z≤4:=@OI
 rw [yb _ (hg.pow_const 2)]
 calc
  _ ≤ ∫⁻ z:ℂ,(4*(B:ℝ≥0∞) ^ 2) *
    (ENNReal.ofReal (jF z)*g (z:Sphere) ^ 2):=by
   apply lintegral_mono
   intro z
   have ha:ENNReal.ofReal (jF z)≤4:=
    (ENNReal.ofReal_le_ofReal (OI z)).trans_eq (by norm_num)
   calc
    gL B g z ^ 2=(B:ℝ≥0∞) ^ 2 *
      ((ENNReal.ofReal (jF z)) ^ 2*g (z:Sphere) ^ 2):=by
     simp only [gL,mul_pow,mul_assoc]
    _≤(B:ℝ≥0∞) ^ 2*((4*ENNReal.ofReal (jF z)) *
      g (z:Sphere) ^ 2):=by
     have ha2:ENNReal.ofReal (jF z) ^ 2 ≤
       4*ENNReal.ofReal (jF z):=by
      simpa only [pow_two] using
       mul_le_mul' ha (le_refl (ENNReal.ofReal (jF z)))
     exact mul_le_mul' le_rfl (mul_le_mul' ha2 le_rfl)
    _=_:=by ring
  _=_:=lintegral_const_mul' _ _ (by finiteness)
lemma Ek :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 ∀ (bj:(∫⁻ p,g p ^ 2 ∂aR) < ∞),(∫⁻ z,gL B g z ^ 2) < ∞:=by
 intro gBorel gBor B g hg
 intro jF aR gL bj
 exact (ao3 B g hg).trans_lt
  (ENNReal.mul_lt_top (by finiteness) bj)
end J
section J
open scoped ENNReal NNReal
lemma Ix :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 Measurable finiteCoord:=by
 intro gMet gBorel gBor
 classical
 obtain ⟨j,hj,he⟩:=OnePoint.isOpenEmbedding_coe.measurableEmbedding.exists_measurable_extend
  (measurable_id (α:=ℂ)) (fun _=> inferInstance)
 have nc:({OnePoint.infty}:Set Sphere).piecewise (fun _=>(0:ℂ)) j=finiteCoord:=by
  funext p
  cases p using OnePoint.rec with
  | infty=> simp [finiteCoord]
  | coe z =>
   simpa only [mem_singleton_iff,OnePoint.coe_ne_infty,not_false_eq_true,piecewise_eq_of_notMem,
    fP,comp_apply,id_eq] using congrFun he z
 rw [← nc]
 exact measurable_const.piecewise (measurableSet_singleton _) hj
lemma Nw :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (L:ℝ≥0) {A:Set ℂ} (hA:MeasurableSet A) {k:ℂ->ℝ≥0∞} (hk:Measurable k),
 let yd (L:ℝ≥0) (A:Set ℂ) (k:ℂ->ℝ≥0∞):Sphere->ℝ≥0∞:=
  fun y=>(L:ℝ≥0∞)*(((↑):ℂ->Sphere) '' A).indicator (fun y=>k (finiteCoord y)) y
 Measurable (yd L A k):=by
 intro gBorel gBor L A hA k hk
 intro yd
 exact measurable_const.mul ((hk.comp Ix).indicator
  (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hA))
lemma a2T (L:ℝ≥0) (A:Set ℂ) (k:ℂ->ℝ≥0∞) (z:ℂ) :
 let yd (L:ℝ≥0) (A:Set ℂ) (k:ℂ->ℝ≥0∞):Sphere->ℝ≥0∞:=
  fun y=>(L:ℝ≥0∞)*(((↑):ℂ->Sphere) '' A).indicator (fun y=>k (finiteCoord y)) y
 yd L A k (z:Sphere)=(L:ℝ≥0∞)*A.indicator k z:=by
 intro yd
 classical
 by_cases hz:z∈A <;> simp [yd,hz]
set_option maxHeartbeats 480000 in
lemma WW :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (L:ℝ≥0) {A:Set ℂ} (hA:MeasurableSet A) {k:ℂ->ℝ≥0∞} (hk:Measurable k) (aF:(∫⁻ z in A,k z ^ 2) < ∞),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let yd (L:ℝ≥0) (A:Set ℂ) (k:ℂ->ℝ≥0∞):Sphere->ℝ≥0∞:=
  fun y=>(L:ℝ≥0∞)*(((↑):ℂ->Sphere) '' A).indicator (fun y=>k (finiteCoord y)) y
 (∫⁻ y,yd L A k y ^ 2 ∂aR) < ∞:=by
 intro gBorel gBor L A hA k hk aF
 intro jF aR yd
 have yb: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),∫⁻x,g x ∂aR = ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=@yb
 have Nw: ∀ (L:ℝ≥0) {A:Set ℂ} (hA:MeasurableSet A) {k:ℂ->ℝ≥0∞} (hk:Measurable k),Measurable (yd L A k):=@Nw
 have a2T: ∀ (L:ℝ≥0) (A:Set ℂ) (k:ℂ->ℝ≥0∞) (z:ℂ),yd L A k (z:Sphere)=(L:ℝ≥0∞)*A.indicator k z:=@a2T
 have OI: ∀ (z:ℂ),jF z≤4:=@OI
 rw [yb _ ((Nw L hA hk).pow_const 2)]
 simp_rw [a2T]
 have hb:(∫⁻ z,ENNReal.ofReal (jF z)*((L:ℝ≥0∞)*A.indicator k z) ^ 2) ≤
   (4:ℝ≥0∞)*(L:ℝ≥0∞) ^ 2 * ∫⁻ z in A,k z ^ 2:=by
  calc
   _ ≤ ∫⁻ z,((4:ℝ≥0∞)*(L:ℝ≥0∞) ^ 2)*A.indicator (fun z=>k z ^ 2) z:=by
    apply lintegral_mono
    intro z
    by_cases hz:z∈A
    ·simp only [indicator_of_mem hz,mul_pow]
     have hD:ENNReal.ofReal (jF z)≤4:=
      (ENNReal.ofReal_le_ofReal (OI z)).trans_eq (by norm_num)
     simpa only [mul_assoc] using mul_le_mul' hD (le_refl ((L:ℝ≥0∞) ^ 2*k z ^ 2))
    ·simp only [indicator_of_notMem hz,mul_zero,zero_pow (by norm_num:(2:ℕ)≠0)]
     exact le_rfl
   _=_:=by rw [lintegral_const_mul' _ _ (by finiteness),lintegral_indicator hA]
 exact hb.trans_lt (ENNReal.mul_lt_top (by finiteness) aF)
end J
section J
open scoped NNReal
lemma Rk :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ (π:Sphere->Sphere) (hπ:Continuous π) (G V:Set Sphere) (aU:π OnePoint.infty∉closure V),
 ∃ L:ℝ≥0,LipschitzOnWith L finiteCoord
   (((↑):ℂ->Sphere) '' (((↑):ℂ->Sphere) ⁻¹' G ∩
    (fun z:ℂ=>π (z:Sphere)) ⁻¹' V)):=by
 intro gMet π hπ G V aU
 have hK:IsCompact (((↑):ℂ->Sphere) ⁻¹' (π ⁻¹' closure V)):=
  oG (isClosed_closure.preimage hπ) aU
 obtain ⟨L,hL⟩:=aeY hK
 refine ⟨L,hL.mono (image_mono ?_)⟩
 intro z hz
 exact subset_closure hz.2
lemma Od
  {G U V:Set Sphere} (e:G ≃ₜ U) (π:Sphere->Sphere)
  (he: ∀ y:G,(e y).val=π y.val)
  (aU:π OnePoint.infty∉V) :
  ∀ x∈U∩V,∃ z:ℂ,
   z∈(((↑):ℂ->Sphere) ⁻¹' G∩(fun z:ℂ=>π (z:Sphere)) ⁻¹' V) ∧
   π (z:Sphere)=x:=by
 intro x hx
 let y:=e.symm ⟨x,hx.1⟩
 have hy:π y.val=x:=by rw [← he y];exact congrArg Subtype.val (e.apply_symm_apply _)
 have hyG:y.val∈G:=y.property
 cases hp:y.val using OnePoint.rec with
 | infty =>
  have hyV:π y.val∈V:=hy.symm ▸ hx.2
  exact (aU (by simpa only [hp] using hyV)).elim
 | coe z =>
  refine ⟨z,⟨?_,?_⟩,?_⟩
  ·simpa only [mem_preimage,← hp] using hyG
  ·change π (z:Sphere)∈V
   rw [← hp,hy]
   exact hx.2
  ·rw [← hp]
   exact hy
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma anz (γ:C(unitInterval,X)) (x:X) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 iO γ x =
   ∑' t:unitInterval,if t ≠ ⊤ ∧ γ t=x then (1:ℝ≥0∞) else 0:=by
 intro Bz mv u4 iO
 have O8 (γ:C(unitInterval,X)) (x:X):mv γ x = ∑' t:unitInterval,if γ t=x then (1:ℝ≥0∞) else 0:=O8 (γ:=γ) (x:=x)
 unfold iO;rw [O8,ENNReal.tsum_eq_add_tsum_ite ⊤]
 have aH:u4 γ x ≠ ∞:=by
  unfold u4
  split <;> simp
 change u4 γ x+_ - u4 γ x=_
 rw [ENNReal.add_sub_cancel_left aH]
 apply tsum_congr
 intro t
 by_cases ht:t = ⊤ <;> simp [ht]
lemma bjh (γ:C(unitInterval,X)) (x:X) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 mv γ x=iO γ x+u4 γ x:=by
 intro Bz mv u4 iO
 have anz (γ:C(unitInterval,X)) (x:X):iO γ x = ∑' t:unitInterval,if t ≠ ⊤ ∧ γ t=x then (1:ℝ≥0∞) else 0:=anz (γ:=γ) (x:=x)
 have O8 (γ:C(unitInterval,X)) (x:X):mv γ x = ∑' t:unitInterval,if γ t=x then (1:ℝ≥0∞) else 0:=O8 (γ:=γ) (x:=x)
 rw [O8,ENNReal.tsum_eq_add_tsum_ite ⊤,
  anz,add_comm]
 congr 1
 apply tsum_congr
 intro t
 by_cases ht:t = ⊤ <;> simp [ht]
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma a41 :
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 Measurable (fun q:C(unitInterval,X) × X=>u4 q.1 q.2):=by
 intro u4
 unfold u4
 exact measurable_const.ite
  ((isClosed_eq ((continuous_eval_const ⊤).comp continuous_fst) continuous_snd).measurableSet)
  measurable_const
end J
section J
open scoped ENNReal Classical
variable {X D:Type} [MetricSpace X] [MeasurableSpace D]
lemma Pu (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)) {A:Set D} (hA:MeasurableSet A) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 let qy {X:Type} {D:Type} [MetricSpace X] [MeasurableSpace D] (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)):Measure D:=
  Measure.sum (fun s=>(c s*iO γ (p s)) • Measure.dirac s)
 qy p c γ A =
   ∑' s,(c s*iO γ (p s))*A.indicator 1 s:=by
 intro Bz mv u4 iO qy
 simp only [qy,Measure.sum_apply _ hA,Measure.smul_apply,
  smul_eq_mul,Measure.dirac_apply' _ hA]
lemma asv (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 let qy {X:Type} {D:Type} [MetricSpace X] [MeasurableSpace D] (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)):Measure D:=
  Measure.sum (fun s=>(c s*iO γ (p s)) • Measure.dirac s)
 qy p c γ univ = ∑' s,c s*iO γ (p s):=by
 intro Bz mv u4 iO qy
 have Pu (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)) {A:Set D} (hA:MeasurableSet A):qy p c γ A = ∑' s,(c s*iO γ (p s))*A.indicator 1 s:=Pu (p:=p) (c:=c) (γ:=γ) (A:=A) (hA:=hA)
 simp only [Pu p c γ MeasurableSet.univ,indicator_univ,
  Pi.one_apply,mul_one]
lemma a2e (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)) (f:D->ℝ≥0∞) (hf:Measurable f) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 let qy {X:Type} {D:Type} [MetricSpace X] [MeasurableSpace D] (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)):Measure D:=
  Measure.sum (fun s=>(c s*iO γ (p s)) • Measure.dirac s)
 ∫⁻ s,f s ∂qy p c γ =
   ∑' s,(c s*iO γ (p s))*f s:=by
 intro Bz mv u4 iO qy
 unfold qy;rw [lintegral_sum_measure]
 simp only [lintegral_smul_measure,lintegral_dirac' _ hf,smul_eq_mul]
end J
section J
open scoped ENNReal Classical
lemma OG (e:ℕ ↪ ℕ) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let nm:bC:=Sum.inl ()
 let yG (e:ℕ ↪ ℕ) (θ:ℕ->bC) (k:ℕ):bC:=
  if h: ∃ i,e i=k then θ h.choose else nm
 ∀ (θ:ℕ->bC) (i:ℕ),yG e θ (e i)=θ i:=by
 intro y1 g2 bC nm yG θ i
 have h: ∃ j,e j=e i:=⟨i,rfl⟩
 have hi:h.choose=i:=e.injective h.choose_spec
 simp only [yG,dif_pos h,hi]
lemma Zd (e:ℕ ↪ ℕ) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let nm:bC:=Sum.inl ()
 let yG (e:ℕ ↪ ℕ) (θ:ℕ->bC) (k:ℕ):bC:=
  if h: ∃ i,e i=k then θ h.choose else nm
 ∀ (θ:ℕ->bC) {k:ℕ} (hk:k∉Set.range e),yG e θ k=nm:=by
 intro y1 g2 bC nm yG θ k hk
 exact dif_neg hk
set_option maxHeartbeats 480000 in
lemma YK {X:Type} [TopologicalSpace X] (B:Set X) (e:ℕ ↪ ℕ) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let nm:bC:=Sum.inl ()
 let yG (e:ℕ ↪ ℕ) (θ:ℕ->bC) (k:ℕ):bC:=
  if h: ∃ i,e i=k then θ h.choose else nm
 let pG {X:Type} [TopologicalSpace X] (e:ℕ ↪ ℕ)
   (Γ:b5 X):b5 X:=(Γ.1,yG e Γ.2)
 ∀ (Γ:b5 X),ej B (pG e Γ)=ej B Γ:=by
 intro y1 g2 bC c7 dO b5 Oq ej nm yG pG Γ
 have OG: ∀ (e:ℕ ↪ ℕ) (θ:ℕ->bC) (i:ℕ),yG e θ (e i)=θ i:=@OG
 have Zd: ∀ (e:ℕ ↪ ℕ) (θ:ℕ->bC) {k:ℕ} (hk:k∉Set.range e),yG e θ k=nm:=@Zd
 ext t
 constructor
 ·rintro ⟨ht,la⟩
  refine ⟨ht,fun i => ?_⟩
  simpa only [pG,OG] using la (e i)
 ·rintro ⟨ht,la⟩
  refine ⟨ht,fun k => ?_⟩
  by_cases hk:k∈Set.range e
  ·obtain ⟨i,rfl⟩:=hk
   simpa only [pG,OG] using la i
  ·left
   simp only [pG,Zd e Γ.2 hk,nm,
    c7,Sum.elim_inl]
   exact le_top
lemma bdp {X:Type} [MetricSpace X] (B:Set X) (e:ℕ ↪ ℕ) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let gS {X:Type} [MetricSpace X] (B:Set X) (Γ:b5 X):Set X:=
  Γ.1 '' ej B Γ
 let nm:bC:=Sum.inl ()
 let yG (e:ℕ ↪ ℕ) (θ:ℕ->bC) (k:ℕ):bC:=
  if h: ∃ i,e i=k then θ h.choose else nm
 let pG {X:Type} [TopologicalSpace X] (e:ℕ ↪ ℕ)
   (Γ:b5 X):b5 X:=(Γ.1,yG e Γ.2)
 ∀ (Γ:b5 X),gS B (pG e Γ)=gS B Γ:=by
 intro y1 g2 bC c7 dO b5 Oq ej gS nm yG pG Γ
 have YK: ∀ {X:Type} [TopologicalSpace X] (B:Set X) (e:ℕ ↪ ℕ) (Γ:b5 X),ej B (pG e Γ)=ej B Γ:=@YK
 unfold gS;rw [YK]
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma bdx {Z:Type} (B:Set X) (I:Set unitInterval) (R:Set (Z × X)) (P:Set X) (e:ℕ ↪ ℕ) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let jD {X:Type} {Y:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) (R:Set (Y × X))
   (P:Set X):Set (b5 X × Y):=
  {q | ∃ t∈ej B q.1,t∈I∧(q.2,q.1.1 t)∈R∧q.1.1 t∉P}
 let nm:bC:=Sum.inl ()
 let yG (e:ℕ ↪ ℕ) (θ:ℕ->bC) (k:ℕ):bC:=
  if h: ∃ i,e i=k then θ h.choose else nm
 let pG {X:Type} [TopologicalSpace X] (e:ℕ ↪ ℕ)
   (Γ:b5 X):b5 X:=(Γ.1,yG e Γ.2)
 ∀ (Γ:b5 X) (z:Z),(pG e Γ,z)∈jD B I R P ↔
   (Γ,z)∈jD B I R P:=by
 intro y1 g2 bC c7 dO b5 Oq ej jD nm yG pG Γ z
 have YK: ∀ {X:Type} [TopologicalSpace X] (B:Set X) (e:ℕ ↪ ℕ) (Γ:b5 X),ej B (pG e Γ)=ej B Γ:=@YK
 change (∃ t∈ej B (pG e Γ),
  t∈I∧(z,Γ.1 t)∈R∧Γ.1 t∉P) ↔ _
 rw [YK]
 rfl
end J
section J
open scoped ENNReal Classical
lemma aqY :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let aiX (n:ℕ) (l:Fin (n+1)->ℕ)
   (p:(Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval):bC:=
  Sum.inr ⟨n,l,p⟩
 let l0 (N: ∀ n:ℕ,(Fin (n+1)->ℕ)->Set (Fin (n+1)->UnitAddCircle)) :
   Set bC:=
  ⋃ n,⋃ l,aiX n l '' (N n l ×ˢ (univ:Set (unitInterval × unitInterval)))
 let cD:=Σ n:ℕ,(Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle)
 let kk (q:g2):cD:=⟨q.1,q.2.1,q.2.2.1⟩
 let qv (q:g2):bC:=Sum.inr q
 let pI (f:cD->ℝ≥0∞) (n:ℕ)
   (l:Fin (n+1)->ℕ):Set (Fin (n+1)->UnitAddCircle):=
  {t | f ⟨n,l,t⟩ = ∞}
 ∀ (f:cD->ℝ≥0∞) (q:g2) (hq:f (kk q) = ∞),qv q∈l0 (pI f):=by
 intro y1 g2 bC aiX l0 cD kk qv pI f q hq
 apply mem_iUnion.mpr
 refine ⟨q.1,mem_iUnion.mpr ⟨q.2.1,?_⟩⟩
 refine ⟨q.2.2,⟨hq,mem_univ _⟩,?_⟩
 rfl
end J
section J
open scoped ENNReal
variable {Y D:Type} [MetricSpace Y] [TopologicalSpace D]
 [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace D] [BorelSpace D]
omit [TopologicalSpace D] [BorelSpace D] in
lemma ast (c:D->ℝ≥0∞) :
 let rx {D:Type} [MeasurableSpace D] (c:D->ℝ≥0∞):Measure D:=
  Measure.sum (fun s=>(c s) ^ 2 • Measure.dirac s)
 rx c univ = ∑' s,(c s) ^ 2:=by
 intro rx
 simp only [rx,Measure.sum_apply _ MeasurableSet.univ,
  Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
omit [TopologicalSpace D] [BorelSpace D] in
lemma a2d (c:D->ℝ≥0∞) (f:D->ℝ≥0∞) (hf:Measurable f) :
 let rx {D:Type} [MeasurableSpace D] (c:D->ℝ≥0∞):Measure D:=
  Measure.sum (fun s=>(c s) ^ 2 • Measure.dirac s)
 ∫⁻ s,f s ∂rx c = ∑' s,(c s) ^ 2*f s:=by
 intro rx
 unfold rx;rw [lintegral_sum_measure]
 simp only [lintegral_smul_measure,lintegral_dirac' _ hf,smul_eq_mul]
end J
section J
open scoped ENNReal Classical
variable {X Y D:Type} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
 [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
 [MeasurableSpace D] [BorelSpace D] [MeasurableSingletonClass D]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
 [MeasurableSpace C(unitInterval,Y)] [BorelSpace C(unitInterval,Y)]
 [SecondCountableTopology X] [Countable D]
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)]
 [BorelSpace C(unitInterval,X)] [SecondCountableTopology X] [TopologicalSpace D]
 [BorelSpace D] [Countable D] in
lemma asu (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)) (s:D) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 let qy {X:Type} {D:Type} [MetricSpace X] [MeasurableSpace D] (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)):Measure D:=
  Measure.sum (fun s=>(c s*iO γ (p s)) • Measure.dirac s)
 qy p c γ {s}=c s*iO γ (p s):=by
 intro Bz mv u4 iO qy
 have Pu (p:D->X) (c:D->ℝ≥0∞) (γ:C(unitInterval,X)) {A:Set D} (hA:MeasurableSet A):qy p c γ A = ∑' s,(c s*iO γ (p s))*A.indicator 1 s:=Pu (p:=p) (c:=c) (γ:=γ) (A:=A) (hA:=hA)
 classical
 rw [Pu p c γ (measurableSet_singleton s)]
 simp [Set.indicator]
end J
section J
open scoped ENNReal
variable {X Y D:Type} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
 [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
 [MeasurableSpace D] [BorelSpace D] [MeasurableSingletonClass D]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
 [MeasurableSpace C(unitInterval,Y)] [BorelSpace C(unitInterval,Y)]
 [SecondCountableTopology X] [Countable D]
omit [TopologicalSpace D] [BorelSpace D] [Countable D] in
lemma ass (c:D->ℝ≥0∞) (s:D) :
 let rx {D:Type} [MeasurableSpace D] (c:D->ℝ≥0∞):Measure D:=
  Measure.sum (fun s=>(c s) ^ 2 • Measure.dirac s)
 rx c {s}=(c s) ^ 2:=by
 intro rx
 classical
 simp only [rx,Measure.sum_apply _ (measurableSet_singleton s),
  Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton s)]
 simp [Set.indicator]
end J
section J
open scoped ENNReal
variable {X:Type} [TopologicalSpace X]
omit [TopologicalSpace X] in
lemma biA (H:ℕ->Set (UnitAddCircle × X)) (x:X) (hx: ∀ i,volume {t:UnitAddCircle | (t,x)∈H i}=0) :
 let cD:=Σ n:ℕ,(Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle)
 let cE:=Σ n:ℕ,Fin (n+1)->ℕ
 let mq (i:cE) (t:Fin (i.1+1)->UnitAddCircle):cD:=
  ⟨i.1,i.2,t⟩
 let yL {X:Type} (H:ℕ->Set (UnitAddCircle × X)) (x:X):Set cD:=
  {q | ∃ j:Fin (q.1+1),(q.2.2 j,x)∈H (q.2.1 j)}
 ∀ (i:cE),volume (mq i ⁻¹' yL H x)=0:=by
 intro cD cE mq yL i
 have heq:mq i ⁻¹' yL H x =
   ⋃ j:Fin (i.1+1),{t:Fin (i.1+1)->UnitAddCircle | (t j,x)∈H (i.2 j)}:=by
  ext t
  simp only [mem_iUnion]
  rfl
 rw [heq]
 apply measure_iUnion_null
 intro j
 exact Measure.pi_eval_preimage_null (fun _:Fin (i.1+1) =>
  (volume:Measure UnitAddCircle)) (hx (i.2 j))
end J
section J
open scoped ENNReal Classical
lemma Ff {D:Type} {a b:D->ℝ≥0∞} (h: ∀ s,a s≤b s) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 a≤a8 b:=by
 intro a8
 apply ENNReal.rpow_le_rpow _ (by norm_num)
 exact ENNReal.tsum_le_tsum (fun s=>pow_le_pow_left' (h s) 2)
lemma acI {D:Type} [Countable D] (a b:D->ℝ≥0∞) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 (a+b)≤a8 a+a8 b:=by
 intro a8
 let:MeasurableSpace D:=⊤
 have h:=ENNReal.lintegral_Lp_add_le (μ:=Measure.count)
  (p:=(2:ℝ)) (measurable_of_countable a).aemeasurable
  (measurable_of_countable b).aemeasurable (by norm_num)
 simpa only [ENNReal.rpow_two,lintegral_count,a8] using h
lemma axT {D X:Type} (p:D->X) (hp:Function.Injective p) (x:X) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 a8 (fun s=> if x=p s then 1 else 0)≤1:=by
 intro a8
 classical
 by_cases ht: ∃ t,p t=x
 ·obtain ⟨t,ht⟩:=ht
  have he:(fun s=> if x=p s then (1:ℝ≥0∞) else 0) =
    fun s=> if s=t then 1 else 0:=by
   funext s
   simp only [← ht,hp.eq_iff,eq_comm]
  simp [he,a8]
 ·have he:(fun s=> if x=p s then (1:ℝ≥0∞) else 0)=fun _=>0:=by
   funext s
   rw [if_neg (fun h=>ht ⟨s,h.symm⟩)]
  simp [he,a8]
lemma ZC {A:Type} [Countable A] (a b:A->ℝ≥0∞) :
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 (∑' x,a x*b x)≤a8 a*a8 b:=by
 intro a8
 let:MeasurableSpace A:=⊤
 have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq (μ:=Measure.count)
  (p:=(2:ℝ)) (q:=(2:ℝ)) (by constructor <;> norm_num)
  (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable
 simpa only [Pi.mul_apply,ENNReal.rpow_two,lintegral_count,a8] using h
end J
lemma aqb {I J:Type} [Fintype I] [Fintype J]
  (e:J->I) (he:Injective e) :
  MeasurePreserving (fun θ:I->UnitAddCircle=>θ∘e) volume volume:=by
 let f:(I->UnitAddCircle) →+ (J->UnitAddCircle):=
  {toFun:=fun θ=>θ∘e
   map_zero':=rfl
   map_add':=fun _ _=>rfl}
 have ar:Surjective f:=by
  intro θ
  refine ⟨Function.extend e θ (fun _=>0),?_⟩
  funext j
  exact he.extend_apply θ (fun _=>0) j
 apply AddMonoidHom.measurePreserving (f:=f)
  (by exact continuous_pi fun j=>continuous_apply (e j)) ar
 change (Measure.pi (fun _:I=>(volume:Measure UnitAddCircle))) univ =
  (Measure.pi (fun _:J=>(volume:Measure UnitAddCircle))) univ
 simp [Measure.pi_univ,AddCircle.measure_univ]
section J
open TopologicalSpace Metric
lemma aZ4 {X:Type} [MetricSpace X] :
  IsClosed {K:NonemptyCompacts X | IsConnected (K:Set X)}:=by
 apply isOpen_compl_iff.mp
 apply isOpen_iff_forall_mem_open.mpr
 intro K hK
 have hn: ¬ IsPreconnected (K:Set X):=fun h=>hK ⟨K.nonempty,h⟩
 rw [isPreconnected_iff_subset_of_fully_disjoint_closed K.isCompact.isClosed] at hn
 push Not at hn
 obtain ⟨A,B,hA,hB,ay,av,hnA,hnB⟩:=hn
 obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩:=normal_separation hA hB av
 have hKU:((K:Set X)∩U).Nonempty:=by
  obtain ⟨x,hx,hxB⟩:=not_subset.mp hnB
  exact ⟨x,hx,hAU ((ay hx).resolve_right hxB)⟩
 have hKV:((K:Set X)∩V).Nonempty:=by
  obtain ⟨x,hx,hxA⟩:=not_subset.mp hnA
  exact ⟨x,hx,hBV ((ay hx).resolve_left hxA)⟩
 let N:Set (NonemptyCompacts X):=
  {L | (L:Set X)⊆U∪V} ∩
   ({L | ((L:Set X)∩U).Nonempty}∩{L | ((L:Set X)∩V).Nonempty})
 refine ⟨N,?_,?_,?_⟩
 ·intro L hL a1
  obtain ⟨x,_,hxU,hxV⟩:=a1.isPreconnected U V hU hV hL.1 hL.2.1 hL.2.2
  exact Set.disjoint_left.mp hUV hxU hxV
 ·exact (NonemptyCompacts.isOpen_subsets_of_isOpen (hU.union hV)).inter
   ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).inter
    (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV))
 ·exact ⟨ay.trans (union_subset_union hAU hBV),hKU,hKV⟩
lemma Wx {X:Type} [MetricSpace X] :
  IsClosed {p:X × NonemptyCompacts X | p.1∈(p.2:Set X)}:=by
 have heq:{p:X × NonemptyCompacts X | p.1∈(p.2:Set X)} =
   {p | infDist p.1 (p.2:Set X)=0}:=by
  ext p
  exact p.2.isCompact.isClosed.mem_iff_infDist_zero p.2.nonempty
 rw [heq]
 exact isClosed_eq Metric.lipschitz_infDist.continuous continuous_const
lemma aZ2
  {X T:Type} [TopologicalSpace X] [TopologicalSpace T]
  {R:Set (X × T)} (hR:IsClosed R) :
  IsClosed {p:NonemptyCompacts X × T | ∀ x∈(p.1:Set X),(x,p.2)∈R}:=by
 let F:NonemptyCompacts X × T->Compacts (X × T):=
  fun p=>p.1.toCompacts ×ˢ ({p.2}:Compacts T)
 have hF:Continuous F:=by
  dsimp [F]
  fun_prop
 have heq:{p:NonemptyCompacts X × T | ∀ x∈(p.1:Set X),(x,p.2)∈R} =
   F ⁻¹' {K:Compacts (X × T) | (K:Set (X × T))⊆R}:=by
  ext p
  constructor
  ·intro h
   rintro ⟨x,t⟩ ⟨hx,ht⟩
   have ht':t=p.2:=ht
   subst t
   exact h x hx
  ·intro h x hx
   exact h ⟨hx,rfl⟩
 rw [heq]
 exact (Compacts.isClosed_subsets_of_isClosed hR).preimage hF
set_option maxHeartbeats 480000 in
lemma a0f {X T:Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace T] {R:Set (X × T)} (hR:IsClosed R) (ε:ℝ) :
 let Yd {X T:Type} [PseudoMetricSpace X]
   (R:Set (X × T)) (ε:ℝ):Set (X × T):=
  {p | ∃ K:NonemptyCompacts X,IsConnected (K:Set X)∧p.1∈(K:Set X) ∧
   (∀ x∈(K:Set X),(x,p.2)∈R) ∧
    ∃ u∈(K:Set X),∃ v∈(K:Set X),ε≤dist u v}
 IsClosed (Yd R ε):=by
 intro Yd
 let F:Set ((X × T) × (NonemptyCompacts X × (X × X))):=
  {p | IsConnected (p.2.1:Set X)∧p.1.1∈(p.2.1:Set X) ∧
   (∀ x∈(p.2.1:Set X),(x,p.1.2)∈R) ∧
    p.2.2.1∈(p.2.1:Set X)∧p.2.2.2∈(p.2.1:Set X) ∧
     ε≤dist p.2.2.1 p.2.2.2}
 have hF:IsClosed F:=
  (aZ4.preimage continuous_snd.fst).inter
   ((Wx.preimage
    (continuous_fst.fst.prodMk continuous_snd.fst)).inter
   ((aZ2 hR |>.preimage
    (continuous_snd.fst.prodMk continuous_fst.snd)).inter
   ((Wx.preimage
    (continuous_snd.snd.fst.prodMk continuous_snd.fst)).inter
   ((Wx.preimage
    (continuous_snd.snd.snd.prodMk continuous_snd.fst)).inter
   (isClosed_le continuous_const (continuous_snd.snd.fst.dist continuous_snd.snd.snd))))))
 have heq:Yd R ε=Prod.fst '' F:=by
  ext p
  constructor
  ·rintro ⟨K,hK,hx,aq,u,hu,v,hv,ff⟩
   exact ⟨(p,(K,(u,v))),⟨hK,hx,aq,hu,hv,ff⟩,rfl⟩
  ·rintro ⟨⟨p,K,u,v⟩,hp,rfl⟩
   exact ⟨K,hp.1,hp.2.1,hp.2.2.1,u,hp.2.2.2.1,v,
    hp.2.2.2.2.1,hp.2.2.2.2.2⟩
 rw [heq]
 exact isClosedMap_fst_of_compactSpace F hF
lemma aZ3
  {X:Type} [TopologicalSpace X] {A:Set X} (hA:IsClosed A) (x:X) :
  IsClosed (connectedComponentIn A x):=by
 by_cases hx:x∈A
 ·rw [connectedComponentIn_eq_image hx]
  exact hA.isClosedMap_subtype_val _ isClosed_connectedComponent
 ·rw [connectedComponentIn_eq_empty hx]
  exact isClosed_empty
set_option maxHeartbeats 480000 in
lemma a6o {X T:Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace T] {R:Set (X × T)} (hR:IsClosed R) :
 let Yd {X T:Type} [PseudoMetricSpace X]
   (R:Set (X × T)) (ε:ℝ):Set (X × T):=
  {p | ∃ K:NonemptyCompacts X,IsConnected (K:Set X)∧p.1∈(K:Set X) ∧
   (∀ x∈(K:Set X),(x,p.2)∈R) ∧
    ∃ u∈(K:Set X),∃ v∈(K:Set X),ε≤dist u v}
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 IJ R =
   ⋃ n:ℕ,Yd R (1/((n:ℝ)+1)):=by
 intro Yd IJ
 ext p
 constructor
 ·intro hp
  let A:Set X:={x | (x,p.2)∈R}
  change (connectedComponentIn A p.1).Nontrivial at hp
  have hx:p.1∈A:=by
   by_contra hx
   have he:=connectedComponentIn_eq_empty hx
   exact Set.not_nontrivial_empty (he ▸ hp)
  have hA:IsClosed A:=hR.preimage (continuous_id.prodMk continuous_const)
  let K:NonemptyCompacts X:=
   ⟨⟨connectedComponentIn A p.1,
    (aZ3 hA p.1).isCompact⟩,
    ⟨p.1,mem_connectedComponentIn hx⟩⟩
  obtain ⟨u,hu,v,hv,huv⟩:=hp
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt (dist_pos.mpr huv)
  refine mem_iUnion.mpr ⟨n,K,isConnected_connectedComponentIn_iff.mpr hx,
   mem_connectedComponentIn hx,?_,u,hu,v,hv,hn.le⟩
  exact fun _ hy=>connectedComponentIn_subset A p.1 hy
 ·intro hp
  obtain ⟨n,K,hK,hx,aq,u,hu,v,hv,ff⟩:=mem_iUnion.mp hp
  have zU:=hK.isPreconnected.subset_connectedComponentIn hx aq
  refine ⟨u,zU hu,v,zU hv,?_⟩
  intro he
  have lT:0<1/((n:ℝ)+1):=by positivity
  have hzero:0<(0:ℝ):=by simpa only [he,dist_self] using lT.trans_le ff
  exact lt_irrefl 0 hzero
lemma a4w {X T:Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace T] [MeasurableSpace (X × T)] [BorelSpace (X × T)] {R:Set (X × T)} (hR:IsClosed R) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 MeasurableSet (IJ R):=by
 intro IJ
 let Yd {X T:Type} [PseudoMetricSpace X]
   (R:Set (X × T)) (ε:ℝ):Set (X × T):=
  {p | ∃ K:NonemptyCompacts X,IsConnected (K:Set X)∧p.1∈(K:Set X) ∧
   (∀ x∈(K:Set X),(x,p.2)∈R) ∧
    ∃ u∈(K:Set X),∃ v∈(K:Set X),ε≤dist u v}
 have a0f: ∀ {X T:Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace T] {R:Set (X × T)} (hR:IsClosed R) (ε:ℝ),IsClosed (Yd R ε):=@a0f
 have a6o: ∀ {X T:Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace T] {R:Set (X × T)} (hR:IsClosed R),IJ R = ⋃ n:ℕ,Yd R (1/((n:ℝ)+1)):=@a6o
 rw [a6o hR]
 exact MeasurableSet.iUnion (fun n =>
  (a0f hR (1/((n:ℝ)+1))).measurableSet)
end J
lemma M4 {X T J Λ:Type} [TopologicalSpace X] [TopologicalSpace T] [Fintype J] {R:Λ->Set (X × T)} (hR: ∀ l,IsClosed (R l)) (labels:J->Λ) :
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 IsClosed (i6 R labels):=by
 intro i6
 apply isClosed_iUnion_of_finite
 intro j
 exact (hR (labels j)).preimage
  (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
lemma a4s {X T J Λ:Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace T] [Fintype J] [MeasurableSpace X] [MeasurableSpace T] [BorelSpace X] [BorelSpace T] [SecondCountableTopology T] {R:Λ->Set (X × T)} (hR: ∀ l,IsClosed (R l)) (labels:J->Λ) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 MeasurableSet (IJ (i6 R labels)):=by
 intro IJ i6
 exact a4w (M4 hR labels)
lemma asc {X T J Λ:Type} [MetricSpace X] [CompactSpace X] [PolishSpace X] [TopologicalSpace T] [PolishSpace T] [Fintype J] [MeasurableSpace X] [MeasurableSpace T] [BorelSpace X] [BorelSpace T] {F:Set X} (hF:MeasurableSet F) {Rnew:Set (X × T)} (fu:IsClosed Rnew) {R:Λ->Set (X × T)} (hR: ∀ l,IsClosed (R l)) (labels:J->Λ) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 AnalyticSet (dr F Rnew R labels):=by
 intro IJ i6 dr
 have Gr:=a4s hR labels
 have aI:MeasurableSet {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}:=
  (hF.preimage measurable_fst).inter
   ((fu.measurableSet.preimage (continuous_fst.prodMk continuous_snd.fst).measurable).inter
    (Gr.preimage (continuous_fst.prodMk continuous_snd.snd).measurable))
 exact aI.analyticSet.image_of_continuous continuous_snd
lemma bbk
  {A B:Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ:Measure A} {ν:Measure B} [SFinite μ] [SFinite ν]
  {E:Set (A × B)} (hE:NullMeasurableSet E (μ.prod ν))
  (Hc: ∀ᵐ x ∂μ,ν (Prod.mk x ⁻¹' E)=0) :
  (μ.prod ν) E=0:=by
 obtain ⟨t,htm,hst⟩:=hE
 rw [measure_congr hst,Measure.prod_apply htm,lintegral_eq_zero_of_ae_eq_zero]
 filter_upwards [Measure.ae_ae_of_ae_prod hst,Hc] with x hx hs
 exact (measure_congr hx).symm.trans hs
section J
open scoped ENNReal Classical
variable {X:Type} [TopologicalSpace X]
set_option maxHeartbeats 480000 in
lemma Z7 :
 let gProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=⟨by simp [AddCircle.measure_univ]⟩
 ∀ (H:ℕ->Set (UnitAddCircle × X)) (F:Set X),
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 let nn {X:Type} (H:ℕ->Set (UnitAddCircle × X)) (i:ℕ):Set (X × UnitAddCircle):=
  Prod.swap ⁻¹' H i
 let n7 {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)) (F:Set X):Prop:=
  ∀ (j n:ℕ) (l:Fin n->ℕ),(∀ k,l k<j) →
   ((volume:Measure UnitAddCircle).prod
    (volume:Measure (Fin n->UnitAddCircle)))
    (dr F (nn H j) (nn H) l)=0
 ∀ (hP:n7 H F) {n m:ℕ} (l:Fin n->ℕ) (r:Fin m->ℕ),∀ᵐ p ∂((volume:Measure (Fin n->UnitAddCircle)).prod
   (volume:Measure (Fin m->UnitAddCircle))),
   ∀ j:Fin m,∀ A:Finset (Fin n),(∀ k∈A,l k<r j) →
    ∀ x∈F,(p.2 j,x)∈H (r j) →
     ¬ (connectedComponentIn (⋃ k∈A,{y | (p.1 k,y)∈H (l k)}) x).Nontrivial:=by
 intro gProb H F
 intro IJ i6 dr nn n7 hP n m l r
 apply ae_all_iff.mpr
 intro j
 apply ae_all_iff.mpr
 intro A
 by_cases rP: ∀ k∈A,l k<r j
 ·let e:Fin (Fintype.card A)->Fin n:=fun k=>((Fintype.equivFin A).symm k).val
  have he:Injective e:=Subtype.val_injective.comp (Fintype.equivFin A).symm.injective
  have hp:=hP (r j) (Fintype.card A) (l∘e) (fun k =>
   rP (e k) ((Fintype.equivFin A).symm k).property)
  have bd:MeasurePreserving
    (fun p:(Fin n->UnitAddCircle) × (Fin m->UnitAddCircle)=>(p.2 j,p.1∘e))
    (volume.prod volume) (volume.prod volume):=by
   exact Measure.measurePreserving_swap.comp
    ((aqb e he).prod
     (measurePreserving_eval (fun _:Fin m=>(volume:Measure UnitAddCircle)) j))
  have hzero:=bd.quasiMeasurePreserving.preimage_null hp
  have cj: ∀ᵐ p ∂((volume:Measure (Fin n->UnitAddCircle)).prod
    (volume:Measure (Fin m->UnitAddCircle))),
    (p.2 j,p.1∘e)∉dr F (nn H (r j))
     (nn H) (l∘e):=by
   rw [ae_iff]
   simpa only [Set.preimage,not_not,ofPred_mem_eq] using hzero
  filter_upwards [cj] with p hp
  intro _ x hx hj hnt
  apply hp
  have iM:{y | (y,p.1∘e)∈i6 (nn H) (l∘e)} =
    ⋃ k∈A,{y | (p.1 k,y)∈H (l k)}:=by
   ext y
   constructor
   ·intro hy
    obtain ⟨k,hk⟩:=mem_iUnion.mp hy
    exact mem_iUnion₂.mpr ⟨e k,((Fintype.equivFin A).symm k).property,hk⟩
   ·intro hy
    obtain ⟨k,hk,hyk⟩:=mem_iUnion₂.mp hy
    refine mem_iUnion.mpr ⟨(Fintype.equivFin A) ⟨k,hk⟩,?_⟩
    change (p.1 (e ((Fintype.equivFin A) ⟨k,hk⟩)),y) ∈
     H (l (e ((Fintype.equivFin A) ⟨k,hk⟩)))
    simpa only [e,Equiv.symm_apply_apply,mem_ofPred_eq] using hyk
  refine ⟨(x,p.2 j,p.1∘e),⟨hx,hj,?_⟩,rfl⟩
  change (connectedComponentIn {y | (y,p.1∘e) ∈
   i6 (nn H) (l∘e)} x).Nontrivial
  rwa [iM]
 ·exact Eventually.of_forall fun _ h=>(rP h).elim
end J
section J
open scoped ENNReal
lemma a1I :
 let cD:=Σ n:ℕ,(Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle)
 let cE:=Σ n:ℕ,Fin (n+1)->ℕ
 let mq (i:cE) (t:Fin (i.1+1)->UnitAddCircle):cD:=
  ⟨i.1,i.2,t⟩
 ∀ (A:Set cD),A = ⋃ i:cE,mq i '' (mq i ⁻¹' A):=by
 intro cD cE mq A
 ext q
 constructor
 ·intro hq
  rcases q with ⟨n,l,t⟩
  exact mem_iUnion.mpr ⟨⟨n,l⟩,t,hq,rfl⟩
 ·intro h
  obtain ⟨i,t,ht,rfl⟩:=mem_iUnion.mp h
  exact ht
end J
section J
open scoped ENNReal
variable {X:Type} [TopologicalSpace X]
lemma aaf :
 let gProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=⟨by simp [AddCircle.measure_univ]⟩
 ∀ {n m:ℕ},
 ∀ᵐ p ∂((volume:Measure (Fin n->UnitAddCircle)).prod
   (volume:Measure (Fin m->UnitAddCircle))),∀ i j,p.1 i≠p.2 j:=by
 intro gProb n m
 apply ae_all_iff.mpr
 intro i
 apply ae_all_iff.mpr
 intro j
 have hd:((volume:Measure UnitAddCircle).prod volume)
   {p:UnitAddCircle × UnitAddCircle | p.1=p.2}=0:=by
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have hz:(volume:Measure UnitAddCircle) {0}=0:=by
   simpa only [image_singleton,AddCircle.coe_zero] using
    (yO (A:={(0:ℝ)}) (measure_singleton 0))
  simp [hz]
 have hp:=(measurePreserving_eval (fun _:Fin n=>(volume:Measure UnitAddCircle)) i).prod
  (measurePreserving_eval (fun _:Fin m=>(volume:Measure UnitAddCircle)) j)
 have cj: ∀ᵐ p ∂((volume:Measure UnitAddCircle).prod volume),p.1≠p.2:=by
  rw [ae_iff]
  simpa only [not_not] using hd
 exact hp.quasiMeasurePreserving.ae cj
end J
section J
variable {X:Type} [TopologicalSpace X] [T2Space X]
omit [T2Space X] in
set_option maxHeartbeats 480000 in
lemma a6p (γ:C(unitInterval,X)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let uR {X:Type} [TopologicalSpace X]:Set (C(unitInterval,X) × bC):=
  {q | ∃ s t:unitInterval,
   c7 q.2< s∧s<dO q.2 ∧
   c7 q.2<t∧t<dO q.2∧q.1 s≠q.1 t}
 let n3 {X:Type} [TopologicalSpace X]:Set (C(unitInterval,X) × bC):=
  (Prod.snd ⁻¹' Set.range (Sum.inl:Unit->bC))∪uR
 ∀ (s:bC) (td:(γ,s)∈n3) (A:Set X) (mF: ∀ t,c7 s<t->t<dO s->γ t∈A) (t:unitInterval) (hl:c7 s<t) (hr:t<dO s),(connectedComponentIn A (γ t)).Nontrivial:=by
 intro y1 g2 bC c7 dO uR n3 s td A mF t hl hr
 have Ap:(γ,s)∈uR:=by
  rcases td with h | h
  ·obtain ⟨u,hu⟩:=h
   change Sum.inl u=s at hu
   rw [← hu] at hl
   exact (not_lt_of_ge le_top hl).elim
  ·exact h
 obtain ⟨a,b,ha,ha',hb,hb',hab⟩:=Ap
 have a1:IsPreconnected (γ '' Ioo (c7 s) (dO s)):=
  isPreconnected_Ioo.image γ γ.continuous.continuousOn
 have aq:γ '' Ioo (c7 s) (dO s)⊆A:=by
  rintro x ⟨u,hu,rfl⟩
  exact mF u hu.1 hu.2
 have hcc:=a1.subset_connectedComponentIn (mem_image_of_mem γ ⟨hl,hr⟩) aq
 exact ⟨γ a,hcc (mem_image_of_mem γ ⟨ha,ha'⟩),
  γ b,hcc (mem_image_of_mem γ ⟨hb,hb'⟩),hab⟩
omit [T2Space X] in
set_option maxHeartbeats 480000 in
lemma Z0 (H:ℕ->Set (UnitAddCircle × X)) (γ:C(unitInterval,X)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let BI {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (g2 × X):=
  {q | ∃ i:Fin (q.1.1+1),(q.1.2.2.1 i,q.2)∈H (q.1.2.1 i)}
 let qs {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (bC × X):=
  {q | match q.1 with
   | Sum.inl _=>True
   | Sum.inr t=>(t,q.2)∈BI H}
 let mo {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (C(unitInterval,X) × bC):=
  {q | ∀ t:unitInterval,c7 q.2<t->t<dO q.2->(q.2,q.1 t)∈qs H}
 let uR {X:Type} [TopologicalSpace X]:Set (C(unitInterval,X) × bC):=
  {q | ∃ s t:unitInterval,
   c7 q.2< s∧s<dO q.2 ∧
   c7 q.2<t∧t<dO q.2∧q.1 s≠q.1 t}
 let n3 {X:Type} [TopologicalSpace X]:Set (C(unitInterval,X) × bC):=
  (Prod.snd ⁻¹' Set.range (Sum.inl:Unit->bC))∪uR
 ∀ (q:g2) (td:(γ,Sum.inr q)∈n3) (mF:(γ,Sum.inr q)∈mo H) (t:unitInterval) (hl:c7 (Sum.inr q)<t) (hr:t<dO (Sum.inr q)),(connectedComponentIn (⋃ j:Fin (q.1+1),{x | (q.2.2.1 j,x)∈H (q.2.1 j)})
   (γ t)).Nontrivial:=by
 intro y1 g2 bC c7 dO BI qs mo uR n3 q td mF t hl hr
 apply a6p γ (Sum.inr q) td _ _ t hl hr
 intro u hu hu'
 exact mem_iUnion.mpr (mF u hu hu')
end J
section J
open scoped Classical
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
set_option maxHeartbeats 480000 in
lemma apP (H:ℕ->Set (UnitAddCircle × X)) (hH: ∀ i,IsClosed (H i)) (γ:C(unitInterval,X)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let BI {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (g2 × X):=
  {q | ∃ i:Fin (q.1.1+1),(q.1.2.2.1 i,q.2)∈H (q.1.2.1 i)}
 let qs {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (bC × X):=
  {q | match q.1 with
   | Sum.inl _=>True
   | Sum.inr t=>(t,q.2)∈BI H}
 let mo {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (C(unitInterval,X) × bC):=
  {q | ∀ t:unitInterval,c7 q.2<t->t<dO q.2->(q.2,q.1 t)∈qs H}
 let uR {X:Type} [TopologicalSpace X]:Set (C(unitInterval,X) × bC):=
  {q | ∃ s t:unitInterval,
   c7 q.2< s∧s<dO q.2 ∧
   c7 q.2<t∧t<dO q.2∧q.1 s≠q.1 t}
 let n3 {X:Type} [TopologicalSpace X]:Set (C(unitInterval,X) × bC):=
  (Prod.snd ⁻¹' Set.range (Sum.inl:Unit->bC))∪uR
 ∀ (q:g2) (td:(γ,Sum.inr q)∈n3) (mF:(γ,Sum.inr q)∈mo H) (t:unitInterval) (hl:c7 (Sum.inr q)<t) (hr:t<dO (Sum.inr q)) (j:ℕ) (SH: ∀ k,(q.2.2.1 k,γ t)∈H (q.2.1 k)->q.2.1 k<j) (cX: ∀ A:Finset (Fin (q.1+1)),(∀ k∈A,q.2.1 k<j) →
   ¬ (connectedComponentIn (⋃ k∈A,{x | (q.2.2.1 k,x)∈H (q.2.1 k)})
    (γ t)).Nontrivial),False:=by
 intro y1 g2 bC c7 dO BI qs mo uR n3 q td mF t hl hr j SH cX
 let L:Fin (q.1+1)->Set X:=fun k=>{x | (q.2.2.1 k,x)∈H (q.2.1 k)}
 let A:Finset (Fin (q.1+1)):=Finset.univ.filter (fun k=>γ t∈L k)
 have hx:γ t ∈ ⋃ k,L k:=mem_iUnion.mpr (mF t hl hr)
 have hxA:γ t ∈ ⋃ k∈A,L k:=by
  obtain ⟨k,hk⟩:=mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩,hk⟩
 have he:(⋃ k∈(Finset.univ:Finset (Fin (q.1+1))),
   ⋃ (_:γ t∈L k),L k) = ⋃ k∈A,L k:=by
  ext x
  simp only [mem_iUnion,exists_prop,Finset.mem_univ,true_and,A,Finset.mem_filter]
 have bh:connectedComponentIn (⋃ k∈A,L k) (γ t)={γ t}:=
  (Set.not_nontrivial_iff.mp (cX A (fun k hk =>
   SH k (Finset.mem_filter.mp hk).2))).eq_singleton_of_mem (mem_connectedComponentIn hxA)
 have gm:connectedComponentIn (⋃ k,L k) (γ t)={γ t}:=by
  have h:=Qb Finset.univ L
   (fun k _=>(hH _).preimage (continuous_const.prodMk continuous_id))
   (by simpa only [Finset.mem_univ,iUnion_true] using hx)
   (by rw [he];exact bh)
  simpa only [Finset.mem_univ,iUnion_true] using h
 have hn:=Z0 H γ q td mF t hl hr
 rw [gm] at hn
 exact Set.not_nontrivial_singleton hn
lemma aYk (H:ℕ->Set (UnitAddCircle × X)) (hH: ∀ i,IsClosed (H i)) (γ δ:C(unitInterval,X)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let BI {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (g2 × X):=
  {q | ∃ i:Fin (q.1.1+1),(q.1.2.2.1 i,q.2)∈H (q.1.2.1 i)}
 let qs {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (bC × X):=
  {q | match q.1 with
   | Sum.inl _=>True
   | Sum.inr t=>(t,q.2)∈BI H}
 let mo {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (C(unitInterval,X) × bC):=
  {q | ∀ t:unitInterval,c7 q.2<t->t<dO q.2->(q.2,q.1 t)∈qs H}
 let uR {X:Type} [TopologicalSpace X] [T2Space X]:Set (C(unitInterval,X) × bC):=
  {q | ∃ s t:unitInterval,
   c7 q.2< s∧s<dO q.2 ∧
   c7 q.2<t∧t<dO q.2∧q.1 s≠q.1 t}
 let n3 {X:Type} [TopologicalSpace X] [T2Space X]:Set (C(unitInterval,X) × bC):=
  (Prod.snd ⁻¹' Set.range (Sum.inl:Unit->bC))∪uR
 ∀ (q r:g2) (aSo:(γ,Sum.inr q)∈n3) (aSM:(δ,Sum.inr r)∈n3) (ahn:(γ,Sum.inr q)∈mo H) (ahs:(δ,Sum.inr r)∈mo H) (t u:unitInterval) (htl:c7 (Sum.inr q)<t) (htr:t<dO (Sum.inr q)) (hul:c7 (Sum.inr r)<u) (hur:u<dO (Sum.inr r)) (heq:δ u=γ t) (c2: ∀ i a b,(a,γ t)∈H i->(b,γ t)∈H i->a=b) (dT: ∀ i j,q.2.1 i=r.2.1 j->q.2.2.1 i≠r.2.2.1 j) (cr: ∀ j,(r.2.2.1 j,γ t)∈H (r.2.1 j) →
   ∀ A:Finset (Fin (q.1+1)),(∀ k∈A,q.2.1 k<r.2.1 j) →
    ¬ (connectedComponentIn (⋃ k∈A,{x | (q.2.2.1 k,x)∈H (q.2.1 k)})
     (γ t)).Nontrivial) (cS: ∀ i,(q.2.2.1 i,δ u)∈H (q.2.1 i) →
   ∀ A:Finset (Fin (r.1+1)),(∀ k∈A,r.2.1 k<q.2.1 i) →
    ¬ (connectedComponentIn (⋃ k∈A,{x | (r.2.2.1 k,x)∈H (r.2.1 k)})
     (δ u)).Nontrivial),False:=by
 intro y1 g2 bC c7 dO BI qs mo uR n3 q r aSo aSM ahn ahs t u htl htr hul hur heq c2 dT cr cS
 let L:=Finset.univ.filter (fun i:Fin (q.1+1)=>(q.2.2.1 i,γ t)∈H (q.2.1 i))
 let R:=Finset.univ.filter (fun j:Fin (r.1+1)=>(r.2.2.1 j,γ t)∈H (r.2.1 j))
 have hL:L.Nonempty:=by
  obtain ⟨i,hi⟩:=ahn t htl htr
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
 have hR:R.Nonempty:=by
  have hr': ∃ j,(r.2.2.1 j,γ t)∈H (r.2.1 j):=by
   simpa only [heq,qs,BI,mem_ofPred_eq] using ahs u hul hur
  obtain ⟨j,hj⟩:=hr'
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
 obtain ⟨i,hi,aQK⟩:=L.exists_max_image q.2.1 hL
 obtain ⟨j,hj,aQL⟩:=R.exists_max_image r.2.1 hR
 have hqi:(q.2.2.1 i,γ t)∈H (q.2.1 i):=(Finset.mem_filter.mp hi).2
 have hrj:(r.2.2.1 j,γ t)∈H (r.2.1 j):=(Finset.mem_filter.mp hj).2
 rcases lt_trichotomy (q.2.1 i) (r.2.1 j) with hlt | he | hgt
 ·apply apP H hH γ q aSo ahn t htl htr
   (r.2.1 j) _ (cr j hrj)
  intro k hk
  exact (aQK k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)).trans_lt hlt
 ·exact dT i j he (c2 (q.2.1 i) _ _ hqi (he ▸ hrj))
 ·apply apP H hH δ r aSM ahs u hul hur
   (q.2.1 i) _ (cS i (heq ▸ hqi))
  intro k hk
  have hk':(r.2.2.1 k,γ t)∈H (r.2.1 k):=heq ▸ hk
  exact (aQL k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk'⟩)).trans_lt hgt
end J
lemma apR {X:Type} [TopologicalSpace X] {G:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ y∈G,|f y| ≤ M) {x:X} (hx:x∈closure G) (bO:limsup f (𝓝[G] x) - liminf f (𝓝[G] x)≤0) :
 let tD {X:Type} [TopologicalSpace X]
   (G:Set X) (f:X->ℝ) (x:X):ℝ:=liminf f (𝓝[G] x)
 Tendsto f (𝓝[G] x) (𝓝 (tD G f x)):=by
 intro tD
 let:NeBot (𝓝[G] x):=mem_closure_iff_nhdsWithin_neBot.mp hx
 have vz: ∀ᶠ y in 𝓝[G] x,-M≤f y∧f y≤M:=by
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact abs_le.mp (hM y hy)
 have gH:IsBoundedUnder (· ≥ ·) (𝓝[G] x) f:=
  isBoundedUnder_of_eventually_ge (vz.mono (fun _ hy=>hy.1))
 have oA:IsBoundedUnder (· ≤ ·) (𝓝[G] x) f:=
  isBoundedUnder_of_eventually_le (vz.mono (fun _ hy=>hy.2))
 have hle:=liminf_le_limsup oA gH
 exact tendsto_of_liminf_eq_limsup rfl (by dsimp [tD];linarith)
  oA gH
lemma QD {X:Type} {a:X->ℝ}
  (ha:Summable (fun x=>a x ^ 2)):{x | a x≠0}.Countable:=by
 simpa only [Function.support,ne_eq,sq_eq_zero_iff] using ha.countable_support
lemma Yr {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [FirstCountableTopology X] {D:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ z∈D,|f z| ≤ M) {x:X} (hx:x∈closure D) (ec:limsup f (𝓝[D] x) - liminf f (𝓝[D] x)≤0) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let tD {X:Type} [TopologicalSpace X]
   (G:Set X) (f:X->ℝ) (x:X):ℝ:=liminf f (𝓝[G] x)
 ∀ t,(x,t)∈c0 (cx D f) ↔ t=tD D f x:=by
 intro cx c0 tD
 have he:=rd hM hx
 obtain ⟨t,ht⟩:=zi hM hx
 have hh:=Eu (cx D f) ht
 have hi:liminf f (𝓝[D] x)≤limsup f (𝓝[D] x):=by
  have bw:t∈Icc (liminf f (𝓝[D] x)) (limsup f (𝓝[D] x)):=he ▸ hh
  exact bw.1.trans bw.2
 have heq:limsup f (𝓝[D] x)=liminf f (𝓝[D] x):=by linarith
 intro t
 change t∈{t | (x,t)∈c0 (cx D f)} ↔ _
 rw [he,heq,Icc_self]
 rfl
lemma aDH {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {D W:Set X} {f:X->ℝ} {M:ℝ} (hM: ∀ z∈D,|f z| ≤ M) {x:X} {a:ℝ} (hW:IsOpen W) (hxW:x∈W) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 ∀ (ef: ∀ t,(x,t)∈c0 (cx D f)->t=a) {ε:ℝ} (hε:0<ε),∃ V:Set X,IsOpen V∧x∈V∧closure V⊆W ∧
   ∀ y∈V,∀ t,(y,t)∈c0 (cx D f) →
    t∈Ioo (a - ε) (a+ε):=by
 intro cx c0 ef ε hε
 obtain ⟨V,hV,hxV,hv⟩:=aDG hM ef hε
 obtain ⟨Q,hQ,hxQ,hQV⟩:=normal_exists_closure_subset
  (isClosed_singleton:IsClosed ({x}:Set X)) (hV.inter hW)
   (singleton_subset_iff.mpr ⟨hxV,hxW⟩)
 refine ⟨Q,hQ,hxQ (mem_singleton x),hQV.trans inter_subset_right,?_⟩
 intro y hy t ht
 exact hv y (hQV (subset_closure hy)).1 t ht
set_option maxHeartbeats 480000 in
lemma acF {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] {D F W:Set X} {f a:X->ℝ} {M:ℝ} (hM: ∀ z∈D,|f z| ≤ M) (hW:IsOpen W) (hFW:F⊆W) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 ∀ (ef: ∀ x∈F,∀ t,(x,t)∈c0 (cx D f)->t=a x),∃ (S:Set X) (V:X->Set X),S⊆F∧S.Countable ∧
   F ⊆ ⋃ x∈S,V x ∧ ∀ x∈S,
    IsOpen (V x)∧x∈V x∧closure (V x)⊆W ∧
    ∀ y∈V x,∀ t,(y,t)∈c0 (cx D f) →
     t∈Ico (a x - 1/2) (a x - 1/2+1):=by
 intro cx c0 ef
 have hn: ∀ x∈F,∃ V:Set X,IsOpen V∧x∈V∧closure V⊆W ∧
   ∀ y∈V,∀ t,(y,t)∈c0 (cx D f) →
    t∈Ico (a x - 1/2) (a x - 1/2+1):=by
  intro x hx
  obtain ⟨V,hV,hxV,hVW,hv⟩:=aDH
   hM hW (hFW hx) (ef x hx) (by norm_num:(0:ℝ)<1/4)
  refine ⟨V,hV,hxV,hVW,?_⟩
  intro y hy t ht
  have hb:=hv y hy t ht
  constructor <;> linarith [hb.1,hb.2]
 have hc: ∀ x,∃ V:Set X,x∈F->IsOpen V∧x∈V∧closure V⊆W ∧
   ∀ y∈V,∀ t,(y,t)∈c0 (cx D f) →
    t∈Ico (a x - 1/2) (a x - 1/2+1):=by
  intro x
  by_cases hx:x∈F
  ·obtain ⟨V,hV⟩:=hn x hx
   exact ⟨V,fun _=>hV⟩
  ·exact ⟨∅,fun h=>(hx h).elim⟩
 choose V hV using hc
 obtain ⟨S,hSF,hSc,ay⟩:=TopologicalSpace.countable_cover_nhdsWithin
  (s:=F) (f:=V) (fun x hx =>
   mem_nhdsWithin_of_mem_nhds ((hV x hx).1.mem_nhds (hV x hx).2.1))
 exact ⟨S,V,hSF,hSc,ay,fun x hx=>hV x (hSF hx)⟩
section J
open scoped ENNReal Classical
lemma apS {A:Type} [Countable A]
  (f:A->ℝ≥0∞) (hf:(∑' a,f a) ≠ ∞) (P:ℕ->Set A)
  (hP: ∀ a,∀ᶠ n in atTop,a∈P n) :
  Tendsto (fun n => ∑' a,if a∈P n then 0 else f a) atTop (𝓝 0):=by
 let:MeasurableSpace A:=⊤
 have h:=tendsto_lintegral_of_dominated_convergence (μ:=Measure.count)
  (F:=fun n a=> if a∈P n then 0 else f a) (f:=fun _=>0) f
  (fun _=> measurable_of_countable _)
  (fun n=>Eventually.of_forall fun a=>by
   change (if a∈P n then 0 else f a)≤f a
   split_ifs <;> simp)
  (by simpa only [lintegral_count] using hf)
  (Eventually.of_forall fun a=>tendsto_const_nhds.congr' ((hP a).mono fun n hn=>by simp [hn]))
 simpa only [lintegral_count,tsum_zero] using h
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma bdL (B:Set X) (I:Set unitInterval) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u5 {Z:Type} (R:Set (Z × unitInterval)) (z:Z):ℝ≥0∞:=
  ∑' t:unitInterval,if (z,t)∈R then (1:ℝ≥0∞) else 0
 let Ot {X:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) :
   Set ((b5 X × X) × unitInterval):=
  {q | q.2∈ej B q.1.1∧q.2∈I∧q.1.1.1 q.2=q.1.2}
 let u0 {X:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) (Γ:b5 X) (x:X):ℝ≥0∞:=
  u5 (Ot B I) (Γ,x)
 ∀ (Γ:b5 X) (x:X),u0 B I Γ x≤ mv Γ.1 x:=by
 intro y1 g2 bC c7 dO b5 Oq ej Bz mv u5 Ot u0 Γ x
 have O8 (γ:C(unitInterval,X)) (x:X):mv γ x = ∑' t:unitInterval,if γ t=x then (1:ℝ≥0∞) else 0:=O8 (γ:=γ) (x:=x)
 unfold u0;unfold u5;rw [O8]
 apply ENNReal.tsum_le_tsum
 intro t
 by_cases h:(Γ.1 t=x)
 ·simp only [h,ite_true]
  split_ifs <;> simp
 ·have hn:((Γ,x),t)∉Ot B I:=fun hh=>h hh.2.2
  simp only [h,hn,ite_false,le_refl]
end J
set_option maxHeartbeats 480000 in
lemma bhq {X:Type} [TopologicalSpace X] (B Free:Set X) (m7:Free⊆B) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 ∀ (Γ:b5 X) (w:X->UnitAddCircle) (Uu:volume (w '' (Γ.1 '' ej B Γ∩Free))=0) (la: ∀ k,volume (w ''
   (Γ.1 '' Ioo (c7 (Γ.2 k)) (dO (Γ.2 k))∩Free))=0),volume (w '' (range Γ.1∩Free))=0:=by
 intro y1 g2 bC c7 dO b5 Oq ej Γ w Uu la
 have aoy: ∀ {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X),ej B Γ=Γ.1 ⁻¹' B \ ⋃ k,Ioo (c7 (Γ.2 k)) (dO (Γ.2 k)):=@aoy
 apply measure_mono_null (t:=(w '' (Γ.1 '' ej B Γ∩Free)) ∪
  ⋃ k,w '' (Γ.1 '' Ioo (c7 (Γ.2 k)) (dO (Γ.2 k))∩Free))
 ·rintro _ ⟨x,⟨⟨t,rfl⟩,hx⟩,rfl⟩
  by_cases ht: ∃ k,t∈Ioo (c7 (Γ.2 k)) (dO (Γ.2 k))
  ·obtain ⟨k,hk⟩:=ht
   exact Or.inr (mem_iUnion.mpr ⟨k,Γ.1 t,⟨⟨t,hk,rfl⟩,hx⟩,rfl⟩)
  ·apply Or.inl
   refine ⟨Γ.1 t,⟨⟨t,?_,rfl⟩,hx⟩,rfl⟩
   rw [aoy]
   exact ⟨m7 hx,fun h=>ht (mem_iUnion.mp h)⟩
 ·exact measure_union_null Uu (measure_iUnion_null la)
lemma aIC
  {X T:Type} [TopologicalSpace X] [MeasurableSpace T]
  (ν:Measure T) (γ:C(unitInterval,X)) (Free:Set X) (w:X->T)
  (H:Set (T × X)) (a9: ∀ x∈Free,∀ t,(t,x)∈H->w x=t)
  (ef:ν (w '' (range γ∩Free))=0) :
  ν {t | ∃ x∈range γ∩Free,(t,x)∈H}=0:=by
 apply measure_mono_null _ ef
 rintro t ⟨x,hx,hxt⟩
 exact ⟨x,hx,a9 x hx.2 t hxt⟩
section J
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma a2Q {X:Type} [TopologicalSpace X] (D Free V:Set X) (H:Set (UnitAddCircle × X)) (f trace:X->ℝ) (γ:C(unitInterval,X)) (T:Set unitInterval) :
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
 ∀ (a9: ∀ x∈V,∀ θ,(x,θ)∈bm D f ↔ (θ,x)∈H) (ef: ∀ x∈Free∩V,∀ a,
   (x,a)∈c0 (cx D f) ↔ a=trace x) (dK:volume ((trace∘γ) '' (γ ⁻¹' Free∩(T∩γ ⁻¹' V)))=0),volume {θ | ∃ t∈T,γ t∈Free∩V∧(θ,γ t)∈H}=0:=by
 intro cx c0 bm a9 ef dK
 apply measure_mono_null (t:=((↑):ℝ->UnitAddCircle) ''
  ((trace∘γ) '' (γ ⁻¹' Free∩(T∩γ ⁻¹' V)))) _
  (yO dK)
 rintro θ ⟨t,ht,hx,hθ⟩
 obtain ⟨⟨x,a⟩,ha,he⟩:=(a9 (γ t) hx.2 θ).mpr hθ
 change (x,(a:UnitAddCircle))=(γ t,θ) at he
 have bkD:x=γ t:=congrArg Prod.fst he
 subst x
 have aL1:a=trace (γ t):=(ef (γ t) hx a).mp ha
 refine ⟨trace (γ t),⟨t,⟨hx.1,ht,hx.2⟩,rfl⟩,?_⟩
 simpa only [aL1] using congrArg Prod.snd he
lemma a1M
  {X I:Type} [TopologicalSpace X] [Countable I]
  (Free:Set X) (H:Set (UnitAddCircle × X))
  (V:I->Set X) (γ:C(unitInterval,X)) (T:Set unitInterval)
  (ay: ∀ x∈Free,∀ θ,(θ,x)∈H -> ∃ i,x∈V i)
  (dK: ∀ i,volume {θ | ∃ t∈T,γ t∈Free∩V i∧(θ,γ t)∈H}=0) :
  volume {θ | ∃ t∈T,γ t∈Free∧(θ,γ t)∈H}=0:=by
 apply measure_mono_null (t:=⋃ i:I,
  {θ | ∃ t∈T,γ t∈Free∩V i∧(θ,γ t)∈H}) _ (measure_iUnion_null dK)
 rintro θ ⟨t,ht,hx,hθ⟩
 obtain ⟨i,hi⟩:=ay (γ t) hx θ hθ
 exact mem_iUnion.mpr ⟨i,t,ht,⟨hx,hi⟩,hθ⟩
end J
section J
open scoped ENNReal Classical
variable {X T:Type} [MetricSpace X]
 [TopologicalSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
set_option maxHeartbeats 480000 in
lemma aZ8 {H:ℕ->Set (X × T)} (hH: ∀ n,IsClosed (H n)) (n:ℕ) (a:Fin n->ℕ) (r:ℝ) :
 let Wb {X:Type} {T:Type} [MetricSpace X] (H:ℕ->Set (X × T)) (n:ℕ)
   (a:Fin n->ℕ) (r:ℝ):Set (C(unitInterval,X) × T):=
  {p | ∃ s:Fin n->unitInterval,
   (∀ i j,i≠j->r≤dist (p.1 (s i)) (p.1 (s j))) ∧
   ∀ i,(p.1 (s i),p.2)∈H (a i)}
 IsClosed (Wb H n a r):=by
 intro Wb
 let E:Set ((C(unitInterval,X) × T) × (Fin n->unitInterval)):=
  {p | (∀ i j,i≠j->r≤dist (p.1.1 (p.2 i)) (p.1.1 (p.2 j))) ∧
   ∀ i,(p.1.1 (p.2 i),p.1.2)∈H (a i)}
 have he (i:Fin n):Continuous
   (fun p:(C(unitInterval,X) × T) × (Fin n->unitInterval)=>p.1.1 (p.2 i)):=
  continuous_eval.comp (continuous_fst.fst.prodMk ((continuous_apply i).comp continuous_snd))
 have hE:IsClosed E:=by
  have hs:IsClosed {p:(C(unitInterval,X) × T) × (Fin n->unitInterval) |
    ∀ i j,i≠j->r≤dist (p.1.1 (p.2 i)) (p.1.1 (p.2 j))}:=by
   simp only [ofPred_forall]
   exact isClosed_iInter fun i=> isClosed_iInter fun j=> isClosed_iInter fun _ =>
    isClosed_le continuous_const ((he i).dist (he j))
  have hm:IsClosed {p:(C(unitInterval,X) × T) × (Fin n->unitInterval) |
    ∀ i,(p.1.1 (p.2 i),p.1.2)∈H (a i)}:=by
   simp only [ofPred_forall]
   exact isClosed_iInter fun i=>(hH (a i)).preimage ((he i).prodMk continuous_fst.snd)
  exact hs.inter hm
 have hp:Prod.fst '' E=Wb H n a r:=by
  ext p
  constructor
  ·rintro ⟨⟨_,s⟩,hs,rfl⟩
   exact ⟨s,hs⟩
  ·rintro ⟨s,hs⟩
   exact ⟨(p,s),hs,rfl⟩
 rw [← hp]
 exact isClosedMap_fst_of_compactSpace E hE
lemma DJ {H:ℕ->Set (X × T)} (hH: ∀ n,IsClosed (H n)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 Measurable (fun p:C(unitInterval,X) × T =>
   aX {x | ∃ n,(x,p.2)∈H n} p.1):=by
 intro aX
 let tk {X:Type} [MetricSpace X] (H:Set X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,Injective (γ∘t) ∧ ∀ i,γ (t i)∈H}
 let Wb {X:Type} {T:Type} [MetricSpace X] (H:ℕ->Set (X × T)) (n:ℕ)
   (a:Fin n->ℕ) (r:ℝ):Set (C(unitInterval,X) × T):=
  {p | ∃ s:Fin n->unitInterval,
   (∀ i j,i≠j->r≤dist (p.1 (s i)) (p.1 (s j))) ∧
   ∀ i,(p.1 (s i),p.2)∈H (a i)}
 have Bb (H:Set X) (γ:C(unitInterval,X)):aX H γ = ⨆ n:ℕ,if γ∈tk H n then (n:ℝ≥0∞) else 0:=Bb (H:=H) (γ:=γ)
 simp_rw [Bb]
 apply Measurable.iSup
 intro n
 apply measurable_const.piecewise _ measurable_const
 have he:{p:C(unitInterval,X) × T |
   p.1∈tk {x | ∃ n,(x,p.2)∈H n} n} =
   ⋃ a:Fin n->ℕ,⋃ m:ℕ,Wb H n a (1/((m:ℝ)+1)):=by
  ext p
  constructor
  ·rintro ⟨s,hs,bw⟩
   choose a ha using bw
   obtain ⟨m,hm⟩:=Cp (p.1∘s) hs
   exact mem_iUnion₂.mpr ⟨a,m,s,hm,ha⟩
  ·intro hp
   obtain ⟨a,m,s,aK,ha⟩:=mem_iUnion₂.mp hp
   refine ⟨s,?_,fun i=>⟨a i,ha i⟩⟩
   intro i j hij
   by_contra hne
   have h:=aK i j hne
   change p.1 (s i)=p.1 (s j) at hij
   rw [hij,dist_self] at h
   have:(0:ℝ)<1/((m:ℝ)+1):=by positivity
   linarith
 change MeasurableSet {p:C(unitInterval,X) × T |
  p.1∈tk {x | ∃ n,(x,p.2)∈H n} n}
 rw [he]
 exact MeasurableSet.iUnion fun a=>MeasurableSet.iUnion fun m =>
  (aZ8 hH n a (1/((m:ℝ)+1))).measurableSet
lemma Ny (π:ℂ->X) (hπ:Continuous π) {A:Set ℂ} (hA:IsSigmaCompact A) (f:ℂ->ℝ) (hf:ContinuousOn f A) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX (π '' (A∩{z | (f z:UnitAddCircle)=p.2})) p.1):=by
 intro aX
 obtain ⟨K,hK,ay⟩:=hA
 let H:ℕ->Set (X × UnitAddCircle):=fun n =>
  (fun z=>(π z,(f z:UnitAddCircle))) '' K n
 have hKA (n:ℕ):K n⊆A:=ay ▸ subset_iUnion K n
 have hH (n:ℕ):IsClosed (H n):=
  ((hK n).image_of_continuousOn (hπ.continuousOn.prodMk
   ((AddCircle.continuous_mk' (1:ℝ)).comp_continuousOn (hf.mono (hKA n))))).isClosed
 have hs (t:UnitAddCircle):{x | ∃ n,(x,t)∈H n} =
   π '' (A∩{z | (f z:UnitAddCircle)=t}):=by
  ext x
  constructor
  ·rintro ⟨n,z,hz,heq⟩
   exact ⟨z,⟨hKA n hz,(Prod.mk.inj heq).2⟩,(Prod.mk.inj heq).1⟩
  ·rintro ⟨z,⟨hz,hzt⟩,rfl⟩
   obtain ⟨n,hn⟩:=mem_iUnion.mp (ay.symm ▸ hz)
   exact ⟨n,z,hn,Prod.ext rfl hzt⟩
 simpa only [hs] using DJ hH
lemma DM {A:Set X} (hA:IsSigmaCompact A) {H:Set (X × T)} (hH:IsClosed H) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 Measurable (fun p:C(unitInterval,X) × T =>
   aX (A∩{x | (x,p.2)∈H}) p.1):=by
 intro aX
 have DJ {H:ℕ->Set (X × T)} (hH: ∀ n,IsClosed (H n)):Measurable (fun p:C(unitInterval,X) × T=>aX {x | ∃ n,(x,p.2)∈H n} p.1):=DJ (H:=H) (hH:=hH)
 obtain ⟨K,hK,ay⟩:=hA
 let R:ℕ->Set (X × T):=fun n=>(K n ×ˢ univ)∩H
 have hR (n:ℕ):IsClosed (R n):=((hK n).isClosed.prod isClosed_univ).inter hH
 have hs (t:T):{x | ∃ n,(x,t)∈R n}=A∩{x | (x,t)∈H}:=by
  ext x
  change (∃ n,(x∈K n∧t∈(univ:Set T))∧(x,t)∈H) ↔ _
  rw [← ay]
  simp only [mem_univ,and_true,mem_inter_iff,mem_iUnion,mem_ofPred_eq,exists_and_right]
 simpa only [hs] using DJ hR
end J
end OMA.S_arxiv_2603_15098
end Work

namespace OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1
open Set Function MeasureTheory OMA.S_arxiv_2603_15098
open scoped ENNReal NNReal
open Metric
set_option maxHeartbeats 480000 in
def H1 : Prop :=
  let w : Sphere := OnePoint.infty
  (∀(A Z:Type) [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z]
 [MeasurableSpace Z] [BorelSpace Z] (K:A→FiniteMeasure Z),Measurable K→
 ∀σ:Measure Z,IsFiniteMeasure σ→∀c:ℝ≥0,0<c→
 (c:ℝ≥0∞)<(⨅ (h:Z→ℝ≥0∞) (_:Measurable h) (_:∀a,1≤∫⁻ z,h z ∂(K a:Measure Z)),∫⁻ z,h z ^ 2 ∂σ)→
 ∃(η:ProbabilityMeasure (FiniteMeasure Z)) (q:Z→ℝ≥0∞),Measurable q∧
 (∀ᵐ v ∂(η:Measure (FiniteMeasure Z)),v∈range K)∧
 (∀E,MeasurableSet E→(∫⁻ v,(v:Measure Z) E ∂(η:Measure (FiniteMeasure Z)))=σ.withDensity q E)∧
 (∫⁻ z,q z ^ 2 ∂σ)≤(c:ℝ≥0∞)⁻¹) →
  (∀γ:Circle→ℂ,Continuous γ→Injective γ→
 ∃H:ℂ≃ₜℂ,∀z:Circle,H (z:ℂ)=γ z)→
 (∀(n:ℕ) (H:Fin n→ℂ≃ₜℂ),
 let K :=fun i=> closure (H i '' Metric.ball (0:ℂ) 1)
 Pairwise (Disjoint on K)→∀e:Sphere≃ₜSphere,
 ∃V f,IsCircleDomain V∧IsConformalEquivalence f
 (e '' (⋃ i,((↑):ℂ→Sphere) '' K i)ᶜ) V)→
 ∀G:Set Sphere,IsOpen G→IsConnected G→w∈G→
 (∃p∈Gᶜ,connectedComponentIn Gᶜ p≠{p})→
 ∀π:Sphere→Sphere,Continuous π→IsClosedMap π→Surjective π→
 (∀x y,π x=π y↔x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x))→
 π w=w→w∈π '' G→IsOpen (π '' G)→
 (∃e:G≃ₜ(π '' G),∀x,(e x).val=π x.val)→IsTotallyDisconnected (π '' G)ᶜ→
 ∃f:Sphere→Sphere,IsConformalOn f G∧InjOn f G∧f w=w∧
 ∀p∈(f '' G)ᶜ,(∃q,connectedComponentIn (f '' G)ᶜ p={q})∨
 ∃(c:ℂ) (r:ℝ),0≤r∧((↑):ℂ→Sphere) '' Metric.closedBall c r=
 connectedComponentIn (f '' G)ᶜ p
def H2 : Prop :=
  ∀ (A Z : Type) [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (K : A → FiniteMeasure Z), Measurable K →
    ∀ σ : Measure Z, IsFiniteMeasure σ → ∀ c : ℝ≥0, 0 < c →
    (c : ℝ≥0∞) < (⨅ (h : Z → ℝ≥0∞) (_ : Measurable h) (_ : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)), ∫⁻ z, h z ^ 2 ∂σ) →
    ∃ (η : ProbabilityMeasure (FiniteMeasure Z)) (q : Z → ℝ≥0∞), Measurable q ∧
      (∀ᵐ v ∂(η : Measure (FiniteMeasure Z)), v ∈ range K) ∧
      (∀ E, MeasurableSet E → (∫⁻ v, (v : Measure Z) E ∂(η : Measure (FiniteMeasure Z))) = σ.withDensity q E) ∧
      (∫⁻ z, q z ^ 2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹
theorem main : H1 → H2 → OMA.R_arxiv_2603_15098_R2_H4_R1.H1 := by
  intro h a
  exact h a
end OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1
