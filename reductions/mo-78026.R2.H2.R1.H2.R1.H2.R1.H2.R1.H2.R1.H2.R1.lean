import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.zdV
open SR.WE SR.zbx Set
open SR.zav (zew)
lemma ZVl {ι α:Type*} {F:RField 4}
    {φ ψ:ι→ Base→ ℝ} {S:ι→ Set Base}
    (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    {s r ρ R:ℝ} {reference:Base→ zae.Tensor}
    {Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ}
    (h: ∀ i,zdu (c i).U (c i).V s r ρ R reference
      (F ∘ (c i).e) (ψ i) (Q i) (c i).χ (c i).e)
    (d: ∀ i,Budgets (c i).U (c i).V s (F ∘ (c i).e) (ψ i) (Q i) (c i).χ (c i).e)
    (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ) (q m:ℕ)
    (A:α→ Base→ zae.Tensor) (hA: ∀ a,ContDiff ℝ ∞ (A a))
    (hball: ∀ a,zaW univ reference r (A a)) {C:ℝ} (hC:0≤ C)
    (hbA: ∀ a,SR.WE.WB univ s (m + q + 1) C (A a)) (a₀:α):
    ∃ b: ∀ a i,zcJ (c i) (coefficient (Q i) (c i).e (A a)) s s q m,
      ∀ a i,(b a i).K=(b a₀ i).K∧(b a i).C=(b a₀ i).C∧
        (b a i).N=(b a₀ i).N∧(b a i).J=(b a₀ i).J∧(b a i).D=(b a₀ i).D:=by
  classical
  choose D hD get using fun i=>
    SR.RM.zdu.ZVR (c i) (h i) (d i) hs hs1 hρ q m hC
  have hb (a:α) (i:ι):=get i s hs le_rfl (A a) (hA a).contDiffOn
    (fun p _=>hball a p (mem_univ p)) ((hbA a).zcr (c i).openU)
  choose b hK hC' hN hJ hD' using hb
  refine ⟨b,?_⟩
  intro a i
  exact ⟨(hK a i).trans (hK a₀ i).symm,(hC' a i).trans (hC' a₀ i).symm,
    (hN a i).trans (hN a₀ i).symm,(hJ a i).trans (hJ a₀ i).symm,
    (hD' a i).trans (hD' a₀ i).symm⟩
lemma XjQ {ι:Type*} [Fintype ι] [DecidableEq ι]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {φ ψ:ι→ Base→ ℝ}
    {S:ι→ Set Base} (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    (v: ∀ l:zb4 ι,zgg F (zgv φ l) (zpi S l))
    {s r₀ r₁ ρ R:ℝ} {reference H:Base→ zae.Tensor}
    {Q:ι→ Base→ zae.Tensor→L[ℝ] ℝ}
    (h: ∀ i,zdu (c i).U (c i).V s r₁ ρ R reference
      (F ∘ (c i).e) (ψ i) (Q i) (c i).χ (c i).e)
    (d: ∀ i,Budgets (c i).U (c i).V s (F ∘ (c i).e) (ψ i) (Q i) (c i).χ (c i).e)
    (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ) (hgap:r₀ < r₁)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (q:ℕ)
    (g: ∀ m l,zd8 (v l) s s q (m + 1))
    {P:ℕ→ ℝ} (hP: ∀ m,0≤ P m)
    (hbφ: ∀ m i w,‖w‖ ≤ 1→ SR.WE.WB univ s (m + 1 + q + 1)
      (P m) (zaa w (φ i)))
    (hdecomp: ∀ A:Base→ zae.Tensor,zaW univ reference r₁ A→
      ∀ p,(∑ i,(c i).U.indicator
        (zpM (zb0 (ψ i) (coefficient (Q i) (c i).e A)) (c i).χ) p)=A p)
    {C₀:ℕ→ ℝ} (hC₀: ∀ m,1≤ C₀ m) (hH:ContDiff ℝ ∞ H)
    (hH0: ∀ p,‖H p - reference p‖ ≤ r₀)
    (hbH: ∀ m,SR.WE.WB univ s m (C₀ m) H):
    ∃ η₀:ℝ,∃ C E T:ℕ→ ℝ,0 < η₀∧η₀≤ 1∧
      (∀ m,0≤ C m∧0≤ E m∧0≤ T m)∧
      ∀ η,0 < η→ η≤ η₀→ ∀ δ,0≤ δ→ δ≤ η * s→
      ∃ U:RField 4,ContDiff ℝ ∞ U∧tsupport U ⊆ ⋃ i,S i∧
        (∀ m,SR.WE.WB univ (η * s) m (C m * (δ * (η * s))) U)∧
        (∀ m,SR.WE.WB univ (η * s) m
          (E m * δ * η ^ (q + 1) + T m * (δ ^ 3 / (η * s)))
          (fun p=>za7 (fun x=>F x + U x) p - za7 F p - δ ^ 2 • H p)):=by
  classical
  obtain ⟨B,K,η₀,hη₀,hη₁,ht⟩:=Zym Finset.univ
    (fun i _=>h i) (fun i _=>d i) hs hs1 hρ hgap
    (fun i _=>(c i).closedS) (fun i _=>(c i).supportU) (fun i _=>(c i).cutoff)
    (fun A hb p=>hdecomp A hb p) q q hC₀ hH hH0 hbH
  let α:={η:ℝ // 0 < η∧η≤ η₀}
  let a₀:α:=⟨η₀,hη₀,le_rfl⟩
  have ha (a:α):=ht a.val a.property.1 a.property.2 q le_rfl
  choose A hA hball hsm hsize hres using ha
  have hb (m:ℕ):=ZVl c h d hs hs1 hρ q
    (m + 1 + q + 1 + 1) A hA hball
    (abs_nonneg (zdy (q + 2) C₀ B q ((m + 1 + q + 1 + 1) + q + 1)))
    (fun a=>(hsize a _).mono_const (le_abs_self _)) a₀
  choose b hnum using hb
  have hi (m:ℕ):=ZqF hF c v hs hs1 (hP m) hφ q m a₀
    (b m) (g m) (hnum m) (hbφ m)
  choose C E T hC hE hT hi using hi
  let D:ℕ→ ℝ:=fun m=> |zdR (q + 2) C₀ B K q m|
  refine ⟨η₀,C,(fun m=>E m + D m),T,hη₀,hη₁,
    (fun m=>⟨hC m,add_nonneg (hE m) (abs_nonneg _),hT m⟩),?_⟩
  intro η hη hηsmall δ hδ hδτ
  let a:α:=⟨η,hη,hηsmall⟩
  have hτ:0 < η * s:=mul_pos hη hs
  have hτs:η * s≤ s:=mul_le_of_le_one_left hs.le (hηsmall.trans hη₁)
  let Z:=fun i=>(c i).amplitude (coefficient (Q i) (c i).e (A a)) δ (η * s) q
  let X:=zew (η * s) φ Z
  let V:=fun p=> ∑ l,(v l).solve (η * s) (zeD (η * s) φ Z l) q p
  let U:=fun p=>X p + V p
  have hinc (m):=hi m a (η * s) hτ hτs δ hδ hδτ
  refine ⟨U,(hinc 0).1,(hinc 0).2.1,(fun m=>(hinc m).2.2.1),?_⟩
  intro m
  have hZ (i):ContDiff ℝ ∞ (Z i):=
    (c i).zgh ((h i).zgh hρ (hA a).contDiffOn
      (fun p _=>hball a p (mem_univ p))) δ (η * s) q |>.1
  have hzero:=zT5 hφ hZ (η * s)
  have heq:zfC (η * s) φ Z=fun p=> ∑ i,
      zcz (η * s) (fun p=>((c i).χ p).1)
        (zi8 (fun i=>(c i).U) δ (η * s) (fun i=>F ∘ (c i).e) ψ Q
          (fun i=>(c i).χ) (fun i=>(c i).e) q (A a) i) p:=by
    funext p
    apply Finset.sum_congr rfl
    intro i hi'
    exact congrFun ((c i).ZEL ((h i).zgh hρ (hA a).contDiffOn
      (fun p _=>hball a p (mem_univ p))) δ (η * s) q) p
  have hr:=(hres a δ m).zdg hτ.le hτs
  change SR.WE.WB univ (η * s) m
    (δ ^ 2 * (zdR (q + 2) C₀ B K q m * η ^ (q + 1)))
    (fun p=>(∑ i,zcz (η * s) (fun p=>((c i).χ p).1)
      (zi8 (fun i=>(c i).U) δ (η * s) (fun i=>F ∘ (c i).e) ψ Q
        (fun i=>(c i).χ) (fun i=>(c i).e) q (A a) i) p) - δ ^ 2 • H p) at hr
  simp only [← congrFun heq] at hr
  have hb1:=(hinc m).2.2.2
  rw [mul_div_cancel_right₀ η hs.ne'] at hb1
  have hleft:=((zlg isOpen_univ (hF.add (hinc m).1).contDiffOn).sub
    (zlg isOpen_univ hF.contDiffOn)).sub hzero.contDiffOn
  have hadd:=WB.add isOpen_univ.uniqueDiffOn hτ.le hleft
    (hzero.sub ((contDiff_const (c:=δ ^ 2)).smul hH)).contDiffOn hb1 hr
  have hδ1:δ≤ 1:=hδτ.trans (hτs.trans hs1)
  have hdd:δ ^ 2≤ δ:=by nlinarith
  have hbmean:δ ^ 2 * (zdR (q + 2) C₀ B K q m * η ^ (q + 1))≤
      D m * δ * η ^ (q + 1):=by
    calc
      _≤ δ ^ 2 * (D m * η ^ (q + 1)):=by gcongr; exact le_abs_self _
      _≤ δ * (D m * η ^ (q + 1)):=mul_le_mul_of_nonneg_right hdd
        (mul_nonneg (abs_nonneg _) (pow_nonneg hη.le _))
      _=_:=by ring
  have hc:E m * δ * η ^ (q + 1) + T m * (δ ^ 3 / (η * s)) +
      δ ^ 2 * (zdR (q + 2) C₀ B K q m * η ^ (q + 1))≤
      (E m + D m) * δ * η ^ (q + 1) + T m * (δ ^ 3 / (η * s)):=by nlinarith [hbmean]
  apply (hadd.mono_const hc).congr
  intro p hp
  simp only
  abel
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Bundle Manifold Filter
lemma XE6 (v w:Space):
    inner ℝ v w= ∑ i:Fin 4,v i * w i:=by
  simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]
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
lemma zai.Zc6 {H:zae.Tensor}
    (h₀:0 < H 0) (hdet:0 < H 0 * H 2 - (H 1)^2):
    ∃ P:zaT,∀ j,0 < P.Q j H:=by
  obtain ⟨β,r,hr,h₁,h₂⟩:=Zc3 h₀ hdet
  let t₀:=β + r * (-(5/2):ℝ)
  let t₁:=β + r * (0:ℝ)
  let t₂:=β + r * (5/2:ℝ)
  have h01:t₀ < t₁:=by dsimp [t₀,t₁]; linarith
  have h12:t₁ < t₂:=by dsimp [t₁,t₂]; linarith
  have hp:=ZfE h₀ hr h₁ h₂
    (show (-(5/2):ℝ)∈ Ioo (-3:ℝ) (-2) by norm_num)
    (show (0:ℝ)∈ Ioo (-(1/4):ℝ) (1/4) by norm_num)
    (show (5/2:ℝ)∈ Ioo (2:ℝ) 3 by norm_num)
  let ξ:Fin 3→ Base:= ![(1,t₀),(1,t₁),(1,t₂)]
  let Q:Fin 3→ zae.Tensor→L[ℝ] ℝ:=
    ![zjj t₀ t₁ t₂,zjj t₁ t₀ t₂,zjj t₂ t₀ t₁]
  have hd: ∀ A,∑ j,Q j A • zdC (ξ j)=A:=by
    intro A
    simpa only [Fin.sum_univ_three,ξ,Q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,
      Fin.succ_zero_eq_one] using
      ZhN h01.ne (h01.trans h12).ne h12.ne A
  have hn: ∀ j,ξ j≠ 0:=by
    intro j
    fin_cases j <;> simp [ξ]
  refine ⟨⟨ξ,Q,hd,hn⟩,?_⟩
  intro j
  fin_cases j
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2
lemma ZwJ (g:SmoothMetric M) (p:M):
    ∃ (P:zaT) (U:Set M),IsOpen U∧p∈ U∧
      U ⊆ (ccV p).source∧
      ∀ q∈ U,∀ j,0 < P.Q j (zbP g p (ccV p q)):=by
  obtain ⟨P,hP⟩:=zai.Zc6
    (zrK g p).1 (zrK g p).2
  let V:Set zae.Tensor:= ⋂ j:Fin 3,{A | 0 < P.Q j A}
  have hV:IsOpen V:=isOpen_iInter_of_finite (fun j=>isOpen_lt continuous_const (P.Q j).continuous)
  have hpV:zbP g p (zbd p)∈ V:=mem_iInter.mpr hP
  have hn:=(zDq g p).preimage_mem_nhds (hV.mem_nhds hpV)
  obtain ⟨W,hWV,hW,hpW⟩:=mem_nhds_iff.mp hn
  let U:Set M:=(ccV p).source ∩ (ccV p) ⁻¹' W
  refine ⟨P,U,(ccV p).isOpen_inter_preimage hW,?_,fun _ h=>h.1,?_⟩
  · refine ⟨?_,?_⟩
    · rw [zcD]
      exact mem_chart_source Plane p
    · change ccV p p∈ W
      simpa [zzd,ziE,zbd,pM] using hpW
  · intro q hq j
    exact mem_iInter.mp (hWV hq.2) j
variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]
omit [SecondCountableTopology M] in
lemma Xix (g:SmoothMetric M):
    ∃ (t:Finset M) (P:t→ zaT) (b:t→ Fin 3→ M→ ℝ),
      (∀ (i:t) j,ContMDiff pM 𝓘(ℝ) ∞ (b i j))∧
      (∀ (i:t) j,HasCompactSupport (b i j))∧
      (∀ (i:t) j,tsupport (b i j) ⊆ (ccV (i:M)).source)∧
      (∀ (i:t) j q,0≤ b i j q)∧
      (∀ (i:t) j,ContMDiffOn pM 𝓘(ℝ) ∞ (zdH (i:M) ((P i).ξ j))
        (ccV (i:M)).source)∧
      ∀ (q:M) (v u:TangentSpace pM q),
        ∑ i,∑ j,(b i j q)^2 *
          (zqP (zdH (i:M) ((P i).ξ j)) q v:ℝ) *
          (zqP (zdH (i:M) ((P i).ξ j)) q u:ℝ)=g.inner q v u:=by
  classical
  choose P U hU hpU hsource hpos using ZwJ g
  obtain ⟨t,χ,hχ,hsupp,hcompact,hnonneg,hsquare⟩:=
    zwr (E:=Plane) U hU hpU
  have hsource' (i:t):tsupport (χ i) ⊆ (ccV (i:M)).source:=
    (hsupp i).trans (hsource i)
  have hpos' (i:t) (q:M) (hq:q∈ tsupport (χ i)) (j):
      0 < (P i).Q j (zbP g (i:M) (ccV (i:M) q)):=
    hpos i q (hsupp i hq) j
  let b:t→ Fin 3→ M→ ℝ:=fun i j=>zl3 g (i:M) ((P i).Q j) (χ i) 1
  obtain ⟨hbsmooth,hbcompact,hdecomp⟩:=zXY g
    (fun i:t=>(i:M)) (fun i:t=>P i) χ (fun _ _=>1)
    hχ hcompact hsource' hsquare (fun _ _=>one_ne_zero) hpos'
  refine ⟨t,(fun i:t=>P i),b,hbsmooth,hbcompact,?_,?_,?_,?_⟩
  · intro i j
    exact (zMm g (i:M) ((P i).Q j) (χ i) 1).trans (hsource' i)
  · intro i j q
    exact mul_nonneg (hnonneg i q) (div_nonneg (Real.sqrt_nonneg _) zero_le_one)
  · intro i j
    exact ZkR (i:M) ((P i).ξ j)
  · intro q v u
    simpa only [one_smul] using hdecomp q v u
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zAK (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (O:Set M):
    Set JP.Base:=
  ((chart q).trans e) '' (O ∩ ((chart q).trans e).source)
lemma zNe (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (O:Set M):
    ∀ y∈ zAK q e O,
      e.symm y∈ (chart q).target∧(chart q).symm (e.symm y)∈ O:=by
  rintro y ⟨p,⟨hpO,hps⟩,rfl⟩
  have hpe:chart q p∈ e.source:=hps.2
  have he:=e.left_inv hpe
  change e.symm (e (chart q p))∈ (chart q).target∧
    (chart q).symm (e.symm (e (chart q p)))∈ O
  rw [he,(chart q).left_inv hps.1]
  exact ⟨(chart q).map_source hps.1,hpO⟩
lemma zNd (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (O:Set M)
    {p:M} (hps:p∈ ((chart q).trans e).source) (hpO:p∈ closure O):
    e (chart q p)∈ closure (zAK q e O):=by
  have hc:ContinuousAt ((chart q).trans e) p:=((chart q).trans e).continuousAt hps
  exact mem_closure_image hc (((chart q).trans e).open_source.closure_inter ⟨hpO,hps⟩)
namespace SmoothingAtlas
variable [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M)
lemma zAP (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hp:p∈ ((chart (i:M)).trans e).source) (hw:A.weight i p≠ 0):
    NF.gramDet
      (SM.zaa SM.dx (A.zao i e.symm F)
        (zac (e (chart (i:M) p))))
      (SM.zaa SM.dy (A.zao i e.symm F)
        (zac (e (chart (i:M) p))))≠ 0:=by
  have hpe:chart (i:M) p∈ e.source:=hp.2
  apply A.zAQ i e he hi hF
  · simpa only [zac.symm_apply_apply] using e.map_source hpe
  · rw [zac.symm_apply_apply,e.left_inv hpe,zbk,
      indicator_of_mem ((chart (i:M)).map_source hp.1),(chart (i:M)).left_inv hp.1]
    exact hw
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP WE
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZsT (i:B.centers) (j:A.centers) (h:Base→ V):
    localize (i:M) (B.weight i) (restore (j:M) (A.outer j) h)=
      fun x=>localize (i:M) (B.weight i) (A.outer j) x •
        h (transition (i:M) (j:M) x):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · simp only [localize,restore,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [localize,restore,indicator_of_mem hi,indicator_of_notMem hj,hz,smul_zero,zero_smul]
  · simp only [localize,indicator_of_notMem hi,zero_smul]
lemma ZsU (i:B.centers) (j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→
      WE.WB univ s m C h→
      WE.WB univ s m (D*C)
        (localize (i:M) (B.weight i) (restore (j:M) (A.outer j) h)):=by
  let K:=(chart (i:M)) '' (tsupport (B.weight i) ∩ tsupport (A.outer j))
  have hK:IsCompact K:=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono (fun _ h=>B.weight_support i h.1))
  have hKO:K ⊆ (transition (i:M) (j:M)).source:=by
    rintro x ⟨p,hp,rfl⟩
    refine ⟨(chart (i:M)).map_source (B.weight_support i hp.1),?_⟩
    change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
    rw [(chart (i:M)).left_inv (B.weight_support i hp.1)]
    exact A.outer_support j hp.2
  obtain ⟨D,hD,hd⟩:=zC3 (V:=V)
    (transition (i:M) (j:M)).open_source hK hKO
    (zdf (i:M) (B.weight_smooth i) (B.weight_support i) (A.outer_smooth j))
    (zsi (i:M) (B.weight_support i) (A.outer j))
    (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hb
  rw [A.ZsT B]
  exact hd h s C hs hs1 hC hh hb
lemma zti (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.WB s m C F→ B.WB s m (D*C) F:=by
  classical
  choose D hD hd using fun (i:B.centers) (j:A.centers)=>
    A.ZsU (V:=V) B i j m
  refine ⟨∑ i:B.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro F s C hs hs1 hC hF hb i
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j*C)
    (fun j=>localize (i:M) (B.weight i)
      (restore (j:M) (A.outer j) (localize (j:M) (A.weight j) F)))
    (fun j _=>(zdf (i:M) (B.weight_smooth i) (B.weight_support i)
      (ze2 (j:M) (A.outer_smooth j) (A.outer_support j)
        (zdf (j:M) (A.weight_smooth j) (A.weight_support j) hF))).contDiffOn)
    (fun j _=>hd i j _ s C hs hs1 hC
      (zdf (j:M) (A.weight_smooth j) (A.weight_support j) hF) (hb j))
  have he:localize (i:M) (B.weight i) F=fun x=> ∑ j:A.centers,
      localize (i:M) (B.weight i)
        (restore (j:M) (A.outer j) (localize (j:M) (A.weight j) F)) x:=by
    conv_lhs=>rw [← A.zGT F]
    exact zul Finset.univ _ _ _
  rw [he]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum
    (fun k _=>Finset.sum_nonneg (fun j _=>hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Topology
namespace SR.JP
lemma zZh {G H:Base→ Space} {x:Base}
    (h:G=ᶠ[𝓝 x] H) (w:List (Fin 2)) (a:Fin 4):
    jet G w a=ᶠ[𝓝 x] jet H w a:=by
  induction w with
  | nil=>exact h.mono (fun _ he=>congrFun he a)
  | cons i w ih=>
    filter_upwards [ih.fderiv (𝕜:=ℝ)] with y hy
    exact congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV i)) hy
namespace Expression
lemma zWh {G H:Base→ Space} {x:Base}
    (h:G=ᶠ[𝓝 x] H) (e:Expression) (t:ℝ):
    e.eval G (x,t)=e.eval H (x,t):=by
  induction e with
  | coeff c=>
    change c (lowJet G x,t)=c (lowJet H x,t)
    rw [zMa h]
  | atom w a e ih=>
    change jet G w a x * e.eval G (x,t)=jet H w a x * e.eval H (x,t)
    rw [(zZh h w a).self_of_nhds,ih]
  | add e f ihe ihf=>
    change e.eval G (x,t)+f.eval G (x,t)=e.eval H (x,t)+f.eval H (x,t)
    rw [ihe,ihf]
end Expression
end SR.JP
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xym:NormedAddCommGroup TF:=inferInstance
local instance Xyn:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xyk: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xyl: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xyo (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xyp (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zz3 (i:A.centers) {X:M→ Space} {p:M}
    (hp:p∈ (chart (i:M)).source) (hX:X=ᶠ[𝓝 p] 0):
    A.zaj i X=ᶠ[𝓝 (chart (i:M) p)] 0:=by
  have ht:=(chart (i:M)).map_source hp
  have hc:Tendsto (chart (i:M)).symm (𝓝 (chart (i:M) p)) (𝓝 p):=by
    simpa only [(chart (i:M)).left_inv hp] using
      ((chart (i:M)).continuousAt_symm ht).tendsto
  have he:=hX.comp_tendsto hc
  filter_upwards [he,(chart (i:M)).open_target.mem_nhds ht] with y hy hyt
  change X ((chart (i:M)).symm y)=0 at hy
  change sC (localize (i:M) (A.outer i) X y)=0
  simp only [localize,indicator_of_mem hyt,hy,smul_zero,map_zero]
lemma zRs {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    (F X:M→ Space) {p:M} (hp:p ∉ tsupport X):
    A.zdP P ε F X p=0:=by
  classical
  unfold zdP zba
  apply Finset.sum_eq_zero
  intro i _
  by_cases ho:A.outer i p=0
  · simp only [zaL,ho,zero_smul]
  · have hps:=A.outer_support i (subset_tsupport (A.outer i) ho)
    have hz:=A.zz3 i hps (notMem_tsupport_iff_eventuallyEq.mp hp)
    have hn:chart (i:M) p ∉ tsupport (A.zaj i X):=
      notMem_tsupport_iff_eventuallyEq.mpr hz
    have hcomp:(A.zaj i X ∘ pI.symm) ∘
        pI=A.zaj i X:=by
      funext y
      simp only [Function.comp_apply,pI.symm_apply_apply]
    have he:zeY (P i) ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0
        (pI (chart (i:M) p))=0:=by
      funext k
      simp only [zeY,linearized,hcomp,
        pI.symm_apply_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [(P i k l).zB0 (A.zaj i F) hn 0,mul_zero]
    simp only [zaL,he,map_zero,smul_zero]
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
lemma zGj {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base}
    (hD: ∀ x∈ U,gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    (v w:Base):ContDiffOn ℝ ∞ (zaf F v w) U:=by
  intro x hx
  exact (zgI
    (zbK hF dx).contDiffAt
    (zbK hF dy).contDiffAt
    (zbK (zbK hF w) v).contDiffAt
    (hD x hx)).contDiffWithinAt
lemma ZNK {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base}
    (hD: ∀ x∈ U,gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    {v:Base→ Base} (hv:ContDiffOn ℝ ∞ v U):
    ContDiffOn ℝ ∞ (fun x=>zaf F (v x) (v x) x) U:=by
  have hx:=zGj hF hD dx dx
  have hxy:=zGj hF hD dx dy
  have hy:=zGj hF hD dy dy
  have hvx:ContDiffOn ℝ ∞ (fun x=>(v x).1) U:=contDiff_fst.comp_contDiffOn hv
  have hvy:ContDiffOn ℝ ∞ (fun x=>(v x).2) U:=contDiff_snd.comp_contDiffOn hv
  have hh:=(((hvx.pow 2).smul hx).add
    ((((contDiffOn_const:ContDiffOn ℝ ∞ (fun _:Base=>(2:ℝ)) U).mul hvx).mul hvy).smul hxy)).add ((hvy.pow 2).smul hy)
  convert hh using 1
  funext x
  rw [zsP hF]
  rfl
lemma zpk {F:RField 4} (hF:ContDiff ℝ ∞ F) (z:ℝ):
    ContDiff ℝ ∞ (zaO F z):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact zbK hF dx
  · exact zbK hF dy
  · exact zbK (zbK hF dy) dy
  · exact zbK (zbK hF dy) dx
  · exact (contDiff_const:ContDiff ℝ ∞ (fun _:Base=>z)).smul (zbK (zbK hF dx) dx)
lemma ZLU {F:RField 4} (hF:ContDiff ℝ ∞ F) (z:ℝ)
    {U:Set Base} (hreg: ∀ x∈ U,zaO F z x∈ zcG):
    ContDiffOn ℝ ∞ (fun x=>zbt (zaO F z x)) U:=by
  intro x hx
  exact ((zyX (hreg x hx)).comp x
    (zpk hF z).contDiffAt).contDiffWithinAt
lemma Zea {F:RField 4} {x:Base}
    (hD:gramDet (zaa dx F x) (zaa dy F x)≠ 0) (v w:Base):
    zaa dx F x ⬝ᵥ zaf F v w x=0∧
    zaa dy F x ⬝ᵥ zaf F v w x=0:=
  zgb _ _ _ hD
end SR.za2
end
section
open Set
open scoped ContDiff
namespace SR.SV.Loop
open JP zaE WE zbz
lemma ZLy {f:JP.Base→ Euclidean}
    {S:Set JP.Base} (hS:IsOpen S)
    (hf:ContDiff ℝ ∞ f) {C z:ℝ} (hC:0≤ C) (hz:0≤ z) (hz1:z≤ 1)
    (hb:WB S 1 2 C f) {p:JP.Base} (hp:p∈ S):
    ‖zdO f z p‖ ≤ C:=by
  have hw (vs:List (Fin 2)) (hlen:vs.length≤ 2):
      ‖zcw (vs.map cvV) f p‖ ≤ C:=by
    have hv: ∀ v∈ vs.map cvV,‖v‖ ≤ 1:=by
      intro v hv
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hv
      exact zsq j
    have hb':WB S 1 (0+(vs.map cvV).length) C f:=
      hb.zaH (by simpa only [zero_add,List.length_map] using hlen)
    have hh:=hb'.zcw hS zero_lt_one hC hf.contDiffOn
      (vs.map cvV) hv 0
    simpa only [one_pow,div_one] using hh.norm_le hp
  have hx:‖zaM f (cvV 0) p‖ ≤ C:=by
    dsimp only [zaM]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [0] (by decide)
  have hy:‖zaM f (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1] (by decide)
  have hdir (v:JP.Base):zaM f v=(fun q=>fderiv ℝ f q v):=rfl
  have hxx:‖zaM (zaM f (cvV 0)) (cvV 0) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [0,0] (by decide)
  have hxy:‖zaM (zaM f (cvV 0)) (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1,0] (by decide)
  have hyy:‖zaM (zaM f (cvV 1)) (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1,1] (by decide)
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hyy
  · exact hxy
  · change ‖z • zaM (zaM f (cvV 0)) (cvV 0) p‖ ≤ C
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left hxx hz).trans (mul_le_of_le_one_left hC hz1)
end SR.SV.Loop
namespace SR.FS
open JP SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zNp (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S)):
    ∃ D:ℝ,0≤ D∧ ∀ F G:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ∀ C z:ℝ,0≤ C→ 0≤ z→ z≤ 1→ A.WB 1 2 C (G-F)→
      ∀ p∈ S,
      ‖zdO (A.zay i G ∘ T) z p-
        zdO (A.zay i F ∘ T) z p‖ ≤ D*C:=by
  obtain ⟨D₀,hD₀,hd⟩:=A.zrb (V:=Space) i 2
  obtain ⟨D₁,hD₁,hcomp⟩:=zSJ (E:=Space) hT hS hSc 2
  refine ⟨D₁*D₀,mul_nonneg (by linarith) hD₀,?_⟩
  intro F G hF hG C z hC hz hz1 hdiff p hp
  have hb:=hd (G-F) 1 C zero_lt_one le_rfl hC (hG.sub hF) hdiff
  have hc:=hcomp (A.zay i (G-F)) (D₀*C)
    (mul_nonneg hD₀ hC) (A.zcx i (hG.sub hF)) hb
  have hid:A.zay i (G-F) ∘ T=
      (A.zay i G ∘ T)-(A.zay i F ∘ T):=by
    rw [A.zQp]
    rfl
  rw [hid] at hc
  rw [← Zde ((A.zcx i hG).comp hT)
    ((A.zcx i hF).comp hT)]
  have hh:=ZLy hS
    (((A.zcx i hG).comp hT).sub ((A.zcx i hF).comp hT))
    (mul_nonneg (by linarith:0≤ D₁) (mul_nonneg hD₀ hC)) hz hz1 hc hp
  change ‖zdO ((A.zay i G ∘ T)-(A.zay i F ∘ T)) z p‖ ≤
    D₁*(D₀*C) at hh
  exact hh.trans_eq (mul_assoc D₁ D₀ C).symm
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh za2 SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZIN (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {F G:M→ Space} {p:JP.Base}
    (hp:T p∈ (chart (i:M)).target)
    (hFG:F=ᶠ[𝓝 ((chart (i:M)).symm (T p))] G):
    A.zao i T F=ᶠ[𝓝 (zac p)] A.zao i T G:=by
  have hsource:=(chart (i:M)).map_target hp
  have hz:F-G=ᶠ[𝓝 ((chart (i:M)).symm (T p))] 0:=by
    filter_upwards [hFG] with q hq
    simp only [Pi.sub_apply,hq,sub_self,Pi.zero_apply]
  have he:=A.zz3 i hsource hz
  rw [(chart (i:M)).right_inv hp] at he
  rw [A.zLS] at he
  have hg:A.zaj i F=ᶠ[𝓝 (T p)] A.zaj i G:=by
    filter_upwards [he] with q hq
    exact sub_eq_zero.mp hq
  have ht:=hT.continuous.tendsto p
  have hb:=zac.symm.continuous.tendsto (zac p)
  rw [zac.symm_apply_apply] at hb
  exact hg.comp_tendsto (ht.comp hb)
lemma ZJk (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {F G:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hG:ContMDiff pM sM ∞ G) {O:Set JP.Base}
    (hO: ∀ p∈ O,T p∈ (chart (i:M)).target)
    (hext: ∀ p∈ O,F=ᶠ[𝓝 ((chart (i:M)).symm (T p))] G)
    (z:ℝ):
    ∀ p∈ closure O,zaO (A.zao i T F) z (zac p)=
      zaO (A.zao i T G) z (zac p):=by
  have he:EqOn (fun p=>zaO (A.zao i T F) z (zac p))
      (fun p=>zaO (A.zao i T G) z (zac p)) O:=by
    intro p hp
    have hh:=A.ZIN i hT (hO p hp) (hext p hp)
    have hd (v:SM.Base):=RM.zlh hh v
    have hdd (v w:SM.Base):=RM.zlh (hd w) v
    funext j
    fin_cases j
    · exact (hd SM.dx).eq_of_nhds
    · exact (hd SM.dy).eq_of_nhds
    · exact (hdd SM.dy SM.dy).eq_of_nhds
    · exact (hdd SM.dx SM.dy).eq_of_nhds
    · exact congrArg (fun v=>z • v) (hdd SM.dx SM.dx).eq_of_nhds
  exact he.closure ((zpk (A.zfM i hT hF) z).continuous.comp
    zac.continuous) ((zpk (A.zfM i hT hG) z).continuous.comp
    zac.continuous)
lemma ZJl (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S)):
    ∃ D:ℝ,0≤ D∧ ∀ F G:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ∀ C z:ℝ,0≤ C→ 0≤ z→ z≤ 1→ A.WB 1 2 C (G-F)→ ∀ p∈ S,
      ‖zaO (A.zao i T G) z (zac p)-
        zaO (A.zao i T F) z (zac p)‖ ≤ D*C:=by
  obtain ⟨D,hD,hbound⟩:=A.zNp i hT hS hSc
  refine ⟨‖zc0‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F G hF hG C z hC hz hz1 hb p hp
  rw [← A.zNi i hT hG,← A.zNi i hT hF,← map_sub]
  exact (zc0.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hbound F G hF hG C z hC hz hz1 hb p hp)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
lemma ZI8 (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S)):
    ∃ D:ℝ,0≤ D∧ ∀ F G V W:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ContMDiff pM sM ∞ V→ ContMDiff pM sM ∞ W→
      ∀ b c:ℝ,0≤ b→ 0≤ c→ A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set JP.Base,(∀ p∈ O,T p∈ (chart (i:M)).target)→
      (∀ p∈ O,V=ᶠ[𝓝 ((chart (i:M)).symm (T p))] G)→
      ∀ p∈ closure O ∩ S,
      ‖zaO (A.zao i T W) 1 (zac p)-
        zaO (A.zao i T F) 1 (zac p)‖ ≤ D*(b+c):=by
  obtain ⟨D,hD,hbound⟩:=A.ZJl i hT hS hSc
  refine ⟨D,hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV O hO hext p hp
  have he:=A.ZJk i hT hV hG hO hext 1 p hp.1
  have hfirst:=hbound V W hV hW c 1 hc zero_le_one le_rfl hWV p hp.2
  have hsecond:=hbound F G hF hG b 1 hb zero_le_one le_rfl hGF p hp.2
  have ht:=norm_sub_le_norm_sub_add_norm_sub (zaO (A.zao i T W) 1 (zac p))
    (zaO (A.zao i T V) 1 (zac p))
    (zaO (A.zao i T F) 1 (zac p))
  rw [he] at ht hfirst
  exact ht.trans ((add_le_add hfirst hsecond).trans_eq (by ring))
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZJC {F G:M→ Space} {p:M}
    (hFG:F=ᶠ[𝓝 p] G) (i:A.centers) (hp:p∈ (chart (i:M)).source):
    (sC ∘ A.zab i F)=ᶠ[
      𝓝 (pI (chart (i:M) p))]
        (sC ∘ A.zab i G):=by
  have ht:Tendsto (fun x:SM.Base=>(chart (i:M)).symm (pI.symm x))
      (𝓝 (pI (chart (i:M) p))) (𝓝 p):=by
    have hc:Tendsto (chart (i:M)).symm (𝓝 (chart (i:M) p)) (𝓝 p):=by
      simpa only [(chart (i:M)).left_inv hp] using
        ((chart (i:M)).continuousAt_symm ((chart (i:M)).map_source hp)).tendsto
    have hi:Tendsto pI.symm
        (𝓝 (pI (chart (i:M) p))) (𝓝 (chart (i:M) p)):=by
      simpa only [LinearIsometryEquiv.symm_apply_apply] using
        (pI.symm.continuousAt (x:=pI (chart (i:M) p))).tendsto
    exact hc.comp hi
  filter_upwards [hFG.comp_tendsto ht] with x hx
  change sC (localize (i:M) (A.outer i) F (pI.symm x))=
    sC (localize (i:M) (A.outer i) G (pI.symm x))
  unfold localize
  by_cases hxT:pI.symm x∈ (chart (i:M)).target
  · simp only [indicator_of_mem hxT]
    change F ((chart (i:M)).symm (pI.symm x))=
      G ((chart (i:M)).symm (pI.symm x)) at hx
    rw [hx]
  · simp only [indicator_of_notMem hxT]
lemma ZJD {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G)
    {O:Set M} (hext: ∀ p∈ O,F=ᶠ[𝓝 p] G)
    (i:A.centers) (m:ℕ):
    ∀ p∈ closure O,p∈ (chart (i:M)).source→
      iteratedFDeriv ℝ m (sC ∘ A.zab i F)
        (pI (chart (i:M) p))=
      iteratedFDeriv ℝ m (sC ∘ A.zab i G)
        (pI (chart (i:M) p)):=by
  let U:=(chart (i:M)).source
  have hU:IsOpen U:=(chart (i:M)).open_source
  let a:=fun p=>iteratedFDeriv ℝ m (sC ∘ A.zab i F)
    (pI (chart (i:M) p))
  let b:=fun p=>iteratedFDeriv ℝ m (sC ∘ A.zab i G)
    (pI (chart (i:M) p))
  have hca:ContinuousOn a U:=
    ((sC.contDiff.comp (A.zbl i hF)).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).comp_continuousOn (pI.continuous.comp_continuousOn (chart (i:M)).continuousOn)
  have hcb:ContinuousOn b U:=
    ((sC.contDiff.comp (A.zbl i hG)).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).comp_continuousOn (pI.continuous.comp_continuousOn (chart (i:M)).continuousOn)
  have he:EqOn a b (O ∩ U):=by
    intro p hp
    exact ((A.ZJC (hext p hp.1) i hp.2).iteratedFDeriv ℝ m).eq_of_nhds
  have hclosed:=he.of_subset_closure (hca.mono inter_subset_right) (hcb.mono inter_subset_right)
    (fun p hp=>⟨subset_closure hp.1,hp.2⟩) hU.closure_inter
  exact fun p hp hpU=>hclosed ⟨hp,hpU⟩
end SmoothingAtlas
end SR.FS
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
lemma zWF (j:A.centers):
    ∃ D:ℝ,0≤ D∧ ∀ F G V W:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ContMDiff pM sM ∞ V→ ContMDiff pM sM ∞ W→
      ∀ b c:ℝ,0≤ b→ 0≤ c→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ q∈ O,V=ᶠ[𝓝 q] G)→
      ∀ p∈ closure O,p∈ tsupport (A.weight j)→
      ∀ m≤ 2,
      ‖iteratedFDeriv ℝ m (sC ∘ A.zab j (W-F))
        (pI (chart (j:M) p))‖ ≤ D*(b+c):=by
  obtain ⟨D,hD,hd⟩:=A.ziW (V:=Space) j 2
  refine ⟨‖sC.toContinuousLinearMap‖*D,
    mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp m hm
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
  have he': ∀ q∈ O,W-F=ᶠ[𝓝 q] H:=by
    intro q hq
    filter_upwards [hext q hq] with x hx
    dsimp [H]
    rw [hx]
    abel
  have hjet:=A.ZJD (hW.sub hF) hH he' j m
    p hpO (A.weight_support j hp)
  change iteratedFDeriv ℝ m (sC ∘ A.zab j (W-F))
    (pI (chart (j:M) p))=_ at hjet
  rw [hjet]
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,mul_assoc] using
    hlinear m hm (pI (chart (j:M) p)) (mem_univ _)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Topology Matrix
namespace SR.za2
open SM RM
lemma ZdV {F G:RField 4} (hF:ContDiff ℝ ∞ F)
    (hG:ContDiff ℝ ∞ G) (z:ℝ) (p:Base):
    zaO (G-F) z p=zaO G z p-zaO F z p:=by
  have hd (v:Base):zaa v (G-F)=zaa v G-zaa v F:=by
    funext y
    change (fderiv ℝ (G-F) y) v=_
    rw [fderiv_sub (hG.differentiable (by simp) y) (hF.differentiable (by simp) y)]
    rfl
  have hdd (v w:Base):zaa v (zaa w (G-F))=
      zaa v (zaa w G)-zaa v (zaa w F):=by
    rw [hd]
    funext y
    change (fderiv ℝ (zaa w G-zaa w F) y) v=_
    rw [fderiv_sub ((zbK hG w).differentiable (by simp) y)
      ((zbK hF w).differentiable (by simp) y)]
    rfl
  funext i
  fin_cases i
  · exact congrFun (hd dx) p
  · exact congrFun (hd dy) p
  · exact congrFun (hdd dy dy) p
  · exact congrFun (hdd dx dy) p
  · change z • zaa dx (zaa dx (G-F)) p=
      z • zaa dx (zaa dx G) p-z • zaa dx (zaa dx F) p
    rw [congrFun (hdd dx dx) p,Pi.sub_apply,smul_sub]
lemma ZdU {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base) {C:ℝ} (hC:0≤ C)
    (hb: ∀ k≤ 2,‖iteratedFDeriv ℝ k F p‖ ≤ C):
    ‖zaO F 1 p‖ ≤ C:=by
  have h1:‖fderiv ℝ F p‖ ≤ C:=by simpa only [norm_iteratedFDeriv_one] using hb 1 (by omega)
  have h2:‖fderiv ℝ (fderiv ℝ F) p‖ ≤ C:=by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hb 2 (by omega)
  have hv (v:Base) (hv:‖v‖ ≤ 1):‖zaa v F p‖ ≤ C:=by
    exact ((fderiv ℝ F p).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa using h1))
  have hvw (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
      ‖zaa v (zaa w F) p‖ ≤ C:=by
    rw [zu0 ((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) p)]
    exact ((fderiv ℝ (fderiv ℝ F) p v).le_opNorm w).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by
        simpa only [mul_one] using ((fderiv ℝ (fderiv ℝ F) p).le_opNorm v).trans
          ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa using h2))))
  have hx:‖dx‖ ≤ 1:=by simp [dx]
  have hy:‖dy‖ ≤ 1:=by simp [dy]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact hv dx hx
  · exact hv dy hy
  · exact hvw dy dy hy hy
  · exact hvw dx dy hx hy
  · change ‖(1:ℝ) • zaa dx (zaa dx F) p‖ ≤ C
    simpa only [one_smul] using hvw dx dx hx hx
end SR.za2
namespace SR.FS
open JP RM SM za2
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma XiT (j:A.centers)
    (houter: ∀ x∈ tsupport (A.weight j),A.outer j=ᶠ[𝓝 x] (fun _=>1)):
    ∃ D:ℝ,0≤ D∧ ∀ F G V W:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ContMDiff pM sM ∞ V→ ContMDiff pM sM ∞ W→
      ∀ b c:ℝ,0≤ b→ 0≤ c→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ p∈ tsupport (A.weight j),V=ᶠ[𝓝 p] G→
      ‖zaO (sC ∘ A.zab j W) 1
        (pI (chart (j:M) p))-
        zaO (sC ∘ A.zab j F) 1
        (pI (chart (j:M) p))‖ ≤ D*(b+c):=by
  obtain ⟨D,hD,hbound⟩:=A.zWE j houter
  refine ⟨D,hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV p hp he
  have hF':=sC.contDiff.comp (A.zbl j hF)
  have hW':=sC.contDiff.comp (A.zbl j hW)
  rw [← ZdV hF' hW']
  have heq:(sC ∘ A.zab j W)-(sC ∘ A.zab j F)=
      sC ∘ A.zab j (W-F):=by
    rw [A.zor]
    funext y
    exact (map_sub sC _ _).symm
  rw [heq]
  exact ZdU
    (sC.contDiff.comp (A.zbl j (hW.sub hF))) _
    (mul_nonneg hD (add_nonneg hb hc)) (hbound F G V W hF hG hV hW b c hb hc hGF hWV p hp he)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Topology Matrix
namespace SR.FS
open JP RM SM za2
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma XiU (j:A.centers):
    ∃ D:ℝ,0≤ D∧ ∀ F G V W:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ContMDiff pM sM ∞ V→ ContMDiff pM sM ∞ W→
      ∀ b c:ℝ,0≤ b→ 0≤ c→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ q∈ O,V=ᶠ[𝓝 q] G)→
      ∀ p∈ closure O,p∈ tsupport (A.weight j)→
      ‖zaO (sC ∘ A.zab j W) 1
        (pI (chart (j:M) p))-
        zaO (sC ∘ A.zab j F) 1
        (pI (chart (j:M) p))‖ ≤ D*(b+c):=by
  obtain ⟨D,hD,hbound⟩:=A.zWF j
  refine ⟨D,hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp
  have hF':=sC.contDiff.comp (A.zbl j hF)
  have hW':=sC.contDiff.comp (A.zbl j hW)
  rw [← ZdV hF' hW']
  have heq:(sC ∘ A.zab j W)-(sC ∘ A.zab j F)=
      sC ∘ A.zab j (W-F):=by
    rw [A.zor]
    funext y
    exact (map_sub sC _ _).symm
  rw [heq]
  exact ZdU
    (sC.contDiff.comp (A.zbl j (hW.sub hF))) _
    (mul_nonneg hD (add_nonneg hb hc)) (hbound F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp)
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
lemma zWD {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hunit: ∀ p,‖n p‖ =1)
    (hN: ∀ p v,inner ℝ (zbB F p v) (n p)=0)
    (hD: ∀ i p,p∈ tsupport (A.weight i)→
      gramDet (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    {ε:ℝ} (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ q∈ O,V=ᶠ[𝓝 q] G)→
      ∀ p∈ closure O,
      A.ze7 W n p≠ 0∧‖A.zef W n p-n p‖ < ε:=by
  classical
  obtain ⟨δ,hδ,hnear⟩:=A.zSH hF hn hunit hN hD hε
  choose D hD0 hbound using fun i=>A.zWF i
  obtain ⟨ρ,hρ,_,hle⟩:=zgo (fun i=>δ/(D i+1))
    (fun i=>div_pos hδ (by have:=hD0 i; positivity))
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hpO
  apply hnear W p
  intro i hi v hv
  have hp:=subset_tsupport (A.weight i) hi
  have hd:=hbound i F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp 1 (by omega)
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
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM za2
variable {M X:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma zDE {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p)) (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:B.centers) {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S))
    {ε:ℝ} (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ (O:Set M) (P:Set JP.Base),
      (∀ y∈ P,T y∈ (chart (i:M)).target)→
      (∀ y∈ P,(chart (i:M)).symm (T y)∈ O)→
      (∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ closure O,∀ q∈ closure P ∩ S,
      A.ze7 W n.vector p≠ 0∧
      ‖sC (A.zef W n.vector p)-sC (n.vector p)‖ < ε∧
      ‖zaO (B.zao i T W) 1 (zac q)-
        zaO (B.zao i T F) 1 (zac q)‖ < ε:=by
  obtain ⟨D,hD,hbound⟩:=B.ZI8 i hT hS hSc
  obtain ⟨E,hE,hchange⟩:=A.zti (V:=Space) B 2
  let L:=‖sC.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  have hLp:0 < L+1:=by positivity
  obtain ⟨r,hr,hnorm⟩:=A.zWD hF n.smooth n.unit n.normal
    (fun j y hy=>A.zAS hF hI houter j hy) (div_pos hε hLp)
  have hDE:0≤ D*E:=mul_nonneg hD hE
  refine ⟨min r (ε/(D*E+1)),lt_min hr (div_pos hε (by positivity)),?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O P hP hPO hext p hp q hq
  obtain ⟨hne,hnear⟩:=hnorm G V W hG hV hW b c hb hc
    (hbc.trans_le (min_le_left _ _)) hGF hWV O hext p hp
  have hprof:=hbound F G V W hF hG hV hW (E*b) (E*c) (mul_nonneg hE hb) (mul_nonneg hE hc)
    (hchange (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hGF)
    (hchange (W-V) 1 c zero_lt_one le_rfl hc (hW.sub hV) hWV)
    P hP (fun y hy=>hext _ (hPO y hy)) q hq
  have hsmall:D*(E*b+E*c) < ε:=by
    have ht:=(lt_div_iff₀ (by positivity:0 < D*E+1)).mp
      (hbc.trans_le (min_le_right _ _))
    have hbc0:0≤ b+c:=add_nonneg hb hc
    nlinarith
  refine ⟨hne,?_,hprof.trans_lt hsmall⟩
  rw [← map_sub]
  calc
    ‖sC (A.zef W n.vector p-n.vector p)‖ ≤
        L*‖A.zef W n.vector p-n.vector p‖ :=
      sC.toContinuousLinearMap.le_opNorm _
    _≤ (L+1)*‖A.zef W n.vector p-n.vector p‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L+1)*(ε/(L+1)):=mul_lt_mul_of_pos_left hnear hLp
    _=ε:=mul_div_cancel₀ _ hLp.ne'
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
public def zgk (J:zbI) (v w:Base):Vec:=
  zaQ (J 0) (J 1)
    ((v.1*w.1) • J 4+(v.1*w.2+v.2*w.1) • J 3+(v.2*w.2) • J 2)
public def zvI (J:zbI) (v w:Base) (κ:ℝ):ℝ:=
  (zgk J v w ⬝ᵥ normalize (zgk J v v))^2+
    κ*NF.gramDet (v.1 • J 0+v.2 • J 1) (w.1 • J 0+w.2 • J 1)
lemma zjJ {F:RField 4} (hF:ContDiff ℝ ∞ F) (p v w:Base):
    zgk (zaO F 1 p) v w=zaf F v w p:=by
  unfold zgk zaO zaf
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,one_smul]
  rw [zON hF v w p]
lemma ztr {F:RField 4} (hF:ContDiff ℝ ∞ F) (p v w:Base) (κ:ℝ):
    zvI (zaO F 1 p) v w κ=zbs F v w p κ:=by
  unfold zvI zbs
  rw [zjJ hF,zjJ hF]
  simp only [zaO,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← zh1 F v,← zh1 F w]
lemma zrH {J:zbI} (v w:Base)
    (hD:NF.gramDet (J 0) (J 1)≠ 0):
    ContinuousAt (fun a:zbI × (Base × Base)=>zgk a.1 a.2.1 a.2.2)
      (J,v,w):=by
  have h0:ContDiff ℝ ∞ (fun a:zbI × (Base × Base)=>a.1 0):=
    (ContinuousLinearMap.proj 0:zbI→L[ℝ] Vec).contDiff.comp contDiff_fst
  have h1:ContDiff ℝ ∞ (fun a:zbI × (Base × Base)=>a.1 1):=
    (ContinuousLinearMap.proj 1:zbI→L[ℝ] Vec).contDiff.comp contDiff_fst
  have h2:ContDiff ℝ ∞ (fun a:zbI × (Base × Base)=>
      (a.2.1.1*a.2.2.1) • a.1 4+(a.2.1.1*a.2.2.2+a.2.1.2*a.2.2.1) • a.1 3+
        (a.2.1.2*a.2.2.2) • a.1 2):=by fun_prop
  exact (zgI h0.contDiffAt h1.contDiffAt h2.contDiffAt hD).continuousAt
lemma zJG {J:zbI} {v w:Base} {κ:ℝ}
    (hD:NF.gramDet (J 0) (J 1)≠ 0) (hP:zgk J v v≠ 0):
    ContinuousAt (fun a:zbI × (Base × (Base × ℝ))=>
      zvI a.1 a.2.1 a.2.2.1 a.2.2.2) (J,v,w,κ):=by
  let Z:=zbI × (Base × (Base × ℝ))
  have hm:Continuous (fun a:Z=>(a.1,a.2.1,a.2.2.1)):=by fun_prop
  have hp:Continuous (fun a:Z=>(a.1,a.2.1,a.2.1)):=by fun_prop
  have hM:=(zrH v w hD).comp
    (f:=fun a:Z=>(a.1,a.2.1,a.2.2.1)) (x:=(J,v,w,κ)) hm.continuousAt
  have hV:=(zrH v v hD).comp
    (f:=fun a:Z=>(a.1,a.2.1,a.2.1)) (x:=(J,v,w,κ)) hp.continuousAt
  have hn:=(zoa contDiffAt_id hP).continuousAt.comp
    (f:=fun a:Z=>zgk a.1 a.2.1 a.2.1) (x:=(J,v,w,κ)) hV
  have hdot:ContinuousAt (fun a:Z=>zgk a.1 a.2.1 a.2.2.1 ⬝ᵥ
      normalize (zgk a.1 a.2.1 a.2.1)) (J,v,w,κ):=by
    have hd:Continuous (fun p:Vec × Vec=>p.1 ⬝ᵥ p.2):=by
      unfold dotProduct
      fun_prop
    exact hd.continuousAt.comp (f:=fun a:Z=>
      (zgk a.1 a.2.1 a.2.2.1,normalize (zgk a.1 a.2.1 a.2.1)))
      (x:=(J,v,w,κ)) (hM.prodMk hn)
  have hgram:Continuous (fun a:Z=>a.2.2.2*
      NF.gramDet (a.2.1.1 • a.1 0+a.2.1.2 • a.1 1) (a.2.2.1.1 • a.1 0+a.2.2.1.2 • a.1 1)):=by
    have hp:Continuous (fun a:Z=>
        (a.2.1.1 • a.1 0+a.2.1.2 • a.1 1,a.2.2.1.1 • a.1 0+a.2.2.1.2 • a.1 1)):=by
      dsimp [Z]
      fun_prop
    exact (show Continuous (fun a:Z=>a.2.2.2) by fun_prop).mul
      (zrF.continuous.comp hp)
  exact (hdot.pow 2).add hgram.continuousAt
end SR.za2
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.za2
open SM RM NF VF
public def zIn:Set (zbI × (Vec × Base)):=
  {a | NF.gramDet (a.1 0) (a.1 1)≠ 0∧
    zgk a.1 a.2.2 a.2.2≠ 0∧
    a.2.1≠ -normalize (zgk a.1 a.2.2 a.2.2)}
lemma ZB6:IsOpen zIn:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z:=zbI × (Vec × Base)
  have hd:Continuous (fun a:Z=>NF.gramDet (a.1 0) (a.1 1)):=by
    exact zrF.continuous.comp (show Continuous (fun a:Z=>(a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm:Continuous (fun a:Z=>(a.1,a.2.2,a.2.2)):=by fun_prop
  have hP:=(zrH a.2.2 a.2.2 ha.1).comp
    (f:=fun a:Z=>(a.1,a.2.2,a.2.2)) (x:=a) hm.continuousAt
  have hnorm:=(zoa contDiffAt_id ha.2.1).continuousAt.comp
    (f:=fun a:Z=>zgk a.1 a.2.2 a.2.2) (x:=a) hP
  have hn:Continuous (fun a:Z=>a.2.1):=by fun_prop
  have hne:=(hn.continuousAt.sub hnorm.neg).eventually_ne (sub_ne_zero.mpr ha.2.2)
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hP.eventually_ne ha.2.1,hne] with b hbD hbP hbn
  exact ⟨hbD,hbP,sub_ne_zero.mp hbn⟩
lemma Zop {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} {n:X→ Vec} {v:X→ Base}
    (hJ:Continuous J) (hn:Continuous n) (hv:Continuous v)
    (hold: ∀ x,(J x,n x,v x)∈ zIn):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ H:zbI,∀ m:Vec,
      ‖H-J x‖ < δ→ ‖m-n x‖ < δ→ (H,m,v x)∈ zIn:=by
  let f:=fun x=>(J x,n x,v x)
  have hf:Continuous f:=hJ.prodMk (hn.prodMk hv)
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    ZB6 (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H m hH hm
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(m,v x)) (J x,(n x,v x)) < δ
  rw [Prod.dist_eq,dist_prod_same_right,dist_eq_norm,dist_eq_norm]
  exact max_lt hH hm
lemma zI6 {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {n:X→ Vec} {v:X→ Base}
    (hp:Continuous p) (hn:Continuous n) (hv:Continuous v)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hP: ∀ x,zaf F (v x) (v x) (p x)≠ 0)
    (havoid: ∀ x,n x≠ -normalize (zaf F (v x) (v x) (p x))):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ m:Vec,
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      ‖m-n x‖ < δ→ zaf G (v x) (v x) (p x)≠ 0∧
        m≠ -normalize (zaf G (v x) (v x) (p x)):=by
  have hJ:Continuous (fun x=>zaO F 1 (p x)):=
    (zpk hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩:=Zop hJ hn hv (by
    intro x
    refine ⟨hD x,?_,?_⟩ <;> rw [zjJ hF]
    · exact hP x
    · exact havoid x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG m hnear hm
  have hh:=hclose x (zaO G 1 (p x)) m hnear hm
  simpa only [zjJ hG] using hh.2
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF
public def zoz (J:zbI):ℝ:=
  (zgk J dx dx ⬝ᵥ zgk J dy dy -
    zgk J dx dy ⬝ᵥ zgk J dx dy) / gramDet (J 0) (J 1)
lemma zIo {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    zoz (zaO F 1 p)=
      zcu (zaq F dx dx) (zaq F dx dy)
        (zaq F dy dy) p:=by
  unfold zoz
  rw [zjJ hF,zjJ hF,zjJ hF,
    zwE hF p hD]
  rfl
lemma zT6 {J:zbI}
    (hD:gramDet (J 0) (J 1)≠ 0):ContinuousAt zoz J:=by
  have hB (v w:Base):ContinuousAt (fun H=>zgk H v w) J:=
    (zrH v w hD).comp
      (f:=fun H=>(H,v,w)) (x:=J) (by fun_prop)
  have hd:Continuous (fun p:Vec × Vec=>p.1 ⬝ᵥ p.2):=by
    unfold dotProduct
    fun_prop
  have hg:Continuous (fun H:zbI=>gramDet (H 0) (H 1)):=
    zrF.continuous.comp
      (show Continuous (fun H:zbI=>(H 0,H 1)) by fun_prop)
  exact ((hd.continuousAt.comp ((hB dx dx).prodMk (hB dy dy))).sub
    (hd.continuousAt.comp ((hB dx dy).prodMk (hB dx dy)))).div hg.continuousAt hD
end SR.za2
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.za2
open SM RM NF VF
public def zIp:Set (zbI × (Vec × Base)):=
  {a | NF.gramDet (a.1 0) (a.1 1)≠ 0∧
    0 < zgk a.1 a.2.2 a.2.2 ⬝ᵥ a.2.1}
lemma ZB7:IsOpen zIp:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z:=zbI × (Vec × Base)
  have hd:Continuous (fun a:Z=>NF.gramDet (a.1 0) (a.1 1)):=
    zrF.continuous.comp (show Continuous (fun a:Z=>(a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm:Continuous (fun a:Z=>(a.1,a.2.2,a.2.2)):=by fun_prop
  have hP:=(zrH a.2.2 a.2.2 ha.1).comp
    (f:=fun a:Z=>(a.1,a.2.2,a.2.2)) (x:=a) hm.continuousAt
  have hn:Continuous (fun a:Z=>a.2.1):=by fun_prop
  have hdot:Continuous (fun p:Vec × Vec=>p.1 ⬝ᵥ p.2):=by
    unfold dotProduct
    fun_prop
  have hh:=hdot.continuousAt.comp (f:=fun a:Z=>
    (zgk a.1 a.2.2 a.2.2,a.2.1)) (x:=a) (hP.prodMk hn.continuousAt)
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hh.eventually (isOpen_Ioi.mem_nhds ha.2)] with b hb hp
  exact ⟨hb,hp⟩
lemma Zor {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} {n:X→ Vec} {v:X→ Base}
    (hJ:Continuous J) (hn:Continuous n) (hv:Continuous v)
    (hold: ∀ x,(J x,n x,v x)∈ zIp):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ H:zbI,∀ m:Vec,
      ‖H-J x‖ < δ→ ‖m-n x‖ < δ→ 0 < zgk H (v x) (v x) ⬝ᵥ m:=by
  let f:=fun x=>(J x,n x,v x)
  have hf:Continuous f:=hJ.prodMk (hn.prodMk hv)
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    ZB7 (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H m hH hm
  apply And.right (a:=NF.gramDet (H 0) (H 1)≠ 0)
  change (H,m,v x)∈ zIp
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(m,v x)) (J x,(n x,v x)) < δ
  rw [Prod.dist_eq,dist_prod_same_right,dist_eq_norm,dist_eq_norm]
  exact max_lt hH hm
lemma zI7 {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {n:X→ Vec} {v:X→ Base}
    (hp:Continuous p) (hn:Continuous n) (hv:Continuous v)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hpositive: ∀ x,0 < zaf F (v x) (v x) (p x) ⬝ᵥ n x):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ m:Vec,
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      ‖m-n x‖ < δ→ 0 < zaf G (v x) (v x) (p x) ⬝ᵥ m:=by
  have hJ:Continuous (fun x=>zaO F 1 (p x)):=
    (zpk hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩:=Zor hJ hn hv (by
    intro x
    refine ⟨hD x,?_⟩
    rw [zjJ hF]
    exact hpositive x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG m hnear hm
  simpa only [zjJ hG] using hclose x (zaO G 1 (p x)) m hnear hm
end SR.za2
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.za2
open SM RM NF VF
public def zyC:Set (zbI × (Base × (Base × ℝ))):=
  {a | NF.gramDet (a.1 0) (a.1 1)≠ 0∧
    zgk a.1 a.2.1 a.2.1≠ 0∧
    zgk a.1 a.2.2.1 a.2.2.1≠ 0∧
    0 < zvI a.1 a.2.1 a.2.2.1 a.2.2.2∧
    0 < zvI a.1 a.2.2.1 a.2.1 a.2.2.2}
lemma zY7:IsOpen zyC:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z:=zbI × (Base × (Base × ℝ))
  have hd:Continuous (fun a:Z=>NF.gramDet (a.1 0) (a.1 1)):=
    zrF.continuous.comp (show Continuous (fun a:Z=>(a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm:Continuous (fun a:Z=>(a.1,a.2.1,a.2.1)):=by fun_prop
  have hn:Continuous (fun a:Z=>(a.1,a.2.2.1,a.2.2.1)):=by fun_prop
  have hP:=(zrH a.2.1 a.2.1 ha.1).comp
    (f:=fun a:Z=>(a.1,a.2.1,a.2.1)) (x:=a) hm.continuousAt
  have hQ:=(zrH a.2.2.1 a.2.2.1 ha.1).comp
    (f:=fun a:Z=>(a.1,a.2.2.1,a.2.2.1)) (x:=a) hn.continuousAt
  have hc:=zJG (w:=a.2.2.1) (κ:=a.2.2.2) ha.1 ha.2.1
  have hswap:Continuous (fun a:Z=>(a.1,a.2.2.1,a.2.1,a.2.2.2)):=by fun_prop
  have hr:=(zJG (w:=a.2.1) (κ:=a.2.2.2) ha.1 ha.2.2.1).comp
    (f:=fun a:Z=>(a.1,a.2.2.1,a.2.1,a.2.2.2)) (x:=a) hswap.continuousAt
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hP.eventually_ne ha.2.1,
    hQ.eventually_ne ha.2.2.1,hc.eventually (isOpen_Ioi.mem_nhds ha.2.2.2.1),
    hr.eventually (isOpen_Ioi.mem_nhds ha.2.2.2.2)] with b hb hP hQ hc hr
  exact ⟨hb,hP,hQ,hc,hr⟩
lemma Zoq {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} {v w:X→ Base} {κ:X→ ℝ}
    (hJ:Continuous J) (hv:Continuous v) (hw:Continuous w) (hκ:Continuous κ)
    (hold: ∀ x,(J x,v x,w x,κ x)∈ zyC):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ H:zbI,
      ‖H-J x‖ < δ→ (H,v x,w x,κ x)∈ zyC:=by
  let f:=fun x=>(J x,v x,w x,κ x)
  have hf:Continuous f:=hJ.prodMk (hv.prodMk (hw.prodMk hκ))
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    zY7 (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H hH
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(v x,w x,κ x)) (J x,(v x,w x,κ x)) < δ
  rwa [dist_prod_same_right,dist_eq_norm]
lemma XdW {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {v w:X→ Base} {κ:X→ ℝ}
    (hp:Continuous p) (hv:Continuous v) (hw:Continuous w) (hκ:Continuous κ)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hP: ∀ x,zaf F (v x) (v x) (p x)≠ 0)
    (hQ: ∀ x,zaf F (w x) (w x) (p x)≠ 0)
    (hcross: ∀ x,0 < zbs F (v x) (w x) (p x) (κ x)∧
      0 < zbs F (w x) (v x) (p x) (κ x)):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      0 < zbs G (v x) (w x) (p x) (κ x)∧
      0 < zbs G (w x) (v x) (p x) (κ x):=by
  have hJ:Continuous (fun x=>zaO F 1 (p x)):=
    (zpk hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩:=Zoq hJ hv hw hκ (by
    intro x
    refine ⟨hD x,?_,?_,?_,?_⟩
    · rw [zjJ hF]; exact hP x
    · rw [zjJ hF]; exact hQ x
    · rw [ztr hF]; exact (hcross x).1
    · rw [ztr hF]; exact (hcross x).2)
  refine ⟨δ,hδ,?_⟩
  intro x G hG hnear
  have hh:=(hclose x (zaO G 1 (p x)) hnear).2.2.2
  simpa only [ztr hG] using hh
end SR.za2
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.za2
open SM RM NF VF
public def zLL:Set (zbI × (Base × Base)):=
  {a | (a.1,a.2.1,a.2.2,zoz a.1)∈ zyC}
lemma ZCb:IsOpen zLL:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have hc:=(zT6 ha.1).comp
    (f:=fun b:zbI × (Base × Base)=>b.1) (x:=a)
    continuous_fst.continuousAt
  have hm:ContinuousAt (fun b:zbI × (Base × Base)=>
      (b.1,b.2.1,b.2.2,zoz b.1)) a:=
    continuous_fst.continuousAt.prodMk
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk
        ((continuous_snd.comp continuous_snd).continuousAt.prodMk hc))
  exact hm.eventually (zY7.mem_nhds ha)
lemma Zo2 {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} {v w:X→ Base}
    (hJ:Continuous J) (hv:Continuous v) (hw:Continuous w)
    (hold: ∀ x,(J x,v x,w x)∈ zLL):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ H:zbI,
      ‖H-J x‖ < δ→ (H,v x,w x)∈ zLL:=by
  let f:=fun x=>(J x,v x,w x)
  have hf:Continuous f:=hJ.prodMk (hv.prodMk hw)
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    ZCb (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H hH
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(v x,w x)) (J x,(v x,w x)) < δ
  rwa [dist_prod_same_right,dist_eq_norm]
lemma Zoe {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {v w:X→ Base}
    (hp:Continuous p) (hv:Continuous v) (hw:Continuous w)
    (hD: ∀ x,gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hP: ∀ x,zaf F (v x) (v x) (p x)≠ 0)
    (hQ: ∀ x,zaf F (w x) (w x) (p x)≠ 0)
    (hcross: ∀ x,
      let κ:=zcu (zaq F dx dx) (zaq F dx dy)
        (zaq F dy dy) (p x)
      0 < zbs F (v x) (w x) (p x) κ∧
        0 < zbs F (w x) (v x) (p x) κ):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      let κ:=zcu (zaq G dx dx) (zaq G dx dy)
        (zaq G dy dy) (p x)
      0 < zbs G (v x) (w x) (p x) κ∧
        0 < zbs G (w x) (v x) (p x) κ:=by
  have hJ:Continuous (fun x=>zaO F 1 (p x)):=
    (zpk hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩:=Zo2 hJ hv hw (by
    intro x
    change (zaO F 1 (p x),v x,w x,
      zoz (zaO F 1 (p x)))∈ zyC
    rw [zIo hF _ (hD x)]
    refine ⟨hD x,?_,?_,?_,?_⟩
    · rw [zjJ hF]; exact hP x
    · rw [zjJ hF]; exact hQ x
    · rw [ztr hF]; exact (hcross x).1
    · rw [ztr hF]; exact (hcross x).2)
  refine ⟨δ,hδ,?_⟩
  intro x G hG hnear
  have hm:=hclose x (zaO G 1 (p x)) hnear
  have hDG:gramDet (zaa dx G (p x)) (zaa dy G (p x))≠ 0:=hm.1
  have hh:=hm.2.2.2
  rw [zIo hG _ hDG] at hh
  simpa only [ztr hG] using hh
end SR.za2
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM za2 VF
variable {M X:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [TopologicalSpace X] [CompactSpace X]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma Xee {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p)) (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:B.centers) {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S))
    {p:X→ M} {q:X→ JP.Base} (hp:Continuous p) (hq:Continuous q)
    {v:X→ SM.Base} (hv:Continuous v)
    (O:Set M) (P:Set JP.Base)
    (hP: ∀ y∈ P,T y∈ (chart (i:M)).target)
    (hPO: ∀ y∈ P,(chart (i:M)).symm (T y)∈ O)
    (hpO: ∀ x,p x∈ closure O) (hqP: ∀ x,q x∈ closure P ∩ S)
    (hD: ∀ x,NF.gramDet
      (zaa dx (B.zao i T F) (zac (q x)))
      (zaa dy (B.zao i T F) (zac (q x)))≠ 0)
    (hB: ∀ x,zaf (B.zao i T F) (v x) (v x) (zac (q x))≠ 0)
    (havoid: ∀ x,sC (n.vector (p x))≠
      -normalize (zaf (B.zao i T F) (v x) (v x) (zac (q x)))):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      (∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ x:X,
      A.ze7 W n.vector (p x)≠ 0∧
      zaf (B.zao i T W) (v x) (v x) (zac (q x))≠ 0∧
      sC (A.zef W n.vector (p x))≠
        -normalize (zaf (B.zao i T W) (v x) (v x) (zac (q x))):=by
  obtain ⟨δ,hδ,havoid'⟩:=zI6 (B.zfM i hT hF)
    (zac.continuous.comp hq) (sC.continuous.comp (n.smooth.continuous.comp hp))
    hv hD hB havoid
  obtain ⟨ρ,hρ,hcontrol⟩:=A.zDE B hF hI n houter i hT hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV hext x
  obtain ⟨hne,hn,hj⟩:=hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P hP hPO hext
    (p x) (hpO x) (q x) (hqP x)
  exact ⟨hne,havoid' x _ (B.zfM i hT hW) _ hj hn⟩
lemma Zpp {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p)) (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:B.centers) {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S))
    {p:X→ M} {q:X→ JP.Base} (hp:Continuous p) (hq:Continuous q)
    (O:Set M) (P:Set JP.Base)
    (hP: ∀ y∈ P,T y∈ (chart (i:M)).target)
    (hPO: ∀ y∈ P,(chart (i:M)).symm (T y)∈ O)
    (hpO: ∀ x,p x∈ closure O) (hqP: ∀ x,q x∈ closure P ∩ S)
    (hD: ∀ x,NF.gramDet
      (zaa dx (B.zao i T F) (zac (q x)))
      (zaa dy (B.zao i T F) (zac (q x)))≠ 0)
    {v w:X→ SM.Base} (hv:Continuous v) (hw:Continuous w)
    (hpositive: ∀ x,
      0 < zaf (B.zao i T F) (v x) (v x)
        (zac (q x)) ⬝ᵥ sC (n.vector (p x))∧
      0 < zaf (B.zao i T F) (w x) (w x)
        (zac (q x)) ⬝ᵥ sC (n.vector (p x)))
    (hcross: ∀ x,
      0 < zbs (B.zao i T F) (v x) (w x)
        (zac (q x)) (zcu (zaq (B.zao i T F) dx dx)
        (zaq (B.zao i T F) dx dy)
        (zaq (B.zao i T F) dy dy)
        (zac (q x)))∧
      0 < zbs (B.zao i T F) (w x) (v x)
        (zac (q x)) (zcu (zaq (B.zao i T F) dx dx)
        (zaq (B.zao i T F) dx dy)
        (zaq (B.zao i T F) dy dy)
        (zac (q x)))):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      (∀ y∈ O,V=ᶠ[𝓝 y] G)→
      ∀ x:X,
      (0 < zaf (B.zao i T W) (v x) (v x)
        (zac (q x)) ⬝ᵥ
          sC (A.zef W n.vector (p x))∧
       0 < zaf (B.zao i T W) (w x) (w x)
        (zac (q x)) ⬝ᵥ
          sC (A.zef W n.vector (p x)))∧
      (0 < zbs (B.zao i T W) (v x) (w x)
        (zac (q x)) (zcu (zaq (B.zao i T W) dx dx)
        (zaq (B.zao i T W) dx dy)
        (zaq (B.zao i T W) dy dy)
        (zac (q x)))∧
       0 < zbs (B.zao i T W) (w x) (v x)
        (zac (q x)) (zcu (zaq (B.zao i T W) dx dx)
        (zaq (B.zao i T W) dx dy)
        (zaq (B.zao i T W) dy dy)
        (zac (q x)))):=by
  have hread:=B.zfM i hT hF
  have hcoord:=zac.continuous.comp hq
  have hn:=sC.continuous.comp (n.smooth.continuous.comp hp)
  obtain ⟨δv,hδv,hvclose⟩:=zI7 hread hcoord hn hv hD
    (fun x=>(hpositive x).1)
  obtain ⟨δw,hδw,hwclose⟩:=zI7 hread hcoord hn hw hD
    (fun x=>(hpositive x).2)
  have hB (a:X→ SM.Base) (h: ∀ x,0 < zaf (B.zao i T F)
      (a x) (a x) (zac (q x)) ⬝ᵥ sC (n.vector (p x))):
      ∀ x,zaf (B.zao i T F) (a x) (a x)
        (zac (q x))≠ 0:=by
    intro x he
    have hx:=h x
    rw [he,zero_dotProduct] at hx
    exact lt_irrefl 0 hx
  obtain ⟨δc,hδc,hcclose⟩:=Zoe hread hcoord hv hw hD
    (hB v (fun x=>(hpositive x).1)) (hB w (fun x=>(hpositive x).2)) hcross
  let δ:=min δv (min δw δc)
  have hδ:0 < δ:=lt_min hδv (lt_min hδw hδc)
  have hδv':δ≤ δv:=min_le_left _ _
  have hδw':δ≤ δw:=(min_le_right _ _).trans (min_le_left _ _)
  have hδc':δ≤ δc:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,hρ,hcontrol⟩:=A.zDE B hF hI n houter i hT hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV hext x
  obtain ⟨_,hnorm,hjet⟩:=hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P hP hPO hext
    (p x) (hpO x) (q x) (hqP x)
  have hW':=B.zfM i hT hW
  exact ⟨⟨hvclose x _ hW' _ (hjet.trans_le hδv') (hnorm.trans_le hδv'),
    hwclose x _ hW' _ (hjet.trans_le hδw') (hnorm.trans_le hδw')⟩,
    hcclose x _ hW' (hjet.trans_le hδc')⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM za2 VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma zTj
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:B.centers) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {C:Set M} (hC:IsCompact C)
    (hCs:C ⊆ ((chart (i:M)).trans e).source)
    (hw: ∀ p∈ C,B.weight i p≠ 0)
    (hB: ∀ p∈ C,zaf (B.zao i e.symm F) dy dy
      (zac (e (chart (i:M) p)))≠ 0)
    (havoid: ∀ p∈ C,sC (n.vector p)≠
      -normalize (zaf (B.zao i e.symm F) dy dy
        (zac (e (chart (i:M) p))))):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ C ∩ closure O,
      A.ze7 W n.vector p≠ 0∧
      zaf (B.zao i e.symm W) dy dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (A.zef W n.vector p)≠
        -normalize (zaf (B.zao i e.symm W) dy dy
          (zac (e (chart (i:M) p)))):=by
  have:CompactSpace C:=isCompact_iff_compactSpace.mp hC
  let Q:C→ JP.Base:=fun p=>e (chart (i:M) p)
  have hQ:Continuous Q:=((chart (i:M)).trans e).continuousOn.comp_continuous
    continuous_subtype_val (fun p=>hCs p.property)
  have hK:IsCompact (Set.range Q):=isCompact_range hQ
  obtain ⟨S,hS,hKS,hSc,_⟩:=zax.zjM hK isOpen_univ (subset_univ _)
  obtain ⟨δ,hδ,hstab⟩:=zI6 (B.zfM i hi hF.1)
    (zac.continuous.comp hQ) (sC.continuous.comp
      (n.smooth.continuous.comp continuous_subtype_val)) continuous_const
    (fun p:C=>B.zAP i e he hi hF (hCs p.property) (hw p p.property))
    (fun p:C=>hB p p.property) (fun p:C=>havoid p p.property)
  obtain ⟨ρ,hρ,hcontrol⟩:=A.zDE B hF.1 (IsSmoothIsometricImmersion.mfderiv_injective hF)
    n houter i hi hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hp
  let P:=zAK (i:M) e O
  have hP:=zNe (i:M) e O
  obtain ⟨hne,hn,hj⟩:=hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P
    (fun y hy=>(hP y hy).1) (fun y hy=>(hP y hy).2) hext p hp.2
    (Q ⟨p,hp.1⟩) ⟨zNd (i:M) e O (hCs hp.1) hp.2,
      hKS (mem_range_self (⟨p,hp.1⟩:C))⟩
  exact ⟨hne,hstab ⟨p,hp.1⟩ _ (B.zfM i hi hW) _ hj hn⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM VF NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
public structure zcb (B:SmoothingAtlas M) where
  index:B.centers
  phase:OpenPartialHomeomorph JP.Base JP.Base
  smooth:ContDiff ℝ ∞ phase
  inverse_smooth:ContDiff ℝ ∞ phase.symm
  carrier:Set M
  compact:IsCompact carrier
  source:carrier ⊆ ((chart (index:M)).trans phase).source
  active: ∀ p∈ carrier,B.weight index p≠ 0
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
public def coordinate (p:M):SM.Base:=zac (c.phase (chart (c.index:M) p))
omit [CompactSpace M] in
lemma zUB:ContinuousOn c.coordinate c.carrier:=
  zac.continuous.comp_continuousOn
    (((chart (c.index:M)).trans c.phase).continuousOn.mono c.source)
omit [CompactSpace M] in
lemma Zr9:IsCompact (c.coordinate '' c.carrier):=
  c.compact.image_of_continuousOn c.zUB
lemma zVs: ∃ β:SM.Base→ ℝ,ContDiff ℝ ∞ β∧HasCompactSupport β∧
    (∀ x∈ c.coordinate '' c.carrier,β x=1)∧
    ∀ x∈ tsupport β,zac.symm x∈ c.phase.target∧
      B.zbk c.index (c.phase.symm (zac.symm x))≠ 0:=by
  apply B.ZI7 c.index c.phase c.inverse_smooth c.Zr9
  · rintro x ⟨p,hp,rfl⟩
    have hs:chart (c.index:M) p∈ c.phase.source:=(c.source hp).2
    simpa only [coordinate,zac.symm_apply_apply] using c.phase.map_source hs
  · rintro x ⟨p,hp,rfl⟩
    have hs:chart (c.index:M) p∈ c.phase.source:=(c.source hp).2
    change B.zbk c.index (c.phase.symm (zac.symm (zac (c.phase (chart (c.index:M) p)))))≠ 0
    rw [zac.symm_apply_apply,c.phase.left_inv hs,SmoothingAtlas.zbk,
      indicator_of_mem ((chart (c.index:M)).map_source (c.source hp).1),
      (chart (c.index:M)).left_inv (c.source hp).1]
    exact c.active p hp
public def cutoff:SM.Base→ ℝ:=Classical.choose c.zVs
lemma zDO:ContDiff ℝ ∞ c.cutoff∧HasCompactSupport c.cutoff∧
    (∀ x∈ c.coordinate '' c.carrier,c.cutoff x=1)∧
    ∀ x∈ tsupport c.cutoff,zac.symm x∈ c.phase.target∧
      B.zbk c.index (c.phase.symm (zac.symm x))≠ 0:=
  Classical.choose_spec c.zVs
public def second (F:M→ Space) (p:M):Vec:=
  sC (B.zxg c.index c.phase c.cutoff F
    (fun _=>dy) (fun _=>dy) p)
lemma ZQA {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F):
    ContMDiff pM 𝓘(ℝ,Vec) ∞ (c.second F):=by
  exact sC.contDiff.contMDiff.comp
    (B.ZIv c.index c.phase c.smooth c.inverse_smooth hF
      c.zDO.1 c.zDO.2.2.2 contDiff_const contDiff_const)
lemma zu5 (F:M→ Space) {p:M} (hp:p∈ c.carrier):
    c.second F p=zaf (B.zao c.index c.phase.symm F)
      dy dy (c.coordinate p):=by
  apply B.Zb3 c.index c.phase c.cutoff F (fun _=>dy) (fun _=>dy)
    (c.source hp).1
  · exact B.outer_one c.index p (subset_tsupport _ (c.active p hp))
  · exact c.zDO.2.2.1 _ ⟨p,hp,rfl⟩
lemma zGE (A:SmoothingAtlas M) (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hp:p∈ c.carrier)
    (hps:p∈ (zas (i:M) e).source) (hw:A.weight i p≠ 0):
    let T:=zbS (c.index:M) c.phase (i:M) e
    c.second F p=zaf (A.zao i e.symm F)
      (fderiv ℝ T (c.coordinate p) dy) (fderiv ℝ T (c.coordinate p) dy)
      (zac (e (chart (i:M) p))):=by
  have hpc:p∈ (zas (c.index:M) c.phase).source:=c.source hp
  have hback:(zas (c.index:M) c.phase).symm (c.coordinate p)=p:=
    (zas (c.index:M) c.phase).left_inv hpc
  have hx:c.coordinate p∈ (zbS (c.index:M) c.phase (i:M) e).source:=by
    refine ⟨(zas (c.index:M) c.phase).map_source hpc,?_⟩
    change (zas (c.index:M) c.phase).symm (c.coordinate p)∈
      (zas (i:M) e).source
    rwa [hback]
  have h:=A.ZtC B i c.index e c.phase he hi c.smooth c.inverse_smooth
    hF c.cutoff hx (by rw [hback]; exact c.active p hp) (by rwa [hback])
    (c.zDO.2.2.1 _ ⟨p,hp,rfl⟩)
  have ht:zbS (c.index:M) c.phase (i:M) e (c.coordinate p)=
      zac (e (chart (i:M) p)):=by
    change (zas (i:M) e)
      ((zas (c.index:M) c.phase).symm (c.coordinate p))=_
    rw [hback]
    rfl
  change sC (B.zxg c.index c.phase c.cutoff F
    (fun _=>dy) (fun _=>dy)
    ((zas (c.index:M) c.phase).symm (c.coordinate p)))=
    zaf (A.zao i e.symm F)
      (fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy)
      (fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy)
      (zbS (c.index:M) c.phase (i:M) e (c.coordinate p)) at h
  rw [hback,ht] at h
  exact h
lemma Zxm (A:SmoothingAtlas M)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hB: ∀ p∈ c.carrier,c.second F p≠ 0)
    (havoid: ∀ p∈ c.carrier,sC (n.vector p)≠ -normalize (c.second F p)):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b d:ℝ,0≤ b→ 0≤ d→ b+d < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 d (W-V)→
      ∀ O:Set M,(∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ c.carrier ∩ closure O,
      A.ze7 W n.vector p≠ 0∧c.second W p≠ 0∧
      sC (A.zef W n.vector p)≠ -normalize (c.second W p):=by
  obtain ⟨ρ,hρ,hpres⟩:=A.zTj B hF n houter
    c.index c.phase c.smooth c.inverse_smooth c.compact c.source c.active
    (fun p hp=>by simpa only [c.zu5 F hp,coordinate] using hB p hp)
    (fun p hp=>by simpa only [c.zu5 F hp,coordinate] using havoid p hp)
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b d hb hd hbd hGF hWV O hext p hp
  simpa only [c.zu5 W hp.1,coordinate] using hpres G V W hG hV hW b d hb hd hbd hGF hWV O hext p hp
end zcb
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zPm (q r:M)
    (e f:OpenPartialHomeomorph JP.Base JP.Base) {p:M}
    (hp:p∈ (zas q e).source):
    zbS q e r f (zas q e p)=zas r f p:=by
  change (zas r f) ((zas q e).symm (zas q e p))=_
  rw [(zas q e).left_inv hp]
omit [IsManifold pM ∞ M] in
lemma zs2 (q r:M)
    (e f:OpenPartialHomeomorph JP.Base JP.Base) {p:M}
    (hp:p∈ (zas q e).source) (hr:p∈ (zas r f).source):
    zas q e p∈ (zbS q e r f).source:=by
  refine ⟨(zas q e).map_source hp,?_⟩
  change (zas q e).symm (zas q e p)∈ (zas r f).source
  rwa [(zas q e).left_inv hp]
omit [IsManifold pM ∞ M] in
lemma ZTp (q₁ q₂ q₃:M)
    (e₁ e₂ e₃:OpenPartialHomeomorph JP.Base JP.Base)
    {p:M} (h₁:p∈ (zas q₁ e₁).source)
    (h₂:p∈ (zas q₂ e₂).source)
    (h₃:p∈ (zas q₃ e₃).source):
    zbS q₂ e₂ q₃ e₃ ∘ zbS q₁ e₁ q₂ e₂=ᶠ[𝓝 (zas q₁ e₁ p)] zbS q₁ e₁ q₃ e₃:=by
  have h₁₂:=zs2 q₁ q₂ e₁ e₂ h₁ h₂
  have h₁₃:=zs2 q₁ q₃ e₁ e₃ h₁ h₃
  filter_upwards [(zbS q₁ e₁ q₂ e₂).open_source.mem_nhds h₁₂,
    (zbS q₁ e₁ q₃ e₃).open_source.mem_nhds h₁₃] with x hx _
  have hxs:(zas q₁ e₁).symm x∈ (zas q₂ e₂).source:=hx.2
  change (zas q₃ e₃) ((zas q₂ e₂).symm
    ((zas q₂ e₂) ((zas q₁ e₁).symm x)))=_
  rw [(zas q₂ e₂).left_inv hxs]
  rfl
omit [IsManifold pM ∞ M] in
lemma ZTr (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {x:SM.Base} (hx:x∈ (zas q e).target):
    zbS q e q e=ᶠ[𝓝 x] id:=by
  filter_upwards [(zas q e).open_target.mem_nhds hx] with y hy
  exact (zas q e).right_inv hy
omit [IsManifold pM ∞ M] in
lemma zG2 (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {x:SM.Base} (hx:x∈ (zas q e).target):
    fderiv ℝ (zbS q e q e) x=ContinuousLinearMap.id ℝ SM.Base:=by
  rw [(ZTr q e hx).fderiv_eq,fderiv_id]
lemma zG1 (q₁ q₂ q₃:M)
    (e₁ e₂ e₃:OpenPartialHomeomorph JP.Base JP.Base)
    (hi₁:ContDiff ℝ ∞ e₁.symm) (he₂:ContDiff ℝ ∞ e₂)
    (hi₂:ContDiff ℝ ∞ e₂.symm) (he₃:ContDiff ℝ ∞ e₃)
    {p:M} (h₁:p∈ (zas q₁ e₁).source)
    (h₂:p∈ (zas q₂ e₂).source)
    (h₃:p∈ (zas q₃ e₃).source):
    fderiv ℝ (zbS q₁ e₁ q₃ e₃) (zas q₁ e₁ p)=
      (fderiv ℝ (zbS q₂ e₂ q₃ e₃) (zas q₂ e₂ p)).comp
        (fderiv ℝ (zbS q₁ e₁ q₂ e₂) (zas q₁ e₁ p)):=by
  have h₁₂:=zs2 q₁ q₂ e₁ e₂ h₁ h₂
  have h₂₃:=zs2 q₂ q₃ e₂ e₃ h₂ h₃
  have hd₁₂:=(((zq0 q₁ e₁ hi₁ q₂ e₂ he₂)
    (zas q₁ e₁ p) h₁₂).contDiffAt
      ((zbS q₁ e₁ q₂ e₂).open_source.mem_nhds h₁₂)).differentiableAt (by simp)
  have hd₂₃:=(((zq0 q₂ e₂ hi₂ q₃ e₃ he₃)
    (zas q₂ e₂ p) h₂₃).contDiffAt
      ((zbS q₂ e₂ q₃ e₃).open_source.mem_nhds h₂₃)).differentiableAt (by simp)
  have hg:=ZTp q₁ q₂ q₃ e₁ e₂ e₃ h₁ h₂ h₃
  rw [← hg.fderiv_eq]
  have ht:=zPm q₁ q₂ e₁ e₂ h₁
  rw [fderiv_comp _ (by rwa [ht]) hd₁₂,ht]
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c d:zcb B)
public def crossing (F:M→ Space) (p:M):ℝ:=
  let H:=B.zao c.index c.phase.symm F
  let T:=zbS (d.index:M) d.phase (c.index:M) c.phase
  let v:=fderiv ℝ T (d.coordinate p) dy
  zbs H dy v (c.coordinate p)
    (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy)
      (c.coordinate p))
lemma zKe (A:SmoothingAtlas M) (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hc:p∈ c.carrier) (hd:p∈ d.carrier)
    (hp:p∈ (zas (i:M) e).source) (hw:A.weight i p≠ 0):
    let H:=A.zao i e.symm F
    let vc:=fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy
    let vd:=fderiv ℝ (zbS (d.index:M) d.phase (i:M) e) (d.coordinate p) dy
    let q:=zac (e (chart (i:M) p))
    c.crossing d F p=zbs H vc vd q
      (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) q):=by
  have hpc:p∈ (zas (c.index:M) c.phase).source:=c.source hc
  have hpd:p∈ (zas (d.index:M) d.phase).source:=d.source hd
  have hback:(zas (c.index:M) c.phase).symm (c.coordinate p)=p:=
    (zas (c.index:M) c.phase).left_inv hpc
  have hx:c.coordinate p∈ (zbS (c.index:M) c.phase (i:M) e).source:=
    zs2 _ _ _ _ hpc hp
  let u:=fderiv ℝ (zbS (d.index:M) d.phase (c.index:M) c.phase)
    (d.coordinate p) dy
  have ht:=B.Zcw A c.index i c.phase e c.smooth c.inverse_smooth
    he hi hF hx (by rw [hback]; exact c.active p hc) (by rwa [hback]) dy u
  have hq:zbS (c.index:M) c.phase (i:M) e (c.coordinate p)=
      zac (e (chart (i:M) p)):=zPm _ _ _ _ hpc
  have hcoc:=zG1 (d.index:M) (c.index:M) (i:M)
    d.phase c.phase e d.inverse_smooth c.smooth c.inverse_smooth he hpd hpc hp
  have hvec:fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) u=
      fderiv ℝ (zbS (d.index:M) d.phase (i:M) e) (d.coordinate p) dy:=by
    exact (congrArg (fun L:SM.Base→L[ℝ] SM.Base=>L dy) hcoc).symm
  dsimp only at ht ⊢
  change c.crossing d F p=_ at ht
  rw [hq,hvec] at ht
  exact ht
end zcb
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c d:zcb B)
public def zmH (p:M):SM.Base:=
  fderiv ℝ (zbS (c.index:M) c.phase (d.index:M) d.phase) (c.coordinate p) dy
lemma ZQx {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hc:p∈ c.carrier) (hd:p∈ d.carrier):
    c.second F p=zaf (B.zao d.index d.phase.symm F)
      (c.zmH d p) (c.zmH d p) (d.coordinate p):=
  c.zGE B d.index d.phase d.smooth d.inverse_smooth hF hc (d.source hd) (d.active p hd)
lemma ZPz {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:M} (hc:p∈ c.carrier) (hd:p∈ d.carrier):
    let H:=B.zao d.index d.phase.symm F
    c.crossing d F p=zbs H (c.zmH d p) dy (d.coordinate p)
      (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy)
        (d.coordinate p)):=by
  have hh:=c.zKe d B d.index d.phase d.smooth d.inverse_smooth hF hc hd
    (d.source hd) (d.active p hd)
  have hx:d.coordinate p∈ (zas (d.index:M) d.phase).target:=
    (zas (d.index:M) d.phase).map_source (d.source hd)
  dsimp only at hh ⊢
  change c.crossing d F p=zbs _ (c.zmH d p)
    (fderiv ℝ (zbS (d.index:M) d.phase (d.index:M) d.phase) (d.coordinate p) dy)
    (d.coordinate p) _ at hh
  rw [zG2 _ _ hx,ContinuousLinearMap.id_apply] at hh
  exact hh
omit [CompactSpace M] in
lemma Zuy:ContinuousOn (c.zmH d) (c.carrier ∩ d.carrier):=by
  let T:=zbS (c.index:M) c.phase (d.index:M) d.phase
  have ht:ContDiffOn ℝ ∞ (fun x=>fderiv ℝ T x dy) T.source:=
    ((zq0 (c.index:M) c.phase c.inverse_smooth
      (d.index:M) d.phase d.smooth).fderiv_of_isOpen T.open_source (by simp)).clm_apply contDiffOn_const
  apply ht.continuousOn.comp (c.zUB.mono inter_subset_left)
  intro p hp
  exact zs2 _ _ _ _ (c.source hp.1) (d.source hp.2)
end zcb
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open RM SM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type*}
public structure zgf (curves:ι→ zcb B) (E:Set M)
    (F:M→ Space) (n:zct F):Prop where
  nonzero: ∀ j p,p∈ (curves j).carrier→ (curves j).second F p≠ 0
  avoids: ∀ j p,p∈ (curves j).carrier→
    sC (n.vector p)≠ -normalize ((curves j).second F p)
  positive: ∀ j k,j≠ k→ ∀ p∈ E,p∈ (curves j).carrier→ p∈ (curves k).carrier→
    0 < (curves j).second F p ⬝ᵥ sC (n.vector p)
  crossing: ∀ j k,j≠ k→ ∀ p∈ E,p∈ (curves j).carrier→ p∈ (curves k).carrier→
    0 < (curves j).crossing (curves k) F p
namespace zgf
lemma restrict {curves:ι→ zcb B} {E:Set M}
    {F:M→ Space} {n:zct F} (h:zgf curves E F n)
    {κ:Type*} (f:κ→ ι) (hf:Function.Injective f) {E':Set M} (hE:E' ⊆ E):
    zgf (curves ∘ f) E' F n where
  nonzero j p hp:=h.nonzero (f j) p hp
  avoids j p hp:=h.avoids (f j) p hp
  positive j k hjk p hp hj hk:=h.positive (f j) (f k) (fun he=>hjk (hf he)) p (hE hp) hj hk
  crossing j k hjk p hp hj hk:=h.crossing (f j) (f k) (fun he=>hjk (hf he)) p (hE hp) hj hk
lemma XuA {curves:ι→ zcb B} {E:Set M}
    {F:M→ Space} {n:zct F} (h:zgf curves E F n)
    {j k:ι} (hjk:j≠ k) {p:M} (hp:p∈ E)
    (hj:p∈ (curves j).carrier) (hk:p∈ (curves k).carrier):
    0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
    0 < (curves k).second F p ⬝ᵥ sC (n.vector p)∧
    0 < (curves j).crossing (curves k) F p∧
    0 < (curves k).crossing (curves j) F p:=
  ⟨h.positive j k hjk p hp hj hk,h.positive k j hjk.symm p hp hk hj,
    h.crossing j k hjk p hp hj hk,h.crossing k j hjk.symm p hp hk hj⟩
end zgf
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
public noncomputable def zdB (curves:ι→ zcb B) (s:Set ι):Set M:=
  {p | ∃ i∈ s,∃ j∈ s,i≠ j∧p∈ (curves i).carrier∧p∈ (curves j).carrier}
omit [CompactSpace M] in
lemma zCK (curves:ι→ zcb B) (s:Set ι)
    (hpair: ∀ i j,i≠ j→ ((curves i).carrier ∩ (curves j).carrier).Finite):
    (zdB curves s).Finite:=by
  classical
  have hU:(⋃ a:{a:ι × ι // a.1≠ a.2},
      (curves a.1.1).carrier ∩ (curves a.1.2).carrier).Finite:=
    Set.finite_iUnion (fun a=>hpair a.1.1 a.1.2 a.2)
  apply hU.subset
  rintro p ⟨i,_,j,_,hij,hi,hj⟩
  exact mem_iUnion.mpr ⟨⟨(i,j),hij⟩,hi,hj⟩
omit [CompactSpace M] [Fintype ι] in
lemma ZlK (curves:ι→ zcb B)
    {s t:Set ι} (hst:s ⊆ t):zdB curves s ⊆ zdB curves t:=by
  rintro p ⟨i,hi,j,hj,hij,hpi,hpj⟩
  exact ⟨i,hst hi,j,hst hj,hij,hpi,hpj⟩
omit [CompactSpace M] [Fintype ι] in
lemma zyB (curves:ι→ zcb B) {s:Set ι}
    {i j:ι} (hi:i∈ s) (hj:j∈ s) (hij:i≠ j) {p:M}
    (hpi:p∈ (curves i).carrier) (hpj:p∈ (curves j).carrier):
    p∈ zdB curves s:=⟨i,hi,j,hj,hij,hpi,hpj⟩
omit [CompactSpace M] [Fintype ι] in
lemma ZlJ (curves:ι→ zcb B)
    {s:Set ι} {a:ι} (ha:a ∉ s)
    (htriple: ∀ i j k,i≠ j→ i≠ k→ j≠ k→
      (curves i).carrier ∩ (curves j).carrier ∩ (curves k).carrier= ∅):
    Disjoint (zdB curves s) (curves a).carrier:=by
  apply Set.disjoint_left.mpr
  rintro p ⟨i,hi,j,hj,hij,hpi,hpj⟩ hpa
  have hia:i≠ a:=fun he=>ha (he ▸ hi)
  have hja:j≠ a:=fun he=>ha (he ▸ hj)
  have hx:p∈ (curves i).carrier ∩ (curves j).carrier ∩ (curves a).carrier:=⟨⟨hpi,hpj⟩,hpa⟩
  rw [htriple i j a hij hia hja] at hx
  exact hx
omit [Fintype ι] in
lemma Xjc {curves:ι→ zcb B}
    {t:Set ι} {F:M→ Space} {n:zct F}
    (h:zgf curves (zdB curves t) F n)
    {s:Set ι} (hst:s ⊆ t):
    zgf (fun i:s=>curves i)
      (zdB curves s) F n:=by
  exact h.restrict Subtype.val Subtype.val_injective (ZlK curves hst)
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
lemma XjE (curves:ι→ zcb B)
    {s:Set ι} {a:ι} (ha:a ∉ s)
    (hpair: ∀ i j,i≠ j→ ((curves i).carrier ∩ (curves j).carrier).Finite)
    (htriple: ∀ i j k,i≠ j→ i≠ k→ j≠ k→
      (curves i).carrier ∩ (curves j).carrier ∩ (curves k).carrier= ∅)
    {F:M→ Space} {n:zct F}
    (h:zgf curves (zdB curves (insert a s)) F n):
    (zdB curves s).Finite∧
    Disjoint (zdB curves s) (curves a).carrier∧
    (∀ p∈ (curves a).carrier,
      zaf (B.zao (curves a).index (curves a).phase.symm F)
        dy dy ((curves a).coordinate p)≠ 0∧
      sC (n.vector p)≠ -normalize
        (zaf (B.zao (curves a).index (curves a).phase.symm F)
          dy dy ((curves a).coordinate p)))∧
    ∀ j∈ s,∀ p∈ (curves j).carrier ∩ (curves a).carrier,
      0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
      0 < (curves a).crossing (curves j) F p∧0 < (curves j).crossing (curves a) F p:=by
  refine ⟨zCK curves s hpair,
    ZlJ curves ha htriple,?_,?_⟩
  · intro p hp
    rw [← (curves a).zu5 F hp]
    exact ⟨h.nonzero a p hp,h.avoids a p hp⟩
  · intro j hj p hp
    have hja:j≠ a:=fun he=>ha (he ▸ hj)
    have hE:p∈ zdB curves (insert a s):=
      zyB curves (mem_insert_of_mem _ hj) (mem_insert _ _) hja hp.1 hp.2
    exact ⟨h.positive j a hja p hE hp.1 hp.2,
      h.crossing a j hja.symm p hE hp.2 hp.1,h.crossing j a hja p hE hp.1 hp.2⟩
omit [CompactSpace M] [Fintype ι] in
lemma ZlL (curves:ι→ zcb B) (s:Set ι)
    (htriple: ∀ i j k,i≠ j→ i≠ k→ j≠ k→
      (curves i).carrier ∩ (curves j).carrier ∩ (curves k).carrier= ∅):
    ∃ left right:zdB curves s→ ι,
      (∀ p,left p∈ s∧right p∈ s∧left p≠ right p∧
        (p:M)∈ (curves (left p)).carrier∧(p:M)∈ (curves (right p)).carrier)∧
      ∀ (p:zdB curves s) j,(p:M)∈ (curves j).carrier→ j=left p ∨ j=right p:=by
  classical
  have hex (p:zdB curves s):
      ∃ i j,i∈ s∧j∈ s∧i≠ j∧
        (p:M)∈ (curves i).carrier∧(p:M)∈ (curves j).carrier:=by
    obtain ⟨i,hi,j,hj,hij,hpi,hpj⟩:=p.2
    exact ⟨i,j,hi,hj,hij,hpi,hpj⟩
  choose left right hchoice using hex
  refine ⟨left,right,hchoice,?_⟩
  intro p j hpj
  by_cases hl:j=left p
  · exact Or.inl hl
  by_cases hr:j=right p
  · exact Or.inr hr
  have hh:=hchoice p
  have hx:(p:M)∈ (curves (left p)).carrier ∩ (curves (right p)).carrier ∩ (curves j).carrier:=
    ⟨⟨hh.2.2.2.1,hh.2.2.2.2⟩,hpj⟩
  rw [htriple (left p) (right p) j hh.2.2.1 (Ne.symm hl) (Ne.symm hr)] at hx
  exact hx.elim
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
open SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type*}
omit [CompactSpace M] in
lemma Zex (curves:ι→ zcb B) (a:ι):
    zdB (fun j:{j:ι // j≠ a}=>curves j) univ ⊆
      zdB curves univ:=by
  rintro p ⟨j,_,k,_,hjk,hj,hk⟩
  exact ⟨j,mem_univ _,k,mem_univ _,fun h=>hjk (Subtype.ext h),hj,hk⟩
omit [CompactSpace M] in
lemma ZOB (curves:ι→ zcb B) (a:ι)
    (htriple: ∀ j k l,j≠ k→ j≠ l→ k≠ l→
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier= ∅):
    Disjoint (zdB (fun j:{j:ι // j≠ a}=>curves j) univ)
      (curves a).carrier:=by
  apply Set.disjoint_left.mpr
  rintro p ⟨j,_,k,_,hjk,hj,hk⟩ ha
  have hx:p∈ (curves j).carrier ∩ (curves k).carrier ∩ (curves a).carrier:=⟨⟨hj,hk⟩,ha⟩
  rw [htriple j k a (fun h=>hjk (Subtype.ext h)) j.2 k.2] at hx
  exact hx.elim
namespace zgf
lemma remove {curves:ι→ zcb B} {F:M→ Space} {n:zct F}
    (h:zgf curves (zdB curves univ) F n) (a:ι):
    zgf (fun j:{j:ι // j≠ a}=>curves j)
      (zdB (fun j:{j:ι // j≠ a}=>curves j) univ) F n:=
  h.restrict Subtype.val Subtype.val_injective (Zex curves a)
lemma ZOA {curves:ι→ zcb B} {F:M→ Space} {n:zct F}
    (h:zgf curves (zdB curves univ) F n) (a:ι):
    ∀ (j:{j:ι // j≠ a}) p,p∈ (curves j).carrier ∩ (curves a).carrier→
      0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
      0 < (curves a).crossing (curves j) F p:=by
  intro j p hp
  have hE:=zyB curves (mem_univ j.val) (mem_univ a) j.2 hp.1 hp.2
  exact ⟨h.positive j a j.2 p hE hp.1 hp.2,h.crossing a j j.2.symm p hE hp.2 hp.1⟩
end zgf
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZTs (p q r:M) (hqr:q=r)
    (e f g:OpenPartialHomeomorph JP.Base JP.Base)
    (hfg: ∀ x,f x=g x):
    (zbS p e q f:SM.Base→ SM.Base)=
      zbS p e r g:=by
  subst r
  funext x
  change zac (f (FS.chart q ((zas p e).symm x)))=
    zac (g (FS.chart q ((zas p e).symm x)))
  rw [hfg]
end SR
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM
public def zce (ell:Base) (L:ℝ) (c p:Base):ℝ:=
  zec ell L (p-c)
lemma zku (ell:Base) (L:ℝ) (c:Base):
    ContDiff ℝ ∞ (zce ell L c):=
  (zUb ell L).comp (contDiff_id.sub contDiff_const)
lemma zIz (ell:Base) (L:ℝ) (c p:Base):
    HasFDerivAt (zce ell L c) (za5 (ell+L • (p-c))) p:=by
  have ht:HasFDerivAt (fun x:Base=>x-c) (ContinuousLinearMap.id ℝ Base) p:=
    (hasFDerivAt_id p).sub_const c
  simpa only [zce,Function.comp_def,ContinuousLinearMap.comp_id] using!
    (zDm ell L (p-c)).comp p ht
lemma Zmi (ell:Base) (L:ℝ) (c p v:Base):
    zaa v (zce ell L c) p=za5 (ell+L • (p-c)) v:=
  congrArg (fun f:Base→L[ℝ] ℝ=>f v)
    (zIz ell L c p).fderiv
lemma zvK (ell:Base) (L:ℝ) (c p:Base):
    zaz (zce ell L c) p=ell+L • (p-c):=by
  unfold zaz
  rw [(zIz ell L c p).fderiv]
  ext <;> simp [zg6,dx,dy]
lemma Zmm (ell:Base) (L:ℝ) (c p v w:Base):
    zaa v (zaa w (zce ell L c)) p=
      L*(v.1*w.1+v.2*w.2):=by
  have he:zaa w (zce ell L c)=
      fun p=>za5 ell w+L*za5 w (p-c):=by
    funext q
    rw [Zmi]
    simp only [zg6,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul]
    ring
  have ht:HasFDerivAt (fun x:Base=>x-c) (ContinuousLinearMap.id ℝ Base) p:=
    (hasFDerivAt_id p).sub_const c
  have hd:HasFDerivAt (fun x:Base=>za5 w (x-c)) (za5 w) p:=by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using!
      ((za5 w).hasFDerivAt (x:=p-c)).comp p ht
  have hh:=(hasFDerivAt_const (za5 ell w) p).add (hd.const_mul L)
  rw [he]
  change (fderiv ℝ ((fun _:Base=>za5 ell w)+
    fun x=>L*za5 w (x-c)) p) v=_
  rw [hh.fderiv]
  simp only [smul_apply,smul_eq_mul,zero_add,zg6]
  ring
lemma Zml {ell c p:Base} {L:ℝ} (hL:0≤ L)
    (hp:L*‖p-c‖ < ‖ell‖):zaz (zce ell L c) p≠ 0:=by
  rw [zvK]
  intro he
  have heq:ell= -(L • (p-c)):=eq_neg_of_add_eq_zero_left he
  rw [heq,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL] at hp
  exact lt_irrefl _ hp
lemma Zmj (h:Base→ zae.Tensor) (ell:Base) (L:ℝ)
    (c p v w:Base):
    zcp h (zce ell L c) p v w=
      L*(v.1*w.1+v.2*w.2)-za5 (ell+L • (p-c))
        (zjN (zgq (h p,fderiv ℝ h p)) v w):=by
  rw [zcp,Zmm,zvK]
lemma Zmk {h:Base→ zae.Tensor}
    {ell c p:Base} {L B K r:ℝ} (hL:0≤ L) (hB:0≤ B)
    (hK:‖ell‖ ≤ K) (hp:‖p-c‖ ≤ r)
    (hGamma: ∀ i,‖zgq (h p,fderiv ℝ h p) i‖ ≤ B) (v:Base):
    (L-4*B*(K+L*r))*(v.1^2+v.2^2)≤
      zcp h (zce ell L c) p v v:=by
  have hg1: |ell.1+L*(p-c).1| ≤ K+L*r:=by
    calc
      _≤ |ell.1|+|L*(p-c).1| :=abs_add_le _ _
      _≤ K+L*r:=by
        rw [abs_mul,abs_of_nonneg hL]
        exact add_le_add ((norm_fst_le ell).trans hK)
          (mul_le_mul_of_nonneg_left ((norm_fst_le (p-c)).trans hp) hL)
  have hg2: |ell.2+L*(p-c).2| ≤ K+L*r:=by
    calc
      _≤ |ell.2|+|L*(p-c).2| :=abs_add_le _ _
      _≤ K+L*r:=by
        rw [abs_mul,abs_of_nonneg hL]
        exact add_le_add ((norm_snd_le ell).trans hK)
          (mul_le_mul_of_nonneg_left ((norm_snd_le (p-c)).trans hp) hL)
  obtain ⟨hc1,hc2⟩:=zTD hB hGamma v
  let C:=zjN (zgq (h p,fderiv ℝ h p)) v v
  have hdot: |za5 (ell+L • (p-c)) C| ≤
      4*B*(K+L*r)*(v.1^2+v.2^2):=by
    have hk:0≤ K+L*r:=(abs_nonneg _).trans hg1
    calc
      _≤ |ell.1+L*(p-c).1| * |C.1|+|ell.2+L*(p-c).2| * |C.2| :=by
        simpa only [zg6,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
          Prod.smul_snd,smul_eq_mul,abs_mul] using
          abs_add_le ((ell.1+L*(p-c).1)*C.1) ((ell.2+L*(p-c).2)*C.2)
      _≤ (K+L*r)*(2*B*(v.1^2+v.2^2))+
          (K+L*r)*(2*B*(v.1^2+v.2^2)):=
        add_le_add (mul_le_mul hg1 hc1 (abs_nonneg _) hk)
          (mul_le_mul hg2 hc2 (abs_nonneg _) hk)
      _=_:=by ring
  rw [Zmj]
  have hh:=(le_abs_self (za5 (ell+L • (p-c)) C)).trans hdot
  dsimp only [C] at hh
  nlinarith
lemma zTm {J:Set ziY}
    (hJ:IsCompact J) (hdet: ∀ j∈ J,zj1 j≠ 0)
    {K:ℝ} (hK:0≤ K):
    ∃ L r:ℝ,0 < L∧0 < r∧
      ∀ (h:Base→ zae.Tensor) (ell c p:Base),‖ell‖ ≤ K→ ‖p-c‖ ≤ r→
        (h p,fderiv ℝ h p)∈ J→ ∀ v:Base,
        (L/2)*(v.1^2+v.2^2)≤
          zcp h (zce ell L c) p v v:=by
  obtain ⟨B,hB,hbound⟩:=zJc hJ hdet
  let L:=16*(B+1)*(K+1)
  let r:=(16*(B+1))⁻¹
  have hBp:0 < 16*(B+1):=by positivity
  have hL:0 < L:=by dsimp [L]; positivity
  have hr:0 < r:=inv_pos.mpr hBp
  have hLr:L*r=K+1:=by
    dsimp [L,r]
    field_simp [hBp.ne']
  have hsmall:4*B*(K+L*r)≤ L/2:=by
    rw [hLr]
    dsimp [L]
    nlinarith
  refine ⟨L,r,hL,hr,fun h ell c p hell hp hj v=> ?_⟩
  have hb:=Zmk hL.le hB hell hp (hbound _ hj) v
  nlinarith [mul_le_mul_of_nonneg_right hsmall (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2))]
lemma Zpm (P:zaT)
    {T:Set zae.Tensor} (hT:IsCompact T)
    (hTpos: ∀ H∈ T,∀ i,0 < P.Q i H)
    {J:Set ziY} (hJ:IsCompact J)
    (hdet: ∀ j∈ J,zj1 j≠ 0):
    ∃ L r eps:ℝ,0 < L∧0 < r∧0 < eps∧
      ∀ ell:Fin 3→ Base,‖ell-P.ξ‖ < eps→ ∀ c p:Base,‖p-c‖ ≤ r→
        let xi:=fun i=>zaz (zce (ell i) L c) p
        zk8 P xi∧
        (∀ H∈ T,∀ i,0 < zkQ P xi i H)∧
        ∀ h:Base→ zae.Tensor,(h p,fderiv ℝ h p)∈ J→ ∀ i v,
          (L/2)*(v.1^2+v.2^2)≤
            zcp h (zce (ell i) L c) p v v:=by
  obtain ⟨eta,heta,hpert⟩:=zJf P hT hTpos
  obtain ⟨L,r,hL,hr,hess⟩:=zTm hJ hdet
    (show 0≤ ‖P.ξ‖+1 by positivity)
  let r':=min r (eta/(4*L))
  let eps:=min (eta/4) 1
  have hr':0 < r':=lt_min hr (div_pos heta (mul_pos (by norm_num) hL))
  have heps:0 < eps:=lt_min (by positivity) zero_lt_one
  refine ⟨L,r',eps,hL,hr',heps,fun ell hell c p hp=> ?_⟩
  dsimp only
  have hnorm:‖(fun i=>zaz (zce (ell i) L c) p)-P.ξ‖ < eta:=by
    have hbound:‖(fun i=>zaz (zce (ell i) L c) p)-P.ξ‖ ≤
        ‖ell-P.ξ‖+L*‖p-c‖ :=by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      simp only [Pi.sub_apply,zvK]
      calc
        ‖ell i+L • (p-c)-P.ξ i‖ =‖(ell i-P.ξ i)+L • (p-c)‖ :=by congr 1; abel
        _≤ ‖ell i-P.ξ i‖+‖L • (p-c)‖ :=norm_add_le _ _
        _≤ ‖ell-P.ξ‖+L*‖p-c‖ :=by
          simpa only [Pi.sub_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL.le] using
            add_le_add (norm_le_pi_norm (ell-P.ξ) i) (le_refl ‖L • (p-c)‖)
    have hpbound:L*‖p-c‖ ≤ eta/4:=by
      calc
        _≤ L*(eta/(4*L)):=
          mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hL.le
        _=eta/4:=by field_simp [hL.ne']
    have hellbound:‖ell-P.ξ‖ < eta/4:=hell.trans_le (min_le_left _ _)
    linarith
  obtain ⟨hinv,hnz,hpos⟩:=hpert _ hnorm
  refine ⟨⟨hinv,hnz⟩,hpos,fun h hj i v=> ?_⟩
  apply hess h (ell i) c p _ (hp.trans (min_le_left _ _)) hj v
  calc
    ‖ell i‖ ≤ ‖ell i-P.ξ i‖+‖P.ξ i‖ :=by simpa using norm_add_le (ell i-P.ξ i) (P.ξ i)
    _≤ ‖ell-P.ξ‖+‖P.ξ‖ :=add_le_add (norm_le_pi_norm (ell-P.ξ) i) (norm_le_pi_norm P.ξ i)
    _≤ ‖P.ξ‖+1:=by
      have:‖ell-P.ξ‖ < 1:=hell.trans_le (min_le_right _ _)
      linarith
public def zrn (P:zaT) (ell:Fin 3→ Base) (L:ℝ)
    (c p:Base):zaT:=
  zpm P (fun i=>zaz (zce (ell i) L c) p)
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
lemma XcS (ell:Fin 3→ Base)
    (hell: ∀ i,ell i≠ 0) (c:Base) {L r₀:ℝ} (hL:0≤ L) (hr₀:0 < r₀):
    ∃ r:ℝ,0 < r∧r≤ r₀∧
      ∃ e:Fin 3→ OpenPartialHomeomorph Base Base,
        (∀ i x,(e i x).1=zce (ell i) L c x)∧
        (∀ i,ContDiff ℝ ∞ (e i)∧ContDiffOn ℝ ∞ (e i).symm (e i).target)∧
        ∀ i p,‖p-c‖ ≤ r→ p∈ (e i).source:=by
  have hcharts (i:Fin 3):
      ∃ e:OpenPartialHomeomorph Base Base,c∈ e.source∧
        (∀ x,(e x).1=zce (ell i) L c x)∧
        ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=by
    apply zKZ (zku (ell i) L c)
    apply Zml hL
    simpa only [sub_self,norm_zero,mul_zero] using norm_pos_iff.mpr (hell i)
  choose e he0 hephase hesmooth heinverse using hcharts
  let U:Set Base:= ⋂ i,(e i).source
  have hU:IsOpen U:=isOpen_iInter_of_finite (fun i=>(e i).open_source)
  have hc:c∈ U:=mem_iInter.mpr he0
  obtain ⟨eps,heps,hball⟩:=Metric.isOpen_iff.mp hU c hc
  refine ⟨min r₀ (eps/2),lt_min hr₀ (half_pos heps),min_le_left _ _,
    e,hephase,fun i=>⟨hesmooth i,heinverse i⟩,?_⟩
  intro i p hp
  have hpball:p∈ Metric.ball c eps:=by
    rw [Metric.mem_ball,dist_eq_norm]
    exact (hp.trans (min_le_right _ _)).trans_lt (by linarith)
  exact mem_iInter.mp (hball hpball) i
lemma Zos (P:zaT)
    {T:Set zae.Tensor} (hT:IsCompact T)
    (hTpos: ∀ H∈ T,∀ i,0 < P.Q i H)
    {J:Set ziY} (hJ:IsCompact J)
    (hdet: ∀ j∈ J,zj1 j≠ 0):
    ∃ L r eps:ℝ,0 < L∧0 < r∧0 < eps∧
      ∀ ell:Fin 3→ Base,‖ell-P.ξ‖ < eps→ ∀ c p:Base,‖p-c‖ ≤ r→
        ((zrn P ell L c p).ξ=
          fun i=>zaz (zce (ell i) L c) p)∧
        (∀ H∈ T,∀ i,0 < (zrn P ell L c p).Q i H)∧
        (∀ i,ContDiffAt ℝ ∞ (fun x=>(zrn P ell L c x).Q i) p)∧
        ∀ h:Base→ zae.Tensor,(h p,fderiv ℝ h p)∈ J→ ∀ i v,
          (L/2)*(v.1^2+v.2^2)≤
            zcp h (zce (ell i) L c) p v v:=by
  obtain ⟨L,r,eps,hL,hr,heps,hall⟩:=
    Zpm P hT hTpos hJ hdet
  refine ⟨L,r,eps,hL,hr,heps,fun ell hell c p hp=> ?_⟩
  obtain ⟨hxi,hpos,hess⟩:=hall ell hell c p hp
  refine ⟨zRQ P ell L c p hxi,?_,
    fun i=>zRP P ell L c hxi i,hess⟩
  intro H hH i
  change 0 < (zpm P _).Q i H
  rw [zOu P hxi i]
  exact hpos H hH i
end SR.zai
end
section
namespace SR.zex
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
public abbrev Plane:=EuclideanSpace ℝ (Fin 2)
public abbrev zgD:=EuclideanSpace ℝ (Fin 3)
public def zvE (M:Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ,Plane) ∞ M]:Prop:=
  ∃ f:M→ zgD,ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,zgD) 1 f∧
    ∀ x,Function.Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,zgD) f x)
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
lemma ZGO (f:Plane→ Plane) (y:Plane):
    y ∉ zzo f↔ ∀ x,f x=y→ Function.Surjective (fderiv ℝ f x):=by
  simp only [zzo,mem_image,mem_ofPred_eq,not_exists,not_and]
  constructor
  · intro h x hxy
    by_contra hn
    exact h x hn hxy
  · intro h x hn hxy
    exact hn (h x hxy)
lemma Zug (hSard:zHU)
    {ι:Type*} [Countable ι] (f:ι→ Plane→ Plane)
    (hf: ∀ i,ContDiff ℝ ∞ (f i)):
    Dense {y | ∀ i x,f i x=y→ Function.Surjective (fderiv ℝ (f i) x)}:=by
  have hnull:volume (⋃ i,zzo (f i))=0:=
    measure_iUnion_null (fun i=>hSard (f i) (hf i))
  have hae: ∀ᵐ y ∂volume,y ∉ ⋃ i,zzo (f i):=by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hnull
  have hd:=Measure.dense_of_ae hae
  simpa only [mem_iUnion,not_exists,ZGO] using hd
lemma ZwV (hSard:zHU)
    {ι:Type*} [Countable ι] (f:ι→ Plane→ Plane)
    (hf: ∀ i,ContDiff ℝ ∞ (f i)) (U:Set Plane)
    (hU:IsOpen U) (hne:U.Nonempty):
    ∃ y∈ U,∀ i x,f i x=y→ Function.Surjective (fderiv ℝ (f i) x):=by
  obtain ⟨y,hy,hyU⟩:=(Zug hSard f hf).inter_open_nonempty U hU hne
  exact ⟨y,hy,hyU⟩
lemma ZwW
    {ι:Type*} [Countable ι] (f:ι→ Plane→ Plane)
    (hf: ∀ i,ContDiff ℝ ∞ (f i)) (U:Set Plane)
    (hU:IsOpen U) (hne:U.Nonempty):
    ∃ y∈ U,∀ i x,f i x=y→ Function.Surjective (fderiv ℝ (f i) x):=
  ZwV Ze7 f hf U hU hne
end SR.zex
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zex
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
lemma XiF {ι:Type*} [Countable ι]
    (f:ι→ Plane→ Plane) (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (K:ι→ Set Plane) (hK: ∀ i,IsCompact (K i))
    (U:Set Plane) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ y∈ U,(∀ i x,f i x=y→ Function.Surjective (fderiv ℝ (f i) x))∧
      ∀ i,(K i ∩ {x | f i x=y}).Finite:=by
  obtain ⟨y,hy,hreg⟩:=ZwW f hf U hU hne
  exact ⟨y,hy,hreg,fun i=>zW7 (hf i) (hK i) y
    (fun x _ hxy=>hreg i x hxy)⟩
end SR.zex
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR.zex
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
end SR.zex
end
section
open Set
open scoped ContDiff
namespace SR.zai
public abbrev zaS:=ℝ × ℝ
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
end SR.zai
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR.zai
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
end SR.zai
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR.zai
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
lemma ZwC {α:Type*} [Countable α]
    (u v w:α→ ℝ→ zaS) (hu: ∀ a,ContDiff ℝ ∞ (u a))
    (hv: ∀ a,ContDiff ℝ ∞ (v a))
    (hdu: ∀ a t,HasDerivAt (u a) (v a t) t)
    (hdv: ∀ a t,HasDerivAt (v a) (w a t) t) (L:α→ ℝ)
    (U:Set zaS) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ ell∈ U,∀ a t,v a t≠ 0→ zgK (u a) (v a) (L a) t ell=0→
      zg0 (u a) (v a) (w a) (L a) t ell≠ 0:=by
  let B:α→ Set zaS:=fun a=>{ell | ∃ t,v a t≠ 0∧
    zgK (u a) (v a) (L a) t ell=0∧
    zg0 (u a) (v a) (w a) (L a) t ell=0}
  have hb:volume (⋃ a,B a)=0:=measure_iUnion_null (fun a=>
    zVj (u a) (v a) (w a) (hu a) (hv a) (hdu a) (hdv a) (L a))
  have hdense:Dense (⋃ a,B a)ᶜ:=Measure.dense_of_ae (μ:=(volume:Measure zaS))
    (by simpa only [ae_iff,mem_compl_iff,not_not,Set.ofPred_mem_eq] using hb)
  obtain ⟨ell,hell,hellB⟩:=hdense.inter_open_nonempty U hU hne
  refine ⟨ell,hell,?_⟩
  intro a t ht hc hz
  exact hellB (mem_iUnion.mpr ⟨a,t,ht,hc,hz⟩)
end SR.zai
end
section
open Set MeasureTheory
open scoped Topology
namespace SR.zai
local instance XtT:(volume:Measure zaS).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
public def zde (v w:zaS):ℝ:=v.1*w.2-v.2*w.1
public def zJ7 (v:zaS):zaS→L[ℝ] ℝ:=
  v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ-v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
lemma XfT (v w:zaS):zJ7 v w=zde v w:=rfl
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
end SR.zai
end
section
open Set
namespace SR.zai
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
lemma ZQS (a b:zaS):
    IsOpen {z:zaS × zaS | zde (z.1+a) (z.2+b)≠ 0}∧
      Dense {z:zaS × zaS | zde (z.1+a) (z.2+b)≠ 0}:=by
  have he:(fun z:zaS × zaS=>(z.1+a,z.2+b))=
      (fun z=>z + (a,b)):=rfl
  constructor
  · have hc:Continuous (fun z:zaS × zaS=>(z.1+a,z.2+b)):=by fun_prop
    exact zDB.1.preimage hc
  · change Dense ((fun z:zaS × zaS=>(z.1+a,z.2+b)) ⁻¹'
        {z | zde z.1 z.2≠ 0})
    rw [he]
    exact zDB.2.preimage (isOpenMap_add_right (a,b))
lemma XnE {i j:ι} (hij:i≠ j) (a b:zaS):
    IsOpen {ell:ι→ zaS | zde (ell i+a) (ell j+b)≠ 0}∧
      Dense {ell:ι→ zaS | zde (ell i+a) (ell j+b)≠ 0}:=by
  have h:=ZQS a b
  exact ⟨h.1.preimage (zuK i j).continuous,
    h.2.preimage ((zuK i j).isOpenMap
      (Zca hij))⟩
end SR.zai
end
section
open Set
namespace SR.zai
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
lemma zUS (A:zaS→L[ℝ] zaS) (v w:zaS):
    zde (zc6 A v) (zc6 A w)=zbJ A * zde v w:=by
  dsimp [zde,zc6,zbJ]
  ring
lemma ZIE {v w t:zaS}
    (hdet:zde v w≠ 0) (ht:t≠ 0) (hv:za5 v t=0):
    za5 w t≠ 0:=by
  intro hw
  by_cases ht1:t.1=0
  · have ht2:t.2≠ 0:=fun ht2=>ht (Prod.ext ht1 ht2)
    have he:zde v w * t.2=v.1 * za5 w t-w.1 * za5 v t:=by
      dsimp [zde,zg6]
      ring
    rw [hv,hw,mul_zero,mul_zero,sub_self] at he
    exact hdet ((mul_eq_zero.mp he).resolve_right ht2)
  · have he:zde v w * t.1=w.2 * za5 v t-v.2 * za5 w t:=by
      dsimp [zde,zg6]
      ring
    rw [hv,hw,mul_zero,mul_zero,sub_self] at he
    exact hdet ((mul_eq_zero.mp he).resolve_right ht1)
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
end SR.zai
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR.zai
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
lemma zzk (q p:M) {x:zaS}
    (hx:x∈ (zbL q p).source):
    zbJ (fderiv ℝ (zbL q p) x)≠ 0:=by
  let e:=zbL q p
  exact zkz e.open_source e.open_target
    (zi0 q p) (zJZ q p)
    e.mapsTo (fun y hy=>e.left_inv hy) hx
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
end SR.zai
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.zai
open SM RM
public def zle (c:zaS) (r t:ℝ):zaS:=
  (c.1+r*Real.cos t,c.2+r*Real.sin t)
public def zvX (r t:ℝ):zaS:=(-r*Real.sin t,r*Real.cos t)
lemma Zns (c:zaS) (r:ℝ):ContDiff ℝ ∞ (zle c r):=by
  change ContDiff ℝ ∞ (fun t=>(c.1+r*Real.cos t,c.2+r*Real.sin t))
  fun_prop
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
lemma zSn (c:zaS) (r t:ℝ):
    zcn c (zle c r t)=r^2:=by
  dsimp [zcn,zle]
  nlinarith [Real.sin_sq_add_cos_sq t]
lemma Znr {c x:zaS} {r:ℝ} (hr:0 < r)
    (hx:zcn c x=r^2):
    ∃ t∈ Icc (-Real.pi) Real.pi,zle c r t=x:=by
  let z:ℂ:=⟨x.1-c.1,x.2-c.2⟩
  have hn:‖z‖ =r:=by
    have hs:‖z‖^2=r^2:=by
      rw [Complex.sq_norm]
      simpa [Complex.normSq_apply,z,zcn,pow_two] using hx
    nlinarith [norm_nonneg z]
  refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,?_⟩
  have hcos:=Complex.norm_mul_cos_arg z
  have hsin:=Complex.norm_mul_sin_arg z
  rw [hn] at hcos hsin
  apply Prod.ext <;> dsimp [zle]
  · dsimp [z] at hcos
    linarith
  · dsimp [z] at hsin
    linarith
end SR.zai
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zcL (p:M) (r:ℝ):Set M:=
  (ccV p).source ∩ (ccV p) ⁻¹'
    {x | zcn (ccV p p) x=r^2}
public def zlc (p:M) (r:ℝ) (t:ℝ):M:=
  (ccV p).symm (zle (ccV p p) r t)
omit [IsManifold pM ∞ M] in
lemma zvT (p:M) {r:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target) (t:ℝ):
    zle (ccV p p) r t∈ (ccV p).target:=
  hreg (le_of_eq (zSn _ _ _))
lemma zCV (p:M) {r:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target):
    ContMDiff 𝓘(ℝ) pM ∞ (zlc p r):=by
  intro t
  exact (((zJJ p) _ (zvT p hreg t)).contMDiffAt
    ((ccV p).open_target.mem_nhds (zvT p hreg t))).comp t
      ((Zns _ r).contMDiff.contMDiffAt)
omit [IsManifold pM ∞ M] in
lemma zSe (p:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target):
    zcL p r=zlc p r '' Icc (-Real.pi) Real.pi:=by
  ext x
  constructor
  · rintro ⟨hxs,hx⟩
    obtain ⟨t,ht,he⟩:=Znr hr hx
    exact ⟨t,ht,by rw [zlc,he,(ccV p).left_inv hxs]⟩
  · rintro ⟨t,ht,rfl⟩
    have htgt:=zvT p hreg t
    refine ⟨(ccV p).map_target htgt,?_⟩
    change zcn _ ((ccV p) ((ccV p).symm _))=_
    rw [(ccV p).right_inv htgt,zSn]
lemma zIL (p:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target):
    IsCompact (zcL p r):=by
  rw [zSe p hr hreg]
  exact isCompact_Icc.image (zCV p hreg).continuous
end SR.FS
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace SR.zai
open SM
private lemma zTt (c x:Base):
    ‖Complex.equivRealProdCLM.symm x - Complex.equivRealProdCLM.symm c‖^2=
      zcn c x:=by
  rw [← map_sub,Complex.sq_norm]
  simp [Complex.equivRealProdCLM_symm_apply,Complex.normSq_apply,zcn,pow_two]
private lemma zSv (c:Base) {r:ℝ} (hr:0 < r):
    {x | zcn c x < r^2}=
      Complex.equivRealProdCLM.symm ⁻¹' ball (Complex.equivRealProdCLM.symm c) r:=by
  ext x
  rw [mem_preimage,mem_ball,dist_eq_norm]
  change zcn c x < r^2↔_
  rw [← zTt]
  exact sq_lt_sq₀ (norm_nonneg _) hr.le
private lemma zSw (c:Base) {r:ℝ} (hr:0 < r):
    {x | zcn c x≤ r^2}=
      Complex.equivRealProdCLM.symm ⁻¹' closedBall (Complex.equivRealProdCLM.symm c) r:=by
  ext x
  rw [mem_preimage,mem_closedBall,dist_eq_norm]
  change zcn c x≤ r^2↔_
  rw [← zTt]
  exact sq_le_sq₀ (norm_nonneg _) hr.le
lemma ZnR (c:Base) {r:ℝ} (hr:0 < r):
    closure {x | zcn c x < r^2}={x | zcn c x≤ r^2}:=by
  rw [zSv c hr]
  change closure (Complex.equivRealProdCLM.symm.toHomeomorph ⁻¹' ball
    (Complex.equivRealProdCLM.symm c) r)=_
  rw [← Complex.equivRealProdCLM.symm.toHomeomorph.preimage_closure,closure_ball _ hr.ne']
  exact (zSw c hr).symm
lemma ZBR (c:Base) {r:ℝ} (hr:0 < r):
    interior {x | zcn c x≤ r^2}={x | zcn c x < r^2}:=by
  rw [zSw c hr]
  change interior (Complex.equivRealProdCLM.symm.toHomeomorph ⁻¹' closedBall
    (Complex.equivRealProdCLM.symm c) r)=_
  rw [← Complex.equivRealProdCLM.symm.toHomeomorph.preimage_interior,interior_closedBall _ hr.ne']
  exact (zSv c hr).symm
end SR.zai
namespace SR.FS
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
omit [IsManifold pM ∞ M] in
lemma zyN (q:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU q r ⊆ (ccV q).target):
    closure (zcf q r)=zdW q r:=by
  let S:={x:SM.Base | zcn (ccV q q) x < r^2}
  have hI:(ccV q).IsImage (zcf q r) S:=by
    intro p hp
    exact ⟨fun hx=>⟨hp,hx⟩,fun hx=>hx.2⟩
  have hc:closure (zcf q r) ⊆ zdW q r:=by
    apply closure_minimal _ (zru q r hreg).isClosed
    intro p hp
    exact (zpP q hreg p).mpr ⟨hp.1,hp.2.le⟩
  apply Subset.antisymm hc
  intro p hp
  obtain ⟨hs,hx⟩:=(zpP q hreg p).mp hp
  apply (hI.closure hs).mp
  simpa only [S,ZnR _ hr,mem_ofPred] using hx
omit [IsManifold pM ∞ M] [T2Space M] in
lemma Znf (q:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU q r ⊆ (ccV q).target):
    interior (zdW q r)=zcf q r:=by
  let S:={x:SM.Base | zcn (ccV q q) x≤ r^2}
  have hI:(ccV q).IsImage (zdW q r) S:=by
    intro p hp
    exact ⟨fun hx=>(zpP q hreg p).mpr ⟨hp,hx⟩,
      fun hx=>((zpP q hreg p).mp hx).2⟩
  ext p
  constructor
  · intro hp
    have hs:=zyO q r hreg (interior_subset hp)
    have hx:=(hI.interior hs).mpr hp
    exact ⟨hs,by simpa only [S,ZBR _ hr,mem_ofPred,mem_preimage] using hx⟩
  · intro hp
    apply (zvU q r).subset_interior_iff.mpr ?_ hp
    exact fun p hp=>(zpP q hreg p).mpr ⟨hp.1,hp.2.le⟩
omit [IsManifold pM ∞ M] in
lemma zSg (q:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU q r ⊆ (ccV q).target):
    frontier (zcf q r)=zcL q r:=by
  rw [frontier,zyN q hr hreg,
    (zvU q r).interior_eq]
  ext p
  simp only [Set.mem_sdiff,zpP q hreg p,zcf,zcL,
    mem_inter_iff,mem_preimage,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hp,hle⟩,hn⟩
    exact ⟨hp,le_antisymm hle (not_lt.mp (fun hlt=>hn ⟨hp,hlt⟩))⟩
  · rintro ⟨hp,he⟩
    exact ⟨⟨hp,he.le⟩,fun hlt=>(lt_irrefl _ (he ▸ hlt.2))⟩
omit [IsManifold pM ∞ M] in
lemma Znb (q:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU q r ⊆ (ccV q).target):
    interior (closure (zcf q r))=zcf q r:=by
  rw [zyN q hr hreg,Znf q hr hreg]
end SR.FS
end
section
open Set Filter Manifold
open scoped Topology
namespace SR
open SM
variable {M:Type*} [TopologicalSpace M]
lemma zS2 (E:OpenPartialHomeomorph M Base)
    {D:Set M} (hD:IsOpen D) (hK:IsCompact (closure D))
    (hS:closure D ⊆ E.source):
    IsOpen (E '' D)∧closure (E '' D)=E '' closure D∧
      frontier (E '' D)=E '' frontier D∧IsCompact (closure (E '' D)):=by
  have hSD:D ⊆ E.source:=subset_trans subset_closure hS
  have hI:E.IsImage D (E '' D):=by
    intro p hp
    constructor
    · rintro ⟨q,hq,he⟩
      have hqp:=E.injOn (hSD hq) hp he
      exact hqp ▸ hq
    · exact fun hpD=>⟨p,hpD,rfl⟩
  have hIE:E.target ∩ E '' D=E '' D:=inter_eq_right.mpr (by
    rintro _ ⟨p,hp,rfl⟩
    exact E.map_source (hSD hp))
  have hO:IsOpen (E '' D):=by
    rw [← hIE]
    exact hI.isOpen_iff.mp (E.open_source.inter hD)
  have hC:IsCompact (E '' closure D):=hK.image_of_continuousOn (E.continuousOn.mono hS)
  have hc:closure (E '' D)=E '' closure D:=by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hC.isClosed
    · rintro _ ⟨p,hp,rfl⟩
      exact (hI.closure (hS hp)).mpr hp
  have hf:frontier (E '' D)=E '' frontier D:=by
    rw [frontier,hO.interior_eq,hc,frontier,hD.interior_eq]
    ext y
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hn⟩
      exact ⟨p,⟨hp,fun hpD=>hn ⟨p,hpD,rfl⟩⟩,rfl⟩
    · rintro ⟨p,⟨hp,hn⟩,rfl⟩
      refine ⟨⟨p,hp,rfl⟩,?_⟩
      rintro ⟨q,hq,he⟩
      have hqp:=E.injOn (hSD hq) (hS hp) he
      exact hn (hqp ▸ hq)
  exact ⟨hO,hc,hf,hc ▸ hC⟩
lemma Zpn {D Ω G:Set Base}
    (hD:IsOpen D) (hK:IsCompact (closure D))
    (hΩ:IsOpen Ω) (hDΩ:closure D ⊆ Ω)
    (hG:IsOpen G) (hDG:frontier D ⊆ G):
    ∃ V:Set Base,IsOpen V∧IsCompact (closure V)∧closure D ⊆ V∧
      closure V ⊆ Ω∧closure V \ D ⊆ G:=by
  have hcover:closure D ⊆ Ω ∩ (D ∪ G):=by
    intro p hp
    refine ⟨hDΩ hp,?_⟩
    by_cases hi:p∈ D
    · exact Or.inl hi
    · exact Or.inr (hDG ⟨hp,by simpa only [hD.interior_eq] using hi⟩)
  obtain ⟨V,hV,hKV,hVG⟩:=hK.exists_isOpen_closure_subset
    ((hΩ.inter (hD.union hG)).mem_nhdsSet.mpr hcover)
  obtain ⟨B,hB,hKB,hBc⟩:=exists_isOpen_superset_and_isCompact_closure hK
  let W:=V ∩ B
  have hWV:closure W ⊆ closure V:=closure_mono inter_subset_left
  have hWB:closure W ⊆ closure B:=closure_mono inter_subset_right
  refine ⟨W,hV.inter hB,hBc.of_isClosed_subset isClosed_closure hWB,
    fun p hp=>⟨hKV hp,hKB hp⟩,fun p hp=>(hVG (hWV hp)).1,?_⟩
  intro p hp
  exact (hVG (hWV hp.1)).2.resolve_left hp.2
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
open zbh SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace zct
variable {F:M→ Space} (n:zct F)
omit [IsManifold pM ∞ M] in
lemma ZMf (hF:ContMDiff pM sM ∞ F)
    {u:Base→ M} {x:Base} (hu:ContMDiffAt 𝓘(ℝ,Base) pM ∞ u x) (v:Base):
    zaa v (sC ∘ F ∘ u) x ⬝ᵥ sC (n.vector (u x))=0:=by
  have hF':ContMDiff pM 𝓘(ℝ,NF.Vec) ∞ (sC ∘ F):=
    sC.contDiff.contMDiff.comp hF
  change fderiv ℝ ((sC ∘ F) ∘ u) x v ⬝ᵥ _=0
  rw [← mfderiv_eq_fderiv,mfderiv_comp x (hF'.mdifferentiable (by simp)).mdifferentiableAt
    (hu.mdifferentiableAt (by simp))]
  rw [mfderiv_comp (u x)
    ((sC.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,
    mfderiv_eq_fderiv,sC.fderiv]
  let vx:TangentSpace 𝓘(ℝ,Base) x:=v
  let w:TangentSpace pM (u x):=mfderiv 𝓘(ℝ,Base) pM u x vx
  change sC (mfderiv pM sM F (u x) w) ⬝ᵥ
    sC (n.vector (u x))=0
  exact (zeQ _ _).trans (n.normal _ w)
public def inPhase (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base):
    Base→ NF.Vec:=sC ∘ n.vector ∘ (zas q e).symm
lemma zYu (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm):
    ContDiffOn ℝ ∞ (n.inPhase q e) (zas q e).target:=
  (sC.contDiff.contMDiff.comp n.smooth |>.comp_contMDiffOn
    (zBJ q e hi)).contDiffOn
omit [IsManifold pM ∞ M] in
lemma ZAU (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (x:Base):n.inPhase q e x ⬝ᵥ n.inPhase q e x=1:=by
  change sC (n.vector _) ⬝ᵥ sC (n.vector _)=1
  rw [zeQ,real_inner_self_eq_norm_sq,n.unit]
  norm_num
lemma zYt (hF:ContMDiff pM sM ∞ F)
    (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {x:Base} (hx:x∈ (zas q e).target)
    (v:Base):zaa v (zqZ q e F) x ⬝ᵥ n.inPhase q e x=0:=by
  exact n.ZMf hF
    ((zBJ q e hi x hx).contMDiffAt
      ((zas q e).open_target.mem_nhds hx)) v
end zct
namespace FS.SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma XyY (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {x:Base} (hx:x∈ (zas (i:M) e).target)
    (hw:A.weight i ((zas (i:M) e).symm x)≠ 0) (v:Base):
    zaa v (A.zao i e.symm F) x ⬝ᵥ n.inPhase (i:M) e x=0:=by
  have he:=A.zxh i e F hx hw
  rw [zaa,he.fderiv_eq]
  exact n.zYt hF (i:M) e hi hx v
end FS.SmoothingAtlas
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma ZzA {D:Set M} (hD:IsOpen D)
    (hDs:closure D ⊆ (zas (c.index:M) c.phase).source)
    (hfront:c.carrier=frontier D)
    {F:M→ Space} (n:zct F)
    (hold: ∀ p∈ c.carrier,c.second F p≠ 0∧
      sC (n.vector p)≠ -normalize (c.second F p)):
    ∀ x∈ frontier ((zas (c.index:M) c.phase) '' D),
      zaf (B.zao c.index c.phase.symm F) dy dy x≠ 0∧
      normalize (zaf (B.zao c.index c.phase.symm F) dy dy x)≠
        -n.inPhase (c.index:M) c.phase x:=by
  let E:=zas (c.index:M) c.phase
  have hK:IsCompact (closure D):=isClosed_closure.isCompact
  have h:=zS2 E hD hK hDs
  intro x hx
  rw [h.2.2.1] at hx
  obtain ⟨p,hp,rfl⟩:=hx
  have hpc:p∈ c.carrier:=hfront.symm ▸ hp
  have hsec:c.second F p=zaf (B.zao c.index c.phase.symm F)
      dy dy (E p):=c.zu5 F hpc
  have hn:n.inPhase (c.index:M) c.phase (E p)=sC (n.vector p):=by
    change sC (n.vector (E.symm (E p)))=_
    rw [E.left_inv (hDs (frontier_subset_closure hp))]
  rw [← hsec,hn]
  refine ⟨(hold p hpc).1,?_⟩
  intro he
  apply (hold p hpc).2
  rw [he,neg_neg]
end zcb
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZJc (j:B.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set M} (hKs:K ⊆ (zas (j:M) e).source)
    (hactive: ∀ p∈ K,B.weight j p≠ 0) {r:ℝ}
    (hsmall: ∀ p∈ K,‖ccV (j:M) p-ccV (j:M) (j:M)‖ < r):
    ∃ Ω:Set Base,IsOpen Ω∧(zas (j:M) e) '' K ⊆ Ω∧
      Ω ⊆ (zas (j:M) e).target∧
      ∀ x∈ Ω,B.weight j ((zas (j:M) e).symm x)≠ 0∧
        ‖ccV (j:M) ((zas (j:M) e).symm x)-
          ccV (j:M) (j:M)‖ < r:=by
  let E:=zas (j:M) e
  let P:={p:M | B.weight j p≠ 0} ∩
    ((ccV (j:M)).source ∩ (ccV (j:M)) ⁻¹'
      Metric.ball (ccV (j:M) (j:M)) r)
  have hP:IsOpen P:=(isOpen_ne.preimage (B.weight_smooth j).continuous).inter
    ((ccV (j:M)).isOpen_inter_preimage Metric.isOpen_ball)
  let W:=E.source ∩ P
  have hW:IsOpen W:=E.open_source.inter hP
  let Ω:=E '' W
  refine ⟨Ω,E.isOpen_image_of_subset_source hW inter_subset_left,?_,?_,?_⟩
  · rintro x ⟨p,hp,rfl⟩
    refine ⟨p,⟨hKs hp,hactive p hp,?_,?_⟩,rfl⟩
    · have hs:p∈ (chart (j:M)).source:=(hKs hp).1
      simpa only [zcD,chart_source] using hs
    · simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hsmall p hp
  · rintro x ⟨p,hp,rfl⟩
    exact E.map_source hp.1
  · rintro x ⟨p,hp,rfl⟩
    rw [E.left_inv hp.1]
    exact ⟨hp.2.1,by simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hp.2.2.2⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zIO (i:B.centers) {r r₀:ℝ} (hr:0 < r)
    (hsmall:r^2 < r₀^2)
    (hpos: ∀ p,0 < B.weight i p↔p∈ zcf (i:M) r₀)
    (hreg:zbU (i:M) r ⊆ (ccV (i:M)).target)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hcover: ∀ x∈ zbU (i:M) r,zac.symm x∈ e.source):
    zcb B where
  index:=i
  phase:=e
  smooth:=he
  inverse_smooth:=hi
  carrier:=zcL (i:M) r
  compact:=zIL (i:M) hr hreg
  source:=by
    intro p hp
    refine ⟨?_,?_⟩
    · change p∈ (chart (i:M)).source
      rw [chart_source]
      simpa only [zcD] using hp.1
    · have hx:=hcover (ccV (i:M) p) hp.2.le
      change zac.symm (zac (chart (i:M) p))∈ e.source at hx
      change chart (i:M) p∈ e.source
      simpa only [zac.symm_apply_apply] using hx
  active:=by
    intro p hp
    apply ne_of_gt ((hpos p).mpr ?_)
    exact ⟨hp.1,hp.2.trans_lt hsmall⟩
omit [CompactSpace M] in
@[simp] lemma Xdb (i:B.centers) {r r₀:ℝ} (hr:0 < r)
    (hsmall:r^2 < r₀^2)
    (hpos: ∀ p,0 < B.weight i p↔p∈ zcf (i:M) r₀)
    (hreg:zbU (i:M) r ⊆ (ccV (i:M)).target)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hcover: ∀ x∈ zbU (i:M) r,zac.symm x∈ e.source):
    (B.zIO i hr hsmall hpos hreg e he hi hcover).carrier=
      zcL (i:M) r:=rfl
omit [CompactSpace M] in
lemma zSu [T2Space M]
    (i:B.centers) {r:ℝ} (hr:0 < r)
    (hreg:zbU (i:M) r ⊆ (ccV (i:M)).target)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hcover: ∀ x∈ zbU (i:M) r,zac.symm x∈ e.source):
    closure (zcf (i:M) r) ⊆ (zas (i:M) e).source:=by
  rw [zyN (i:M) hr hreg]
  intro p hp
  obtain ⟨hs,hx⟩:=(zpP (i:M) hreg p).mp hp
  refine ⟨?_,?_⟩
  · change p∈ (chart (i:M)).source
    rw [chart_source]
    simpa only [zcD] using hs
  · have h:=hcover (ccV (i:M) p) hx
    change zac.symm (zac (chart (i:M) p))∈ e.source at h
    change chart (i:M) p∈ e.source
    simpa only [zac.symm_apply_apply] using h
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zQo (i:A.centers) (F:M→ Space) {p:M}
    (hp:p∈ tsupport (A.weight i))
    (ho:A.outer i=ᶠ[𝓝 p] (fun _=>(1:ℝ))):
    A.zay i F=ᶠ[𝓝 (chart (i:M) p)] F ∘ (chart (i:M)).symm:=by
  have hps:=A.weight_support i hp
  have hpt:=(chart (i:M)).map_source hps
  have ht:Tendsto (chart (i:M)).symm (𝓝 (chart (i:M) p)) (𝓝 p):=by
    have hc:=((chart (i:M)).continuousOn_symm _ hpt).continuousAt
      ((chart (i:M)).open_target.mem_nhds hpt)
    simpa only [(chart (i:M)).left_inv hps] using hc.tendsto
  filter_upwards [(chart (i:M)).open_target.mem_nhds hpt,ho.comp_tendsto ht] with y hy he
  change localize (i:M) (A.outer i) F y=_
  rw [localize,indicator_of_mem hy]
  simp only [Function.comp_apply] at he ⊢
  rw [he,one_pow,one_smul]
lemma XqU (i:A.centers) (F:M→ Space) {p:M}
    (hp:p∈ tsupport (A.weight i))
    (ho:A.outer i=ᶠ[𝓝 p] (fun _=>(1:ℝ))):
    localize (i:M) (A.weight i) F=ᶠ[𝓝 (chart (i:M) p)]
      (fun y=>(A.zbk i y)^2 • A.zay i F y):=by
  have hr:=A.zQo i F hp ho
  filter_upwards [(chart (i:M)).open_target.mem_nhds
    ((chart (i:M)).map_source (A.weight_support i hp)),hr] with y hy he
  simp only [localize,zbk,indicator_of_mem hy]
  rw [he]
  rfl
lemma XIC (i:A.centers) (F:M→ Space) {p:M}
    (hp:p∈ tsupport (A.weight i))
    (ho:A.outer i=ᶠ[𝓝 p] (fun _=>(1:ℝ))):
    A.zay i (zcR.zdr ∘ F)=ᶠ[𝓝 (chart (i:M) p)]
      zcR.zdr ∘ A.zay i F:=by
  have h₁:=A.zQo i (zcR.zdr ∘ F) hp ho
  have h₂:=A.zQo i F hp ho
  filter_upwards [h₁,h₂] with y h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂ ⊢
  rw [h₁,h₂]
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP zae
local instance Xsz:NormedAddCommGroup TF:=inferInstance
local instance XsA:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xsx: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xsy: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XsB (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XsC (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZUy (g:SmoothMetric M) (i:A.centers)
    {p:M} (hp:p∈ (chart (i:M)).source) (ho:A.outer i p=1):
    A.zaw i g.inner (ccV (i:M) p)=
      zbP g (i:M) (ccV (i:M) p):=by
  change A.zbw i g.inner
    (pI.symm (pI (chart (i:M) p)))=_
  rw [LinearIsometryEquiv.symm_apply_apply]
  have hread:A.zbw i g.inner (chart (i:M) p)=
      zdx (A.zdm A.zap i g.inner p):=by
    change zdx (localize (i:M) (A.outer i)
      (A.zdm A.zap i g.inner) (chart (i:M) p))=_
    rw [zsh _ _ _ hp,ho]
    simp only [one_pow,one_smul]
  rw [hread]
  ext k
  rw [zK3,A.Zhs g i hp]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases k <;> simp [evaluate,zbV,zbW,SM.dx,SM.dy]
lemma Zhz (g:SmoothMetric M) (i:A.centers)
    {p:M} (hp:p∈ (chart (i:M)).source)
    (ho:A.outer i=ᶠ[𝓝 p] (fun _=>(1:ℝ))):
    A.zaw i g.inner=ᶠ[𝓝 (ccV (i:M) p)] zbP g (i:M):=by
  let e:=ccV (i:M)
  have hps:p∈ e.source:=by simpa only [e,zcD,chart_source] using hp
  have hpt:=e.map_source hps
  have ht:Tendsto e.symm (𝓝 (e p)) (𝓝 p):=by
    have hc:=(e.continuousOn_symm _ hpt).continuousAt (e.open_target.mem_nhds hpt)
    simpa only [e.left_inv hps] using hc.tendsto
  filter_upwards [e.open_target.mem_nhds hpt,ho.comp_tendsto ht] with y hy hoy
  have hq:e.symm y∈ (chart (i:M)).source:=by
    simpa only [e,zcD,chart_source] using e.map_target hy
  have he:=A.ZUy g i hq hoy
  change A.zaw i g.inner (e (e.symm y))=zbP g (i:M) (e (e.symm y)) at he
  simpa only [e.right_inv hy] using he
lemma ZUw (g:SmoothMetric M) (i:A.centers)
    {p:M} (hp:p∈ (chart (i:M)).source)
    (ho:A.outer i=ᶠ[𝓝 p] (fun _=>(1:ℝ))):
    (A.zaw i g.inner (ccV (i:M) p),
      fderiv ℝ (A.zaw i g.inner) (ccV (i:M) p))=
    (zbP g (i:M) (ccV (i:M) p),
      fderiv ℝ (zbP g (i:M)) (ccV (i:M) p)):=by
  have he:=A.Zhz g i hp ho
  exact Prod.ext he.eq_of_nhds he.fderiv_eq
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff Topology
namespace SR.JP
public def zg7 (e:OpenPartialHomeomorph Base Base):
    OpenPartialHomeomorph SM.Base SM.Base:=
  (pI.symm.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph
    pI.toHomeomorph
lemma Zd8 (e:OpenPartialHomeomorph Base Base) (x:SM.Base):
    zg7 e x=pI (e (pI.symm x)):=rfl
lemma zGi (e:OpenPartialHomeomorph Base Base) (x:SM.Base):
    (zg7 e).symm x=pI (e.symm (pI.symm x)):=rfl
lemma XBH (e:OpenPartialHomeomorph Base Base):
    (zg7 e).source=pI.symm ⁻¹' e.source:=rfl
lemma XBI (e:OpenPartialHomeomorph Base Base):
    (zg7 e).target=pI.symm ⁻¹' e.target:=rfl
lemma zBj (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e):
    ContDiff ℝ ∞ (zg7 e):=
  pI.contDiff.comp (he.comp pI.symm.contDiff)
lemma zxw (e:OpenPartialHomeomorph Base Base) (hi:ContDiff ℝ ∞ e.symm):
    ContDiff ℝ ∞ (zg7 e).symm:=
  pI.contDiff.comp (hi.comp pI.symm.contDiff)
end SR.JP
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.RM
open SM NF zai
lemma ZBm {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (i:Fin 3):
    zgq (zcB F p,fderiv ℝ (zcB F) p) i=
      let X:=zaa dx F p
      let Y:=zaa dy F p
      let C:=(![zaa dx (zaa dx F) p,
        zaa dx (zaa dy F) p,zaa dy (zaa dy F) p]:Fin 3→ RVec 4) i
      (((Y ⬝ᵥ Y)*(X ⬝ᵥ C)-(X ⬝ᵥ Y)*(Y ⬝ᵥ C))/gramDet X Y,
       ((X ⬝ᵥ X)*(Y ⬝ᵥ C)-(X ⬝ᵥ Y)*(X ⬝ᵥ C))/gramDet X Y):=by
  have hcomm:=zqK hF p dy dx
  fin_cases i <;>
    simp only [zgq,zj1,Matrix.cons_val_zero',Matrix.cons_val_succ']
  all_goals
    simp only [zYz hF]
    simp only [zcB,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    simp only [zBe hF,hcomm]
    simp only [zaq,NF.gramDet,dotProduct_comm]
    congr 1 <;> congr 1 <;> ring
lemma Zfr {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base):
    let Gamma:=zgq (zcB F p,fderiv ℝ (zcB F) p)
    zaa v (zaa w F) p=
      fderiv ℝ F p (zjN Gamma v w) + zaf F v w p:=by
  dsimp only
  have hb (i:Fin 3):
      (![zaa dx (zaa dx F) p,zaa dx (zaa dy F) p,
        zaa dy (zaa dy F) p]:Fin 3→ RVec 4) i=
      fderiv ℝ F p
        (zgq (zcB F p,fderiv ℝ (zcB F) p) i) +
      zak F p i:=by
    rw [ZBm hF p i]
    change _=zaa _ F p + _
    conv_rhs=>lhs; rw [zh1]
    fin_cases i <;> simp only [zak,Matrix.cons_val_zero',Matrix.cons_val_succ',
      zaf,zaQ] <;> abel
  have h0:=hb 0
  have h1:=hb 1
  have h2:=hb 2
  change zaa dx (zaa dx F) p=_ at h0
  change zaa dx (zaa dy F) p=_ at h1
  change zaa dy (zaa dy F) p=_ at h2
  rw [zON hF,h0,h1,h2,zjN,map_add,map_add,
    map_smul,map_smul,map_smul,zoi hF]
  simp only [zak]
  module
lemma ZP2 {phi:Base→ ℝ} {f:Base→ Base}
    (hphi:ContDiff ℝ ∞ phi) (hf:ContDiff ℝ ∞ f) (v w p:Base):
    zaa v (zaa w (phi ∘ f)) p=
      zaa (fderiv ℝ f p v) (zaa (fderiv ℝ f p w) phi) (f p) +
      fderiv ℝ phi (f p) (zaa v (zaa w f) p):=by
  have hDF:ContDiff ℝ ∞ (fderiv ℝ phi):=hphi.fderiv_right (m:= ∞) (by simp)
  have hD1:=((hDF.differentiable (by simp)) (f p)).hasFDerivAt.comp p
    ((hf.differentiable (by simp)) p).hasFDerivAt
  have hD2:=(((hf.fderiv_right (m:= ∞) (by simp)).clm_apply
      (show ContDiff ℝ ∞ (fun _:Base=>w) from contDiff_const)).differentiable
    (by simp) p).hasFDerivAt
  have hp:=hD1.clm_apply hD2
  have he:(fun q=>(fderiv ℝ phi ∘ f) q (zaa w f q))=zaa w (phi ∘ f):=by
    funext q
    simp only [zaa,fderiv_comp q (hphi.differentiable (by simp) _) (hf.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply,Function.comp_apply]
  change HasFDerivAt (fun q=>(fderiv ℝ phi ∘ f) q (zaa w f q)) _ p at hp
  rw [he] at hp
  have heval:=congrArg (fun L=>L v) hp.fderiv
  have hsecond:=(((hDF.differentiable (by simp)) (f p)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (fderiv ℝ f p w) (f p))).fderiv
  change fderiv ℝ (fun q=>fderiv ℝ phi q (fderiv ℝ f p w)) (f p)=_ at hsecond
  change fderiv ℝ (zaa (fderiv ℝ f p w) phi) (f p)=_ at hsecond
  change fderiv ℝ (zaa w (phi ∘ f)) p v=
    fderiv ℝ (zaa (fderiv ℝ f p w) phi) (f p) (fderiv ℝ f p v) +
    fderiv ℝ phi (f p) (fderiv ℝ (fun x=>fderiv ℝ f x w) p v)
  rw [hsecond]
  simpa only [zaa,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add,add_zero,Function.comp_apply,add_comm] using heval
lemma ZI0 {F:RField 4} {f:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hf:ContDiff ℝ ∞ f) (p:Base)
    (hImm:Function.Injective (fderiv ℝ F (f p)))
    (hdet:zbJ (fderiv ℝ f p)≠ 0):
    let oldGamma:=zgq (zcB F (f p),
      fderiv ℝ (zcB F) (f p))
    let newGamma:=zgq (zcB (F ∘ f) p,
      fderiv ℝ (zcB (F ∘ f)) p) 2
    fderiv ℝ f p newGamma=zaa dy (zaa dy f) p +
      zjN oldGamma (fderiv ℝ f p dy) (fderiv ℝ f p dy):=by
  dsimp only
  apply hImm
  have hD:=zfX _ hImm
  have hs:=Zft hF hf dy dy p
  rw [Zfr hF] at hs
  have hn:=Zfr (hF.comp hf) p dy dy
  simp only [zjN,dy,zero_mul,one_mul,mul_zero,add_zero,zero_add,
    zero_smul,one_smul] at hn
  change zaa dy (zaa dy (F ∘ f)) p=
    fderiv ℝ (F ∘ f) p
      (zgq (zcB (F ∘ f) p,
        fderiv ℝ (zcB (F ∘ f)) p) 2) +
      zaf (F ∘ f) dy dy p at hn
  rw [zsO hF hf dy dy p hD hdet] at hn
  have he:=hn.symm.trans hs
  rw [fderiv_comp p (hF.differentiable (by simp) _) (hf.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply] at he
  rw [map_add]
  apply add_right_cancel (b:=zaf F (fderiv ℝ f p dy) (fderiv ℝ f p dy) (f p))
  exact he.trans (by abel)
lemma zFy {F:RField 4} {phi:Base→ ℝ} {f:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hphi:ContDiff ℝ ∞ phi) (hf:ContDiff ℝ ∞ f)
    (p:Base) (hphase:phi ∘ f=ᶠ[𝓝 p] Prod.fst)
    (hImm:Function.Injective (fderiv ℝ F (f p)))
    (hdet:zbJ (fderiv ℝ f p)≠ 0):
    zcp (zcB (F ∘ f)) Prod.fst p dy dy=
      zcp (zcB F) phi (f p)
        (fderiv ℝ f p dy) (fderiv ℝ f p dy):=by
  let a:=fderiv ℝ f p dy
  let oldGamma:=zgq (zcB F (f p),
      fderiv ℝ (zcB F) (f p))
  let newGamma:=zgq (zcB (F ∘ f) p,
      fderiv ℝ (zcB (F ∘ f)) p) 2
  have hd:(fderiv ℝ phi (f p)).comp (fderiv ℝ f p)=ContinuousLinearMap.fst ℝ ℝ ℝ:=by
    rw [← fderiv_comp p (hphi.differentiable (by simp) _) (hf.differentiable (by simp) _),
      hphase.fderiv_eq,fderiv_fst]
  have hs:zaa dy (zaa dy (phi ∘ f)) p=0:=by
    have he:zaa dy (phi ∘ f)=ᶠ[𝓝 p] zaa dy Prod.fst:=by
      filter_upwards [hphase.eventuallyEq_nhds] with x hx
      exact congrArg (fun L:Base→L[ℝ] ℝ=>L dy) hx.fderiv_eq
    rw [zaa,he.fderiv_eq]
    change zaa dy (zaa dy Prod.fst) p=0
    have he:zaa dy (Prod.fst:Base→ ℝ)=fun _=>0:=by
      funext q
      simp [zaa,fderiv_fst,dy]
    rw [he]
    simp [zaa]
  rw [ZP2 hphi hf] at hs
  have hc:=ZI0 hF hf p hImm hdet
  change fderiv ℝ f p newGamma=_ + zjN oldGamma a a at hc
  have hp:=congrArg (fderiv ℝ phi (f p)) hc
  rw [map_add] at hp
  have hn:fderiv ℝ phi (f p) (fderiv ℝ f p newGamma)=newGamma.1:=by
    change ((fderiv ℝ phi (f p)).comp (fderiv ℝ f p)) newGamma=_
    rw [hd]
    rfl
  rw [hn] at hp
  rw [zJR,zcp,
    zuJ]
  change -newGamma.1=zaa a (zaa a phi) (f p) -
    fderiv ℝ phi (f p) (zjN oldGamma a a)
  change zaa a (zaa a phi) (f p) + _=0 at hs
  linarith
lemma XtA {F:RField 4} {phi:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hphi:ContDiff ℝ ∞ phi)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=phi x)
    (hImm: ∀ x∈ e.source,Function.Injective (fderiv ℝ F x))
    (hHess: ∀ x∈ e.source,∀ v:Base,v≠ 0→
      0 < zcp (zcB F) phi x v v)
    {p:Base} (hp:p∈ e.target):
    ∃ mu nu:ℝ,mu < 0∧zaa dy (zaa dy (F ∘ e.symm)) p=
      mu • zaa dx (F ∘ e.symm) p + nu • zaa dy (F ∘ e.symm) p +
        zaf (F ∘ e.symm) dy dy p:=by
  have hcomp:phi ∘ e.symm=ᶠ[𝓝 p] Prod.fst:=by
    filter_upwards [e.open_target.mem_nhds hp] with x hx
    change phi (e.symm x)=x.1
    rw [← hphase,e.right_inv hx]
  have hdet:zbJ (fderiv ℝ e.symm p)≠ 0:=
    zkz e.open_target e.open_source
      hi.contDiffOn he.contDiffOn (fun _ hx=>e.map_target hx) (fun x hx=>e.right_inv hx) hp
  apply ZFy (hF.comp hi) p
  rw [zFy hF hphi hi p hcomp (hImm _ (e.map_target hp)) hdet]
  apply hHess _ (e.map_target hp)
  intro hz
  have hzero:=zsd e he hi hp
    (hz.trans (map_zero (fderiv ℝ e.symm p)).symm)
  have hy:(dy:Base)≠ 0:=by simp [dy]
  exact hy hzero
end SR.RM
end
section
open Set Manifold
open scoped ContDiff
namespace SR.FS
open RM zbh za2
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zja (i:A.centers) (F:M→ Space):RField 4:=
  A.zaj i F ∘ zac.symm
lemma zGc (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    ContDiff ℝ ∞ (A.zja i F):=
  (A.za3 i hF).comp zac.symm.contDiff
lemma ZNl (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (z:ℝ) (p:JP.Base):
    zc0 (SV.Loop.zdO (A.zay i F) z p)=
      zaO (A.zja i F) z (zac p):=by
  have he:(fun q=>zaE.toEuclidean (A.zja i F (zac q)))=
      A.zay i F:=by
    funext q
    change sC.symm
      (A.zaj i F (zac.symm (zac q)))=A.zay i F q
    rw [zac.symm_apply_apply]
    exact sC.symm_apply_apply _
  simpa only [he] using zRJ (A.zGc i hF) z p
lemma XBE (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (z:ℝ) (p:JP.Base)
    (J:zrf) {ε:ℝ} (hε:0 < ε)
    (hclose:‖SV.Loop.zdO (A.zay i F) z p - J‖ <
      ε / (‖zc0‖ + 1)):
    ‖zaO (A.zja i F) z (zac p) - zc0 J‖ < ε:=by
  rw [← A.ZNl i hF z p,← map_sub]
  calc
    ‖zc0 _‖ ≤ ‖zc0‖ *
        ‖SV.Loop.zdO (A.zay i F) z p - J‖ :=
      zc0.le_opNorm _
    _ < (‖zc0‖ + 1) * (ε / (‖zc0‖ + 1)):=by
      have hn:=norm_nonneg zc0
      have hd:0 < ‖zc0‖ + 1:=by positivity
      have he:0 < ε / (‖zc0‖ + 1):=div_pos hε hd
      nlinarith [mul_le_mul_of_nonneg_left hclose.le hn]
    _=ε:=mul_div_cancel₀ ε (by positivity)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai zbh
lemma zUt {h k:Base→ zae.Tensor} {p:Base}
    (hh:h=ᶠ[𝓝 p] k) (phi:Base→ ℝ) (v w:Base):
    zcp h phi p v w=zcp k phi p v w:=by
  simp only [zcp,hh.eq_of_nhds,hh.fderiv_eq]
namespace FS.SmoothingAtlas
open JP
local instance Xvr:NormedAddCommGroup TF:=inferInstance
local instance Xvs:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xvp: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xvq: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xvt (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xvu (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable (A:SmoothingAtlas M)
lemma ZNj (i:A.centers) {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:M} (hp:A.weight i p≠ 0)
    (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    zcB (A.zja i F)=ᶠ[𝓝 (ccV (i:M) p)]
      zbP g (i:M):=by
  have hs:=A.weight_support i (subset_tsupport _ hp)
  have hw:A.zbk i (zac.symm (ccV (i:M) p))≠ 0:=by
    rw [show ccV (i:M) p=zac (chart (i:M) p) from rfl,
      zac.symm_apply_apply]
    rw [zbk,indicator_of_mem ((chart (i:M)).map_source hs),(chart (i:M)).left_inv hs]
    exact hp
  have hmetric:g.inner=zaA F:=by
    funext q; ext v w; exact (hF.2 q v w).symm
  have hc:Continuous (fun y:SM.Base=>A.zbk i (zac.symm y)):=
    (A.zjk i).continuous.comp zac.symm.continuous
  have hr:zcB (A.zja i F)=ᶠ[𝓝 (ccV (i:M) p)]
      A.zaw i g.inner:=by
    filter_upwards [(isOpen_ne.preimage hc).mem_nhds hw] with y hy
    have hh:=A.Zan i hF.1 hy
    rw [← hmetric] at hh
    change za7 (A.zaj i F ∘ pI.symm)
      (pI (zac.symm y))=_ at hh
    have hb:pI (zac.symm y)=y:=by
      change zac (zac.symm y)=y
      exact zac.apply_symm_apply y
    rw [hb] at hh
    exact hh
  exact hr.trans (A.Zhz g i hs ho)
lemma XvY (i:A.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {phi:SM.Base→ ℝ} (hphi:ContDiff ℝ ∞ phi)
    (hphase: ∀ x,(zg7 e x).1=phi x)
    {p:M} (hp:p∈ (zas (i:M) e).source) (hw:A.weight i p≠ 0)
    (hpositive: ∀ v:SM.Base,v≠ 0→
      0 < zcp (zbP g (i:M)) phi (ccV (i:M) p) v v):
    0 < zcp (zcB (A.zao i e.symm F))
      Prod.fst (zac (e (chart (i:M) p))) dy dy:=by
  let er:=zg7 e
  let x:=zac (e (chart (i:M) p))
  have hx:x∈ er.target:=by
    change zac.symm (zac (e (chart (i:M) p)))∈ e.target
    rw [zac.symm_apply_apply]
    exact e.map_source hp.2
  have hback:er.symm x=ccV (i:M) p:=by
    change zac (e.symm (zac.symm (zac (e (chart (i:M) p)))))=_
    rw [zac.symm_apply_apply]
    have hps:chart (i:M) p∈ e.source:=hp.2
    exact (congrArg zac (e.left_inv hps)).trans (show zac (chart (i:M) p)=ccV (i:M) p from rfl)
  have her:=zBj e he
  have hir:=zxw e hi
  have hcomp:phi ∘ er.symm=ᶠ[𝓝 x] Prod.fst:=by
    filter_upwards [er.open_target.mem_nhds hx] with y hy
    change phi (er.symm y)=y.1
    rw [← hphase,er.right_inv hy]
  have hdet:zbJ (fderiv ℝ er.symm x)≠ 0:=
    zkz er.open_target er.open_source hir.contDiffOn
      her.contDiffOn er.symm.mapsTo (fun y hy=>er.right_inv hy) hx
  have hg:=A.zAS hF.1 (IsSmoothIsometricImmersion.mfderiv_injective hF)
    houter i (subset_tsupport _ hw)
  have hI:Function.Injective (fderiv ℝ (A.zja i F) (er.symm x)):=by
    rw [hback]
    exact zmP _ hg
  have hH:=zFy (A.zGc i hF.1) hphi hir x hcomp hI hdet
  have hmap:A.zao i e.symm F=A.zja i F ∘ er.symm:=by
    funext y
    simp only [zao,zja,Function.comp_apply,er,zGi]
    have hb:(pI:JP.Base→ SM.Base)=zac:=rfl
    have hbs:(pI.symm:SM.Base→ JP.Base)=zac.symm:=rfl
    rw [hb,hbs,zac.symm_apply_apply]
  rw [hmap,hH,hback,
    zUt (A.ZNj i hF hw (houter i p (subset_tsupport _ hw)))]
  apply hpositive
  have hI':=zsd er her hir hx
  intro hz
  have hh:(dy:SM.Base)=0:=hI' (hz.trans (map_zero _).symm)
  exact (show (dy:SM.Base)≠ 0 by simp [dy]) hh
end FS.SmoothingAtlas
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zJP {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) (q:M) {x:Base}
    (hx:x∈ zeA q) (v w:Base):
    zaq (zaG F q) v w x=zae.evaluate (zbP g q x) v w:=by
  have hi:=((zrJ q) x hx).contMDiffAt
    ((zhJ q).mem_nhds hx)
  have hm:=(hF.1 (zdn q x)).mdifferentiableAt (by simp)
  have hic:=hi.mdifferentiableAt (by simp)
  have hd:=mfderiv_comp x hm hic
  rw [mfderiv_eq_fderiv] at hd
  have hs:DifferentiableAt ℝ (F ∘ zdn q) x:=(hm.comp x hic).differentiableAt
  have he:fderiv ℝ (zaG F q) x=sC.toContinuousLinearMap.comp
      ((mfderiv pM sM F (zdn q x)).comp
        (mfderiv 𝓘(ℝ,Base) pM (zdn q) x)):=by
    change fderiv ℝ (sC ∘ (F ∘ zdn q)) x=_
    rw [fderiv_comp x sC.differentiableAt hs,sC.fderiv,hd]
    rfl
  rw [zwe]
  change fderiv ℝ (zaG F q) x v ⬝ᵥ fderiv ℝ (zaG F q) x w=_
  rw [he]
  let vv:TangentSpace 𝓘(ℝ,Base) x:=v
  let ww:TangentSpace 𝓘(ℝ,Base) x:=w
  let dv:TangentSpace pM (zdn q x):=
    mfderiv 𝓘(ℝ,Base) pM (zdn q) x vv
  let dw:TangentSpace pM (zdn q x):=
    mfderiv 𝓘(ℝ,Base) pM (zdn q) x ww
  change sC (mfderiv pM sM F (zdn q x) dv) ⬝ᵥ
    sC (mfderiv pM sM F (zdn q x) dw)=g.inner _ dv dw
  exact (zeQ _ _).trans (hF.2 _ dv dw)
lemma ZrH {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) (q:M) {x:Base}
    (hx:x∈ zeA q):
    zcB (zaG F q) x=zbP g q x:=by
  ext k
  fin_cases k
  · change zaq (zaG F q) dx dx x=zbP g q x 0
    simpa [zae.evaluate,dx,dy] using zJP hF q hx dx dx
  · change zaq (zaG F q) dx dy x=zbP g q x 1
    simpa [zae.evaluate,dx,dy] using zJP hF q hx dx dy
  · change zaq (zaG F q) dy dy x=zbP g q x 2
    simpa [zae.evaluate,dx,dy] using zJP hF q hx dy dy
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zNj (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:SM.Base} (hx:x∈ (zas (i:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1)):
    A.zao i e.symm F=ᶠ[𝓝 x] zqZ (i:M) e F:=by
  have hh:=ho.comp_tendsto ((zas (i:M) e).continuousAt_symm hx)
  filter_upwards [(zas (i:M) e).open_target.mem_nhds hx,hh] with y hy hoy
  have hyt:e.symm (zac.symm y)∈ (chart (i:M)).target:=hy.2
  change sC (A.zay i F (e.symm (zac.symm y)))=
    sC (F ((chart (i:M)).symm (e.symm (zac.symm y))))
  change A.outer i ((chart (i:M)).symm (e.symm (zac.symm y)))=1 at hoy
  simp only [zay,localize,indicator_of_mem hyt,hoy,one_pow,one_smul]
lemma ZdW (i:A.centers) (F:M→ Space) {p:M}
    (hp:p∈ (chart (i:M)).source) (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    A.zja i F=ᶠ[𝓝 (ccV (i:M) p)] zaG F (i:M):=by
  let e:OpenPartialHomeomorph JP.Base JP.Base:= .refl _
  have hx:ccV (i:M) p∈ (zas (i:M) e).target:=by
    change (zac.symm (ccV (i:M) p)∈ Set.univ)∧
      e.symm (zac.symm (ccV (i:M) p))∈ (chart (i:M)).target
    refine ⟨mem_univ _,?_⟩
    rw [show ccV (i:M) p=zac (chart (i:M) p) from rfl,
      zac.symm_apply_apply]
    exact (chart (i:M)).map_source hp
  have hback:(zas (i:M) e).symm (ccV (i:M) p)=p:=by
    change (chart (i:M)).symm (zac.symm (ccV (i:M) p))=p
    rw [show ccV (i:M) p=zac (chart (i:M) p) from rfl,
      zac.symm_apply_apply,(chart (i:M)).left_inv hp]
  have hh:=A.zNj i e F hx (by rwa [hback])
  exact hh
lemma ZNk (i:A.centers) {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:M}
    (hp:p∈ (chart (i:M)).source) (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    zcB (A.zja i F)=ᶠ[𝓝 (ccV (i:M) p)]
      zbP g (i:M):=by
  have hg:=A.ZdW i F hp ho
  have hpc:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using hp
  have hpt:ccV (i:M) p∈ zeA (i:M):=by
    rw [← zjr]
    exact (ccV (i:M)).map_source hpc
  filter_upwards [hg.eventuallyEq_nhds,(zhJ (i:M)).mem_nhds hpt] with y hy hyt
  rw [← ZrH hF (i:M) hyt]
  simp only [zcB,zaq,zaa,hy.fderiv_eq]
lemma ZdX (i:A.centers) {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:M}
    (hp:p∈ (chart (i:M)).source) (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    Function.Injective (fderiv ℝ (A.zja i F) (ccV (i:M) p)):=by
  rw [(A.ZdW i F hp ho).fderiv_eq]
  apply ztL hF.1 (IsSmoothIsometricImmersion.mfderiv_injective hF)
  rw [← zjr]
  apply (ccV (i:M)).map_source
  simpa only [zcD,chart_source] using hp
lemma Zc9 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {x:SM.Base}
    (hx:x∈ (zas (i:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1))
    (v:SM.Base):
    zaa v (A.zao i e.symm F) x ⬝ᵥ n.inPhase (i:M) e x=0:=by
  rw [zaa,(A.zNj i e F hx ho).fderiv_eq]
  exact n.zYt hF (i:M) e hi hx v
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS.SmoothingAtlas
open JP zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable (A:SmoothingAtlas M)
lemma ZI9 (i:A.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {phi:SM.Base→ ℝ} (hphi:ContDiff ℝ ∞ phi)
    (hphase: ∀ x,(zg7 e x).1=phi x)
    {p:M} (hp:p∈ (zas (i:M) e).source) (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hpositive: ∀ v:SM.Base,v≠ 0→
      0 < zcp (zbP g (i:M)) phi (ccV (i:M) p) v v):
    0 < zcp (zcB (A.zao i e.symm F))
      Prod.fst (zac (e (chart (i:M) p))) dy dy:=by
  let er:=zg7 e
  let x:=zac (e (chart (i:M) p))
  have hx:x∈ er.target:=by
    change zac.symm (zac (e (chart (i:M) p)))∈ e.target
    rw [zac.symm_apply_apply]
    exact e.map_source hp.2
  have hback:er.symm x=ccV (i:M) p:=by
    change zac (e.symm (zac.symm (zac (e (chart (i:M) p)))))=_
    rw [zac.symm_apply_apply]
    have hps:chart (i:M) p∈ e.source:=hp.2
    exact (congrArg zac (e.left_inv hps)).trans (show zac (chart (i:M) p)=ccV (i:M) p from rfl)
  have her:=zBj e he
  have hir:=zxw e hi
  have hcomp:phi ∘ er.symm=ᶠ[𝓝 x] Prod.fst:=by
    filter_upwards [er.open_target.mem_nhds hx] with y hy
    change phi (er.symm y)=y.1
    rw [← hphase,er.right_inv hy]
  have hdet:zbJ (fderiv ℝ er.symm x)≠ 0:=
    zkz er.open_target er.open_source hir.contDiffOn
      her.contDiffOn er.symm.mapsTo (fun y hy=>er.right_inv hy) hx
  have hI:Function.Injective (fderiv ℝ (A.zja i F) (er.symm x)):=by
    rw [hback]
    exact A.ZdX i hF hp.1 ho
  have hH:=zFy (A.zGc i hF.1) hphi hir x hcomp hI hdet
  have hmap:A.zao i e.symm F=A.zja i F ∘ er.symm:=by
    funext y
    simp only [zao,zja,Function.comp_apply,er,zGi]
    have hb:(pI:JP.Base→ SM.Base)=zac:=rfl
    have hbs:(pI.symm:SM.Base→ JP.Base)=zac.symm:=rfl
    rw [hb,hbs,zac.symm_apply_apply]
  rw [hmap,hH,hback,
    zUt (A.ZNk i hF hp.1 ho)]
  apply hpositive
  have hI':=zsd er her hir hx
  intro hz
  have hh:(dy:SM.Base)=0:=hI' (hz.trans (map_zero _).symm)
  exact (show (dy:SM.Base)≠ 0 by simp [dy]) hh
end SR.FS.SmoothingAtlas
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZIM (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space):
    A.zao i e.symm F=A.zja i F ∘ (zg7 e).symm:=by
  funext y
  simp only [zao,zja,Function.comp_apply,zGi]
  have hb:(pI:JP.Base→ SM.Base)=zac:=rfl
  have hbs:(pI.symm:SM.Base→ JP.Base)=zac.symm:=rfl
  rw [hb,hbs,zac.symm_apply_apply]
lemma ZJa (i:A.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:M} (hp:p∈ (zas (i:M) e).source)
    (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    Function.Injective (fderiv ℝ (A.zao i e.symm F)
      (zas (i:M) e p)):=by
  let er:=zg7 e
  let x:=zas (i:M) e p
  have hx:x∈ er.target:=by
    change zac.symm (zac (e (chart (i:M) p)))∈ e.target
    rw [zac.symm_apply_apply]
    exact e.map_source hp.2
  have hback:er.symm x=ccV (i:M) p:=by
    change zac (e.symm (zac.symm (zac (e (chart (i:M) p)))))=_
    rw [zac.symm_apply_apply]
    have hps:chart (i:M) p∈ e.source:=hp.2
    exact (congrArg zac (e.left_inv hps)).trans rfl
  have hI:Function.Injective (fderiv ℝ (A.zja i F) (er.symm x)):=by
    rw [hback]
    exact A.ZdX i hF hp.1 ho
  rw [A.ZIM,fderiv_comp _
    ((A.zGc i hF.1).differentiable (by simp) _)
    ((zxw e hi).differentiable (by simp) _)]
  exact hI.comp (zsd er (zBj e he)
    (zxw e hi) hx)
omit [CompactSpace M] in
lemma ZJg (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {T Ω:Set SM.Base} (hΩ:IsOpen Ω)
    (hTΩ:T ⊆ Ω) (hΩe:Ω ⊆ (zas (i:M) e).target)
    (hT: ∀ x∈ T,A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1)):
    ∃ U:Set SM.Base,IsOpen U∧T ⊆ U∧U ⊆ Ω∧
      ∀ x∈ U,A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1):=by
  let P:={p:M | A.outer i=ᶠ[𝓝 p] (fun _=>1)}
  have hP:IsOpen P:=isOpen_setOfPred_eventually_nhds
  let E:=zas (i:M) e
  let U:=Ω ∩ (E.target ∩ E.symm ⁻¹' P)
  have hU:IsOpen U:=hΩ.inter (E.symm.isOpen_inter_preimage hP)
  exact ⟨U,hU,fun x hx=>⟨hTΩ hx,hΩe (hTΩ hx),hT x hx⟩,
    inter_subset_left,fun _ hx=>hx.2.2⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma Zcv (i:A.centers) (j:B.centers)
    (hc:(i:M)=(j:M))
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:Base} (hx:x∈ (zas (j:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (j:M) e).symm x)] (fun _=>1))
    (hw:B.weight j ((zas (j:M) e).symm x)≠ 0):
    A.zao i e.symm F=ᶠ[𝓝 x] B.zao j e.symm F:=by
  have hxA:x∈ (zas (i:M) e).target:=by rwa [hc]
  have hoA:A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1):=by rwa [hc]
  have hA:=A.zNj i e F hxA hoA
  have hB:=B.zxh j e F hx hw
  rw [hc] at hA
  exact hA.trans hB.symm
lemma ZJm (i:A.centers) (j:B.centers)
    (hc:(i:M)=(j:M))
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:Base} (hx:x∈ (zas (j:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (j:M) e).symm x)] (fun _=>1))
    (hw:B.weight j ((zas (j:M) e).symm x)≠ 0) (v w:Base):
    zaf (A.zao i e.symm F) v w x=
      zaf (B.zao j e.symm F) v w x:=
  (zjC (A.Zcv B i j hc e F hx ho hw) v w).eq_of_nhds
lemma XvW (i:A.centers) (j:B.centers)
    (hc:(i:M)=(j:M))
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:Base} (hx:x∈ (zas (j:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (j:M) e).symm x)] (fun _=>1))
    (hw:B.weight j ((zas (j:M) e).symm x)≠ 0) (v w:Base):
    zbs (A.zao i e.symm F) v w x
        (zcu (zaq (A.zao i e.symm F) dx dx)
          (zaq (A.zao i e.symm F) dx dy)
          (zaq (A.zao i e.symm F) dy dy) x)=
      zbs (B.zao j e.symm F) v w x
        (zcu (zaq (B.zao j e.symm F) dx dx)
          (zaq (B.zao j e.symm F) dx dy)
          (zaq (B.zao j e.symm F) dy dy) x):=
  zFj (A.Zcv B i j hc e F hx ho hw) v w
end SmoothingAtlas
end SR.FS
end
section
open Set Function Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma zWA (q:M) {K U:Set M}
    (hK:IsCompact K) (hqK:q∈ K) (hU:IsOpen U) (hKU:K ⊆ U)
    (hUs:U ⊆ (chart q).source):
    ∃ (A:SmoothingAtlas M) (i:A.centers),(i:M)=q∧
      (∀ p∈ K,0 < A.weight i p)∧tsupport (A.weight i) ⊆ U∧
      (∀ j p,0≤ A.weight j p)∧
      ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1):=by
  classical
  let V:M→ Set M:=fun p=>if p=q then U else (chart p).source \ {q}
  have hV: ∀ p,IsOpen (V p):=by
    intro p
    by_cases hp:p=q
    · simpa only [V,if_pos hp] using hU
    · simpa only [V,if_neg hp] using (chart p).open_source.sdiff isClosed_singleton
  have hpV: ∀ p,p∈ V p:=by
    intro p
    by_cases hp:p=q
    · subst p; simpa only [V,if_pos rfl] using hKU hqK
    · simp only [V,if_neg hp,mem_sdiff,mem_singleton_iff]
      exact ⟨by rw [chart_source]; exact mem_chart_source Plane p,hp⟩
  obtain ⟨t,ψ,hψ,hsupp,_,hnon,hpart⟩:=zwr
    (E:=Plane) V hV hpV
  have hψ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i):=by
    intro i
    simpa only [pM] using hψ i
  have hqt:q∈ t:=by
    by_contra hnot
    have hz (i:t):ψ i q=0:=by
      apply image_eq_zero_of_notMem_tsupport
      intro hh
      have hi:(i:M)≠ q:=fun he=>hnot (he ▸ i.2)
      have hm:=hsupp i hh
      simp only [V,if_neg hi,mem_sdiff,mem_singleton_iff] at hm
      exact hm.2 trivial
    have he:=hpart q
    simp only [hz,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at he
    norm_num at he
  let iq:t:=⟨q,hqt⟩
  obtain ⟨W,hW,hKW,hWU⟩:=hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨β,hβ,_,hβs,hβone⟩:=exists_contMDiff_support_eq_eq_one_iff
    (I:=pM) (n:=(⊤ :ℕ∞)) hW hK.isClosed hKW
  have hβU:tsupport β ⊆ U:=by
    change closure (support β) ⊆ U
    rw [hβs]
    exact hWU
  let f:t→ M→ ℝ:=fun i p=>ψ i p + if i=iq then (β p)^2 else 0
  have hf: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (f i):=by
    intro i
    by_cases hi:i=iq
    · have heq:f i=ψ i + fun p=>(β p)^2:=by
        funext p; simp only [f,if_pos hi,Pi.add_apply]
      rw [heq]
      exact (hψ i).add (hβ.pow 2)
    · simpa only [f,if_neg hi,add_zero] using hψ i
  have hfnon: ∀ i p,0≤ f i p:=by
    intro i p
    exact add_nonneg (hnon i p) (by split_ifs <;> positivity)
  have hfle: ∀ i p,ψ i p≤ f i p:=by
    intro i p
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  have hfcover (p:M): ∃ i,0 < f i p:=by
    by_contra hh
    have hz: ∀ i,ψ i p=0:=by
      intro i
      have hni: ¬ 0 < f i p:=fun h=>hh ⟨i,h⟩
      exact le_antisymm ((hfle i p).trans (le_of_not_gt hni)) (hnon i p)
    have hp:=hpart p
    simp only [hz,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hp
    norm_num at hp
  have hfV: ∀ i,tsupport (f i) ⊆ V i:=by
    intro i
    by_cases hi:i=iq
    · subst i
      have hs:tsupport (f iq) ⊆ tsupport (ψ iq) ∪ tsupport β:=by
        have heq:f iq=ψ iq + fun p=>(β p)^2:=by
          funext p; simp [f]
        rw [heq]
        exact (tsupport_add _ _).trans (union_subset_union_right _ (show tsupport (fun p=>(β p)^2) ⊆ tsupport β from by
          apply closure_mono
          intro p hp
          exact fun hz=>hp (by change (β p)^2=0; rw [hz,zero_pow (by decide:2≠ 0)])))
      apply hs.trans
      apply union_subset (hsupp iq)
      simpa only [V,show (iq:M)=q from rfl,if_pos rfl] using hβU
    · simpa only [f,if_neg hi,add_zero] using hsupp i
  obtain ⟨w,hw,hwnon,hwpos,hwsupp,hwsum⟩:=ZaZ f hf hfnon hfcover
  have hwV (i:t):tsupport (w i) ⊆ V i:=by rw [hwsupp]; exact hfV i
  have hwchart (i:t):tsupport (w i) ⊆ (chart (i:M)).source:=by
    intro p hp
    have hv:=hwV i hp
    by_cases hi:(i:M)=q
    · have hu:p∈ U:=by simpa only [V,if_pos hi] using hv
      simpa only [hi] using hUs hu
    · have hh:p∈ (chart (i:M)).source∧p ∉ ({q}:Set M):=by
        simpa only [V,if_neg hi,mem_sdiff] using hv
      exact hh.1
  have hout: ∀ i:t,∃ chi:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ chi∧tsupport chi ⊆ (chart (i:M)).source∧
      ∀ p∈ tsupport (w i),chi=ᶠ[𝓝 p] (fun _=>1):=by
    intro i
    have hc:IsCompact (tsupport (w i)):=(isClosed_tsupport _).isCompact
    obtain ⟨B,hB,hKB,hBc⟩:=hc.exists_isOpen_closure_subset
      ((chart (i:M)).open_source.mem_nhdsSet.mpr (hwchart i))
    obtain ⟨O,hO,hKO,hOc⟩:=hc.exists_isOpen_closure_subset (hB.mem_nhdsSet.mpr hKB)
    obtain ⟨chi,hchi,_,hchis,hchione⟩:=exists_contMDiff_support_eq_eq_one_iff
      (I:=pM) (n:=(⊤ :ℕ∞)) hB isClosed_closure hOc
    refine ⟨chi,hchi,?_,?_⟩
    · change closure (support chi) ⊆ _
      rw [hchis]
      exact hBc
    · intro p hp
      filter_upwards [hO.mem_nhds (hKO hp)] with y hy
      exact (hchione y).mp (subset_closure hy)
  choose chi hchi hchis hchione using hout
  let A:SmoothingAtlas M:=
    ⟨t,w,chi,hw,hwchart,hchi,hchis,fun i p hp=>(hchione i p hp).eq_of_nhds,hwsum⟩
  refine ⟨A,iq,rfl,?_,?_,hwnon,hchione⟩
  · intro p hp
    apply (hwpos iq p).mpr
    change 0 < ψ iq p + if iq=iq then (β p)^2 else 0
    rw [if_pos rfl,(hβone p).mp hp]
    linarith [hnon iq p]
  · simpa only [V,show (iq:M)=q from rfl,if_pos rfl] using hwV iq
end SR.FS
end
section
open Set Filter Function Manifold
open scoped ContDiff Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zu3 (i:A.centers) {K:Set M}
    (hK:IsCompact K) (hKs:K ⊆ (chart (i:M)).source)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1)):
    ∃ B:SmoothingAtlas M,∃ hcenters:B.centers=A.centers,
      (∀ j p,B.weight (hcenters.symm ▸ j) p=A.weight j p)∧
      (∀ j p,p∈ tsupport (B.weight j)→ B.outer j=ᶠ[𝓝 p] (fun _=>1))∧
      ∀ p∈ K,B.outer (hcenters.symm ▸ i)=ᶠ[𝓝 p] (fun _=>1):=by
  classical
  obtain ⟨W,hW,hKW,hWs⟩:=hK.exists_isOpen_closure_subset
    ((chart (i:M)).open_source.mem_nhdsSet.mpr hKs)
  obtain ⟨O,hO,hKO,hOW⟩:=hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨β,hβ,_,hβs,hβone⟩:=exists_contMDiff_support_eq_eq_one_iff
    (I:=pM) (n:=(⊤ :ℕ∞)) hW isClosed_closure hOW
  have hβsupport:tsupport β ⊆ (chart (i:M)).source:=by
    change closure (support β) ⊆ _
    rw [hβs]
    exact hWs
  have hβgerm: ∀ p∈ K,β=ᶠ[𝓝 p] (fun _=>1):=by
    intro p hp
    filter_upwards [hO.mem_nhds (hKO hp)] with y hy
    exact (hβone y).mp (subset_closure hy)
  let outer:A.centers→ M→ ℝ:=fun j=>
    if j=i then fun p=>A.outer j p + β p - A.outer j p * β p else A.outer j
  have hsmooth (j:A.centers):ContMDiff pM 𝓘(ℝ) ∞ (outer j):=by
    by_cases hj:j=i
    · have he:outer j=(A.outer j + β) - A.outer j * β:=by funext p; simp [outer,hj]
      rw [he]
      exact ((A.outer_smooth j).add hβ).sub ((A.outer_smooth j).mul hβ)
    · simpa only [outer,if_neg hj] using A.outer_smooth j
  have hsupp (j:A.centers):tsupport (outer j) ⊆ (chart (j:M)).source:=by
    by_cases hj:j=i
    · subst j
      apply subset_trans (b:=tsupport (A.outer i) ∪ tsupport β) ?_
        (union_subset (A.outer_support i) hβsupport)
      apply closure_minimal _ ((isClosed_tsupport (A.outer i)).union (isClosed_tsupport β))
      · intro p hp
        by_contra hh
        have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport (fun ho=>hh (Or.inl ho))
        have hb:β p=0:=image_eq_zero_of_notMem_tsupport (fun hb=>hh (Or.inr hb))
        apply hp
        simp [outer,ho,hb]
    · simpa only [outer,if_neg hj] using A.outer_support j
  have hgerm (j:A.centers) (p:M) (hp:p∈ tsupport (A.weight j)):
      outer j=ᶠ[𝓝 p] (fun _=>1):=by
    filter_upwards [houter j p hp] with x hx
    by_cases hj:j=i
    · subst j; simp [outer,hx]
    · simp [outer,hj,hx]
  let B:SmoothingAtlas M:=⟨A.centers,A.weight,outer,A.weight_smooth,A.weight_support,
    hsmooth,hsupp,fun j p hp=>(hgerm j p hp).eq_of_nhds,A.partition⟩
  refine ⟨B,rfl,fun _ _=>rfl,hgerm,?_⟩
  intro p hp
  filter_upwards [hβgerm p hp] with x hx
  change outer i x=1
  simp [outer,hx]
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma Zw5 (q:M) {K U P:Set M}
    (hK:IsCompact K) (hqK:q∈ K) (hU:IsOpen U) (hKU:K ⊆ U)
    (hUs:U ⊆ (chart q).source) (hP:IsCompact P) (hPs:P ⊆ (chart q).source):
    ∃ (A:SmoothingAtlas M) (i:A.centers),(i:M)=q∧
      (∀ p∈ K,0 < A.weight i p)∧tsupport (A.weight i) ⊆ U∧
      (∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))∧
      ∀ p∈ P,A.outer i=ᶠ[𝓝 p] (fun _=>1):=by
  obtain ⟨A,i,hiq,hpos,hsupp,_hnon,ho⟩:=zWA q hK hqK hU hKU hUs
  have hPs':P ⊆ (chart (i:M)).source:=by simpa only [hiq] using hPs
  obtain ⟨B,hcenters,hw,hout,hplateau⟩:=A.Zu3 i hP hPs' ho
  have hcast {s t:Finset M} (h:s=t) (j:s):
      ((h ▸ j:t):M)=(j:M):=by
    subst t
    rfl
  refine ⟨B,hcenters.symm ▸ i,(hcast hcenters.symm i).trans hiq,?_,?_,hout,hplateau⟩
  · intro p hp
    rw [hw]
    exact hpos p hp
  · have he:B.weight (hcenters.symm ▸ i)=A.weight i:=funext (hw i)
    rwa [he]
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma ZjX (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {K:Set M} (hK:IsCompact K) (hqK:q∈ K)
    (hKs:K ⊆ (zas q e).source)
    {V:Set Base} (hV:IsOpen V) (hVc:IsCompact (closure V))
    (hKV:(zas q e) '' K ⊆ V)
    (hVs:closure V ⊆ (zas q e).target):
    ∃ (A:SmoothingAtlas M) (i:A.centers)
      (f:OpenPartialHomeomorph JP.Base JP.Base),
      (i:M)=q∧(∀ x,f x=e x)∧(∀ x,f.symm x=e.symm x)∧
      ContDiff ℝ ∞ f∧ContDiff ℝ ∞ f.symm∧
      (∀ p∈ K,0 < A.weight i p)∧
      (∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))∧
      (A.zan i:Set JP.Base) ⊆ f.source∧
      MapsTo f f.source (zac ⁻¹' V)∧
      K ⊆ (zas (i:M) f).source∧
      ∀ x∈ closure V,A.outer i=ᶠ[𝓝 ((zas q e).symm x)] (fun _=>1):=by
  let E:=zas q e
  let U:=E.source ∩ E ⁻¹' V
  have hU:IsOpen U:=E.isOpen_inter_preimage hV
  have hKU:K ⊆ U:=fun p hp=>⟨hKs hp,hKV (mem_image_of_mem E hp)⟩
  let P:=E.symm '' closure V
  have hP:IsCompact P:=hVc.image_of_continuousOn (E.symm.continuousOn.mono hVs)
  have hPs:P ⊆ (chart q).source:=by
    rintro _ ⟨x,hx,rfl⟩
    exact (E.map_target (hVs hx)).1
  obtain ⟨A,i,hiq,hpos,hweight,ho,hplateau⟩:=Zw5 q
    hK hqK hU hKU (fun _ hp=>hp.1.1) hP hPs
  let W:=(fun x:JP.Base=>zac (e x)) ⁻¹' V
  have hW:IsOpen W:=hV.preimage (zac.continuous.comp he.continuous)
  let f:=e.restrOpen W hW
  have hsource:(A.zan i:Set JP.Base) ⊆ f.source:=by
    rintro x ⟨p,hp,rfl⟩
    have hpU:=hweight hp
    change chart (i:M) p∈ e.source ∩ W
    rw [hiq]
    exact ⟨hpU.1.2,hpU.2⟩
  refine ⟨A,i,f,hiq,(fun _=>rfl),(fun _=>rfl),he,hi,hpos,ho,hsource,?_,?_,?_⟩
  · intro x hx
    exact hx.2
  · intro p hp
    have hu:=hKU hp
    change p∈ (chart (i:M)).source∧chart (i:M) p∈ f.source
    rw [hiq]
    exact ⟨hu.1.1,hu.1.2,hu.2⟩
  · intro x hx
    exact hplateau _ ⟨x,hx,rfl⟩
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh JP SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLP (i:A.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {phi:SM.Base→ ℝ} (hphi:ContDiff ℝ ∞ phi)
    (hphase: ∀ x,(zg7 e x).1=phi x)
    {T Ω:Set SM.Base} (hΩ:IsOpen Ω) (hTΩ:T ⊆ Ω)
    (hΩe:Ω ⊆ (zas (i:M) e).target)
    (houter: ∀ x∈ T,A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1))
    (hconvex: ∀ x∈ Ω,∀ v:SM.Base,v≠ 0→
      0 < zcp (zbP g (i:M)) phi
        (ccV (i:M) ((zas (i:M) e).symm x)) v v):
    ∃ U:Set SM.Base,IsOpen U∧T ⊆ U∧U ⊆ Ω∧
      ContDiffOn ℝ ∞ (n.inPhase (i:M) e) U∧
      (∀ x∈ U,Function.Injective (fderiv ℝ (A.zao i e.symm F) x))∧
      (∀ x∈ U,zaa dx (A.zao i e.symm F) x ⬝ᵥ n.inPhase (i:M) e x=0∧
        zaa dy (A.zao i e.symm F) x ⬝ᵥ n.inPhase (i:M) e x=0∧
        n.inPhase (i:M) e x ⬝ᵥ n.inPhase (i:M) e x=1)∧
      ∀ x∈ U,0 < zcp
        (zcB (A.zao i e.symm F)) Prod.fst x dy dy:=by
  obtain ⟨U,hU,hTU,hUΩ,ho⟩:=A.ZJg i e hΩ hTΩ hΩe houter
  let E:=zas (i:M) e
  have hUE:U ⊆ E.target:=hUΩ.trans hΩe
  refine ⟨U,hU,hTU,hUΩ,(n.zYu (i:M) e hi).mono hUE,?_,?_,?_⟩
  · intro x hx
    have hp:=E.map_target (hUE hx)
    have hh:=A.ZJa i hF e he hi hp (ho x hx)
    change Function.Injective (fderiv ℝ (A.zao i e.symm F) (E (E.symm x))) at hh
    rwa [E.right_inv (hUE hx)] at hh
  · intro x hx
    exact ⟨A.Zc9 i hF.1 n e hi (hUE hx) (ho x hx) dx,
      A.Zc9 i hF.1 n e hi (hUE hx) (ho x hx) dy,
      n.ZAU (i:M) e x⟩
  · intro x hx
    have hh:=A.ZI9 i hF e he hi hphi hphase
      (E.map_target (hUE hx)) (ho x hx) (hconvex x (hUΩ hx))
    change 0 < zcp _ Prod.fst (E (E.symm x)) dy dy at hh
    rwa [E.right_inv (hUE hx)] at hh
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.za2
open SM RM NF VF
lemma ZjK {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base} (hD: ∀ x∈ U,gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    (hB: ∀ x∈ U,zaf F dy dy x≠ 0)
    {v:Base→ Base} (hv:ContinuousOn v U):
    ContinuousOn (fun x=>zbs F dy (v x) x
      (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) x)) U:=by
  let J:=zaO F 1
  have hJ:Continuous J:=(zpk hF 1).continuous
  have hκ:ContinuousOn (fun x=>zoz (J x)) U:=by
    intro x hx
    exact ((zT6 (hD x hx)).comp hJ.continuousAt).continuousWithinAt
  have hcross:ContinuousOn (fun x=>zvI (J x) dy (v x)
      (zoz (J x))) U:=by
    intro x hx
    have hb:zgk (J x) dy dy≠ 0:=by
      rw [zjJ hF]
      exact hB x hx
    exact (zJG (J:=J x) (v:=dy) (w:=v x)
      (κ:=zoz (J x)) (hD x hx) hb).comp_continuousWithinAt
      (f:=fun y=>(J y,dy,v y,zoz (J y)))
      (hJ.continuousAt.continuousWithinAt.prodMk
        (continuousWithinAt_const.prodMk ((hv x hx).prodMk (hκ x hx))))
  exact hcross.congr (fun x hx=>by
    dsimp only [J]
    rw [ztr hF,zIo hF x (hD x hx)])
lemma ZLK {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {Ω D:Set Base} (hΩ:IsOpen Ω) (hD:IsOpen D)
    (hDc:IsCompact (closure D)) (hDΩ:closure D ⊆ Ω)
    (hI: ∀ x∈ Ω,gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    {n:Base→ Vec} (hn:ContDiffOn ℝ ∞ n Ω)
    (hboundary: ∀ x∈ frontier D,zaf F dy dy x≠ 0∧
      normalize (zaf F dy dy x)≠ -n x)
    {ι:Type*} [Finite ι] (C:ι→ Set Base) (hC: ∀ i,IsClosed (C i))
    (v:ι→ Base→ Base) (hv: ∀ i,ContDiff ℝ ∞ (v i))
    (hold: ∀ i x,x∈ C i→ x∈ frontier D→
      0 < zbs F dy (v i x) x
        (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) x)):
    ∃ V:Set Base,IsOpen V∧IsCompact (closure V)∧closure D ⊆ V∧closure V ⊆ Ω∧
      (∀ x∈ closure V \ D,zaf F dy dy x≠ 0∧
        normalize (zaf F dy dy x)≠ -n x)∧
      ∀ i x,x∈ C i→ x∈ closure V \ D→
        0 < zbs F dy (v i x) x
          (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) x):=by
  classical
  have:Fintype ι:=Fintype.ofFinite ι
  let N:={x | x∈ Ω∧zaf F dy dy x≠ 0∧
    normalize (zaf F dy dy x)≠ -n x}
  have hN:IsOpen N:=ZaF hΩ (zGj hF hI dy dy) hn
  have hDN:frontier D ⊆ N:=fun x hx=>⟨hDΩ (frontier_subset_closure hx),hboundary x hx⟩
  let Q:=fun i x=>zbs F dy (v i x) x
    (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) x)
  have hQ (i:ι):ContinuousOn (Q i) N:=
    ZjK hF (fun x hx=>hI x hx.1)
      (fun _ hx=>hx.2.1) ((hv i).continuous.continuousOn)
  let G:=N ∩ ⋂ i,(C i)ᶜ ∪ (N ∩ (Q i) ⁻¹' Ioi 0)
  have hG:IsOpen G:=hN.inter (isOpen_iInter_of_finite (fun i=>
    (hC i).isOpen_compl.union ((hQ i).isOpen_inter_preimage hN isOpen_Ioi)))
  have hDG:frontier D ⊆ G:=by
    intro x hx
    refine ⟨hDN hx,mem_iInter.mpr fun i=> ?_⟩
    by_cases hi:x∈ C i
    · exact Or.inr ⟨hDN hx,hold i x hi hx⟩
    · exact Or.inl hi
  obtain ⟨V,hV,hVc,hDV,hVΩ,hVG⟩:=Zpn hD hDc hΩ hDΩ hG hDG
  refine ⟨V,hV,hVc,hDV,hVΩ,fun x hx=>(hVG hx).1.2,?_⟩
  intro i x hi hx
  exact (Or.resolve_left (mem_iInter.mp (hVG hx).2 i) (not_not.mpr hi)).2
end SR.za2
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZjY (j:B.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D) (hqD:(j:M)∈ D)
    (hDs:closure D ⊆ (zas (j:M) e).source)
    {Ω:Set Base} (hΩ:IsOpen Ω)
    (hDΩ:(zas (j:M) e) '' closure D ⊆ Ω)
    (hΩe:Ω ⊆ (zas (j:M) e).target)
    (hactive: ∀ x∈ Ω,B.weight j ((zas (j:M) e).symm x)≠ 0)
    {phi:Base→ ℝ} (hphi:ContDiff ℝ ∞ phi)
    (hphase: ∀ x,(JP.zg7 e x).1=phi x)
    (hconvex: ∀ x∈ Ω,∀ v:Base,v≠ 0→
      0 < zcp (zbP g (j:M)) phi
        (ccV (j:M) ((zas (j:M) e).symm x)) v v)
    (hboundary: ∀ x∈ frontier ((zas (j:M) e) '' D),
      zaf (B.zao j e.symm F) dy dy x≠ 0∧
      normalize (zaf (B.zao j e.symm F) dy dy x)≠ -n.inPhase (j:M) e x):
    ∃ (V:Set Base) (A:SmoothingAtlas M) (i:A.centers)
      (f:OpenPartialHomeomorph JP.Base JP.Base) (U:Set Base),
      IsOpen V∧IsCompact (closure V)∧
      (zas (j:M) e) '' closure D ⊆ V∧closure V ⊆ Ω∧
      (i:M)=(j:M)∧(∀ x,f x=e x)∧(∀ x,f.symm x=e.symm x)∧
      ContDiff ℝ ∞ f∧ContDiff ℝ ∞ f.symm∧
      (∀ p∈ closure D,0 < A.weight i p)∧
      (∀ k p,p∈ tsupport (A.weight k)→ A.outer k=ᶠ[𝓝 p] (fun _=>1))∧
      (A.zan i:Set JP.Base) ⊆ f.source∧
      MapsTo f f.source (zac ⁻¹' V)∧
      closure D ⊆ (zas (i:M) f).source∧
      IsOpen U∧closure V ⊆ U∧U ⊆ Ω∧
      ContDiffOn ℝ ∞ (n.inPhase (j:M) e) U∧
      (∀ x∈ U,Function.Injective (fderiv ℝ (A.zao i f.symm F) x))∧
      (∀ x∈ U,zaa dx (A.zao i f.symm F) x ⬝ᵥ n.inPhase (j:M) e x=0∧
        zaa dy (A.zao i f.symm F) x ⬝ᵥ n.inPhase (j:M) e x=0∧
        n.inPhase (j:M) e x ⬝ᵥ n.inPhase (j:M) e x=1)∧
      (∀ x∈ U,0 < zcp
        (zcB (A.zao i f.symm F)) Prod.fst x dy dy)∧
      ∀ x∈ closure V \ ((zas (j:M) e) '' D),
        zaf (A.zao i f.symm F) dy dy x≠ 0∧
        normalize (zaf (A.zao i f.symm F) dy dy x)≠ -n.inPhase (j:M) e x:=by
  let E:=zas (j:M) e
  have hDc:IsCompact (closure D):=isClosed_closure.isCompact
  obtain ⟨hED,hEDcl,_hEDfront,hEDc⟩:=zS2 E hD hDc hDs
  have hEDΩ:closure (E '' D) ⊆ Ω:=by rwa [hEDcl]
  have hgram: ∀ x∈ Ω,NF.gramDet
      (zaa dx (B.zao j e.symm F) x)
      (zaa dy (B.zao j e.symm F) x)≠ 0:=by
    intro x hx
    have hh:=B.zAP j e he hi hF
      (E.map_target (hΩe hx)) (hactive x hx)
    change NF.gramDet _ _≠ 0 at hh
    have heq:=E.right_inv (hΩe hx)
    change zac (e (chart (j:M) (E.symm x)))=x at heq
    rwa [heq] at hh
  obtain ⟨V,hV,hVc,hDV,hVΩ,hzero,_hcross⟩:=za2.ZLK
    (B.zfM j hi hF.1) hΩ hED hEDc hEDΩ hgram
    ((n.zYu (j:M) e hi).mono hΩe) hboundary
    (fun _:Fin 0=>(∅ :Set Base)) (fun _=>isClosed_empty)
    (fun _:Fin 0=>(fun _:Base=>(0:Base))) (fun _=>contDiff_const)
    (fun i=>Fin.elim0 i)
  have hDV':E '' closure D ⊆ V:=by rwa [← hEDcl]
  obtain ⟨A,i,f,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,hplateau⟩:=
    ZjX (j:M) e he hi hDc (subset_closure hqD) hDs hV hVc hDV'
      (hVΩ.trans hΩe)
  have hΩA:Ω ⊆ (zas (i:M) e).target:=by rwa [hij]
  have hpA: ∀ x∈ closure V,
      A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1):=by
    simpa only [hij] using hplateau
  have hcvA: ∀ x∈ Ω,∀ v:Base,v≠ 0→
      0 < zcp (zbP g (i:M)) phi
        (ccV (i:M) ((zas (i:M) e).symm x)) v v:=by
    simpa only [hij] using hconvex
  obtain ⟨U,hU,hVU,hUΩ,hn,hI,hN,hH⟩:=A.ZLP i hF n e he hi
    hphi hphase hΩ hVΩ hΩA hpA hcvA
  have hm:A.zao i f.symm F=A.zao i e.symm F:=by
    rw [show (f.symm:JP.Base→ JP.Base)=e.symm from funext hfi]
  have hn':n.inPhase (i:M) e=n.inPhase (j:M) e:=by rw [hij]
  refine ⟨V,A,i,f,U,hV,hVc,hDV',hVΩ,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,
    hU,hVU,hUΩ,?_,?_,?_,?_,?_⟩
  · rwa [hn'] at hn
  · rwa [hm]
  · rw [hm]
    simpa only [hn'] using hN
  · rwa [hm]
  · intro x hx
    rw [hm,A.ZJm B i j hij e F (hΩe (hVΩ hx.1))
      (hplateau x hx.1) (hactive x (hVΩ hx.1)) dy dy]
    exact hzero x hx
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZTM (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hDc:IsCompact (closure D))
    (hDs:closure D ⊆ (zas q e).source)
    {f:M→ ℝ} (hf:ContMDiff pM 𝓘(ℝ) ∞ f)
    (hf0: ∀ p,0≤ f p) (hfpos: ∀ p,0 < f p↔p∈ D):
    ∃ a:SM.Base→ ℝ,ContDiff ℝ ∞ a∧(∀ x,0≤ a x)∧
      (∀ p∈ (zas q e).source,a (zas q e p)=f p)∧
      (∀ x,0 < a x↔x∈ (zas q e) '' D)∧
      ∀ x ∉ (zas q e) '' closure D,a x=0:=by
  let E:=zas q e
  let K:=E '' closure D
  have hK:IsCompact K:=hDc.image_of_continuousOn (E.continuousOn.mono hDs)
  have hKt:K ⊆ E.target:=by
    rintro _ ⟨p,hp,rfl⟩
    exact E.map_source (hDs hp)
  obtain ⟨β,hβ,hβc,hβrange,hβs,hβone⟩:=
    zax.zky hK E.open_target hKt
  have hraw:ContDiffOn ℝ ∞ (f ∘ E.symm) E.target:=by
    exact (hf.comp_contMDiffOn (zBJ q e hi)).contDiffOn
  let a:=fun x=>β x * f (E.symm x)
  have ha:ContDiff ℝ ∞ a:=
    zax.ZgQ E.open_target hβ hraw hβs
  have hzero {p:M} (hp:p ∉ D):f p=0:=
    le_antisymm (le_of_not_gt (fun hh=>hp ((hfpos p).mp hh))) (hf0 p)
  have heq (p:M) (hp:p∈ E.source):a (E p)=f p:=by
    change β (E p)*f (E.symm (E p))=f p
    rw [E.left_inv hp]
    by_cases hpD:p∈ closure D
    · rw [hβone _ (mem_image_of_mem E hpD),one_mul]
    · rw [hzero (fun hh=>hpD (subset_closure hh)),mul_zero]
  refine ⟨a,ha,fun x=>mul_nonneg (hβrange x).1 (hf0 _),heq,?_,?_⟩
  · intro x
    constructor
    · intro hx
      have hbx:β x≠ 0:=by intro hz; change 0 < β x*f (E.symm x) at hx; rw [hz,zero_mul] at hx; exact lt_irrefl _ hx
      have hxt:x∈ E.target:=hβs (subset_tsupport β hbx)
      have hfx:0 < f (E.symm x):=by
        rw [← E.right_inv hxt,heq _ (E.map_target hxt)] at hx
        exact hx
      exact ⟨E.symm x,(hfpos _).mp hfx,E.right_inv hxt⟩
    · rintro ⟨p,hp,rfl⟩
      rw [heq _ (hDs (subset_closure hp))]
      exact (hfpos p).mpr hp
  · intro x hx
    by_cases hb0:β x=0
    · exact by change β x*f (E.symm x)=0; rw [hb0,zero_mul]
    have hxt:x∈ E.target:=hβs (subset_tsupport β hb0)
    have hpD:E.symm x ∉ D:=by
      intro hp
      exact hx ⟨E.symm x,subset_closure hp,E.right_inv hxt⟩
    exact by change β x*f (E.symm x)=0; rw [hzero hpD,mul_zero]
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR.FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def zkY (e:OpenPartialHomeomorph Base Base) (χ:Base→ ℝ)
    (f:Base→ V) (x:Base):V:=χ x • f (e x)
lemma ZgL (e:OpenPartialHomeomorph Base Base)
    {χ:Base→ ℝ} {f:Base→ V} (he:ContDiff ℝ ∞ e)
    (hχ:ContDiff ℝ ∞ χ) (hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (zkY e χ f):=hχ.smul (hf.comp he)
lemma ZgM (e:OpenPartialHomeomorph Base Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:Base→ ℝ} {f:Base→ V} {K:Set Base}
    (hK:IsCompact K) (hχ:tsupport χ ⊆ e.source) (hf:tsupport f ⊆ K):
    tsupport (zkY e χ f) ⊆ e.symm '' K:=by
  apply closure_minimal _ (hK.image hi.continuous).isClosed
  intro x hx
  have hn:χ x • f (e x)≠ 0:=hx
  have hc:χ x≠ 0:=fun hz=>hn (by rw [hz,zero_smul])
  have hfx:f (e x)≠ 0:=fun hz=>hn (by rw [hz,smul_zero])
  exact ⟨e x,hf (subset_tsupport f hfx),e.left_inv (hχ (subset_tsupport χ hc))⟩
lemma ZgK (e:OpenPartialHomeomorph Base Base)
    {χ:Base→ ℝ} {f:Base→ V} {K:Set Base}
    (hf:tsupport f ⊆ K) (hχ: ∀ x∈ e.symm '' K,χ x=1)
    {x:Base} (hx:x∈ e.source):
    zkY e χ f x=f (e x):=by
  by_cases hz:f (e x)=0
  · simp only [zkY,hz,smul_zero]
  · have hxK:x∈ e.symm '' K:=⟨e x,hf (subset_tsupport f hz),e.left_inv hx⟩
    simp only [zkY,hχ x hxK,one_smul]
lemma ZSY (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hcompact:HasCompactSupport χ) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WE.WB univ s m C f→
      WE.WB univ s m (D*C) (zkY e χ f):=
  zC3 isOpen_univ hcompact (subset_univ _)
    hχ (Subset.rfl) he.contDiffOn m
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance XFD:NormedAddCommGroup TF:=inferInstance
local instance XFE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XFB: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XFC: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XFF (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XFG (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZeJ (i:A.centers) (u: ∀ p:M,CT p)
    {p:M} (hp:p∈ tsupport (A.weight i)) (hu: ∀ v w,u p v w=u p w v):
    A.zaL A.zap i (fun x=>zaU (A.zbw i u x)) p=u p:=by
  have hsource:=A.weight_support i hp
  have hc: ∀ v w,A.zdm A.zap i u p v w=
      A.zdm A.zap i u p w v:=by
    intro v w
    rw [A.zoo i u hsource,A.zoo i u hsource]
    exact hu _ _
  change A.outer i p • (A.zap i).symmL ℝ p
    (zaU (A.zbw i u (chart (i:M) p)))=_
  rw [A.zpu i u hp,ztZ _ hc,
    A.outer_one i p hp,one_smul]
  exact (A.zap i).symmL_continuousLinearMapAt (A.zb1 i hsource) _
lemma ZS8 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (i:A.centers) (Q:Fin 3→ Fin m→ Expression)
    (F X:M→ Space)
    (hsp:tsupport X ⊆ tsupport (A.weight i)) (ε:ℝ)
    (hread: ∀ x∈ (A.zan i:Set Base),
      zeY Q ε (A.zaj i F)
          (A.zaj i X ∘ pI.symm) 0 (pI x)=
        A.zbw i (A.zdP P ε F X) x):
    A.zdP P ε F X=A.zaL A.zap i
      (fun x=>zaU (zeY Q ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0 (pI x))):=by
  funext p
  by_cases hp:p∈ tsupport (A.weight i)
  · have he:=A.ZeJ i (A.zdP P ε F X) hp
      (A.zvm _ p)
    have hr:=hread (chart (i:M) p) ⟨p,hp,rfl⟩
    change _=A.outer i p • (A.zap i).symmL ℝ p (zaU _)
    rw [hr]
    exact he.symm
  · have hX:p ∉ tsupport X:=fun hx=>hp (hsp hx)
    rw [A.zRs P ε F X hX]
    by_cases ho:A.outer i p=0
    · simp only [zaL,ho,zero_smul]
    · have hsource:=A.outer_support i (subset_tsupport (A.outer i) ho)
      have hn:chart (i:M) p ∉ tsupport (A.zaj i X):=
        notMem_tsupport_iff_eventuallyEq.mpr
          (A.zz3 i hsource (notMem_tsupport_iff_eventuallyEq.mp hX))
      have hcomp:(A.zaj i X ∘ pI.symm) ∘
          pI=A.zaj i X:=by
        funext y
        simp only [Function.comp_apply,pI.symm_apply_apply]
      have hz:zeY Q ε (A.zaj i F)
          (A.zaj i X ∘ pI.symm) 0
          (pI (chart (i:M) p))=0:=by
        funext k
        simp only [zeY,linearized,hcomp,
          pI.symm_apply_apply,Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro l _
        rw [(Q k l).zB0 (A.zaj i F) hn 0,mul_zero]
      simp only [zaL,hz,map_zero,smul_zero]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance XCL:NormedAddCommGroup TF:=inferInstance
local instance XCM:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCJ: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XCK: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XCN (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XCO (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zz4 (i:A.centers) (X:RM.RField 4)
    (hX:tsupport X ⊆ (zad (A.zan i):Set SM.Base)):
    A.zaj i (restore (i:M) (A.outer i)
      ((sC.symm ∘ X) ∘ pI))=X ∘ pI:=by
  have hsp:=(tsupport_comp_subset (g:=sC.symm) (map_zero _) X).trans hX
  funext x
  by_cases hx:x∈ (chart (i:M)).target
  · change sC (localize (i:M) (A.outer i)
      (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI)) x)=_
    rw [localize,indicator_of_mem hx,A.zOx i _ hsp hx]
    simp only [Function.comp_apply,map_smul,ContinuousLinearEquiv.apply_symm_apply]
    by_cases hz:X (pI x)=0
    · rw [hz,smul_zero]
    · have hp:(chart (i:M)).symm x∈ tsupport (A.weight i):=by
        apply A.zw0 i ((chart (i:M)).map_target hx)
        rw [(chart (i:M)).right_inv hx]
        exact hX (subset_tsupport X hz)
      rw [A.outer_one i _ hp,one_pow,one_smul]
  · have hz:X (pI x)=0:=by
      by_contra hn
      obtain ⟨y,hy,he⟩:=hX (subset_tsupport X hn)
      have hyx:y=x:=pI.injective he
      subst y
      obtain ⟨p,hp,rfl⟩:=hy
      exact hx ((chart (i:M)).map_source (A.weight_support i hp))
    change sC (localize (i:M) (A.outer i) _ x)=_
    rw [localize,indicator_of_notMem hx,map_zero]
    exact hz.symm
lemma ZPn {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (i:A.centers) (Q:Fin 3→ Fin m→ Expression)
    (F:M→ Space) (X:RM.RField 4)
    (hsp:tsupport X ⊆ (zad (A.zan i):Set SM.Base)) (ε:ℝ)
    (hread: ∀ x∈ (A.zan i:Set Base),
      zeY Q ε (A.zaj i F) X 0 (pI x)=
        A.zbw i (A.zdP P ε F
          (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI))) x):
    A.zdP P ε F
      (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI))=
      A.zaL A.zap i (fun x=>zaU
        (zeY Q ε (A.zaj i F) X 0 (pI x))):=by
  have hs:=A.zqN i (sC.symm ∘ X)
    ((tsupport_comp_subset (g:=sC.symm) (map_zero _) X).trans hsp)
  have he:A.zaj i (restore (i:M) (A.outer i)
      ((sC.symm ∘ X) ∘ pI)) ∘ pI.symm=X:=by
    rw [A.zz4 i X hsp]
    funext y
    simp only [Function.comp_apply,pI.apply_symm_apply]
  have hh:=A.ZS8 P i Q F
    (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI)) hs ε
  simpa only [he] using hh (by simpa only [he] using hread)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O:TopologicalSpace.Opens A}
lemma zWP (F:A→ E) (U:ℕ→ Family O E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {Z:Set A} (hZ:IsOpen Z)
    (hzero: ∀ i p,p∈ Z→ (U i).val p=0) {p:A} (hp:p∈ Z):
    zbp F U ℓ L z=ᶠ[𝓝 p] F:=by
  filter_upwards [hZ.mem_nhds hp] with q hq
  simp only [zbp,Family.zbc,hzero _ q hq,
    ContinuousMap.zero_apply,smul_zero,Finset.sum_const_zero,add_zero]
lemma zWO (F:A→ E) (U:ℕ→ Family O E)
    {K:Set A} (hK:IsClosed K) (hzero: ∀ i p,p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {p:A} (hp:p ∉ K):
    zbp F U ℓ L z=ᶠ[𝓝 p] F:=
  zWP F U ℓ L z hK.isOpen_compl hzero hp
lemma ZxA (F:A→ E) (U:ℕ→ Family O E)
    {K:Set A} (hK:IsClosed K) (hzero: ∀ i p,p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L m:ℕ) (z:ℝ) {p:A} (hp:p ∉ K):
    iteratedFDeriv ℝ m (zbp F U ℓ L z) p=iteratedFDeriv ℝ m F p:=
  ((zWO F U hK hzero ℓ L z hp).iteratedFDeriv ℝ m).eq_of_nhds
lemma zp8 (F:A→ E) (U:ℕ→ Family O E)
    {K:Set A} (hK:IsClosed K) (hzero: ∀ i p,p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    tsupport (fun p=>zbp F U ℓ L z p-F p) ⊆ K:=by
  apply closure_minimal _ hK
  intro p hp
  by_contra hpK
  apply (Function.mem_support.mp hp)
  rw [Zxy F U hzero ℓ L z hpK,sub_self]
lemma ZxB (F:A→ E) (U:ℕ→ Family O E)
    {K:Set A} (hK:IsClosed K) (hzero: ∀ i p,p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L m:ℕ) (z:ℝ):
    tsupport (fun p=>iteratedFDeriv ℝ m (zbp F U ℓ L z) p-
      iteratedFDeriv ℝ m F p) ⊆ K:=by
  apply closure_minimal _ hK
  intro p hp
  by_contra hpK
  apply (Function.mem_support.mp hp)
  rw [ZxA F U hK hzero ℓ L m z hpK,sub_self]
lemma Xi3 {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family O E) {K:Set A} (hK:IsCompact K) (hKO:K ⊆ O)
    (hzero: ∀ i p,p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiff ℝ ∞ (zbp F U ℓ L z)∧
      HasCompactSupport (fun p=>zbp F U ℓ L z p-F p)∧
      tsupport (fun p=>zbp F U ℓ L z p-F p) ⊆ K∧
      (∀ m,HasCompactSupport (fun p=>
        iteratedFDeriv ℝ m (zbp F U ℓ L z) p-iteratedFDeriv ℝ m F p))∧
      ∀ p,p ∉ K→ zbp F U ℓ L z=ᶠ[𝓝 p] F:=by
  have hs:=zp8 F U hK.isClosed hzero ℓ L z
  refine ⟨zoT hF U hK.isClosed hKO
    (fun i p _ hp=>hzero i p hp) ℓ L z,
    hK.of_isClosed_subset (isClosed_tsupport _) hs,hs,?_,?_⟩
  · intro m
    exact hK.of_isClosed_subset (isClosed_tsupport _)
      (ZxB F U hK.isClosed hzero ℓ L m z)
  · intro p hp
    exact zWO F U hK.isClosed hzero ℓ L z hp
namespace Geometry
variable [FiniteDimensional ℝ A] [CompleteSpace E]
  {dy:A} (g:Geometry (E:=E) O dy)
lemma Xi4 (F:A→ E) (U:ℕ→ Family O E)
    (hcoeff: ∀ Z:Set A,IsOpen Z→ Z ⊆ O→
      (∀ p∈ Z,g.initial.val p=0)→ ∀ i p,p∈ Z→ (U i).val p=0)
    {Z:Set A} (hZ:IsOpen Z) (hZO:Z ⊆ O)
    (hzero: ∀ p∈ Z,g.initial.val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {p:A} (hp:p∈ Z):
    zbp F U ℓ L z=ᶠ[𝓝 p] F:=
  zWP F U ℓ L z hZ (hcoeff Z hZ hZO hzero) hp
end Geometry
end SR.zbm
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zj4 (i:A.centers) (F:M→ Space)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):M→ Space:=
  F+restore (i:M) (A.outer i)
    (zbp (A.zay i F) U ℓ L z-A.zay i F)
lemma zZc (i:A.centers) (H:JP.Base→ Space)
    (hH:tsupport H ⊆ (A.zan i:Set JP.Base)):
    A.zaj i (restore (i:M) (A.outer i) H)=sC ∘ H:=by
  let X:RM.RField 4:=sC ∘ H ∘ pI.symm
  have hx:tsupport X ⊆ (zad (A.zan i):Set SM.Base):=by
    have hs:=tsupport_comp_subset (g:=sC) (map_zero _)
      (H ∘ pI.symm)
    have ht:=zs8 H pI.symm pI.symm.continuous
    intro x hxx
    have hh:=hH (ht (hs hxx))
    exact ⟨pI.symm x,hh,pI.apply_symm_apply x⟩
  have he:(sC.symm ∘ X) ∘ pI=H:=by
    funext x
    simp [X]
  have hh:=A.zz4 i X hx
  rw [he] at hh
  funext x
  simpa only [X,Function.comp_apply,pI.symm_apply_apply] using congrFun hh x
lemma ZHZ (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContMDiff pM sM ∞ (A.zj4 i F U ℓ L z):=by
  have hlocal:=zoT (A.zcx i hF) U hK hKO
    (fun j x _ hx=>hzero j x hx) ℓ L z
  exact hF.add (ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (hlocal.sub (A.zcx i hF)))
lemma ZbH (i:A.centers) (F:M→ Space)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K)
    (hKA:K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    A.zaj i (A.zj4 i F U ℓ L z)=
      sC ∘ zbp (A.zay i F) U ℓ L z:=by
  have hs:=(zp8 (A.zay i F) U hK hzero ℓ L z).trans hKA
  unfold zj4
  have hr:=A.zZc i
    (zbp (A.zay i F) U ℓ L z-A.zay i F) hs
  rw [A.zql,hr]
  funext x
  change sC (A.zay i F x)+
    sC (zbp (A.zay i F) U ℓ L z x-A.zay i F x)=_
  rw [map_sub]
  change _=sC (zbp (A.zay i F) U ℓ L z x)
  abel
lemma ZbJ (i:A.centers) (F:M→ Space)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K)
    (hKA:K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {p:M} (hp:p ∉ tsupport (A.weight i)):
    A.zj4 i F U ℓ L z=ᶠ[𝓝 p] F:=by
  let H:=zbp (A.zay i F) U ℓ L z-A.zay i F
  have hs:=(zp8 (A.zay i F) U hK hzero ℓ L z).trans hKA
  have hs':tsupport (H ∘ pI.symm) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    have hh:=hs (zs8 H pI.symm pI.symm.continuous hx)
    exact ⟨pI.symm x,hh,pI.apply_symm_apply x⟩
  have he:(H ∘ pI.symm) ∘ pI=H:=by
    funext x
    simp
  have ht:=A.zqN i (H ∘ pI.symm) hs'
  rw [he] at ht
  have hz:=notMem_tsupport_iff_eventuallyEq.mp (fun hx=>hp (ht hx))
  filter_upwards [hz] with x hx
  change F x+restore (i:M) (A.outer i) H x=F x
  rw [hx]
  exact add_zero _
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zbm WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZfN (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:JP.Base→ Space),ContDiff ℝ ∞ f→
      ∀ (s C:ℝ),0 < s→ s≤ 1→ 0≤ C→
      WE.WB univ s m C f→
      A.WB s m (D*C) (restore (i:M) (A.outer i) f):=by
  classical
  obtain ⟨D,hD,hd⟩:=A.zxB (V:=Space) m
  refine ⟨D,hD,?_⟩
  intro f hf s C hs hs1 hC hb
  have hh:=hd (fun j=>if j=i then f else 0) s C hs hs1 hC
    (by intro j; split_ifs; exact hf; exact contDiff_const)
    (by
      intro j
      split_ifs
      · exact hb
      · exact (zdF _ s m).mono_const hC)
  have he:(∑ j:A.centers,restore (j:M) (A.outer j) (if j=i then f else 0))=
      restore (i:M) (A.outer i) f:=by
    funext p
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji,restore]
    · exact fun hi=>False.elim (hi (Finset.mem_univ _))
  rw [he] at hh
  exact hh
lemma ZHX (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
    ∀ (S:TopologicalSpace.Opens JP.Base) (U:ℕ→ Family S Space)
      (K:Set JP.Base),IsClosed K→ K ⊆ S→
      (∀ j p,p ∉ K→ (U j).val p=0)→
    ∀ (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      WE.WB S s m C
        (zbp (A.zay i G) U ℓ L z-A.zay i G)→
      A.WB s m (D*C) (A.zj4 i G U ℓ L z-G):=by
  obtain ⟨D,hD,hd⟩:=A.ZfN i m
  refine ⟨D,hD,?_⟩
  intro G hG S U K hK hKS hzero ℓ L z s C hs hs1 hC hb
  let f:=zbp (A.zay i G) U ℓ L z-A.zay i G
  have hf:ContDiff ℝ ∞ f:=
    (zoT (A.zcx i hG) U hK hKS
      (fun j p _ hp=>hzero j p hp) ℓ L z).sub (A.zcx i hG)
  have hsupport:tsupport f ⊆ S:=
    (zp8 (A.zay i G) U hK hzero ℓ L z).trans hKS
  have hglobal:=hb.zeO S.isOpen hsupport hC
  have hout:=hd f hf s C hs hs1 hC hglobal
  have he:A.zj4 i G U ℓ L z-G=restore (i:M) (A.outer i) f:=by
    funext p
    exact add_sub_cancel_left _ _
  rw [he]
  exact hout
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP JP.Perturbation zbm zaR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zsD (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (χ:JP.Base→ ℝ)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):JP.Base→ Space:=
  zkY e χ
    (zbp (A.zay i F ∘ e.symm) U ℓ L z - (A.zay i F ∘ e.symm))
public def zir (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (χ:JP.Base→ ℝ)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):M→ Space:=
  F + restore (i:M) (A.outer i) (A.zsD i F e χ U ℓ L z)
lemma Zb0 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiff ℝ ∞ (A.zsD i F e χ U ℓ L z):=by
  have hG:=(A.zcx i hF).comp hi
  exact ZgL e he hχ
    ((zoT hG U hK hKO (fun j x _ hx=>hzero j x hx) ℓ L z).sub hG)
omit [CompactSpace M] in
lemma zFs (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    tsupport (A.zsD i F e χ U ℓ L z) ⊆ e.symm '' K:=
  ZgM e hi hK hχ
    (zp8 _ U hK.isClosed hzero ℓ L z)
lemma ZIi (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContMDiff pM sM ∞ (A.zir i F e χ U ℓ L z):=
  hF.add (ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (A.Zb0 i hF e he hi hχ U hK hKO hzero ℓ L z))
lemma ZIe (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (hχone: ∀ x∈ e.symm '' K,χ x=1)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {x:JP.Base} (hx:x∈ e.source):
    A.zaj i (A.zir i F e χ U ℓ L z) x=
      sC (zbp (A.zay i F ∘ e.symm) U ℓ L z (e x)):=by
  have hs:=(A.zFs i F e hi hχ U hK hzero ℓ L z).trans hKA
  have heq:=A.zZc i (A.zsD i F e χ U ℓ L z) hs
  rw [zir,A.zql,heq]
  change sC (A.zay i F x) +
    sC (zkY e χ
      (zbp (A.zay i F ∘ e.symm) U ℓ L z -
        (A.zay i F ∘ e.symm)) x)=_
  have hpull:=ZgK e
    (f:=zbp (A.zay i F ∘ e.symm) U ℓ L z - (A.zay i F ∘ e.symm))
    (show tsupport (zbp (A.zay i F ∘ e.symm) U ℓ L z - (A.zay i F ∘ e.symm)) ⊆ K from
      zp8 _ U hK.isClosed hzero ℓ L z) hχone hx
  rw [hpull]
  simp only [Pi.sub_apply,Function.comp_apply,e.left_inv hx,map_sub]
  abel
lemma ZbV (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {p:M} (hp:p ∉ tsupport (A.weight i)):
    A.zir i F e χ U ℓ L z=ᶠ[𝓝 p] F:=by
  let H:=A.zsD i F e χ U ℓ L z
  have hs:tsupport H ⊆ (A.zan i:Set JP.Base):=
    (A.zFs i F e hi hχ U hK hzero ℓ L z).trans hKA
  have hs':tsupport (H ∘ pI.symm) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    have hh:=hs (zs8 H pI.symm pI.symm.continuous hx)
    exact ⟨pI.symm x,hh,pI.apply_symm_apply x⟩
  have heq:(H ∘ pI.symm) ∘ pI=H:=by
    funext x
    simp
  have ht:=A.zqN i (H ∘ pI.symm) hs'
  rw [heq] at ht
  have hz:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hp (ht h))
  filter_upwards [hz] with x hx
  change F x + restore (i:M) (A.outer i) H x=F x
  rw [hx]
  exact add_zero _
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zev (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (K:Set JP.Base):Set M:=
  closure ((chart (i:M)).symm '' (e.symm '' K))
lemma XvT (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set JP.Base}
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base)):
    A.zev i e K ⊆ tsupport (A.weight i):=by
  apply closure_minimal _ (isClosed_tsupport _)
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨p,hp,rfl⟩:=hKA hq
  simpa only [(chart (i:M)).left_inv (A.weight_support i hp)] using hp
omit [CompactSpace M] in
lemma ZIj (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    tsupport (A.zir i F e χ U ℓ L z-F) ⊆ A.zev i e K:=by
  let H:=A.zsD i F e χ U ℓ L z
  have he:A.zir i F e χ U ℓ L z-F=restore (i:M) (A.outer i) H:=by
    funext p
    change F p+restore (i:M) (A.outer i) H p-F p=_
    abel
  rw [he]
  apply closure_minimal _ isClosed_closure
  intro p hp
  by_cases hs:p∈ (chart (i:M)).source
  · have hn:H (chart (i:M) p)≠ 0:=by
      intro hz
      apply hp
      simp only [restore,indicator_of_mem hs,hz,smul_zero]
    have hmem:=A.zFs i F e hi hχ U hK hzero ℓ L z
      (subset_tsupport H hn)
    apply subset_closure
    exact ⟨chart (i:M) p,hmem,(chart (i:M)).left_inv hs⟩
  · exact False.elim (hp (by simp only [restore,indicator_of_notMem hs]))
omit [CompactSpace M] in
lemma ZbW (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {p:M} (hp:p ∉ A.zev i e K):
    A.zir i F e χ U ℓ L z=ᶠ[𝓝 p] F:=by
  have hz:=notMem_tsupport_iff_eventuallyEq.mp
    (fun h=>hp (A.ZIj i F e hi hχ U hK hzero ℓ L z h))
  filter_upwards [hz] with q hq
  change A.zir i F e χ U ℓ L z q-F q=0 at hq
  exact sub_eq_zero.mp hq
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR.FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIR (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {C:Set M} (hC:IsClosed C) (hchart:C ⊆ (chart (i:M)).source)
    (hphase:(chart (i:M)) '' C ⊆ e.source):
    A.zev i e (e '' ((chart (i:M)) '' C))=C:=by
  have he:e.symm '' (e '' ((chart (i:M)) '' C))=(chart (i:M)) '' C:=by
    ext y
    constructor
    · rintro ⟨z,⟨q,hq,rfl⟩,rfl⟩
      simpa only [e.left_inv (hphase hq)] using hq
    · intro hy
      exact ⟨e y,⟨y,hy,rfl⟩,e.left_inv (hphase hy)⟩
  have hc:(chart (i:M)).symm '' ((chart (i:M)) '' C)=C:=by
    ext p
    constructor
    · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
      simpa only [(chart (i:M)).left_inv (hchart hx)] using hx
    · intro hp
      exact ⟨chart (i:M) p,⟨p,hp,rfl⟩,(chart (i:M)).left_inv (hchart hp)⟩
  rw [zev,he,hc,hC.closure_eq]
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zpx (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) {D:Set M} (hD:IsCompact D)
    (hDs:D ⊆ (zas (i:M) e).source)
    (hactive: ∀ p∈ D,A.weight i p≠ 0):
    ∃ K:Set JP.Base,IsCompact K∧K ⊆ e.target∧
      A.zev i e K=D∧
      e.symm '' K ⊆ (A.zan i:Set JP.Base)∧
      (∀ p∈ D,e (chart (i:M) p)∈ K)∧
      (∀ y∈ K,A.zbk i (e.symm y)≠ 0)∧
      ∃ χ:JP.Base→ ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ∧
        tsupport χ ⊆ e.source∧ ∀ x∈ e.symm '' K,χ x=1:=by
  let C:=(chart (i:M)) '' D
  have hC:IsCompact C:=hD.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (fun _ hp=>(hDs hp).1))
  have hCe:C ⊆ e.source:=by
    rintro _ ⟨p,hp,rfl⟩
    exact (hDs hp).2
  let K:=e '' C
  have hK:IsCompact K:=hC.image he.continuous
  have hinv:e.symm '' K=C:=by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.left_inv (hCe hz)] using hz
    · exact fun hx=>⟨e x,⟨x,hx,rfl⟩,e.left_inv (hCe hx)⟩
  refine ⟨K,hK,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hCe hx)
  · exact A.ZIR i e hD.isClosed
      (fun _ hp=>(hDs hp).1) hCe
  · rw [hinv]
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,subset_tsupport _ (hactive p hp),rfl⟩
  · exact fun p hp=>⟨chart (i:M) p,⟨p,hp,rfl⟩,rfl⟩
  · rintro y ⟨x,⟨p,hp,rfl⟩,rfl⟩
    have hpe:chart (i:M) p∈ e.source:=(hDs hp).2
    rw [e.left_inv hpe,zbk,
      indicator_of_mem ((chart (i:M)).map_source (hDs hp).1),
      (chart (i:M)).left_inv (hDs hp).1]
    exact hactive p hp
  · obtain ⟨χ,hχ,hχc,_,hχs,hχone⟩:=zax.zky hC e.open_source hCe
    exact ⟨χ,hχ,hχc,hχs,fun x hx=>hχone x (hinv ▸ hx)⟩
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff Topology
namespace SR.JP
open WE
public def zcP (T:Base→ Base) (χ:Base→ ℝ)
    (f:Base→ zae.Tensor) (x:Base):zae.Tensor:=
  χ x • zhD T x (f (T x))
lemma zZV {T:Base→ Base} {χ:Base→ ℝ}
    {f:Base→ zae.Tensor} (hT:ContDiff ℝ ∞ T) (hχ:ContDiff ℝ ∞ χ)
    (hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (zcP T χ f):=
  hχ.smul ((zBL hT).clm_apply (hf.comp hT))
lemma ZDU {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hc:HasCompactSupport χ)
    {O W:Set Base} (hO:IsOpen O) (hW:IsOpen W)
    (hχO:tsupport χ ⊆ O) (hTW:MapsTo T O W) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ zae.Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WB W s m C f→
      SR.WE.WB univ s m (D*C) (zcP T χ f):=by
  obtain ⟨V,hV,hχV,hVO,hVc⟩:=exists_open_between_and_isCompact_closure hc hO hχO
  have hsub:V ⊆ O:=subset_closure.trans hVO
  obtain ⟨D,hD,hd⟩:=Zza hT hV hVc hW (hTW.mono_left hsub) m
  obtain ⟨A,hA,ha⟩:=zeX hV isOpen_univ hVc
    subset_closure (subset_univ _) hχ.contDiffOn m
  refine ⟨2^m*A*D,by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hp:=(ha s hs.le hs1).smul_real hV.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (mul_nonneg hD hC) hχ.contDiffOn
    (((zBL hT).clm_apply (hf.comp hT)).contDiffOn)
    (hd f s C hs hs1 hC hf.contDiffOn hb)
  have hg:=zZV hT hχ hf
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx:x∈ V
  · have ht:ContDiffAt ℝ (j:ℕ∞ω) (zcP T χ f) x:=
      (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hh:=hp j hj x hx
    change s^j * ‖iteratedFDerivWithin ℝ j (zcP T χ f) V x‖ ≤ _ at hh
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn ht hx] at hh
    convert hh using 1
    first | rfl | ring
  · have hz:x ∉ tsupport χ:=fun hx'=>hx (hχV hx')
    have heq:zcP T χ f=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp only [Pi.zero_apply] at hy
      simp only [zcP,hy,zero_smul]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity
end SR.JP
end
section
open scoped ContDiff Matrix
namespace SR.JP
public def zzE (T:Base→ Base) (x:Base):SM.Base:=
  ((fderiv ℝ T x (cvV 0)) 0,(fderiv ℝ T x (cvV 1)) 0)
lemma ZT9 (T:Base→ Base) (x:Base) (a:ℝ):
    zhD T x ![a^2,0,0]=
      a^2 • zai.zdC (zzE T x):=by
  have hx:pI.symm SM.dx=cvV 0:=by
    ext i
    fin_cases i <;> rfl
  have hy:pI.symm SM.dy=cvV 1:=by
    ext i
    fin_cases i <;> rfl
  ext k
  rw [← zPF,Fin.sum_univ_three]
  fin_cases k <;> simp [zs3,zzE,
    zai.zdC,zae.zbV,zae.zbW,
    hx,hy] <;> ring
lemma zZU (T:Base→ Base) (χ a:Base→ ℝ) (x:Base):
    zcP T χ (fun y=> ![a y^2,0,0]) x=
      (χ x * (a (T x))^2) • zai.zdC (zzE T x):=by
  rw [zcP,ZT9,smul_smul]
end SR.JP
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
open zbh
namespace JP
lemma ZyR (T:Base→ Base) (x v:Base):
    za5 (zzE T x) (zac v)=(fderiv ℝ T x v) 0:=by
  have hv:v=v 0 • cvV 0 + v 1 • cvV 1:=by
    ext k
    fin_cases k <;> simp [cvV]
  conv_rhs=>rw [hv]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change (fderiv ℝ T x (cvV 0)) 0 * v 0 +
    (fderiv ℝ T x (cvV 1)) 0 * v 1=_
  ring
end JP
namespace FS.SmoothingAtlas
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
lemma Zb7 (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) {phi:M→ ℝ} {p:M}
    (hp:p∈ (chart (i:M)).source)
    (hphi:phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0))
    (v:TangentSpace pM p):
    mfderiv pM 𝓘(ℝ) phi p v=
      za5 (JP.zzE e (chart (i:M) p))
        (za9
          ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)):=by
  let f:JP.Base→ ℝ:=fun y=>e y 0
  have hf:ContDiff ℝ ∞ f:=(contDiff_pi.mp he 0)
  have hc:=(chart_smooth (i:M) p hp).contMDiffAt ((chart (i:M)).open_source.mem_nhds hp)
  rw [hphi.mfderiv_eq]
  change mfderiv pM 𝓘(ℝ) (f ∘ chart (i:M)) p v=_
  rw [mfderiv_comp p (hf.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,A.zZd i hp]
  change fderiv ℝ f (chart (i:M) p)
    ((EuclideanSpace.equiv (Fin 2) ℝ)
      ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v))=_
  rw [fderiv_apply (he.differentiable (by simp) _) 0]
  exact (JP.ZyR e _ _).symm
end FS.SmoothingAtlas
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zbh zai
local instance Xlo:NormedAddCommGroup TF:=inferInstance
local instance Xlp:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xlm: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xln: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xlq (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xlr (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDT (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (χ:JP.Base→ ℝ) (a:SM.Base→ ℝ)
    {phi:M→ ℝ} {p:M} (hp:p∈ (chart (i:M)).source)
    (hphi:phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0)):
    A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)) p=
      (A.outer i p * χ (chart (i:M) p) * (a (zas (i:M) e p))^2) •
        zgt phi p:=by
  ext v w
  rw [A.zoq i _ hp,zZU,map_smul]
  simp only [smul_apply,smul_eq_mul,zlY,zzn]
  rw [← A.Zb7 i e he hp hphi v,← A.Zb7 i e he hp hphi w]
  let dv:ℝ:=mfderiv pM 𝓘(ℝ) phi p v
  let dw:ℝ:=mfderiv pM 𝓘(ℝ) phi p w
  change A.outer i p * (χ (chart (i:M) p) * (a (zac (e (chart (i:M) p))))^2 *
    (dv * dw))=
    (A.outer i p * χ (chart (i:M) p) * (a (zac (e (chart (i:M) p))))^2) *
      (dv * dw)
  ring
lemma ZJj (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) {χ:JP.Base→ ℝ}
    (hχs:tsupport χ ⊆ e.source) {a:SM.Base→ ℝ}
    (ha0: ∀ x,0≤ a x) {D:Set M}
    (hDs:D ⊆ (zas (i:M) e).source)
    (hapos: ∀ x,0 < a x↔x∈ (zas (i:M) e) '' D)
    {f phi:M→ ℝ}
    (haf: ∀ p∈ D,a (zas (i:M) e p)=f p)
    (hfzero: ∀ p ∉ D,f p=0)
    (houter: ∀ p∈ D,A.outer i p=1)
    (hone: ∀ p∈ D,χ (chart (i:M) p)=1)
    (hphi: ∀ p∈ D,phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0)):
    A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y))=
      fun p=>(f p)^2 • zgt phi p:=by
  funext p
  by_cases hpD:p∈ D
  · rw [A.ZDT i e he χ a (hDs hpD).1 (hphi p hpD),
      houter p hpD,hone p hpD,haf p hpD,one_mul,one_mul]
  rw [hfzero p hpD,zero_pow (by decide:2≠ 0),zero_smul]
  by_cases hp:p∈ (chart (i:M)).source
  · have hzero:zcP e χ (fun q=> ![(a (zac q))^2,0,0])
        (chart (i:M) p)=0:=by
      by_cases hχ:χ (chart (i:M) p)=0
      · simp only [zcP,hχ,zero_smul]
      have hep:p∈ (zas (i:M) e).source:=
        ⟨hp,hχs (subset_tsupport χ hχ)⟩
      have ha:a (zas (i:M) e p)=0:=by
        apply le_antisymm _ (ha0 _)
        apply le_of_not_gt
        intro hpos
        obtain ⟨q,hq,heq⟩:=(hapos _).mp hpos
        have hqp:q=p:=(zas (i:M) e).injOn (hDs hq) hep heq
        exact hpD (hqp ▸ hq)
      rw [zZU]
      change (χ (chart (i:M) p) * (a (zas (i:M) e p))^2) • _=0
      rw [ha,zero_pow (by decide:2≠ 0),mul_zero,zero_smul]
    ext v w
    rw [A.zoq i _ hp,hzero,map_zero]
    simp
  · have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp only [zaL,ho,zero_smul]
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zbh zai
local instance XeC:NormedAddCommGroup TF:=inferInstance
local instance XeD:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XeA: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XeB: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XeE (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XeF (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZqG (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hDs:closure D ⊆ (zas (i:M) e).source)
    (hactive: ∀ p∈ closure D,A.weight i p≠ 0)
    {f phi:M→ ℝ} (hf:ContMDiff pM 𝓘(ℝ) ∞ f)
    (hf0: ∀ p,0≤ f p) (hfpos: ∀ p,0 < f p↔p∈ D)
    (hphi: ∀ p∈ D,phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0)):
    ∃ K:Set JP.Base,IsCompact K∧K ⊆ e.target∧
      A.zev i e K=closure D∧
      e.symm '' K ⊆ (A.zan i:Set JP.Base)∧
      (∀ p∈ closure D,e (chart (i:M) p)∈ K)∧
      (∀ y∈ K,A.zbk i (e.symm y)≠ 0)∧
      ∃ χ:JP.Base→ ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ∧
        tsupport χ ⊆ e.source∧(∀ x∈ e.symm '' K,χ x=1)∧
      ∃ a:SM.Base→ ℝ,ContDiff ℝ ∞ a∧(∀ x,0≤ a x)∧
        (∀ p∈ (zas (i:M) e).source,a (zas (i:M) e p)=f p)∧
        (∀ x,0 < a x↔x∈ (zas (i:M) e) '' D)∧
        (∀ x ∉ K,a (zac x)=0)∧
        A.zaL A.zap i
          (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y))=
          fun p=>(f p)^2 • zgt phi p:=by
  have hDc:IsCompact (closure D):=isClosed_closure.isCompact
  obtain ⟨K,hK,hKt,hSupport,hKA,hDK,hactiveK,χ,hχ,hχc,hχs,hχone⟩:=
    A.Zpx i e he hDc hDs hactive
  obtain ⟨a,ha,ha0,haf,hapos,_haoff⟩:=ZTM (i:M) e hi hDc hDs hf hf0 hfpos
  have hfzero (p:M) (hp:p ∉ D):f p=0:=
    le_antisymm (le_of_not_gt (fun hh=>hp ((hfpos p).mp hh))) (hf0 p)
  have hχD (p:M) (hp:p∈ D):χ (chart (i:M) p)=1:=by
    have hpe:chart (i:M) p∈ e.source:=(hDs (subset_closure hp)).2
    apply hχone
    exact ⟨e (chart (i:M) p),hDK p (subset_closure hp),e.left_inv hpe⟩
  have hzero (x:JP.Base) (hx:x ∉ K):a (zac x)=0:=by
    apply le_antisymm _ (ha0 _)
    apply le_of_not_gt
    intro hpos
    obtain ⟨p,hp,heq⟩:=(hapos _).mp hpos
    apply hx
    have heqx:=congrArg zac.symm heq
    change zac.symm (zac (e (chart (i:M) p)))=zac.symm (zac x) at heqx
    have hh:e (chart (i:M) p)=x:=by
      simpa only [zac.symm_apply_apply] using heqx
    exact hh ▸ hDK p (subset_closure hp)
  refine ⟨K,hK,hKt,hSupport,hKA,hDK,hactiveK,χ,hχ,hχc,hχs,hχone,a,ha,ha0,haf,hapos,hzero,?_⟩
  exact A.ZJj i e he hχs ha0
    (fun _ hp=>hDs (subset_closure hp)) hapos (fun p hp=>haf p (hDs (subset_closure hp)))
    hfzero (fun p hp=>A.outer_one i p (subset_tsupport _ (hactive p (subset_closure hp)))) hχD hphi
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh
 public def phaseWindow {V:Set SM.Base} (hV:IsOpen V):TopologicalSpace.Opens JP.Base:=
  ⟨zac ⁻¹' V,hV.preimage zac.continuous⟩
lemma Zci {V:Set SM.Base} (hV:IsOpen V):
    closure (phaseWindow hV:Set JP.Base)=zac ⁻¹' closure V:=
  (zac.toHomeomorph.preimage_closure V).symm
lemma ZIT {V:Set SM.Base} (hV:IsOpen V)
    (hVc:IsCompact (closure V)):IsCompact (closure (phaseWindow hV:Set JP.Base)):=by
  rw [Zci]
  exact zac.toHomeomorph.isCompact_preimage.mpr hVc
lemma ZIU {V:Set SM.Base} (hV:IsOpen V):
    zac '' closure (phaseWindow hV:Set JP.Base)=closure V:=by
  rw [Zci]
  exact Set.image_preimage_eq _ zac.surjective
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIP (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set JP.Base} (hKt:K ⊆ e.target)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    {y:JP.Base} (hy:y∈ K):
    ∃ p∈ A.zev i e K,zas (i:M) e p=zac y:=by
  obtain ⟨p,hp,hpy⟩:=hKA (mem_image_of_mem e.symm hy)
  have hps:=A.weight_support i hp
  refine ⟨p,?_,?_⟩
  · apply subset_closure
    exact ⟨e.symm y,mem_image_of_mem e.symm hy,by rw [← hpy,(chart (i:M)).left_inv hps]⟩
  · change zac (e (chart (i:M) p))=zac y
    rw [hpy,e.right_inv (hKt hy)]
lemma ZIQ (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set JP.Base} (hKt:K ⊆ e.target)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    {V:Set SM.Base} (hV:IsOpen V)
    (hCV:(zas (i:M) e) '' A.zev i e K ⊆ V):
    K ⊆ (phaseWindow hV:Set JP.Base):=by
  intro y hy
  obtain ⟨p,hp,heq⟩:=A.ZIP i e hKt hKA hy
  change zac y∈ V
  rw [← heq]
  exact hCV (mem_image_of_mem _ hp)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zbh SM RM zai VF
local instance XuF:NormedAddCommGroup TF:=inferInstance
local instance XuG:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XuD: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XuE: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XuH (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XuI (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public structure zjg (A:SmoothingAtlas M) (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (F:M→ Space) (amp phi:M→ ℝ) (D:Set M) where
  zgP:ContDiff ℝ ∞ e
  inverse_smooth:ContDiff ℝ ∞ e.symm
  outer: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)
  cover:(A.zan i:Set JP.Base) ⊆ e.source
  cutoff:JP.Base→ ℝ
  zoR:ContDiff ℝ ∞ cutoff
  cutoff_compact:HasCompactSupport cutoff
  cutoff_source:tsupport cutoff ⊆ e.source
  amplitude:SM.Base→ ℝ
  zgh:ContDiff ℝ ∞ amplitude
  amplitude_nonneg: ∀ x,0≤ amplitude x
  amplitude_surface: ∀ p∈ (zas (i:M) e).source,
    amplitude (zas (i:M) e p)=amp p
  amplitude_positive: ∀ x,0 < amplitude x↔x∈ (zas (i:M) e) '' D
  compactSet:Set JP.Base
  compact:IsCompact compactSet
  target:compactSet ⊆ e.target
  support:A.zev i e compactSet=closure D
  inverse_support:e.symm '' compactSet ⊆ (A.zan i:Set JP.Base)
  cutoff_one: ∀ x∈ e.symm '' compactSet,cutoff x=1
  amplitude_off: ∀ x ∉ compactSet,amplitude (zac x)=0
  compact_active: ∀ x∈ compactSet,A.zbk i (e.symm x)≠ 0
  closed_coordinates: ∀ p∈ closure D,e (chart (i:M) p)∈ compactSet
  source_closed:closure D ⊆ (zas (i:M) e).source
  active_closed: ∀ p∈ closure D,A.weight i p≠ 0
  window:TopologicalSpace.Opens JP.Base
  window_compact:IsCompact (closure (window:Set JP.Base))
  phase_window:MapsTo e e.source window
  support_window:compactSet ⊆ window
  region:Set SM.Base
  region_compact:IsCompact region
  window_region:zac '' closure (window:Set JP.Base) ⊆ region
  openRegion:Set SM.Base
  open_region:IsOpen openRegion
  zsQ:region ⊆ openRegion
  normal:SM.Base→ NF.Vec
  normal_smooth:ContDiffOn ℝ ∞ normal openRegion
  immersion: ∀ x∈ openRegion,Function.Injective (fderiv ℝ (A.zao i e.symm F) x)
  normal_properties: ∀ x∈ openRegion,
    zaa dx (A.zao i e.symm F) x ⬝ᵥ normal x=0∧
    zaa dy (A.zao i e.symm F) x ⬝ᵥ normal x=0∧normal x ⬝ᵥ normal x=1
  convexity: ∀ x∈ openRegion,0 < zcp
    (zcB (A.zao i e.symm F)) Prod.fst x dy dy
  boundary: ∀ x∈ region,amplitude x=0→
    zaf (A.zao i e.symm F) dy dy x≠ 0∧
    normalize (zaf (A.zao i e.symm F) dy dy x)≠ -normal x
  tensor:A.zaL A.zap i
    (fun y=>zaU (zcP e cutoff (fun q=> ![(amplitude (zac q))^2,0,0]) y))=
      fun p=>(amp p)^2 • SmoothingAtlas.zgt phi p
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZS9 (i:A.centers) {F:M→ Space}
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (hcover:(A.zan i:Set JP.Base) ⊆ e.source)
    {D:Set M} (hDs:closure D ⊆ (zas (i:M) e).source)
    (hactive: ∀ p∈ closure D,A.weight i p≠ 0)
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p) (hamppos: ∀ p,0 < amp p↔p∈ D)
    (hphi: ∀ p∈ D,phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0))
    {V U:Set SM.Base} (hV:IsOpen V) (hVc:IsCompact (closure V))
    (hDV:(zas (i:M) e) '' closure D ⊆ V)
    (heV:MapsTo e e.source (zac ⁻¹' V))
    (hU:IsOpen U) (hVU:closure V ⊆ U)
    {n:SM.Base→ NF.Vec} (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ x∈ U,Function.Injective (fderiv ℝ (A.zao i e.symm F) x))
    (hN: ∀ x∈ U,zaa dx (A.zao i e.symm F) x ⬝ᵥ n x=0∧
      zaa dy (A.zao i e.symm F) x ⬝ᵥ n x=0∧n x ⬝ᵥ n x=1)
    (hH: ∀ x∈ U,0 < zcp
      (zcB (A.zao i e.symm F)) Prod.fst x dy dy)
    (hb: ∀ x∈ closure V \ (zas (i:M) e) '' D,
      zaf (A.zao i e.symm F) dy dy x≠ 0∧
      normalize (zaf (A.zao i e.symm F) dy dy x)≠ -n x):
    Nonempty (zjg A i e F amp phi D):=by
  obtain ⟨K,hK,hKt,hs,hKA,hDK,hKa,χ,hχ,hχc,hχs,hχone,a,ha,ha0,haf,hapos,haoff,htensor⟩:=
    A.ZqG i e he hi hDs hactive hamp hamp0 hamppos hphi
  have hKS:K ⊆ (phaseWindow hV:Set JP.Base):=by
    apply A.ZIQ i e hKt hKA hV
    rwa [hs]
  refine ⟨{
    zgP:=he,inverse_smooth:=hi,
    outer:=houter,cover:=hcover,cutoff:=χ,zoR:=hχ,
    cutoff_compact:=hχc,cutoff_source:=hχs,amplitude:=a,zgh:=ha,
    amplitude_nonneg:=ha0,amplitude_surface:=haf,amplitude_positive:=hapos,
    compactSet:=K,compact:=hK,target:=hKt,support:=hs,inverse_support:=hKA,
    cutoff_one:=hχone,amplitude_off:=haoff,compact_active:=hKa,
    closed_coordinates:=hDK,source_closed:=hDs,active_closed:=hactive,
    window:=phaseWindow hV,window_compact:=ZIT hV hVc,
    phase_window:=heV,support_window:=hKS,region:=closure V,region_compact:=hVc,
    window_region:= ?_,openRegion:=U,open_region:=hU,zsQ:=hVU,
    normal:=n,normal_smooth:=hn,immersion:=hI,normal_properties:=hN,
    convexity:=hH,boundary:= ?_,tensor:=htensor }⟩
  · rw [ZIU]
  · intro x hx ha0x
    apply hb x ⟨hx,?_⟩
    intro hin
    have hp:=(hapos x).mpr hin
    rw [ha0x] at hp
    exact lt_irrefl _ hp
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZqD (j:B.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D) (hqD:(j:M)∈ D)
    (hDs:closure D ⊆ (zas (j:M) e).source)
    {Ω:Set Base} (hΩ:IsOpen Ω)
    (hDΩ:(zas (j:M) e) '' closure D ⊆ Ω)
    (hΩe:Ω ⊆ (zas (j:M) e).target)
    (hactive: ∀ x∈ Ω,B.weight j ((zas (j:M) e).symm x)≠ 0)
    {localPhase:Base→ ℝ} (hlocalPhase:ContDiff ℝ ∞ localPhase)
    (hphase: ∀ x,(JP.zg7 e x).1=localPhase x)
    (hconvex: ∀ x∈ Ω,∀ v:Base,v≠ 0→
      0 < zcp (zbP g (j:M)) localPhase
        (ccV (j:M) ((zas (j:M) e).symm x)) v v)
    (hboundary: ∀ x∈ frontier ((zas (j:M) e) '' D),
      zaf (B.zao j e.symm F) dy dy x≠ 0∧
      normalize (zaf (B.zao j e.symm F) dy dy x)≠ -n.inPhase (j:M) e x)
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p) (hamppos: ∀ p,0 < amp p↔p∈ D)
    (hphi: ∀ p∈ D,phi=ᶠ[𝓝 p] (fun q=>(e (chart (j:M) q)) 0)):
    ∃ (A:SmoothingAtlas M) (i:A.centers)
      (f:OpenPartialHomeomorph JP.Base JP.Base),
      (i:M)=(j:M)∧(∀ x,f x=e x)∧(∀ x,f.symm x=e.symm x)∧
      Nonempty (zjg A i f F amp phi D):=by
  obtain ⟨V,A,i,f,U,hV,hVc,hDV,hVΩ,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,
      hU,hVU,_hUΩ,hn,hI,hN,hH,hb⟩:=B.ZjY j hF n e he hi
    hD hqD hDs hΩ hDΩ hΩe hactive hlocalPhase hphase hconvex hboundary
  have hE:(zas (i:M) f:M→ Base)=zas (j:M) e:=by
    funext p
    simp only [zG0,hij,hfe]
  have hph:(fun q=>(f (chart (i:M) q)) 0)=(fun q=>(e (chart (j:M) q)) 0):=by
    funext p
    rw [hij,hfe]
  refine ⟨A,i,f,hij,hfe,hfi,?_⟩
  apply A.ZS9 i f hfs hfis houter hcover hDf
    (fun p hp=>(hw p hp).ne') hamp hamp0 hamppos
    (by simpa only [hph] using hphi) hV hVc
    (by simpa only [hE] using hDV) hsource hU hVU hn hI hN hH
  simpa only [hE] using hb
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open zbh SM RM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma ZS2
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F) {r r₀ R:ℝ} (hr:0 < r)
    (hrr₀:r^2 < r₀^2) (hrR:r < R)
    (hpos: ∀ p,0 < B.weight c.index p↔p∈ zcf (c.index:M) r₀)
    (hreg:zbU (c.index:M) r ⊆ (ccV (c.index:M)).target)
    (hfront:c.carrier=zcL (c.index:M) r)
    (hcover: ∀ x∈ zbU (c.index:M) r,zac.symm x∈ c.phase.source)
    {localPhase:Base→ ℝ} (hlocalPhase:ContDiff ℝ ∞ localPhase)
    (hphase: ∀ x,(JP.zg7 c.phase x).1=localPhase x)
    (hconvex: ∀ p∈ tsupport (B.weight c.index),
      ‖ccV (c.index:M) p-ccV (c.index:M) (c.index:M)‖ ≤ R→
      ∀ v:Base,v≠ 0→ 0 < zcp (zbP g (c.index:M))
        localPhase (ccV (c.index:M) p) v v)
    (hboundary: ∀ p∈ c.carrier,c.second F p≠ 0∧
      sC (n.vector p)≠ -normalize (c.second F p))
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p)
    (hamppos: ∀ p,0 < amp p↔p∈ zcf (c.index:M) r)
    (hphi: ∀ p∈ zcf (c.index:M) r,
      phi=ᶠ[𝓝 p] (fun q=>(c.phase (chart (c.index:M) q)) 0)):
    ∃ (A:SmoothingAtlas M) (i:A.centers)
      (e:OpenPartialHomeomorph JP.Base JP.Base),
      (i:M)=(c.index:M)∧(∀ x,e x=c.phase x)∧(∀ x,e.symm x=c.phase.symm x)∧
      Nonempty (zjg A i e F amp phi (zcf (c.index:M) r)):=by
  let D:=zcf (c.index:M) r
  have hD:IsOpen D:=zvU (c.index:M) r
  have hDs:closure D ⊆ (zas (c.index:M) c.phase).source:=
    B.zSu c.index hr hreg c.phase hcover
  have hDj:(c.index:M)∈ D:=by
    refine ⟨?_,?_⟩
    · rw [zcD]
      exact mem_chart_source Plane (c.index:M)
    · change zcn (ccV (c.index:M) (c.index:M))
        (ccV (c.index:M) (c.index:M)) < r^2
      simp only [zcn,sub_self,zero_pow (by decide:2≠ 0),add_zero]
      exact sq_pos_of_pos hr
  have hclosed (p:M) (hp:p∈ closure D):
      p∈ (ccV (c.index:M)).source∧
        zcn (ccV (c.index:M) (c.index:M))
          (ccV (c.index:M) p)≤ r^2:=by
    have hc:closure D=zdW (c.index:M) r:=
      zyN (c.index:M) hr hreg
    exact (zpP (c.index:M) hreg p).mp (hc ▸ hp)
  have hw (p:M) (hp:p∈ closure D):B.weight c.index p≠ 0:=by
    apply ne_of_gt ((hpos p).mpr ?_)
    exact ⟨(hclosed p hp).1,((hclosed p hp).2).trans_lt hrr₀⟩
  have hsmall (p:M) (hp:p∈ closure D):
      ‖ccV (c.index:M) p-ccV (c.index:M) (c.index:M)‖ < R:=by
    have hh:=zyP (hclosed p hp).2
    rw [abs_of_pos hr] at hh
    exact hh.trans_lt hrR
  obtain ⟨Ω,hΩ,hDΩ,hΩe,hΩprop⟩:=B.ZJc c.index c.phase hDs hw hsmall
  have hcv: ∀ x∈ Ω,∀ v:Base,v≠ 0→
      0 < zcp (zbP g (c.index:M)) localPhase
        (ccV (c.index:M) ((zas (c.index:M) c.phase).symm x)) v v:=by
    intro x hx v hv
    exact hconvex _ (subset_tsupport _ (hΩprop x hx).1) (hΩprop x hx).2.le v hv
  have hb:=c.ZzA hD hDs
    (hfront.trans (zSg (c.index:M) hr hreg).symm) n hboundary
  exact B.ZqD c.index hF n c.phase c.smooth c.inverse_smooth
    hD hDj hDs hΩ hDΩ hΩe (fun x hx=>(hΩprop x hx).1)
    hlocalPhase hphase hcv hb hamp hamp0 hamppos hphi
end zcb
end SR.FS
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.RM
open SM
private lemma znf {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f) (v:Base):
    ContDiff ℝ ∞ (zaa v f):=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
private lemma zY0 {U:Set Base}
    {E F G a b c d:Base→ ℝ} (hE:ContinuousOn E U) (hF:ContinuousOn F U)
    (hG:ContinuousOn G U) (ha:ContinuousOn a U) (hb:ContinuousOn b U)
    (hc:ContinuousOn c U) (hd:ContinuousOn d U)
    (hdet: ∀ x∈ U,E x*G x-(F x)^2≠ 0):
    ContinuousOn (fun x=>zug (E x) (F x) (G x) (a x) (b x) (c x) (d x)) U:=
  ((((hG.mul ha).mul hc).sub (hF.mul ((ha.mul hd).add (hb.mul hc)))).add
    ((hE.mul hb).mul hd)).div ((hE.mul hG).sub (hF.pow 2)) hdet
lemma zUo {U:Set Base} {E F G:Base→ ℝ}
    (hE:ContDiff ℝ ∞ E) (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    (hdet: ∀ x∈ U,E x*G x-(F x)^2≠ 0):
    ContinuousOn (zco E F G) U:=by
  have he₁:=(znf hE dx).continuous.continuousOn (s:=U)
  have he₂:=(znf hE dy).continuous.continuousOn (s:=U)
  have hf₁:=(znf hF dx).continuous.continuousOn (s:=U)
  have hf₂:=(znf hF dy).continuous.continuousOn (s:=U)
  have hg₁:=(znf hG dx).continuous.continuousOn (s:=U)
  have hg₂:=(znf hG dy).continuous.continuousOn (s:=U)
  have hraw:ContinuousOn (fun p=>(2*zaa dx (zaa dy F) p-
      zaa dy (zaa dy E) p-zaa dx (zaa dx G) p)/2) U:=by
    exact ((continuousOn_const.mul
      (znf (znf hF dy) dx).continuous.continuousOn).sub
      (znf (znf hE dy) dy).continuous.continuousOn |>.sub
      (znf (znf hG dx) dx).continuous.continuousOn).div_const 2
  exact (hraw.sub (zY0 hE.continuous.continuousOn
    hF.continuous.continuousOn hG.continuous.continuousOn (he₁.div_const 2)
    (hf₁.sub (he₂.div_const 2)) (hf₂.sub (hg₁.div_const 2)) (hg₂.div_const 2) hdet)).add
    (zY0 hE.continuous.continuousOn
      hF.continuous.continuousOn hG.continuous.continuousOn (he₂.div_const 2)
      (hg₁.div_const 2) (he₂.div_const 2) (hg₁.div_const 2) hdet)
lemma Xeb {C:Set Base} (hC:IsCompact C)
    {E F G:Base→ ℝ} (hE:ContDiff ℝ ∞ E) (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    (hdet: ∀ x∈ C,E x*G x-(F x)^2≠ 0):
    ∃ K:ℝ,1≤ K∧ ∀ H:RField 4,ContDiff ℝ ∞ H→ ∀ p∈ C,
      NF.gramDet (zaa dx H p) (zaa dy H p)≠ 0→
      zaq H dx dx=ᶠ[𝓝 p] E→ zaq H dx dy=ᶠ[𝓝 p] F→
      zaq H dy dy=ᶠ[𝓝 p] G→
      |zaf H dx dx p ⬝ᵥ zaf H dy dy p-
        zaf H dx dy p ⬝ᵥ zaf H dx dy p| ≤ K:=by
  have hc:=zUo hE hF hG hdet
  obtain ⟨B,hB⟩:=(hC.image_of_continuousOn hc.abs).bddAbove
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro H hH p hp hD he hf hg
  rw [ZzI hH p hD he hf hg]
  exact (hB (mem_image_of_mem _ hp)).trans (le_max_right _ _)
end SR.RM
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open RM zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Xef (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    (g:SmoothMetric M) {C:Set SM.Base} (hC:IsCompact C)
    (hactive: ∀ x∈ C,A.zbk i (T (zac.symm x))≠ 0)
    (hdet: ∀ x∈ C,A.zbC i T g x 0 * A.zbC i T g x 2 -
      (A.zbC i T g x 1)^2≠ 0):
    ∃ B:ℝ,1≤ B∧ ∀ F:M→ Space,IsSmoothIsometricImmersion M g F→ ∀ x∈ C,
      |zco (zaq (A.zao i T F) SM.dx SM.dx)
        (zaq (A.zao i T F) SM.dx SM.dy)
        (zaq (A.zao i T F) SM.dy SM.dy) x| ≤ B:=by
  have hm:=A.zNh i hT g
  have hc:=zUo (contDiff_pi.mp hm 0) (contDiff_pi.mp hm 1)
    (contDiff_pi.mp hm 2) hdet
  obtain ⟨B,hB⟩:=(hC.image_of_continuousOn hc.abs).bddAbove
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro F hF x hx
  rw [A.zsF i hT hF (hactive x hx)]
  exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.RM
open SM
private lemma zng {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f) (v:Base):
    ContDiff ℝ ∞ (zaa v f):=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
private lemma zY1 {U:Set Base}
    {E F G a b c d:Base→ ℝ} (hE:ContDiffOn ℝ ∞ E U) (hF:ContDiffOn ℝ ∞ F U)
    (hG:ContDiffOn ℝ ∞ G U) (ha:ContDiffOn ℝ ∞ a U) (hb:ContDiffOn ℝ ∞ b U)
    (hc:ContDiffOn ℝ ∞ c U) (hd:ContDiffOn ℝ ∞ d U)
    (hdet: ∀ x∈ U,E x*G x-(F x)^2≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zug (E x) (F x) (G x) (a x) (b x) (c x) (d x)) U:=
  ((((hG.mul ha).mul hc).sub (hF.mul ((ha.mul hd).add (hb.mul hc)))).add
    ((hE.mul hb).mul hd)).div ((hE.mul hG).sub (hF.pow 2)) hdet
lemma ZrB {U:Set Base} {E F G:Base→ ℝ}
    (hE:ContDiff ℝ ∞ E) (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    (hdet: ∀ x∈ U,E x*G x-(F x)^2≠ 0):
    ContDiffOn ℝ ∞ (zco E F G) U:=by
  have he₁:=(zng hE dx).contDiffOn (s:=U)
  have he₂:=(zng hE dy).contDiffOn (s:=U)
  have hf₁:=(zng hF dx).contDiffOn (s:=U)
  have hf₂:=(zng hF dy).contDiffOn (s:=U)
  have hg₁:=(zng hG dx).contDiffOn (s:=U)
  have hg₂:=(zng hG dy).contDiffOn (s:=U)
  have hraw:ContDiffOn ℝ ∞ (fun p=>(2*zaa dx (zaa dy F) p-
      zaa dy (zaa dy E) p-zaa dx (zaa dx G) p)/2) U:=by
    exact ((contDiffOn_const.mul
      (zng (zng hF dy) dx).contDiffOn).sub
      (zng (zng hE dy) dy).contDiffOn |>.sub
      (zng (zng hG dx) dx).contDiffOn).div_const 2
  exact (hraw.sub (zY1 hE.contDiffOn
    hF.contDiffOn hG.contDiffOn (he₁.div_const 2)
    (hf₁.sub (he₂.div_const 2)) (hf₂.sub (hg₁.div_const 2)) (hg₂.div_const 2) hdet)).add
    (zY1 hE.contDiffOn
      hF.contDiffOn hG.contDiffOn (he₂.div_const 2)
      (hg₁.div_const 2) (he₂.div_const 2) (hg₁.div_const 2) hdet)
end SR.RM
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open RM zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zct (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    (g:SmoothMetric M) {C:Set SM.Base} (hC:IsCompact C)
    (hactive: ∀ x∈ C,A.zbk i (T (zac.symm x))≠ 0)
    (hdet: ∀ x∈ C,A.zbC i T g x 0 * A.zbC i T g x 2 -
      (A.zbC i T g x 1)^2≠ 0):
    ∃ V:Set SM.Base,IsOpen V∧C ⊆ V∧
    ∃ k:SM.Base→ ℝ,ContDiff ℝ ∞ k∧
      (∀ x∈ V,k x=zco (fun y=>A.zbC i T g y 0)
        (fun y=>A.zbC i T g y 1) (fun y=>A.zbC i T g y 2) x)∧
    ∃ B:ℝ,1≤ B∧(∀ x∈ C,|k x| ≤ B)∧
      ∀ F:M→ Space,IsSmoothIsometricImmersion M g F→ ∀ x∈ C,
        zco (zaq (A.zao i T F) SM.dx SM.dx)
          (zaq (A.zao i T F) SM.dx SM.dy)
          (zaq (A.zao i T F) SM.dy SM.dy) x=k x:=by
  let D:=fun x=>A.zbC i T g x 0 * A.zbC i T g x 2 -
    (A.zbC i T g x 1)^2
  let U:Set SM.Base:={x | D x≠ 0}
  have hm:=A.zNh i hT g
  have hd:Continuous D:=((contDiff_pi.mp hm 0).mul (contDiff_pi.mp hm 2) |>.sub
    ((contDiff_pi.mp hm 1).pow 2)).continuous
  have hU:IsOpen U:=isOpen_ne.preimage hd
  have hCU:C ⊆ U:=hdet
  have hkg:=ZrB (contDiff_pi.mp hm 0) (contDiff_pi.mp hm 1)
    (contDiff_pi.mp hm 2) (show ∀ x∈ U,D x≠ 0 from fun _ hx=>hx)
  obtain ⟨V,hV,hCV,_,k,hk,heq⟩:=zax.zfT hC hU hCU hkg
  obtain ⟨B,hB⟩:=(hC.image hk.continuous.abs).bddAbove
  refine ⟨V,hV,hCV,k,hk,heq,max 1 B,le_max_left _ _,?_,?_⟩
  · intro x hx
    exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · intro F hF x hx
    rw [A.zsF i hT hF (hactive x hx)]
    exact (heq (hCV hx)).symm
end SmoothingAtlas
end SR.FS
end
section
open Set
namespace SR
variable {X ι κ:Type*} [TopologicalSpace X] [T2Space X] [Fintype ι] [Fintype κ]
lemma Zx9 (x:ι→ X) (hx:Function.Injective x)
    (left right:ι→ κ) (C:κ→ Set X) (hC: ∀ k,IsClosed (C k))
    (honly: ∀ i k,x i∈ C k→ k=left i ∨ k=right i)
    (V:ι→ Set X) (hV: ∀ i,IsOpen (V i)) (hxV: ∀ i,x i∈ V i):
    ∃ O:ι→ Set X,(∀ i,IsOpen (O i))∧(∀ i,x i∈ O i)∧
      (∀ i,O i ⊆ V i)∧Pairwise (fun i j=>Disjoint (O i) (O j))∧
      ∀ i k y,y∈ O i→ y∈ C k→ k=left i ∨ k=right i:=by
  classical
  obtain ⟨W,hW,hdisj⟩:=(Set.finite_range x).t2_separation
  let O:ι→ Set X:=fun i=>W (x i) ∩ V i ∩
    ⋂ k:κ,if k=left i ∨ k=right i then univ else (C k)ᶜ
  have hopen (i:ι):IsOpen (O i):=by
    apply ((hW (x i)).2.inter (hV i)).inter
    apply isOpen_iInter_of_finite
    intro k
    split_ifs
    · exact isOpen_univ
    · exact (hC k).isOpen_compl
  have hmem (i:ι):x i∈ O i:=by
    refine ⟨⟨(hW (x i)).1,hxV i⟩,?_⟩
    apply mem_iInter.mpr
    intro k
    split_ifs with h
    · trivial
    · exact fun hc=>h (honly i k hc)
  refine ⟨O,hopen,hmem,(fun i y hy=>hy.1.2),?_,?_⟩
  · intro i j hij
    exact (hdisj (mem_range_self i) (mem_range_self j) (fun h=>hij (hx h))).mono
      (fun y hy=>hy.1.1) (fun y hy=>hy.1.1)
  · intro i k y hy hyC
    by_contra h
    have hy':=mem_iInter.mp hy.2 k
    simp only [h,ite_false,mem_compl_iff] at hy'
    exact hy' hyC
end SR
end
section
open Set
open scoped ContDiff
namespace SR.VF
variable {E F ι:Type*}
public def zt0 [AddCommGroup F] (s:Finset ι) (n:E→ F) (g:ι→ E→ F):E→ F:=
  fun x=>n x + ∑ i∈ s,(g i x - n x)
lemma ZxH
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s:Finset ι} {n:E→ F}
    {g:ι→ E→ F} {U:Set E} (hn:ContDiffOn ℝ ∞ n U)
    (hg: ∀ i∈ s,ContDiffOn ℝ ∞ (g i) U):
    ContDiffOn ℝ ∞ (zt0 s n g) U:=by
  exact hn.add (ContDiffOn.sum fun i hi=>(hg i hi).sub hn)
lemma zWS [AddCommGroup F] [DecidableEq ι] {s:Finset ι} {n:E→ F}
    {g:ι→ E→ F} {O:ι→ Set E}
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (O i) (O j))
    (hext: ∀ i∈ s,∀ x ∉ O i,g i x=n x)
    {i:ι} (hi:i∈ s) {x:E} (hx:x∈ O i):
    zt0 s n g x=g i x:=by
  have hz: ∀ j∈ s,j≠ i→ g j x-n x=0:=by
    intro j hj hji
    apply sub_eq_zero.mpr
    apply hext j hj x
    intro hxj
    exact Set.disjoint_left.mp (hdisj hj hi hji) hxj hx
  unfold zt0
  rw [Finset.sum_eq_single i (fun j hj hji=>hz j hj hji) (by simp [hi])]
  abel
lemma zWR [AddCommGroup F] {s:Finset ι} {n:E→ F}
    {g:ι→ E→ F} {O:ι→ Set E}
    (hext: ∀ i∈ s,∀ x ∉ O i,g i x=n x)
    {x:E} (hx: ∀ i∈ s,x ∉ O i):
    zt0 s n g x=n x:=by
  unfold zt0
  have hz: ∑ i∈ s,(g i x-n x)=0:=Finset.sum_eq_zero fun i hi=>by
    rw [hext i hi x (hx i hi),sub_self]
  rw [hz,add_zero]
lemma ZxG [AddCommGroup F] [DecidableEq ι] {s:Finset ι} {n:E→ F}
    {g:ι→ E→ F} {O:ι→ Set E} {U:Set E} {P:E→ F→ Prop}
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (O i) (O j))
    (hext: ∀ i∈ s,∀ x ∉ O i,g i x=n x)
    (hn: ∀ x∈ U,P x (n x))
    (hg: ∀ i∈ s,∀ x∈ U ∩ O i,P x (g i x)):
    ∀ x∈ U,P x (zt0 s n g x):=by
  intro x hx
  by_cases hex: ∃ i∈ s,x∈ O i
  · obtain ⟨i,hi,hxi⟩:=hex
    rw [zWS hdisj hext hi hxi]
    exact hg i hi x ⟨hx,hxi⟩
  · have hout: ∀ i∈ s,x ∉ O i:=by
      intro i hi hxi
      exact hex ⟨i,hi,hxi⟩
    rw [zWR hext hout]
    exact hn x hx
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
lemma Ziq {n p:Vec} (hp:0 < p ⬝ᵥ n):
    n≠ -normalize p:=by
  intro he
  have h:=zsv hp
  rw [he,dotProduct_neg,zo8 (zux hp)] at h
  norm_num at h
lemma Zj1 {n p q:Vec} (hn:n ⬝ᵥ n=1)
    (hchoice:(0 < p ⬝ᵥ n∧0 < q ⬝ᵥ n) ∨
      (0 < p ⬝ᵥ q∧ ∃ m:Vec,n ⬝ᵥ m=0∧0 < p ⬝ᵥ m∧0 < q ⬝ᵥ m)):
    ∃ γ:ℝ→ Vec,ContDiffOn ℝ ∞ γ (Icc (0:ℝ) 1)∧γ 0=n∧
      (∀ t∈ Icc (0:ℝ) 1,
        γ t ⬝ᵥ γ t=1∧γ t≠ -normalize p∧γ t≠ -normalize q∧
        ∀ v:Vec,v ⬝ᵥ n=0→ v ⬝ᵥ p=0→ v ⬝ᵥ γ t=0)∧
      0 < p ⬝ᵥ γ 1∧0 < q ⬝ᵥ γ 1:=by
  rcases hchoice with hpos | ⟨hacute,m,hnm,hpm,hqm⟩
  · refine ⟨fun _=>n,contDiffOn_const,rfl,?_,hpos.1,hpos.2⟩
    exact fun _ _=>⟨hn,Ziq hpos.1,
      Ziq hpos.2,fun _ hv _=>hv⟩
  · let γ:ℝ→ Vec:=fun t=>first n (normalize p) t
    have hγ:ContDiffOn ℝ ∞ γ (Icc (0:ℝ) 1):=by
      intro t ht
      exact (zVa
        (n:=fun _:ℝ=>n) (p:=fun _:ℝ=>p) (m:=fun _:ℝ=>m)
        contDiffAt_const contDiffAt_const contDiffAt_id hn hnm hpm ht).contDiffWithinAt
    refine ⟨γ,hγ,zzF hn,?_,?_⟩
    · intro t ht
      obtain ⟨hunit,hp,hq⟩:=zKc hn hnm hpm hqm ht
      refine ⟨hunit,hp,hq,?_⟩
      intro v hvn hvp
      change v ⬝ᵥ normalize (blend n (normalize p) t)=0
      apply zjR
      simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul,hvn,
        show v ⬝ᵥ normalize p=0 from zjR hvp,mul_zero,add_zero]
    · exact zU9 hpm hacute
end SR.VF
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZS3 {U W:Set E} (hU:IsOpen U) (hW:IsOpen W)
    (hWU:W ⊆ U) {n p q m:E→ Vec} {χ:E→ ℝ}
    (hn:ContDiffOn ℝ ∞ n U) (hp:ContDiffOn ℝ ∞ p W)
    (hχ:ContDiff ℝ ∞ χ) (hχrange: ∀ x,χ x∈ Icc (0:ℝ) 1)
    (hχsupport:tsupport χ ⊆ W) (hnunit: ∀ x∈ U,n x ⬝ᵥ n x=1)
    (hgeom: ∀ x∈ W,n x ⬝ᵥ m x=0∧0 < p x ⬝ᵥ m x∧
      0 < q x ⬝ᵥ m x∧0 < p x ⬝ᵥ q x):
    let g:=fun x=>first (n x) (normalize (p x)) (χ x)
    ContDiffOn ℝ ∞ g U∧
      (∀ x∈ U,g x ⬝ᵥ g x=1)∧
      (∀ x∈ U,x ∉ tsupport χ→ g x=n x)∧
      (∀ x∈ W,g x≠ -normalize (p x)∧g x≠ -normalize (q x))∧
      (∀ x∈ W,χ x=1→ 0 < p x ⬝ᵥ g x∧0 < q x ⬝ᵥ g x)∧
      (∀ x∈ U,∀ v:Vec,v ⬝ᵥ n x=0→ v ⬝ᵥ p x=0→ v ⬝ᵥ g x=0):=by
  dsimp only
  have hzero (x:E) (hx:x ∉ tsupport χ):χ x=0:=by
    by_contra he
    exact hx (subset_tsupport χ (Function.mem_support.mpr he))
  have heq (x:E) (hxU:x∈ U) (hx:x ∉ tsupport χ):
      first (n x) (normalize (p x)) (χ x)=n x:=by
    rw [hzero x hx,zzF (hnunit x hxU)]
  refine ⟨?_,?_,heq,?_,?_,?_⟩
  · intro x hxU
    by_cases hxW:x∈ W
    · exact (zVa
        (hn.contDiffAt (hU.mem_nhds hxU)) (hp.contDiffAt (hW.mem_nhds hxW))
        hχ.contDiffAt (hnunit x hxU) (hgeom x hxW).1 (hgeom x hxW).2.1
        (hχrange x)).contDiffWithinAt
    · have hx:x ∉ tsupport χ:=fun h=>hxW (hχsupport h)
      apply ((hn.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx,hU.mem_nhds hxU] with y hy hyU
      simp only [Pi.zero_apply] at hy
      rw [hy,zzF (hnunit y hyU)]
  · intro x hxU
    by_cases hxW:x∈ W
    · exact (zKc (hnunit x hxU) (hgeom x hxW).1
        (hgeom x hxW).2.1 (hgeom x hxW).2.2.1 (hχrange x)).1
    · rw [heq x hxU (fun h=>hxW (hχsupport h))]
      exact hnunit x hxU
  · intro x hx
    exact (zKc (hnunit x (hWU hx)) (hgeom x hx).1
      (hgeom x hx).2.1 (hgeom x hx).2.2.1 (hχrange x)).2
  · intro x hx hχx
    rw [hχx]
    exact zU9 (hgeom x hx).2.1 (hgeom x hx).2.2.2
  · intro x _ v hvn hvp
    change v ⬝ᵥ normalize (blend (n x) (normalize (p x)) (χ x))=0
    apply zjR
    simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul,hvn,
      show v ⬝ᵥ normalize (p x)=0 from zjR hvp,mul_zero,add_zero]
end SR.VF
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Ztn {U:Set E} (hU:IsOpen U)
    {n p q:E→ Vec} (hn:ContDiffOn ℝ ∞ n U)
    (hp:ContDiffOn ℝ ∞ p U) (hq:ContDiffOn ℝ ∞ q U)
    (hunit: ∀ x∈ U,n x ⬝ᵥ n x=1) {x:E} (hx:x∈ U) {w:Vec}
    (hnw:n x ⬝ᵥ w=0) (hpw:0 < p x ⬝ᵥ w) (hqw:0 < q x ⬝ᵥ w)
    (hpq:0 < p x ⬝ᵥ q x):
    ∃ W:Set E,IsOpen W∧x∈ W∧W ⊆ U∧
      ∃ m:E→ Vec,ContDiffOn ℝ ∞ m U∧
        ∀ y∈ W,n y ⬝ᵥ m y=0∧0 < p y ⬝ᵥ m y∧
          0 < q y ⬝ᵥ m y∧0 < p y ⬝ᵥ q y:=by
  let m:E→ Vec:=fun y=>w-(n y ⬝ᵥ w) • n y
  have hm:ContDiffOn ℝ ∞ m U:=
    contDiffOn_const.sub ((zjS hn contDiffOn_const).smul hn)
  have hmx:m x=w:=by simp [m,hnw]
  have hP: ∀ᶠ y in 𝓝 x,0 < p y ⬝ᵥ m y:=
    ((zjS hp hm).contDiffAt (hU.mem_nhds hx)).continuousAt
      (Ioi_mem_nhds (by simpa only [hmx] using hpw))
  have hQ: ∀ᶠ y in 𝓝 x,0 < q y ⬝ᵥ m y:=
    ((zjS hq hm).contDiffAt (hU.mem_nhds hx)).continuousAt
      (Ioi_mem_nhds (by simpa only [hmx] using hqw))
  have hPQ: ∀ᶠ y in 𝓝 x,0 < p y ⬝ᵥ q y:=
    ((zjS hp hq).contDiffAt (hU.mem_nhds hx)).continuousAt (Ioi_mem_nhds hpq)
  have hnb:{y | y∈ U∧0 < p y ⬝ᵥ m y∧0 < q y ⬝ᵥ m y∧0 < p y ⬝ᵥ q y}∈ 𝓝 x:=by
    filter_upwards [hU.mem_nhds hx,hP,hQ,hPQ] with y hy hyP hyQ hyPQ
    exact ⟨hy,hyP,hyQ,hyPQ⟩
  obtain ⟨W,hsub,hW,hxW⟩:=mem_nhds_iff.mp hnb
  refine ⟨W,hW,hxW,fun y hy=>(hsub hy).1,m,hm,?_⟩
  intro y hy
  obtain ⟨hyU,hyP,hyQ,hyPQ⟩:=hsub hy
  refine ⟨?_,hyP,hyQ,hyPQ⟩
  simp only [m,dotProduct_sub,dotProduct_smul,smul_eq_mul,hunit y hyU,mul_one,sub_self]
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma ZDx {U O:Set E} (hU:IsOpen U) (hO:IsOpen O)
    {n p q:E→ Vec} (hn:ContDiffOn ℝ ∞ n U)
    (hp:ContDiffOn ℝ ∞ p U) (hq:ContDiffOn ℝ ∞ q U)
    (hunit: ∀ y∈ U,n y ⬝ᵥ n y=1) {x:E} (hx:x∈ U) (hxO:x∈ O)
    {w:Vec} (hnw:n x ⬝ᵥ w=0) (hpw:0 < p x ⬝ᵥ w)
    (hqw:0 < q x ⬝ᵥ w) (hpq:0 < p x ⬝ᵥ q x):
    ∃ g:E→ Vec,ContDiffOn ℝ ∞ g U∧
      (∀ y∈ U,g y ⬝ᵥ g y=1)∧
      (∀ y∈ U,y ∉ O→ g y=n y)∧
      (∀ y∈ U,n y≠ -normalize (p y)→ g y≠ -normalize (p y))∧
      (∀ y∈ U,n y≠ -normalize (q y)→ g y≠ -normalize (q y))∧
      (∀ y∈ U,∀ v:Vec,v ⬝ᵥ n y=0→ v ⬝ᵥ p y=0→ v ⬝ᵥ g y=0)∧
      0 < p x ⬝ᵥ g x∧0 < q x ⬝ᵥ g x:=by
  obtain ⟨W,hW,hxW,hWU,m,_,hgeom⟩:=
    Ztn hU hn hp hq hunit hx hnw hpw hqw hpq
  obtain ⟨χ,hχ,_,hχrange,hχsupport,hχone⟩:=zax.zky
    (isCompact_singleton:IsCompact ({x}:Set E)) (hW.inter hO)
    (by intro y hy; simpa only [mem_inter_iff,mem_singleton_iff.mp hy] using And.intro hxW hxO)
  have hs:tsupport χ ⊆ W:=hχsupport.trans inter_subset_left
  obtain ⟨hg,hgu,hge,hga,hgpos,hgperp⟩:=ZS3 hU hW hWU
    hn (hp.mono hWU) hχ hχrange hs hunit hgeom
  let g:E→ Vec:=fun y=>first (n y) (normalize (p y)) (χ y)
  have hpos:=hgpos x hxW (hχone x (mem_singleton x))
  refine ⟨g,hg,hgu,?_,?_,?_,hgperp,hpos⟩
  · intro y hy hyO
    exact hge y hy (fun h=>hyO (hχsupport h).2)
  · intro y hy hanti
    by_cases hyW:y∈ W
    · exact (hga y hyW).1
    · exact fun he=>hanti ((hge y hy (fun h=>hyW (hs h))).symm.trans he)
  · intro y hy hanti
    by_cases hyW:y∈ W
    · exact (hga y hyW).2
    · exact fun he=>hanti ((hge y hy (fun h=>hyW (hs h))).symm.trans he)
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma ZDy {U O:Set E} (hU:IsOpen U) (hO:IsOpen O)
    {n p q:E→ Vec} (hn:ContDiffOn ℝ ∞ n U)
    (hp:ContDiffOn ℝ ∞ p U) (hq:ContDiffOn ℝ ∞ q U)
    (hunit: ∀ y∈ U,n y ⬝ᵥ n y=1) {x:E} (hx:x∈ U) (hxO:x∈ O)
    (hchoice:(0 < p x ⬝ᵥ n x∧0 < q x ⬝ᵥ n x) ∨
      (0 < p x ⬝ᵥ q x∧ ∃ w:Vec,n x ⬝ᵥ w=0∧
        0 < p x ⬝ᵥ w∧0 < q x ⬝ᵥ w)):
    ∃ g:E→ Vec,ContDiffOn ℝ ∞ g U∧
      (∀ y∈ U,g y ⬝ᵥ g y=1)∧
      (∀ y∈ U,y ∉ O→ g y=n y)∧
      (∀ y∈ U,n y≠ -normalize (p y)→ g y≠ -normalize (p y))∧
      (∀ y∈ U,n y≠ -normalize (q y)→ g y≠ -normalize (q y))∧
      (∀ y∈ U,∀ v:Vec,v ⬝ᵥ n y=0→ v ⬝ᵥ p y=0→ v ⬝ᵥ g y=0)∧
      0 < p x ⬝ᵥ g x∧0 < q x ⬝ᵥ g x:=by
  rcases hchoice with hpos | ⟨hpq,w,hnw,hpw,hqw⟩
  · exact ⟨n,hn,hunit,fun _ _ _=>rfl,fun _ _ h=>h,fun _ _ h=>h,
      fun _ _ _ h _=>h,hpos⟩
  · exact ZDx hU hO hn hp hq hunit hx hxO hnw hpw hqw hpq
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι]
lemma Zya {U:Set E} (hU:IsOpen U)
    {n:E→ Vec} (hn:ContDiffOn ℝ ∞ n U)
    (hunit: ∀ y∈ U,n y ⬝ᵥ n y=1)
    (v:κ→ E→ Vec) (hv: ∀ k,ContDiffOn ℝ ∞ (v k) U)
    (left right:ι→ κ) (x:ι→ E) (hx: ∀ i,x i∈ U)
    (O:ι→ Set E) (hO: ∀ i,IsOpen (O i)) (hxo: ∀ i,x i∈ O i)
    (hdisj:Pairwise fun i j=>Disjoint (O i) (O j))
    (C:κ→ Set E)
    (hcurves: ∀ i k y,y∈ O i→ y∈ C k→ k=left i ∨ k=right i)
    (hchoice: ∀ i,
      (0 < v (left i) (x i) ⬝ᵥ n (x i)∧0 < v (right i) (x i) ⬝ᵥ n (x i)) ∨
      (0 < v (left i) (x i) ⬝ᵥ v (right i) (x i)∧
        ∃ w:Vec,n (x i) ⬝ᵥ w=0∧
          0 < v (left i) (x i) ⬝ᵥ w∧0 < v (right i) (x i) ⬝ᵥ w)):
    ∃ g:E→ Vec,ContDiffOn ℝ ∞ g U∧
      (∀ y∈ U,g y ⬝ᵥ g y=1)∧
      (∀ y∈ U,(∀ i,y ∉ O i)→ g y=n y)∧
      (∀ k y,y∈ U→ y∈ C k→ n y≠ -normalize (v k y)→
        g y≠ -normalize (v k y))∧
      (∀ y∈ U,∀ w:Vec,w ⬝ᵥ n y=0→
        (∀ k,w ⬝ᵥ v k y=0)→ w ⬝ᵥ g y=0)∧
      ∀ i,0 < v (left i) (x i) ⬝ᵥ g (x i)∧
        0 < v (right i) (x i) ⬝ᵥ g (x i):=by
  classical
  choose f hfs hfu hfe hfl hfr hfn hfp using fun i=>
    ZDy hU (hO i) hn (hv (left i)) (hv (right i))
      hunit (hx i) (hxo i) (hchoice i)
  let f':ι→ E→ Vec:=fun i y=>if y∈ U then f i y else n y
  have hfeq (i:ι) {y:E} (hy:y∈ U):f' i y=f i y:=by simp only [f',hy,ite_true]
  have hfext: ∀ i∈ (Finset.univ:Finset ι),∀ y ∉ O i,f' i y=n y:=by
    intro i _ y hy
    by_cases hyU:y∈ U
    · rw [hfeq i hyU]
      exact hfe i y hyU hy
    · simp only [f',hyU,ite_false]
  have hd:((Finset.univ:Finset ι):Set ι).Pairwise fun i j=>Disjoint (O i) (O j):=
    fun i _ j _ hij=>hdisj hij
  let g:=zt0 Finset.univ n f'
  have heq (i:ι) {y:E} (hy:y∈ U) (hyO:y∈ O i):g y=f i y:=
    (zWS hd hfext (Finset.mem_univ i) hyO).trans (hfeq i hy)
  have hprop {P:E→ Vec→ Prop} (hnP: ∀ y∈ U,P y (n y))
      (hfP: ∀ i y,y∈ U ∩ O i→ P y (f i y)): ∀ y∈ U,P y (g y):=by
    apply ZxG hd hfext hnP
    intro i _ y hy
    rw [hfeq i hy.1]
    exact hfP i y hy
  refine ⟨g,?_,?_,?_,?_,?_,?_⟩
  · apply ZxH hn
    intro i _
    apply (hfs i).congr
    intro y hy
    exact hfeq i hy
  · exact hprop (P:=fun _ a=>a ⬝ᵥ a=1) hunit (fun i y hy=>hfu i y hy.1)
  · intro y _ hy
    exact zWR hfext (fun i _=>hy i)
  · intro k y hy hyC hanti
    apply hprop (P:=fun z a=>z∈ C k→ n z≠ -normalize (v k z)→ a≠ -normalize (v k z))
      (fun _ _ _ h=>h) ?_ y hy hyC hanti
    intro i z hz hzC hzanti
    rcases hcurves i k z hz.2 hzC with rfl | rfl
    · exact hfl i z hz.1 hzanti
    · exact hfr i z hz.1 hzanti
  · intro y hy w hwn hwv
    exact hprop (P:=fun z a=>w ⬝ᵥ n z=0→ (∀ k,w ⬝ᵥ v k z=0)→ w ⬝ᵥ a=0)
      (fun _ _ h _=>h)
      (fun i z hz h hzv=>hfn i z hz.1 w h (hzv (left i))) y hy hwn hwv
  · intro i
    rw [heq i (hx i) (hxo i)]
    exact hfp i
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
lemma ZjJ {F:RField 4} (hF:ContDiff ℝ ∞ F) (z:ℝ)
    {U V:Set Base} (hV:IsOpen V)
    (hreg: ∀ y∈ U,zaO F z y∈ zcG)
    (Y:κ→ Base→ Base) (hY: ∀ k,ContDiffOn ℝ ∞ (Y k) U)
    (left right:ι→ κ) (x:ι→ Base) (hxinj:Function.Injective x)
    (hxU: ∀ i,x i∈ U) (hxV: ∀ i,x i∈ V)
    (C:κ→ Set Base) (hC: ∀ k,IsClosed (C k))
    (honly: ∀ i k,x i∈ C k→ k=left i ∨ k=right i)
    (hchoice: ∀ i,
      (0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ
          zbt (zaO F z (x i))∧
       0 < zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ
          zbt (zaO F z (x i))) ∨
      (0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ
          zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i)∧
        ∃ w:Vec,zbt (zaO F z (x i)) ⬝ᵥ w=0∧
          0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ w∧
          0 < zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ w))
    (hU:IsOpen U):
    ∃ g:Base→ Vec,ContDiffOn ℝ ∞ g U∧
      (∀ y∈ U,g y ⬝ᵥ g y=1)∧
      (∀ y∈ U,∀ w:Base,zaa w F y ⬝ᵥ g y=0)∧
      (∀ y∈ U,y ∉ V→ g y=zbt (zaO F z y))∧
      (∀ k y,y∈ U→ y∈ C k→
        zbt (zaO F z y)≠
          -normalize (zaf F (Y k y) (Y k y) y)→
        g y≠ -normalize (zaf F (Y k y) (Y k y) y))∧
      ∀ i,0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ g (x i)∧
        0 < zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ g (x i):=by
  let n:Base→ Vec:=fun y=>zbt (zaO F z y)
  let P:κ→ Base→ Vec:=fun k y=>zaf F (Y k y) (Y k y) y
  have hD: ∀ y∈ U,gramDet (zaa dx F y) (zaa dy F y)≠ 0:=
    fun y hy=>(hreg y hy).1
  have hPs: ∀ k,ContDiffOn ℝ ∞ (P k) U:=
    fun k=>ZNK hF hD (hY k)
  have hns:ContDiffOn ℝ ∞ n U:=ZLU hF z hreg
  have hnu: ∀ y∈ U,n y ⬝ᵥ n y=1:=fun y hy=>zNM (hreg y hy)
  obtain ⟨O,hO,hxo,hOV,hdisj,hcurve⟩:=Zx9 x hxinj left right C hC honly
    (fun _=>V) (fun _=>hV) hxV
  obtain ⟨g,hg,hgu,hge,hga,hgn,hgp⟩:=Zya hU hns hnu P hPs left right x hxU
    O hO hxo hdisj C hcurve hchoice
  refine ⟨g,hg,hgu,?_,?_,hga,hgp⟩
  · intro y hy w
    have hnperp:=zF1 (hreg y hy)
    have hperp (d:Base) (hd:zaa d F y ⬝ᵥ n y=0)
        (hsecond: ∀ k,zaa d F y ⬝ᵥ P k y=0):zaa d F y ⬝ᵥ g y=0:=
      hgn y hy _ hd hsecond
    have hxg:=hperp dx hnperp.1
      (fun k=>(Zea (hD y hy) (Y k y) (Y k y)).1)
    have hyg:=hperp dy hnperp.2
      (fun k=>(Zea (hD y hy) (Y k y) (Y k y)).2)
    rw [zh1 F w y]
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hxg,hyg,mul_zero,add_zero]
  · intro y hy hyV
    exact hge y hy (fun i h=>hyV (hOV i h))
end SR.za2
end
section
namespace SR.za2
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Zat {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1)
    {S D N L k t u sHi d T:ℝ} (hS:0 < S) (hShi:S≤ sHi)
    (hD: |D| ≤ d) (ht: |t| ≤ T) (hu: |u| ≤ T):
    ‖zcg n m (zhA S D N L k t u)-
      zcg n m (zcH S D N L k t)‖ ≤ 2*T*(d+sHi*T+|N|):=by
  rw [← zLj,zMq hS.ne',zLi,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (zLh hn hm _) (abs_nonneg _)).trans
    (zKd hS.le hShi hD ht hu)
lemma ZRg (S D N L k t u:ℝ):
    zhA S D N L k t u=zhA S D N L k u t:=by
  ext <;> dsimp [zhA] <;> ring
lemma ZMg {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1)
    {S D N L k t u sHi d T:ℝ} (hS:0 < S) (hShi:S≤ sHi)
    (hD: |D| ≤ d) (ht: |t| ≤ T) (hu: |u| ≤ T):
    ‖zcg n m (zcH S D N L k u)-
      zcg n m (zcH S D N L k t)‖ ≤ 4*T*(d+sHi*T+|N|):=by
  let P:=zcg n m (zcH S D N L k t)
  let Q:=zcg n m (zcH S D N L k u)
  let Z:=zcg n m (zhA S D N L k t u)
  have hP:‖Z-P‖ ≤ 2*T*(d+sHi*T+|N|):=Zat hn hm hS hShi hD ht hu
  have hQ:‖Z-Q‖ ≤ 2*T*(d+sHi*T+|N|):=by
    dsimp [Z,Q]
    rw [ZRg]
    exact Zat hn hm hS hShi hD hu ht
  have hsplit:Q-P=(Q-Z)+(Z-P):=by abel
  have hh:=norm_add_le (Q-Z) (Z-P)
  rw [← hsplit,norm_sub_rev Q Z] at hh
  change ‖Q-P‖ ≤ _
  linarith
lemma ZBE {P Q:E} (h:‖Q-P‖ < ‖P‖):
    0 < inner ℝ P Q:=by
  have hP:P≠ 0:=by intro hz; rw [hz,norm_zero] at h; exact (not_lt_of_ge (norm_nonneg _) h)
  have hb:=zMp (Z:=Q) hP
  have hp:0 < inner ℝ Q (‖P‖⁻¹ • P):=by linarith
  rw [real_inner_smul_right] at hp
  have hi:0 < ‖P‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr hP)
  rw [real_inner_comm]
  nlinarith
lemma zV3 {N t B T:ℝ} (hB:0≤ B) (hN: |N| ≤ B) (ht: |t| ≤ T):
    |2*N*t| ≤ 2*B*T:=by
  simp only [abs_mul,show |(2:ℝ)| =2 by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht
    (abs_nonneg _) (by positivity)
lemma ZDY (sHi d B T:ℝ) (hsHi:0≤ sHi)
    (hd:0≤ d) (hB:0≤ B) (hT:0≤ T):
    ∃ J:ℝ,0 < J∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,0 < S→ S≤ sHi→ |D| ≤ d→ |N| ≤ B→
      |t| ≤ T→ |u| ≤ T→ J < |L| →
      let P:=zcg n m (zcH S D N L k t)
      let Q:=zcg n m (zcH S D N L k u)
      0 < inner ℝ P Q∧ ∃ w:E,inner ℝ n w=0∧0 < inner ℝ P w∧0 < inner ℝ Q w:=by
  let J:=2*B*T+4*T*(d+sHi*T+B)+1
  have hJ:0 < J:=by dsimp [J]; positivity
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hS hShi hD hN ht hu hL
  dsimp only
  let P:=zcg n m (zcH S D N L k t)
  let Q:=zcg n m (zcH S D N L k u)
  have hpn:=zZW (S:=S) (D:=D) (N:=N) (L:=L) (k:=k) hm hmn hB hN ht
  have hdiff:=ZMg (N:=N) (L:=L) (k:=k) hn hm hS hShi hD ht hu
  have hdiff':‖Q-P‖ ≤ 4*T*(d+sHi*T+B):=hdiff.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hN) (by positivity))
  have hnear:‖Q-P‖ < ‖P‖ :=by dsimp [J] at hL; linarith
  refine ⟨ZBE hnear,?_⟩
  have htm:inner ℝ P m=L+2*N*t:=zEl hm hmn _
  have hum:inner ℝ Q m=L+2*N*u:=zEl hm hmn _
  have htb:=abs_le.mp (zV3 hB hN ht)
  have hub:=abs_le.mp (zV3 hB hN hu)
  have hbig:2*B*T < |L| :=by
    dsimp [J] at hL
    have hh:0≤ 4*T*(d+sHi*T+B):=by positivity
    linarith
  have hnm:inner ℝ n m=0:=by rw [real_inner_comm]; exact hmn
  by_cases hL0:0≤ L
  · refine ⟨m,hnm,?_,?_⟩
    · change 0 < inner ℝ P m
      change inner ℝ P m=L+2*N*t at htm
      rw [abs_of_nonneg hL0] at hbig
      linarith
    · change 0 < inner ℝ Q m
      change inner ℝ Q m=L+2*N*u at hum
      rw [abs_of_nonneg hL0] at hbig
      linarith
  · refine ⟨-m,by simp [hnm],?_,?_⟩
    · change 0 < inner ℝ P (-m)
      change inner ℝ P m=L+2*N*t at htm
      rw [inner_neg_right]
      rw [abs_of_neg (lt_of_not_ge hL0)] at hbig
      linarith
    · change 0 < inner ℝ Q (-m)
      change inner ℝ Q m=L+2*N*u at hum
      rw [inner_neg_right]
      rw [abs_of_neg (lt_of_not_ge hL0)] at hbig
      linarith
end SR.za2
end
section
open Set
namespace SR.za2
variable {E X:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
lemma ZoD (sLo sHi K d T:ℝ)
    (hsLo:0 < sLo) (hsHi:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ C:Set X,IsCompact C→
      ∀ A N₀:X→ ℝ,Continuous A→ Continuous N₀→
      (∀ x∈ C,A x=0→ H+2 < |N₀ x|)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ C,
      ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
      ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→
      |t| ≤ T→ |u| ≤ T→ |N-N₀ x| < η→ |z*L-A x| < η→
      let P:=zcg n m (zcH S D N L k t)
      let Q:=zcg n m (zcH S D N L k u)
      (0 < inner ℝ P n∧0 < inner ℝ Q n) ∨
        (0 < inner ℝ P Q∧ ∃ w:E,
          inner ℝ n w=0∧0 < inner ℝ P w∧0 < inner ℝ Q w):=by
  obtain ⟨H,hH,htransverse⟩:=Zh6 (E:=E)
    sLo sHi K d T 0 hsLo hsHi hK hd hT le_rfl
  refine ⟨H,hH,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩:=(hC.image hN₀.abs).bddAbove
  let B₀:=max 0 B+1
  have hB₀:0≤ B₀:=by dsimp [B₀]; positivity
  have hbound: ∀ x∈ C,|N₀ x| ≤ max 0 B:=fun x hx=>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  obtain ⟨J,hJ,hlong⟩:=ZDY (E:=E)
    sHi d B₀ T hsHi.le hd hB₀ hT
  obtain ⟨η₀,hη₀,halt⟩:=zOX hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min zero_lt_one hη₀,?_⟩
  intro z hz hzη x hx n m hn hm hmn S D N L k t u hS hShi hk hD ht hu hN hL
  dsimp only
  have hNsmall: |N-N₀ x| < 1:=hN.trans_le (min_le_left _ _)
  have hNbound: |N| ≤ B₀:=by
    have hh:=abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at hh
    dsimp [B₀]
    linarith [hbound x hx]
  rcases halt z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
      (hL.trans_le (min_le_right _ _)) with hlargeN | hlargeL
  · left
    rw [zEk hn hmn,zEk hn hmn]
    exact ⟨(htransverse n m hn hm hmn S D N L k t u hS hShi hk hD ht hu hlargeN).1,
      (htransverse n m hn hm hmn S D N L k u t hS hShi hk hD hu ht hlargeN).1⟩
  · right
    exact hlong n m hn hm hmn S D N L k t u (hsLo.trans_le hS) hShi hD hNbound ht hu hlargeL
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
lemma Zod {F:RField 4} (hF:ContDiff ℝ ∞ F) (z:ℝ)
    {T V:Set Base} (hV:IsOpen V)
    (hreg: ∀ p∈ T,zaO F z p∈ zcG)
    (Y:κ→ Base→ Base) (hY: ∀ k,ContDiff ℝ ∞ (Y k))
    (left right:ι→ κ) (x:ι→ Base) (hxinj:Function.Injective x)
    (hxT: ∀ i,x i∈ T) (hxV: ∀ i,x i∈ V)
    (C:κ→ Set Base) (hC: ∀ k,IsClosed (C k))
    (honly: ∀ i k,x i∈ C k→ k=left i ∨ k=right i)
    (havoid: ∀ k p,p∈ T→ p∈ C k→
      normalize (zaf F (Y k p) (Y k p) p)≠ -zbt (zaO F z p))
    (hchoice: ∀ i,
      (0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ
          zbt (zaO F z (x i))∧
       0 < zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ
          zbt (zaO F z (x i))) ∨
      (0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ
          zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i)∧
        ∃ w:Vec,zbt (zaO F z (x i)) ⬝ᵥ w=0∧
          0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ w∧
          0 < zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ w)):
    ∃ U:Set Base,IsOpen U∧T ⊆ U∧ ∃ g:Base→ Vec,ContDiffOn ℝ ∞ g U∧
      (∀ p∈ U,g p ⬝ᵥ g p=1)∧
      (∀ p∈ U,∀ v:Base,zaa v F p ⬝ᵥ g p=0)∧
      (∀ p∈ U,p ∉ V→ g p=zbt (zaO F z p))∧
      (∀ k p,p∈ T→ p∈ C k→ g p≠ -normalize (zaf F (Y k p) (Y k p) p))∧
      ∀ i,0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ g (x i)∧
        0 < zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ g (x i):=by
  let U:=zaO F z ⁻¹' zcG
  have hU:IsOpen U:=zz1.preimage (zpk hF z).continuous
  have hTU:T ⊆ U:=hreg
  obtain ⟨g,hg,hunit,hnormal,hout,havoid',hpos⟩:=ZjJ hF z hV
    (fun _ hp=>hp) Y (fun k=>(hY k).contDiffOn) left right x hxinj
    (fun i=>hTU (hxT i)) hxV C hC honly hchoice hU
  refine ⟨U,hU,hTU,g,hg,hunit,hnormal,hout,?_,hpos⟩
  intro k p hpT hpC
  apply havoid' k p (hTU hpT) hpC
  intro hbad
  apply havoid k p hpT hpC
  rw [hbad,neg_neg]
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
namespace zkn
variable {F:RField 4} {p:Base} {k:ℝ} (d:zkn F p k)
lemma ZY3 (hF:ContDiff ℝ ∞ F) (t u:ℝ)
    (hchoice:
      (0 < inner ℝ (zcg (sC.symm d.n) (sC.symm d.m)
        (zcH d.S d.D d.N d.L k t)) (sC.symm d.n)∧
       0 < inner ℝ (zcg (sC.symm d.n) (sC.symm d.m)
        (zcH d.S d.D d.N d.L k u)) (sC.symm d.n)) ∨
      (0 < inner ℝ (zcg (sC.symm d.n) (sC.symm d.m)
        (zcH d.S d.D d.N d.L k t))
        (zcg (sC.symm d.n) (sC.symm d.m)
        (zcH d.S d.D d.N d.L k u))∧
       ∃ w:Space,inner ℝ (sC.symm d.n) w=0∧
        0 < inner ℝ (zcg (sC.symm d.n) (sC.symm d.m)
          (zcH d.S d.D d.N d.L k t)) w∧
        0 < inner ℝ (zcg (sC.symm d.n) (sC.symm d.m)
          (zcH d.S d.D d.N d.L k u)) w)):
    ∃ γ:ℝ→ Vec,ContDiffOn ℝ ∞ γ (Icc (0:ℝ) 1)∧γ 0=d.n∧
      (∀ s∈ Icc (0:ℝ) 1,
        γ s ⬝ᵥ γ s=1∧
        γ s≠ -normalize (zaf F (1,t) (1,t) p)∧
        γ s≠ -normalize (zaf F (1,u) (1,u) p)∧
        zaa dx F p ⬝ᵥ γ s=0∧zaa dy F p ⬝ᵥ γ s=0)∧
      0 < zaf F (1,t) (1,t) p ⬝ᵥ γ 1∧
      0 < zaf F (1,u) (1,u) p ⬝ᵥ γ 1:=by
  rw [← d.zBB hF t,← d.zBB hF u] at hchoice
  have hraw:
      (0 < zaf F (1,t) (1,t) p ⬝ᵥ d.n∧
       0 < zaf F (1,u) (1,u) p ⬝ᵥ d.n) ∨
      (0 < zaf F (1,t) (1,t) p ⬝ᵥ zaf F (1,u) (1,u) p∧
       ∃ w:Vec,d.n ⬝ᵥ w=0∧
        0 < zaf F (1,t) (1,t) p ⬝ᵥ w∧
        0 < zaf F (1,u) (1,u) p ⬝ᵥ w):=by
    rcases hchoice with hpos | ⟨hpq,w,hnw,hpw,hqw⟩
    · left
      simpa only [zkc] using hpos
    · right
      refine ⟨by simpa only [zkc] using hpq,sC w,?_,?_,?_⟩
      · simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hnw
      · simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hpw
      · simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hqw
  obtain ⟨γ,hγ,hzero,hunit,hend⟩:=Zj1 d.unit_n hraw
  refine ⟨γ,hγ,hzero,?_,hend⟩
  intro s hs
  obtain ⟨hu,hp,hq,hperp⟩:=hunit s hs
  have htangent (v:Base) (hv:zaa v F p ⬝ᵥ d.n=0)
      (hvm:zaa v F p ⬝ᵥ d.m=0):zaa v F p ⬝ᵥ γ s=0:=by
    apply hperp _ hv
    rw [d.Zdw hF]
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hv,hvm,mul_zero,add_zero]
  exact ⟨hu,hp,hq,htangent dx d.tangent_n.1 d.tangent_m.1,
    htangent dy d.tangent_n.2 d.tangent_m.2⟩
end zkn
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
lemma zNL (H J:zbI) (i:Fin 4):
    |zbE H i-zbE J i| ≤
      ‖zjA H-zjA J‖ :=by
  have h:=(norm_le_pi_norm ((zjA H-zjA J).2) i).trans
    (norm_snd_le (zjA H-zjA J))
  simpa only [zjA,Prod.snd_sub,Pi.sub_apply,Real.norm_eq_abs] using h
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
lemma Zoi (sLo sHi K d T:ℝ)
    (hsLo:0 < sLo) (hsHi:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ J:X→ zbI,Continuous J→
      (∀ x,J x∈ zcG)→
      (∀ x,sLo≤ zbE (J x) 0)→
      (∀ x,zbE (J x) 0≤ sHi)→
      (∀ x,|zbE (J x) 1| ≤ d)→
      (∀ x,zbE (J x) 3=0→ H+2 < |zbE (J x) 2|)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x:X,
      ∀ F:RField 4,ContDiff ℝ ∞ F→ ∀ p:Base,
      ‖zaO F z p-J x‖ < η→
      ∀ κ:ℝ,
      zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
        κ*gramDet (zaa dx F p) (zaa dy F p)→
      -K≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      ∀ t u:ℝ,|t| ≤ T→ |u| ≤ T→
        0 < zbs F (1,t) (1,u) p κ∧
        0 < zbs F (1,u) (1,t) p κ:=by
  obtain ⟨H,hH,hcross⟩:=ZoE (E:=Space) (X:=X)
    (sLo/2) (sHi+1) K (d+1) T (half_pos hsLo) (by linarith) hK (by linarith) hT
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hhi hD hturn
  have hc:Continuous (fun x=>zbE (J x)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (zyV (hreg x)).continuousAt.comp hJ.continuousAt
  let A:X→ ℝ:=fun x=>zbE (J x) 3
  let N₀:X→ ℝ:=fun x=>zbE (J x) 2
  have hA:Continuous A:=(continuous_apply 3).comp hc
  have hN₀:Continuous N₀:=(continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩:=hcross univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx=>hturn x hx)
  let ε:=min 1 (min (sLo/2) η₀)
  have hε:0 < ε:=lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩:=zvY
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror κ hk hcurv t u ht hu
  obtain ⟨hactual,hnear⟩:=hprofile (J x) (mem_image_of_mem J (mem_univ x))
    (zaO F z p) (herror.trans_le (min_le_left _ _))
  obtain ⟨f,hn,hm,hcoef⟩:=zD9 hF z p hactual
  have hdiff (j:Fin 4):
      |(![f.S,f.D,f.N,z*f.L] j)-zbE (J x) j| < ε:=by
    rw [← hcoef]
    exact (zNL _ _ j).trans_lt hnear
  have hS: |f.S-zbE (J x) 0| < ε:=by simpa using hdiff 0
  have hD': |f.D-zbE (J x) 1| < ε:=by simpa using hdiff 1
  have hN: |f.N-N₀ x| < η₀:=by
    exact (show |f.N-N₀ x| < ε by simpa [N₀] using hdiff 2).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hL: |z*f.L-A x| < η₀:=by
    exact (show |z*f.L-A x| < ε by simpa [A] using hdiff 3).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hεone:ε≤ 1:=min_le_left _ _
  have hεS:ε≤ sLo/2:=(min_le_right 1 _).trans (min_le_left _ _)
  have hsmin:sLo/2≤ f.S:=by
    have hh:=(abs_lt.mp hS).1
    linarith [hlo x]
  have hsmax:f.S≤ sHi+1:=by
    have hh:=(abs_lt.mp hS).2
    linarith [hhi x]
  have hdbound: |f.D| ≤ d+1:=by
    have hh:=abs_sub_le f.D (zbE (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hmn:inner ℝ (sC.symm f.m) (sC.symm f.n)=0:=by
    rw [zkc,dotProduct_comm]
    exact f.orthogonal
  have hh:=hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    (sC.symm f.n) (sC.symm f.m)
    (zxS f.unit_n) (zxS f.unit_m) hmn
    f.S f.D f.N f.L _ t u hsmin hsmax hcurv hdbound ht hu hN hL
  rw [f.Zbm hF κ t u hk,f.Zbm hF κ u t hk]
  exact hh
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
lemma Zoh (sLo sHi K d T:ℝ)
    (hsLo:0 < sLo) (hsHi:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ J:X→ zbI,Continuous J→
      (∀ x,J x∈ zcG)→
      (∀ x,sLo≤ zbE (J x) 0)→
      (∀ x,zbE (J x) 0≤ sHi)→
      (∀ x,|zbE (J x) 1| ≤ d)→
      (∀ x,zbE (J x) 3=0→ H+2 < |zbE (J x) 2|)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x:X,
      ∀ F:RField 4,ContDiff ℝ ∞ F→ ∀ p:Base,
      ‖zaO F z p-J x‖ < η→
      -K≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      ∀ t u:ℝ,|t| ≤ T→ |u| ≤ T→
        (0 < zaf F (1,t) (1,t) p ⬝ᵥ zbt (zaO F z p)∧
         0 < zaf F (1,u) (1,u) p ⬝ᵥ zbt (zaO F z p)) ∨
        (0 < zaf F (1,t) (1,t) p ⬝ᵥ zaf F (1,u) (1,u) p∧
          ∃ w:Vec,zbt (zaO F z p) ⬝ᵥ w=0∧
            0 < zaf F (1,t) (1,t) p ⬝ᵥ w∧
            0 < zaf F (1,u) (1,u) p ⬝ᵥ w):=by
  obtain ⟨H,hH,hcross⟩:=ZoD (E:=Space) (X:=X)
    (sLo/2) (sHi+1) K (d+1) T (half_pos hsLo) (by linarith) hK (by linarith) hT
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hhi hD hturn
  have hc:Continuous (fun x=>zbE (J x)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (zyV (hreg x)).continuousAt.comp hJ.continuousAt
  let A:X→ ℝ:=fun x=>zbE (J x) 3
  let N₀:X→ ℝ:=fun x=>zbE (J x) 2
  have hA:Continuous A:=(continuous_apply 3).comp hc
  have hN₀:Continuous N₀:=(continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩:=hcross univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx=>hturn x hx)
  let ε:=min 1 (min (sLo/2) η₀)
  have hε:0 < ε:=lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩:=zvY
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror hcurv t u ht hu
  obtain ⟨hactual,hnear⟩:=hprofile (J x) (mem_image_of_mem J (mem_univ x))
    (zaO F z p) (herror.trans_le (min_le_left _ _))
  obtain ⟨f,hn,hm,hcoef⟩:=zD9 hF z p hactual
  have hdiff (j:Fin 4):
      |(![f.S,f.D,f.N,z*f.L] j)-zbE (J x) j| < ε:=by
    rw [← hcoef]
    exact (zNL _ _ j).trans_lt hnear
  have hS: |f.S-zbE (J x) 0| < ε:=by simpa using hdiff 0
  have hD': |f.D-zbE (J x) 1| < ε:=by simpa using hdiff 1
  have hN: |f.N-N₀ x| < η₀:=by
    exact (show |f.N-N₀ x| < ε by simpa [N₀] using hdiff 2).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hL: |z*f.L-A x| < η₀:=by
    exact (show |z*f.L-A x| < ε by simpa [A] using hdiff 3).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hεone:ε≤ 1:=min_le_left _ _
  have hεS:ε≤ sLo/2:=(min_le_right 1 _).trans (min_le_left _ _)
  have hsmin:sLo/2≤ f.S:=by
    have hh:=(abs_lt.mp hS).1
    linarith [hlo x]
  have hsmax:f.S≤ sHi+1:=by
    have hh:=(abs_lt.mp hS).2
    linarith [hhi x]
  have hdbound: |f.D| ≤ d+1:=by
    have hh:=abs_sub_le f.D (zbE (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hmn:inner ℝ (sC.symm f.m) (sC.symm f.n)=0:=by
    rw [zkc,dotProduct_comm]
    exact f.orthogonal
  have hh:=hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    (sC.symm f.n) (sC.symm f.m)
    (zxS f.unit_n) (zxS f.unit_m) hmn
    f.S f.D f.N f.L _ t u hsmin hsmax hcurv hdbound ht hu hN hL
  rw [← f.zBB hF t,← f.zBB hF u] at hh
  rcases hh with hpos | ⟨hpq,w,hnw,hpw,hqw⟩
  · left
    simpa only [zkc,hn] using hpos
  · right
    refine ⟨by simpa only [zkc] using hpq,sC w,?_,?_,?_⟩
    · rw [← hn]
      simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hnw
    · simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hpw
    · simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hqw
end SR.za2
end
section
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
lemma Ztl {n p q:Vec} {r s:ℝ} (hr:0 < r) (hs:0 < s)
    (hchoice:(0 < p ⬝ᵥ n∧0 < q ⬝ᵥ n) ∨
      (0 < p ⬝ᵥ q∧ ∃ w:Vec,n ⬝ᵥ w=0∧0 < p ⬝ᵥ w∧0 < q ⬝ᵥ w)):
    (0 < (r • p) ⬝ᵥ n∧0 < (s • q) ⬝ᵥ n) ∨
      (0 < (r • p) ⬝ᵥ (s • q)∧ ∃ w:Vec,n ⬝ᵥ w=0∧
        0 < (r • p) ⬝ᵥ w∧0 < (s • q) ⬝ᵥ w):=by
  rcases hchoice with ⟨hp,hq⟩ | ⟨hpq,w,hnw,hpw,hqw⟩
  · left
    simpa only [smul_dotProduct,smul_eq_mul] using And.intro (mul_pos hr hp) (mul_pos hs hq)
  · right
    refine ⟨?_,w,hnw,?_,?_⟩
    · simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_assoc] using mul_pos hs (mul_pos hr hpq)
    · simpa only [smul_dotProduct,smul_eq_mul] using mul_pos hr hpw
    · simpa only [smul_dotProduct,smul_eq_mul] using mul_pos hs hqw
lemma ZNJ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (r:ℝ) (v p:Base):
    zaf F (r • v) (r • v) p=r^2 • zaf F v v p:=by
  rw [zsP hF,zai.zu4,
    ← zsP hF]
lemma Zeb {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (b c:ℝ) (p:Base) (hb:b≠ 0):
    zaf F (b,c) (b,c) p=b^2 • zaf F (1,c/b) (1,c/b) p:=by
  have hv:(b,c)=b • ((1,c/b):Base):=by
    apply Prod.ext
    · simp
    · change c=b*(c/b)
      field_simp
  rw [hv,ZNJ hF]
lemma Ztk {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base) (n:Vec) (v w:Base) (hv:v.1≠ 0) (hw:w.1≠ 0)
    (hchoice:
      (0 < zaf F (1,v.2/v.1) (1,v.2/v.1) p ⬝ᵥ n∧
       0 < zaf F (1,w.2/w.1) (1,w.2/w.1) p ⬝ᵥ n) ∨
      (0 < zaf F (1,v.2/v.1) (1,v.2/v.1) p ⬝ᵥ
        zaf F (1,w.2/w.1) (1,w.2/w.1) p∧
       ∃ a:Vec,n ⬝ᵥ a=0∧
        0 < zaf F (1,v.2/v.1) (1,v.2/v.1) p ⬝ᵥ a∧
        0 < zaf F (1,w.2/w.1) (1,w.2/w.1) p ⬝ᵥ a)):
    (0 < zaf F v v p ⬝ᵥ n∧0 < zaf F w w p ⬝ᵥ n) ∨
      (0 < zaf F v v p ⬝ᵥ zaf F w w p∧
       ∃ a:Vec,n ⬝ᵥ a=0∧
        0 < zaf F v v p ⬝ᵥ a∧0 < zaf F w w p ⬝ᵥ a):=by
  have h:=Ztl (sq_pos_of_ne_zero hv) (sq_pos_of_ne_zero hw) hchoice
  rw [← Zeb hF v.1 v.2 p hv,
    ← Zeb hF w.1 w.2 p hw] at h
  exact h
end SR.za2
end
section
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
lemma ZGp (v:Vec) {c:ℝ} (hc:0 < c):
    VF.normalize (c • v)=VF.normalize v:=by
  have hs:Real.sqrt ((c • v) ⬝ᵥ (c • v))=c*Real.sqrt (v ⬝ᵥ v):=by
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
  simp only [VF.normalize,hs,mul_inv_rev,smul_smul]
  congr 1
  field_simp
lemma ZNI {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (r s:ℝ) (v w p:Base):
    zaf F (r • v) (s • w) p=(r*s) • zaf F v w p:=by
  rw [zoi hF,zoi hF]
  ext j
  simp [zak]
  ring
lemma ZAi (X Y:Vec) (r s:ℝ):
    NF.gramDet (r • X) (s • Y)=r^2*s^2*NF.gramDet X Y:=by
  simp only [NF.gramDet,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring
lemma ZHq {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {r s:ℝ} (hr:r≠ 0) (v w p:Base) (κ:ℝ):
    zbs F (r • v) (s • w) p κ=r^2*s^2*zbs F v w p κ:=by
  have hd (t:ℝ) (u:Base):zaa (t • u) F p=t • zaa u F p:=by
    simp [zaa]
  simp only [zbs,ZNI hF,
    show r*r=r^2 by ring,ZGp _ (sq_pos_of_ne_zero hr),
    hd,ZAi,smul_dotProduct,smul_eq_mul]
  ring
lemma Zbn {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (v w p:Base) (κ:ℝ) (hv:v.1≠ 0) (hw:w.1≠ 0):
    zbs F v w p κ=v.1^2*w.1^2*
      zbs F (1,v.2/v.1) (1,w.2/w.1) p κ:=by
  have hh (u:Base) (hu:u.1≠ 0):u.1 • ((1,u.2/u.1):Base)=u:=by
    apply Prod.ext
    · simp
    · change u.1*(u.2/u.1)=u.2
      field_simp
  convert ZHq hF hv ((1,v.2/v.1):Base)
    ((1,w.2/w.1):Base) p κ (s:=w.1) using 1
  rw [hh v hv,hh w hw]
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
lemma zTd {F:RField 4} (hF:ContDiff ℝ ∞ F) (z:ℝ)
    {T V:Set Base} (hV:IsOpen V)
    (hreg: ∀ p∈ T,zaO F z p∈ zcG)
    (Y:κ→ Base→ Base) (hY: ∀ k,ContDiff ℝ ∞ (Y k))
    (left right:ι→ κ) (x:ι→ Base) (hxinj:Function.Injective x)
    (hxT: ∀ i,x i∈ T) (hxV: ∀ i,x i∈ V)
    (C:κ→ Set Base) (hC: ∀ k,IsClosed (C k))
    (honly: ∀ i k,x i∈ C k→ k=left i ∨ k=right i)
    (havoid: ∀ k p,p∈ T→ p∈ C k→
      normalize (zaf F (Y k p) (Y k p) p)≠ -zbt (zaO F z p))
    (hv: ∀ i,(Y (left i) (x i)).1≠ 0∧(Y (right i) (x i)).1≠ 0)
    (d:ℝ) (hd: ∀ i,|(Y (left i) (x i)).2/(Y (left i) (x i)).1| ≤ d∧
      |(Y (right i) (x i)).2/(Y (right i) (x i)).1| ≤ d)
    (curv:Base→ ℝ)
    (hcross: ∀ i,∀ r s:ℝ,|r| ≤ d→ |s| ≤ d→
      0 < zbs F (1,r) (1,s) (x i) (curv (x i))∧
      0 < zbs F (1,s) (1,r) (x i) (curv (x i))∧
      ((0 < zaf F (1,r) (1,r) (x i) ⬝ᵥ zbt (zaO F z (x i))∧
        0 < zaf F (1,s) (1,s) (x i) ⬝ᵥ zbt (zaO F z (x i))) ∨
       (0 < zaf F (1,r) (1,r) (x i) ⬝ᵥ zaf F (1,s) (1,s) (x i)∧
        ∃ w:Vec,zbt (zaO F z (x i)) ⬝ᵥ w=0∧
          0 < zaf F (1,r) (1,r) (x i) ⬝ᵥ w∧
          0 < zaf F (1,s) (1,s) (x i) ⬝ᵥ w))):
    ∃ U:Set Base,IsOpen U∧T ⊆ U∧ ∃ g:Base→ Vec,ContDiffOn ℝ ∞ g U∧
      (∀ p∈ U,g p ⬝ᵥ g p=1)∧
      (∀ p∈ U,∀ v:Base,zaa v F p ⬝ᵥ g p=0)∧
      (∀ p∈ U,p ∉ V→ g p=zbt (zaO F z p))∧
      (∀ k p,p∈ T→ p∈ C k→ g p≠ -normalize (zaf F (Y k p) (Y k p) p))∧
      ∀ i,
        0 < zbs F (Y (left i) (x i)) (Y (right i) (x i)) (x i) (curv (x i))∧
        0 < zbs F (Y (right i) (x i)) (Y (left i) (x i)) (x i) (curv (x i))∧
        0 < zaf F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ g (x i)∧
        0 < zaf F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ g (x i):=by
  have hdata (i:ι):=hcross i _ _ (hd i).1 (hd i).2
  obtain ⟨U,hU,hTU,g,hg,hunit,hnormal,hout,havoid',hpos⟩:=Zod
    hF z hV hreg Y hY left right x hxinj hxT hxV C hC honly havoid
    (fun i=>Ztk hF (x i) (zbt (zaO F z (x i)))
      _ _ (hv i).1 (hv i).2 (hdata i).2.2)
  refine ⟨U,hU,hTU,g,hg,hunit,hnormal,hout,havoid',?_⟩
  intro i
  have hp:=mul_pos (sq_pos_of_ne_zero (hv i).1) (sq_pos_of_ne_zero (hv i).2)
  refine ⟨?_,?_,(hpos i).1,(hpos i).2⟩
  · rw [Zbn hF _ _ _ _ (hv i).1 (hv i).2]
    exact mul_pos hp (hdata i).1
  · rw [Zbn hF _ _ _ _ (hv i).2 (hv i).1]
    exact mul_pos (by simpa [mul_comm] using hp) (hdata i).2.1
end SR.za2
end
section
open Set
open scoped ContDiff
namespace SR.zbx
open WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ZyD {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} (hs:0≤ s) {reference H:E→ F} {r0 r1:ℝ} (hgap:r0 < r1)
    {L:ℕ} {T:ℝ→ (E→ F)→ E→ F} {B K:ℕ→ ℝ→ ℝ}
    (hT:zdd U s reference r1 L T B K)
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiffOn ℝ ∞ H U)
    (hH0: ∀ p∈ U,‖H p-reference p‖ ≤ r0)
    (hbH: ∀ m,WB U s m (C m) H) (n:ℕ) (D:ℝ)
    (hbD: ∀ j≤ n,B 0 (zdy L C B j L)≤ D)
    {η:ℝ} (hη:0 < η) (hη1:η≤ 1) (hηD:r0+η*D < r1):
    ∀ j≤ n,ContDiffOn ℝ ∞ (trial H T η j) U∧
      zaW U reference r1 (trial H T η j)∧
      (∀ m,WB U s m (zdy L C B j m) (trial H T η j))∧
      (∀ m,WB U s m (zdR L C B K j m*η^(j+1))
        (trial H T η j+T η (trial H T η j)-H)):=by
  have hstates: ∀ j≤ n + 1,
      ContDiffOn ℝ ∞ (trial H T η j) U∧zaW U reference r1 (trial H T η j)∧
      ∀ m,WB U s m (zdy L C B j m) (trial H T η j):=by
    intro j
    induction j with
    | zero=>
      intro hj
      exact ⟨hH,fun p hp=>(hH0 p hp).trans_lt hgap,hbH⟩
    | succ j ih=>
      intro hj
      obtain ⟨hjS,hjBall,hjB⟩:=ih (by omega)
      have hTS:=hT.smooth η hη hη1 _ hjS hjBall
      have hVal (m:ℕ):=hT.value η hη hη1 m (zdy L C B j (m + L))
        (trial H T η j) (znk hC hT.B_pos _ _) hjS hjBall (hjB (m + L))
      refine ⟨hH.sub hTS,?_,?_⟩
      · intro p hp
        calc
          ‖trial H T η (j + 1) p - reference p‖ =
              ‖(H p - reference p) - T η (trial H T η j) p‖ :=by
            congr 1
            dsimp [trial]
            abel
          _≤ ‖H p - reference p‖ + ‖T η (trial H T η j) p‖ :=norm_sub_le _ _
          _≤ r0 + η * D:=by
            apply add_le_add (hH0 p hp)
            exact ((hVal 0).norm_le hp).trans (mul_le_mul_of_nonneg_left (by simpa using hbD j (by omega)) hη.le)
          _ < r1:=hηD
      · intro m
        have hh:=(hbH m).sub hU hs hH hTS (hVal m)
        apply hh.mono_const
        dsimp only [zdy]
        have hp:0≤ B m (zdy L C B j (m + L)):=
          le_trans zero_le_one (hT.B_pos m _ (znk hC hT.B_pos j (m + L)))
        nlinarith
  have hdiff: ∀ j≤ n,∀ m,
      WB U s m (zdR L C B K j m * η ^ (j + 1))
        (trial H T η (j + 1) - trial H T η j):=by
    intro j
    induction j with
    | zero=>
      intro hj m
      have hBall:zaW U reference r1 H:=fun p hp=>(hH0 p hp).trans_lt hgap
      have hTS:=hT.smooth η hη hη1 H hH hBall
      have hh:=(hT.value η hη hη1 m (C (m + L)) H (hC _) hH hBall (hbH _)).neg hU hTS
      have he:trial H T η (0 + 1) - trial H T η 0= -(T η H):=by
        funext p; simp only [trial,Pi.sub_apply,Pi.neg_apply]; abel
      rw [he]
      have hh':WB U s m (η * B m (C (m + L))) (-(T η H)):=
        hh.congr (by intro p hp; rfl)
      convert hh' using 1
      try rfl
      dsimp only [zdR]
      simp only [Nat.zero_add,pow_one]
      ring
    | succ j ih=>
      intro hj m
      obtain ⟨hf,hfBall,hbf⟩:=hstates (j + 1) (by omega)
      obtain ⟨hg,hgBall,hbg⟩:=hstates j (by omega)
      let C':=max (zdy L C B (j + 1) (m + L)) (zdy L C B j (m + L))
      have hC':1≤ C':=(znk hC hT.B_pos _ _).trans (le_max_left _ _)
      have hD':0≤ zdR L C B K j (m + L) * η ^ (j + 1):=
        mul_nonneg (zzr hC hT.B_pos hT.K_pos _ _) (pow_nonneg hη.le _)
      have hh:=hT.difference η hη hη1 m C' _ _ _ hC' hD' hf hg hfBall hgBall
        ((hbf (m + L)).mono_const (le_max_left _ _))
        ((hbg (m + L)).mono_const (le_max_right _ _)) (ih (by omega) (m + L))
      have hTF:=hT.smooth η hη hη1 _ hf hfBall
      have hTG:=hT.smooth η hη hη1 _ hg hgBall
      have hn:=hh.neg hU (hTF.sub hTG)
      rw [show j + 1 + 1=j + 2 by omega,zP3]
      have hn':WB U s m
          (K m C' * η * (zdR L C B K j (m + L) * η ^ (j + 1)))
          (-(T η (trial H T η (j + 1)) - T η (trial H T η j))):=
        hn.congr (fun _ _=>rfl)
      convert hn' using 1
      dsimp only [zdR,C']
      rw [pow_succ]
      ring
  intro j hj
  obtain ⟨hjS,hjBall,hjB⟩:=hstates j (by omega)
  refine ⟨hjS,hjBall,hjB,?_⟩
  intro m
  rw [zP4]
  have hnext:=(hstates (j + 1) (by omega)).1
  exact (hdiff j hj m).neg hU (hnext.sub hjS)
lemma zXi {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} (hs:0≤ s) {reference H:E→ F} {r0 r1:ℝ} (hgap:r0 < r1)
    {L:ℕ} {T:ℝ→ (E→ F)→ E→ F} {B K:ℕ→ ℝ→ ℝ}
    (hT:zdd U s reference r1 L T B K)
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiffOn ℝ ∞ H U)
    (hH0: ∀ p∈ U,‖H p-reference p‖ ≤ r0)
    (hbH: ∀ m,WB U s m (C m) H) (n:ℕ) {D:ℝ} (hD:0 < D)
    (hbD: ∀ j≤ n,B 0 (zdy L C B j L)≤ D):
    0 < min 1 ((r1-r0)/(2*D))∧
    ∀ η:ℝ,0 < η→ η≤ min 1 ((r1-r0)/(2*D))→
    ∀ j≤ n,ContDiffOn ℝ ∞ (trial H T η j) U∧
      zaW U reference r1 (trial H T η j)∧
      (∀ m,WB U s m (zdy L C B j m) (trial H T η j))∧
      (∀ m,WB U s m (zdR L C B K j m*η^(j+1))
        (trial H T η j+T η (trial H T η j)-H)):=by
  refine ⟨lt_min zero_lt_one (div_pos (sub_pos.mpr hgap) (by positivity)),?_⟩
  intro η hη hsmall
  have hη1:η≤ 1:=hsmall.trans (min_le_left _ _)
  have hηD:r0+η*D < r1:=by
    have hh:=(le_div_iff₀ (by positivity:0 < 2*D)).mp
      (hsmall.trans (min_le_right _ _))
    nlinarith
  exact ZyD hU hs hgap hT hC hH hH0 hbH n D hbD hη hη1 hηD
end SR.zbx
end
section
open Set
open scoped ContDiff
namespace SR.SM
open RM WE
lemma ZKv {U:Set Base} {F:RField 4}
    (hF:ContDiff ℝ ∞ F) (hU:zb6 F U) {s C K:ℝ} {m:ℕ}
    (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    (hb:WB U s m C (zbY F))
    (hGD: ∀ x∈ U,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ K)
    (hGN: ∀ x∈ U,‖(zgw F x ⬝ᵥ zgw F x)⁻¹‖ ≤ K):
    zbX (fun p=>complexify (F p)) U s m (zlu m C K):=by
  let J:=zbY F
  have hJ:ContDiff ℝ ∞ J:=zrG hF
  have hJn: ∀ x∈ U,zfe (J x) 4≠ 0:=hU.good
  obtain ⟨hscalar,hvector⟩:=ZXU hU.isOpen.uniqueDiffOn
    hJ hs hC hK hb hU.determinant hJn hGD hGN
  have hmap:MapsTo (zjo ∘ J) U zCm:=
    fun x hx=>zTu (hU.determinant x hx) (hU.good x hx)
  have hcoeff:=zQ4.zOY.comp
    (zjo.contDiff.comp hJ).contDiffOn hmap
  have hsc (i:Fin 8):ContDiffOn ℝ ∞ (fun x=>zxx (J x) i) U:=by
    have hh:=Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hcoeff (Sum.inl i))
    apply hh.congr
    intro x hx
    change zxx (J x) i=(LowJet.zsR (zjo (J x)) i).re
    rw [Ze9,Complex.ofReal_re]
  have hvc (i:Fin 5):ContDiffOn ℝ ∞ (fun x=>zxy (J x) i) U:=by
    apply contDiffOn_pi.mpr
    intro a
    have hh:=Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hcoeff (Sum.inr (i,a)))
    apply hh.congr
    intro x hx
    change zxy (J x) i a=(LowJet.zrc (zjo (J x)) i a).re
    rw [ZiD,Complex.ofReal_re]
  have hcs (i:Fin 8):WB U s m (zlu m C K)
      (fun p=>LowJet.zsR (twoJet (fun p=>complexify (F p)) p) i):=by
    have hh:=zCb hU.isOpen.uniqueDiffOn (hsc i) (hscalar i) Complex.ofRealLI
    apply hh.congr
    intro p hp
    change LowJet.zsR (twoJet (fun p=>complexify (F p)) p) i=
      (zxx (J p) i:ℂ)
    rw [show twoJet (fun p=>complexify (F p)) p=zjo (J p) from
      congrFun (zHx hF) p]
    exact Ze9 (J p) i
  have hcv (i:Fin 5):WB U s m (zlu m C K)
      (fun p=>LowJet.zrc (twoJet (fun p=>complexify (F p)) p) i):=by
    have hh:=zCb hU.isOpen.uniqueDiffOn (hvc i) (hvector i) (zTv 4)
    apply hh.congr
    intro p hp
    change LowJet.zrc (twoJet (fun p=>complexify (F p)) p) i=
      complexify (zxy (J p) i)
    rw [show twoJet (fun p=>complexify (F p)) p=zjo (J p) from
      congrFun (zHx hF) p]
    ext a
    exact ZiD (J p) i a
  exact ⟨⟨⟨hcs 0,hcs 1,hcs 2,hcs 3,hcs 4,hcs 5,hcs 6,hcs 7⟩,hcv 0,hcv 1⟩,
    hcv 2,hcv 3,hcv 4⟩
end SR.SM
end
section
open Set
open scoped ContDiff
namespace SR
open WE
namespace SM
lemma zbX.mono_const {n:ℕ} {F:Field n}
    {U:Set Base} {s C D:ℝ} {m:ℕ}
    (h:zbX F U s m C) (hCD:C≤ D):
    zbX F U s m D:=
  ⟨⟨⟨h.xxX.mono_const hCD,h.xxY.mono_const hCD,h.xyX.mono_const hCD,
      h.xyY.mono_const hCD,h.yyX.mono_const hCD,h.yyY.mono_const hCD,
      h.ratioxx.mono_const hCD,h.ratioxy.mono_const hCD⟩,
      h.secondxx.mono_const hCD,h.secondxy.mono_const hCD⟩,
      h.dualx.mono_const hCD,h.dualy.mono_const hCD,h.dualn.mono_const hCD⟩
end SM
namespace RM
open SM
lemma zNw (m:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧
      ∀ {U:Set Base} {F:RField 4},ContDiff ℝ ∞ F→ zb6 F U→
      ∀ {s B:ℝ},0 < s→ 1≤ B→
      WB U s m B (zbY F)→
      (∀ x∈ U,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B)→
      (∀ x∈ U,‖(zgw F x ⬝ᵥ zgw F x)⁻¹‖ ≤ B)→
      zbX (fun x=>complexify (F x)) U s m (A*B^d)∧
      WB U s m (A*B^d) (zdb F):=by
  obtain ⟨D,hD,hfree⟩:=ZJ7 m
  obtain ⟨d,A,hA,hpoly⟩:=
    (ZN0 m).add (Zzr m (zero_le_one.trans hD))
  refine ⟨d,A,hA,?_⟩
  intro U F hF hU s B hs hB hb hG hN
  have hp:=hpoly B hB
  have hfb:0≤ zzL m D B B:=by
    unfold zzL zt6
    have hnormal:=ZaS m (zero_le_one.trans hB) (zero_le_one.trans hB)
    unfold zj5 zAm zrM zfl
    positivity
  have hrb:=(Zek m (zero_le_one.trans hB) (zero_le_one.trans hB)).1
  constructor
  · exact (ZKv hF hU hs hB hB hb hG hN).mono_const
      ((le_add_of_nonneg_right hfb).trans hp.2)
  · exact (hfree hF hU hs hB hB hb hG
      (fun x hx=>(le_abs_self _).trans (hN x hx))).mono_const
      ((le_add_of_nonneg_left (zero_le_one.trans hrb)).trans hp.2)
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR.zdV
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def znn (m:ℕ) (D B:ℝ):ℝ:=
  2^m*B*((m.factorial:ℝ)*D*B^(m+1)*B^m)
public def zok (m:ℕ) (D B:ℝ):ℝ:=
  2^m*((m.factorial:ℝ)^2*B^(m+1)*(1+2*znn m D B)^m)
lemma ZgC (m:ℕ) {D B:ℝ} (hD:0≤ D) (hB:0≤ B):
    0≤ znn m D B:=by unfold znn; positivity
lemma ZB5 {x B:ℝ} (hx:0 < x) (hB:1≤ B) (hi:x⁻¹≤ B):
    (Real.sqrt x)⁻¹≤ B:=by
  have hh:=zY4 hx hB hi (j:=0) (m:=0) (Nat.le_refl 0)
  have he:x^(-1/2:ℝ)=(Real.sqrt x)⁻¹:=by
    rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hx.le]
  simpa only [Nat.cast_zero,Nat.zero_add,sub_zero,pow_one,he] using hh
lemma ZKB (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ {U:Set E},UniqueDiffOn ℝ U→
      ∀ {s B:ℝ} {f:E→ ℝ},0 < s→ 1≤ B→
      ContDiffOn ℝ ∞ f U→ (∀ x∈ U,0 < f x)→
      (∀ x∈ U,(f x)⁻¹≤ B)→ WB U s m B f→
      WB U s m (znn m D B) (fun x=>Real.sqrt (f x)):=by
  obtain ⟨D,hD,hbound⟩:=Zi0 (E:=E) m
  refine ⟨D,hD,?_⟩
  intro U hU s B f hs hB hf hp hi hb
  have hr:=hf.sqrt (fun x hx=>(hp x hx).ne')
  have hi':=hr.inv (fun x hx=>(Real.sqrt_pos.mpr (hp x hx)).ne')
  have hh:=hb.mul_real hU hs.le (zero_le_one.trans hB) (by positivity)
    hf hi' (hbound hU hs hB hB hf hp hi hb)
  apply hh.congr
  intro x hx
  change Real.sqrt (f x)=f x*(Real.sqrt (f x))⁻¹
  rw [← div_eq_mul_inv,eq_div_iff (Real.sqrt_pos.mpr (hp x hx)).ne']
  exact Real.mul_self_sqrt (hp x hx).le
lemma ZKw (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ {U:Set E},UniqueDiffOn ℝ U→
      ∀ {s B A:ℝ} {f g:E→ ℝ},0 < s→ 1≤ B→ 0≤ A→
      ContDiffOn ℝ ∞ f U→ ContDiffOn ℝ ∞ g U→
      (∀ x∈ U,0 < f x)→ (∀ x∈ U,0 < g x)→
      (∀ x∈ U,(f x)⁻¹≤ B)→ (∀ x∈ U,(g x)⁻¹≤ B)→
      WB U s m B f→ WB U s m B g→
      WB U s m A (f-g)→
      WB U s m (znn m D B) (fun x=>Real.sqrt (f x))∧
      WB U s m (znn m D B) (fun x=>Real.sqrt (g x))∧
      WB U s m (zok m D B*A)
        (fun x=>Real.sqrt (f x)-Real.sqrt (g x)):=by
  obtain ⟨D,hD,hr⟩:=ZKB (E:=E) m
  refine ⟨D,hD,?_⟩
  intro U hU s B A f g hs hB hA hf hg hfp hgp hfi hgi hfb hgb hdiff
  have hrf:=hf.sqrt (fun x hx=>(hfp x hx).ne')
  have hrg:=hg.sqrt (fun x hx=>(hgp x hx).ne')
  have bF:=hr hU hs hB hf hfp hfi hfb
  have bG:=hr hU hs hB hg hgp hgi hgb
  have hS:0≤ znn m D B:=ZgC m (zero_le_one.trans hD) (zero_le_one.trans hB)
  have hsum:=bF.add hU hs.le hrf hrg bG
  have hsum':WB U s m (1+2*znn m D B)
      (fun x=>Real.sqrt (f x)+Real.sqrt (g x)):=hsum.mono_const (by linarith)
  have hpos (x:E) (hx:x∈ U):0 < Real.sqrt (f x)+Real.sqrt (g x):=
    add_pos (Real.sqrt_pos.mpr (hfp x hx)) (Real.sqrt_pos.mpr (hgp x hx))
  have hinv (x:E) (hx:x∈ U):
      ‖(Real.sqrt (f x)+Real.sqrt (g x))⁻¹‖ ≤ B:=by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos x hx))]
    exact ((inv_le_inv₀ (hpos x hx) (Real.sqrt_pos.mpr (hfp x hx))).mpr
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans (ZB5 (hfp x hx) hB (hfi x hx))
  have bInv:=hsum'.zwN hU hs (by linarith) hB (hrf.add hrg)
    (fun x hx=>(hpos x hx).ne') hinv
  have hsmoothInv:=(hrf.add hrg).inv (fun x hx=>(hpos x hx).ne')
  have hh:=hdiff.mul_real hU hs.le hA (by positivity) (hf.sub hg) hsmoothInv bInv
  refine ⟨bF,bG,?_⟩
  have hh':WB U s m (zok m D B*A)
      (fun x=>(f x-g x)*(Real.sqrt (f x)+Real.sqrt (g x))⁻¹):=by
    exact (hh.congr (fun _ _=>rfl)).mono_const (by unfold zok; linarith)
  apply hh'.congr
  intro x hx
  exact ZgD (hfp x hx) (hgp x hx)
end SR.zdV
end
section
open Set
open scoped ContDiff
namespace SR.zdV
open WE RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zxe (m:ℕ) (D B:ℝ):ℝ:=
  1+2^m*B*znn m D B+2^m*B*zok m D B
lemma ZKp (m:ℕ):
    ∃ d:ℕ,∃ C:ℝ,1≤ C∧
    ∀ {U:Set E},UniqueDiffOn ℝ U→ ∀ {s B A:ℝ} {ψ f g:E→ ℝ},
      0 < s→ 1≤ B→ 0≤ A→
      ContDiffOn ℝ ∞ ψ U→ ContDiffOn ℝ ∞ f U→ ContDiffOn ℝ ∞ g U→
      (∀ x∈ U,0 < f x)→ (∀ x∈ U,0 < g x)→
      (∀ x∈ U,(f x)⁻¹≤ B)→ (∀ x∈ U,(g x)⁻¹≤ B)→
      WB U s m B ψ→ WB U s m B f→ WB U s m B g→
      WB U s m A (f-g)→
      WB U s m (C*B^d) (zb0 ψ f)∧
      WB U s m (C*B^d) (zb0 ψ g)∧
      WB U s m (C*B^d*A) (fun x=>zb0 ψ f x-zb0 ψ g x):=by
  obtain ⟨D,hD,hr⟩:=ZKw (E:=E) m
  have hpoly:zar (zxe m D):=by
    unfold zxe zok znn
    repeat first
      | exact zga
      | apply zar.add
      | apply zar.mul
      | apply zar.pow
      | (apply za4; positivity)
  obtain ⟨d,C,hC,hpoly⟩:=hpoly
  refine ⟨d,C,hC,?_⟩
  intro U hU s B A ψ f g hs hB hA hψ hf hg hfp hgp hfi hgi hbψ hbf hbg hdiff
  obtain ⟨bF,bG,bDiff⟩:=hr hU hs hB hA hf hg hfp hgp hfi hgi hbf hbg hdiff
  have hB0:=zero_le_one.trans hB
  have hS:=ZgC m (zero_le_one.trans hD) hB0
  have hR:0≤ zok m D B:=by unfold zok; positivity
  have hleft:2^m*B*znn m D B≤ zxe m D B:=by
    unfold zxe
    have hn:0≤ 2^m*B*zok m D B:=by positivity
    linarith
  have hright:2^m*B*zok m D B≤ zxe m D B:=by
    unfold zxe
    have hn:0≤ 2^m*B*znn m D B:=by positivity
    linarith
  have hfroot:=hf.sqrt (fun x hx=>(hfp x hx).ne')
  have hgroot:=hg.sqrt (fun x hx=>(hgp x hx).ne')
  have hfa:=hbψ.mul_real hU hs.le hB0 hS hψ hfroot bF
  have hga:=hbψ.mul_real hU hs.le hB0 hS hψ hgroot bG
  refine ⟨hfa.mono_const (hleft.trans (hpoly B hB).2),
    hga.mono_const (hleft.trans (hpoly B hB).2),?_⟩
  have hda:=hbψ.mul_real hU hs.le hB0 (mul_nonneg hR hA) hψ (hfroot.sub hgroot) bDiff
  have hsize:2^m*B*(zok m D B*A)≤ C*B^d*A:=by
    calc
      _=(2^m*B*zok m D B)*A:=by ring
      _≤ C*B^d*A:=mul_le_mul_of_nonneg_right (hright.trans (hpoly B hB).2) hA
  apply (hda.mono_const hsize).congr
  intro x hx
  dsimp only [zb0]
  ring
end SR.zdV
end
section
open Set
open scoped ContDiff
namespace SR.zae
open SM RM zdV WE zbx
public def ziF (m:ℕ) (B:ℝ):ℝ:=2^m*B*(m.factorial:ℝ)*B^m
lemma zIW (m:ℕ):zar (ziF m):=by
  unfold ziF
  repeat first
    | exact zga
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
variable {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
lemma ZBF (d:Budgets U V s F ψ Q χ e)
    (m:ℕ) {B:ℝ} (hB:1≤ B) (hi:d.inv m≤ B) (hf:d.forms m≤ B):
    zfY d m≤ ziF m B:=by
  have hI:=d.inv_pos m
  have hF:=d.forms_pos m
  unfold zfY ziF
  gcongr
lemma ZcR (m:ℕ):
    ∃ p:ℕ,∃ C:ℝ,1≤ C∧
    ∀ {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
      {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base},
      ∀ (_h:zdu U V s r ρ R reference F ψ Q χ e)
        (d:Budgets U V s F ψ Q χ e),
      0 < s→ s≤ 1→ 0 < ρ→ ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      d.inv m≤ B→ d.forms m≤ B→ d.psi m≤ B→
    ∀ (A A':Base→ Tensor) (D:ℝ),0≤ D→
      ContDiffOn ℝ ∞ A U→ ContDiffOn ℝ ∞ A' U→
      zaW U reference r A→ zaW U reference r A'→
      WB U s m B A→ WB U s m B A'→
      WB U s m D (A-A')→
      WB V s m (C*B^p) (zb0 ψ (coefficient Q e A))∧
      WB V s m (C*B^p) (zb0 ψ (coefficient Q e A'))∧
      WB V s m (C*B^p*D)
        (fun x=>zb0 ψ (coefficient Q e A) x-zb0 ψ (coefficient Q e A') x):=by
  obtain ⟨k,C₀,hC₀,hamp⟩:=ZKp (E:=Base) m
  let S:=fun B:ℝ=>1+B+ziF m B*B
  have hSp:zar S:=
    ((za4 zero_le_one).add zga).add
      ((zIW m).mul zga)
  have hpoly:zar (fun B=>C₀*(S B)^k*(1+ziF m B)):=
    ((za4 (zero_le_one.trans hC₀)).mul (hSp.pow k)).mul
      ((za4 zero_le_one).add (zIW m))
  obtain ⟨p,C,hC,hpoly⟩:=hpoly
  refine ⟨p,C,hC,?_⟩
  intro U V s r ρ R reference F ψ Q χ e h d hs hs1 hρ B hB hρB hi hf hψ A A' D hD hA hA' hball hball' hbA hbA' hbD
  have hB0:=zero_le_one.trans hB
  have hJ:0≤ ziF m B:=by unfold ziF; positivity
  have hS:1≤ S B∧B≤ S B∧ziF m B*B≤ S B:=by
    dsimp [S]
    have hh:0≤ ziF m B*B:=mul_nonneg hJ hB0
    constructor
    · linarith
    constructor <;> linarith
  have hfactor:=ZBF d m hB hi hf
  have hcoeff (T:Base→ Tensor) (hT:ContDiffOn ℝ ∞ T U)
      (hbT:WB U s m B T):WB V s m (S B) (coefficient Q e T):=by
    have hh:=zHI h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
      (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hB0 h.smoothQ h.smoothInv
      h.invInto hT (d.inv_bound m) (d.forms_bound m) hbT
    exact hh.mono_const ((mul_le_mul_of_nonneg_right hfactor hB0).trans hS.2.2)
  have hdiff:=zQr h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
    (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hD h.smoothQ h.smoothInv
    h.invInto hA hA' (d.inv_bound m) (d.forms_bound m) hbD
  have hdiff':WB V s m (ziF m B*D)
      ((coefficient Q e A)-(coefficient Q e A')):=
    hdiff.mono_const (mul_le_mul_of_nonneg_right hfactor hD)
  have hpos (T:Base→ Tensor) (ht:zaW U reference r T):
      ∀ x∈ V,0 < coefficient Q e T x:=
    fun x hx=>hρ.trans_le (zoG h.invInto h.margin ht hx).1
  have hinv (T:Base→ Tensor) (ht:zaW U reference r T):
      ∀ x∈ V,(coefficient Q e T x)⁻¹≤ S B:=by
    intro x hx
    exact ((inv_le_inv₀ (hpos T ht x hx) hρ).mpr
      (zoG h.invInto h.margin ht hx).1).trans (hρB.trans hS.2.1)
  obtain ⟨ha,ha',hd⟩:=hamp h.domain.isOpen.uniqueDiffOn hs hS.1 (mul_nonneg hJ hD)
    h.smoothPsi (zpU h.smoothQ h.smoothInv h.invInto hA)
    (zpU h.smoothQ h.smoothInv h.invInto hA')
    (hpos A hball) (hpos A' hball') (hinv A hball) (hinv A' hball')
    ((d.psi_bound m).mono_const (hψ.trans hS.2.1)) (hcoeff A hA hbA) (hcoeff A' hA' hbA') hdiff'
  have hsize:=(hpoly B hB).2
  have hbase:C₀*(S B)^k≤ C*B^p:=by
    calc
      _≤ C₀*(S B)^k*(1+ziF m B):=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _≤ _:=hsize
  have hdiffsize:C₀*(S B)^k*(ziF m B*D)≤ C*B^p*D:=by
    calc
      _≤ (C₀*(S B)^k*(1+ziF m B))*D:=by
        have hz:0≤ C₀*(S B)^k:=by positivity
        nlinarith [mul_nonneg hz hD]
      _≤ _:=mul_le_mul_of_nonneg_right hsize hD
  exact ⟨ha.mono_const hbase,ha'.mono_const hbase,hd.mono_const hdiffsize⟩
end SR.zae
end
section
namespace SR.SM
open RM
lemma zD1 (m:ℕ):
    zar (zcO m):=by
  unfold zcO znb
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma zLo (n m:ℕ):
    zar (zck n m):=by
  unfold zck znb zmm
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma zH1 (n m:ℕ):
    zar (zgE n m):=by
  unfold zgE zmm
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma zwJ (n m:ℕ):
    zar (zb7 n m):=by
  unfold zb7
  exact ((za4 (by positivity)).add
    ((za4 (by positivity)).mul zga)).add
      (zH1 n m)
lemma zXG (n m q:ℕ):
    zar (fun x=>zhh n m x q):=by
  induction q with
  | zero=>exact zH1 n m
  | succ q ih=>
    exact ih.add ((zwJ n m).mul
      ((zLo n (m+1+q)).pow (q+1)))
lemma zX5 (n m q:ℕ):
    zar (fun x=>zkH n m x q):=
  ((za4 zero_le_one).add (zXG n (m+1) q)).add
    (zXG n m q)
lemma ZEw (n m q:ℕ):
    zar (fun x=>zhO n m x q):=by
  unfold zhO
  exact (((za4 (Nat.cast_nonneg n)).mul
    (za4 (by positivity))).mul
      (zX5 n m q)).mul
        ((za4 (by positivity)).add (zX5 n m q))
end SR.SM
namespace SR.zch
open RM
lemma zCJ (L:ℕ) (K C:ℕ→ ℝ→ ℝ)
    (hK: ∀ m,zar (K m)) (hC: ∀ m,zar (C m))
    (q m:ℕ):zar (fun x=>zdi L (fun r=>K r x) (fun r=>C r x) q m):=by
  induction q generalizing m with
  | zero=>exact hC m
  | succ q ih=>exact (hK m).mul (ih (m+L))
end SR.zch
namespace SR.SM
open RM
lemma Zzh (n L:ℕ) (B D:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hD: ∀ m,zar (D m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q m:ℕ):
    zar (fun x=>zoW n L (fun r=>B r x) (fun r=>D r x) q m):=by
  let κ:=fun r x=>max (zcO r (B r x))
    (D r x * zb7 n (r+L) (B (r+L) x))
  have hκ (r:ℕ):zar (κ r):=
    ((zD1 r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((zwJ n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hi:=(zwJ n m).comp (hB m) (hB1 m)
  have hsum:=zar.sum (Finset.range q)
    (fun i x=>zb7 n m (B m x)*
      zch.zdi (L+1) (fun r=>κ r x) (fun r=>κ r x) i (m+(L+1)))
    (fun i _=>hi.mul (zch.zCJ (L+1) κ κ hκ hκ i (m+(L+1))))
  exact hi.add hsum
end SR.SM
end
section
open Set
open scoped ContDiff
namespace SR.zae
open SM RM zdV WE zbx
variable {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
lemma ZHA (d:Budgets U V s F ψ Q χ e)
    (m:ℕ) {B:ℝ} (hB:1≤ B) (hc:d.chi m≤ B) (hp:d.pull m≤ B):
    zi6 d m≤ ziF m B:=by
  have hχ:=d.chi_pos m
  have hP:=d.pull_pos m
  unfold zi6 ziF
  gcongr
lemma ZKg (q m:ℕ):
    ∃ p:ℕ,∃ C:ℝ,1≤ C∧
    ∀ {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
      {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base},
      ∀ (_h:zdu U V s r ρ R reference F ψ Q χ e)
        (d:Budgets U V s F ψ Q χ e),
      0 < s→ s≤ 1→ 0 < ρ→ ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      d.inv (m+q+2)≤ B→ d.forms (m+q+2)≤ B→ d.psi (m+q+2)≤ B→
      d.mode (m+q+2)≤ B→ d.normal (m+q+2)≤ B→ d.chi m≤ B→ d.pull m≤ B→
    ∀ δ η:ℝ,0 < δ→ 0 < η→ η≤ 1→
    ∀ (A A':Base→ Tensor) (D:ℝ),0≤ D→
      ContDiffOn ℝ ∞ A U→ ContDiffOn ℝ ∞ A' U→
      zaW U reference r A→ zaW U reference r A'→
      WB U s (m+q+2) B A→ WB U s (m+q+2) B A'→
      WB U s (m+q+2) D (A-A')→
      WB U s m (η*(C*B^p)) (zj0 δ s F ψ Q χ e q η A)∧
      WB U s m ((C*B^p)*η*D)
        (zj0 δ s F ψ Q χ e q η A-zj0 δ s F ψ Q χ e q η A'):=by
  obtain ⟨a,C₀,hC₀,hamp⟩:=ZcR (m+q+2)
  let Z:=fun B:ℝ=>zhO 4 m B q *
    (Real.sqrt 2 * 2^(m+q+2)*B)^2*(C₀*B^a)^2
  have hZ:zar Z:=
    ((ZEw 4 m q).mul
      ((((za4 (by positivity)).mul (za4 (by positivity))).mul
        zga).pow 2)).mul
      (((za4 (zero_le_one.trans hC₀)).mul (zga.pow a)).pow 2)
  obtain ⟨p,C,hC,hpoly⟩:=(za4 zero_le_one).add
    (((za4 (show (0:ℝ)≤ 2 by norm_num)).mul (zIW m)).mul hZ)
  refine ⟨p,C,hC,?_⟩
  intro U V s r ρ R reference F ψ Q χ e h d hs hs1 hρ B hB hρB hi hf hψ hm hn hχ hp δ η hδ hη hη1 A A' D hD hA hA' hball hball' hbA hbA' hbD
  obtain ⟨ha,ha',had⟩:=hamp h d hs hs1 hρ B hB hρB hi hf hψ A A' D hD hA hA' hball hball' hbA hbA' hbD
  have hB0:=zero_le_one.trans hB
  have hAB:0≤ C₀*B^a:=by positivity
  have hsa:=h.zgh hρ hA hball
  have hsb:=h.zgh hρ hA' hball'
  have hτs:η*s≤ s:=mul_le_of_le_one_left hs.le hη1
  have hcancel:η*s/s=η:=mul_div_cancel_right₀ _ hs.ne'
  have hcoeff:=(d.mode_bound (m+q+2)).mono_const hm
  have hnormal:=(d.normal_bound (m+q+2)).mono_const hn
  have hval:=Zi2 h.smoothF h.domain hsa hδ (mul_pos hη hs) hs hτs hs1
    hB0 hAB hB0 q m hcoeff ha hnormal
  have hval':WB V s m (Z B*η)
      (zhP δ (η*s) F (zb0 ψ (coefficient Q e A)) q):=by
    convert hval using 1
    rw [hcancel]
    dsimp [Z]
    ring
  have hz:0≤ Z B:=by
    have hh:=zEZ 4 m q hB0
    dsimp [Z]
    positivity
  have hv:=h.zHs d hs hs1 (mul_nonneg hz hη.le)
    (znI h.smoothF h.domain hsa δ (η*s) q) hval'
  have hdiff:=Zi3 h.smoothF h.domain hsa hsb hδ
    (mul_pos hη hs) hs hτs hs1 hB0 hAB (mul_nonneg hAB hD) hB0 q m hcoeff ha ha' had hnormal
  have hdiff':WB V s m (2*Z B*D*η)
      (fun x=>zhP δ (η*s) F (zb0 ψ (coefficient Q e A)) q x-
        zhP δ (η*s) F (zb0 ψ (coefficient Q e A')) q x):=by
    convert hdiff using 1
    rw [hcancel]
    dsimp [Z]
    ring
  have hd:=h.zHs d hs hs1 (by positivity)
    ((znI h.smoothF h.domain hsa δ (η*s) q).sub
      (znI h.smoothF h.domain hsb δ (η*s) q)) hdiff'
  have hout:=ZHA d m hB hχ hp
  have hbudget:1+2*ziF m B*Z B≤ C*B^p:=(hpoly B hB).2
  have hb0:0≤ ziF m B:=by unfold ziF; positivity
  have hvalue:zi6 d m*Z B≤ C*B^p:=
    (mul_le_mul_of_nonneg_right hout hz).trans (by nlinarith [mul_nonneg hb0 hz])
  have hdifference:2*zi6 d m*Z B≤ C*B^p:=by
    have hh:=mul_le_mul_of_nonneg_right hout (mul_nonneg (by norm_num:(0:ℝ)≤ 2) hz)
    nlinarith
  constructor
  · apply hv.mono_const
    calc
      _=η*(zi6 d m*Z B):=by ring
      _≤ _:=mul_le_mul_of_nonneg_left hvalue hη.le
  · apply (hd.mono_const (show zi6 d m*(2*Z B*D*η)≤ C*B^p*η*D from by
      calc
        _=(2*zi6 d m*Z B)*(η*D):=by ring
        _≤ _:=by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right hdifference (mul_nonneg hη.le hD))).congr
    intro x hx
    exact (map_sub (zcS χ x) _ _).symm
end SR.zae
end
section
open Set
open scoped ContDiff
namespace SR.zae
open SM RM zdV WE zbx
public def zek (p:ℕ→ ℕ) (C G:ℕ→ ℝ) (m:ℕ) (A:ℝ):ℝ:=
  C m*(G m+max 1 A)^(p m)
lemma ZKh (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C:ℕ→ ℝ),(∀ m,1≤ C m)∧
    ∀ {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
      {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base},
      ∀ (_h:zdu U V s r ρ R reference F ψ Q χ e)
        (d:Budgets U V s F ψ Q χ e),
      0 < s→ s≤ 1→ 0 < ρ→ ∀ G:ℕ→ ℝ,(∀ m,1≤ G m)→
      (∀ m,ρ⁻¹≤ G m∧d.inv (m+q+2)≤ G m∧d.forms (m+q+2)≤ G m∧
        d.psi (m+q+2)≤ G m∧d.mode (m+q+2)≤ G m∧d.normal (m+q+2)≤ G m∧
        d.chi m≤ G m∧d.pull m≤ G m)→
      ∀ δ:ℝ,0 < δ→ zdd U s reference r (q+2)
        (zj0 δ s F ψ Q χ e q) (zek p C G) (zek p C G):=by
  classical
  choose p C hC hmean using fun m=>ZKg q m
  refine ⟨p,C,hC,?_⟩
  intro U V s r ρ R reference F ψ Q χ e h d hs hs1 hρ G hG hbounds δ hδ
  have hmajor (m:ℕ) (A:ℝ) (_hA:1≤ A):1≤ zek p C G m A:=by
    apply one_le_mul_of_one_le_of_one_le (hC m)
    apply one_le_pow₀
    exact (hG m).trans (le_add_of_nonneg_right ((zero_le_one.trans (le_max_left 1 A))))
  have happly (m:ℕ) (A:ℝ) (hA:1≤ A) (η:ℝ) (hη:0 < η) (hη1:η≤ 1)
      (f g:Base→ Tensor) (D:ℝ) (hD:0≤ D)
      (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
      (hfball:zaW U reference r f) (hgball:zaW U reference r g)
      (hfb:WB U s (m+(q+2)) A f) (hgb:WB U s (m+(q+2)) A g)
      (hdb:WB U s (m+(q+2)) D (f-g)):=by
    let B:=G m+max 1 A
    have hBG:G m≤ B:=le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A))
    have hBA:A≤ B:=(le_max_right 1 A).trans
      (le_add_of_nonneg_left (zero_le_one.trans (hG m)))
    have hB:1≤ B:=(hG m).trans hBG
    obtain ⟨hρG,hi,hforms,hψ,hmode,hnormal,hχ,hpull⟩:=hbounds m
    have horders:m+(q+2)=m+q+2:=by omega
    rw [horders] at hfb hgb hdb
    exact hmean m h d hs hs1 hρ B hB (hρG.trans hBG) (hi.trans hBG) (hforms.trans hBG)
      (hψ.trans hBG) (hmode.trans hBG) (hnormal.trans hBG) (hχ.trans hBG) (hpull.trans hBG)
      δ η hδ hη hη1 f g D hD hf hg hfball hgball (hfb.mono_const hBA) (hgb.mono_const hBA) hdb
  refine ⟨hmajor,hmajor,?_,?_,?_⟩
  · intro η hη hη1 f hf hfball
    exact h.zAi hρ hf hfball δ q η
  · intro η hη hη1 m A f hA hf hfball hb
    have hz:WB U s (m+(q+2)) 0 (f-f):=by
      apply (zdF U s (m+(q+2)) (F:=Tensor)).congr
      intro x hx
      simp
    exact (happly m A hA η hη hη1 f f 0 le_rfl hf hf hfball hfball hb hb hz).1
  · intro η hη hη1 m A D f g hA hD hf hg hfball hgball hfb hgb hdb
    exact (happly m A hA η hη hη1 f g D hD hf hg hfball hgball hfb hgb hdb).2
end SR.zae
end
section
namespace SR.RM
lemma zar.nonneg {f:ℝ→ ℝ} (hf:zar f)
    {x:ℝ} (hx:1≤ x):0≤ f x:=by
  obtain ⟨_,_,_,h⟩:=hf
  exact (h x hx).1
end SR.RM
namespace SR.zae
open RM zbx
lemma zFJ (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m) (hG: ∀ m,zar (G m))
    (m:ℕ) {H:ℝ→ ℝ} (hH:zar H):
    zar (fun x=>zek p C (fun r=>G r x) m (H x)):=
  (za4 (hC m)).mul
    (((hG m).add ((za4 zero_le_one).max hH)).pow (p m))
public def zxn (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (j m:ℕ) (x:ℝ):ℝ:=
  zdy L (fun r=>H r x) (zek p C (fun r=>G r x)) j m
public def zFI (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (j m:ℕ) (x:ℝ):ℝ:=
  zdR L (fun r=>H r x)
    (zek p C (fun r=>G r x)) (zek p C (fun r=>G r x)) j m
lemma zFK (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m))
    (j m:ℕ):zar (zxn L p C G H j m):=by
  induction j generalizing m with
  | zero=>exact hH m
  | succ j ih=>
    exact (hH m).add (zFJ p C G hC hG m (ih (m+L)))
lemma ZJM (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m))
    (j m:ℕ):zar (zFI L p C G H j m):=by
  induction j generalizing m with
  | zero=>exact zFJ p C G hC hG m (hH (m+L))
  | succ j ih=>
    exact (zFJ p C G hC hG m
      ((zFK L p C G H hC hG hH (j+1) (m+L)).max
        (zFK L p C G H hC hG hH j (m+L)))).mul (ih (m+L))
lemma ZcN (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m)) (n:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧ ∀ x:ℝ,1≤ x→ ∀ j≤ n,
      zek p C (fun r=>G r x) 0 (zxn L p C G H j L x)≤ A*x^d:=by
  let f:=fun j x=>zek p C (fun r=>G r x) 0
    (zxn L p C G H j L x)
  have hf (j:ℕ):zar (f j):=
    zFJ p C G hC hG 0 (zFK L p C G H hC hG hH j L)
  obtain ⟨d,A,hA,hsum⟩:=zar.sum (Finset.range (n+1)) f (fun j _=>hf j)
  refine ⟨d,A,hA,?_⟩
  intro x hx j hj
  exact (Finset.single_le_sum (fun i _=>(hf i).nonneg hx)
    (Finset.mem_range.mpr (by omega:j < n+1))).trans (hsum x hx).2
end SR.zae
end
section
open scoped BigOperators
namespace SR.zbr
open RM
lemma Zy2 (k:ℕ) (D B K:ℝ→ ℝ) (C:ℕ→ ℝ→ ℝ)
    (hD:zar D) (hB:zar B) (hK:zar K)
    (hC: ∀ m,zar (C m)):
    zar (fun x=>znX k (D x) (B x) (K x) (fun m=>C m x)):=by
  have hp:=(((za4 (show (0:ℝ)≤ 2 by norm_num)).add (hD.mul hB)).add hK).add
    (zar.sum (Finset.range (k/2+1)) C (fun m _=>hC m))
  apply zar.of_le hp
  · intro x hx
    have hd:=hD.nonneg hx
    have hb:=hB.nonneg hx
    have hk:=hK.nonneg hx
    unfold znX
    positivity
  · intro x hx
    have habs: ∀ m,|C m x| =C m x:=fun m=>abs_of_nonneg ((hC m).nonneg hx)
    simp only [znX,habs]
    exact le_rfl
lemma zE2 {x y:ℝ} (hx:0 < x) (hy:0 < y):
    (min x y)⁻¹≤ x⁻¹+y⁻¹:=by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    linarith [inv_nonneg.mpr hy.le]
  · rw [min_eq_right h]
    linarith [inv_nonneg.mpr hx.le]
lemma Zy3 (k:ℕ)
    (ρ a η D B K:ℝ→ ℝ) (C:ℕ→ ℝ→ ℝ) (R A H:ℝ→ ℝ)
    (hD:zar D) (hB:zar B) (hK:zar K)
    (hC: ∀ m,zar (C m))
    (hR:zar R) (hA:zar A) (hH:zar H)
    (hρ: ∀ x,1≤ x→ 0 < ρ x) (ha: ∀ x,1≤ x→ 0 < a x)
    (hη: ∀ x,1≤ x→ 0 < η x)
    (hρR: ∀ x,1≤ x→ (ρ x)⁻¹≤ R x)
    (haA: ∀ x,1≤ x→ (a x)⁻¹≤ A x)
    (hηH: ∀ x,1≤ x→ (η x)⁻¹≤ H x):
    zar (fun x=>(zwz k (ρ x) (a x) (η x)
      (D x) (B x) (K x) (fun m=>C m x))⁻¹):=by
  let S:=fun x=>znX k (D x) (B x) (K x) (fun m=>C m x)
  have hS:zar S:=Zy2 k D B K C hD hB hK hC
  let b:=fun x=>min (η x) (min (ρ x/4) (a x/8))
  let P:=fun x=>H x+4*R x+8*A x
  have hP:zar P:=(hH.add
    ((za4 (show (0:ℝ)≤ 4 by norm_num)).mul hR)).add
      ((za4 (show (0:ℝ)≤ 8 by norm_num)).mul hA)
  apply zNC 10 S b S P hS hP
    (fun x hx=>hS.nonneg hx) (fun x hx=>lt_min (hη x hx)
      (lt_min (div_pos (hρ x hx) (by norm_num)) (div_pos (ha x hx) (by norm_num))))
    (fun _ _=>le_rfl)
  intro x hx
  have hρp:0 < ρ x/4:=div_pos (hρ x hx) (by norm_num)
  have hap:0 < a x/8:=div_pos (ha x hx) (by norm_num)
  have hρi:(ρ x/4)⁻¹≤ 4*R x:=by
    rw [inv_div,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hρR x hx) (by norm_num)
  have hai:(a x/8)⁻¹≤ 8*A x:=by
    rw [inv_div,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (haA x hx) (by norm_num)
  have hi:=zE2 (hη x hx) (lt_min hρp hap)
  have hj:=zE2 hρp hap
  change (min (η x) (min (ρ x/4) (a x/8)))⁻¹≤ H x+4*R x+8*A x
  linarith [hηH x hx]
end SR.zbr
end
section
namespace SR.zbr
open RM
lemma ZcQ {f g:ℝ→ ℝ}
    (hf:zar (fun x=>(f x)⁻¹))
    (hg:zar (fun x=>(g x)⁻¹))
    (hfp: ∀ x,1≤ x→ 0 < f x) (hgp: ∀ x,1≤ x→ 0 < g x):
    zar (fun x=>(min (f x) (g x))⁻¹):=by
  apply zar.of_le (hf.add hg)
  · intro x hx
    exact inv_nonneg.mpr (lt_min (hfp x hx) (hgp x hx)).le
  · intro x hx
    exact zE2 (hfp x hx) (hgp x hx)
lemma Zsv
    (A B N L:ℝ→ ℝ) (a:ℝ) (ha:0 < a)
    (hB:zar B) (hN:zar N) (hL:zar L)
    (hgap: ∀ x,1≤ x→ 1≤ B x-A x):
    zar (fun x=>(zwj (A x) (B x) a (N x) (L x))⁻¹):=by
  let C₁:=fun x=>N x*(1+B x)
  let C₂:=fun x=>L x*(1+2*B x)
  have hC₁:zar C₁:=hN.mul ((za4 zero_le_one).add hB)
  have hC₂:zar C₂:=hL.mul ((za4 zero_le_one).add
    ((za4 (by norm_num:(0:ℝ)≤ 2)).mul hB))
  have h₁:zar (fun x=>(zlq 5 |N x*(1+B x)| (B x-A x))⁻¹):=by
    apply zNC 5 _ _ C₁ (fun _=>1) hC₁
      (za4 zero_le_one) (fun _ _=>abs_nonneg _) (fun x hx=>zero_lt_one.trans_le (hgap x hx))
    · intro x hx
      exact le_of_eq (abs_of_nonneg (hC₁.nonneg hx))
    · intro x hx
      simpa only [one_div,inv_one] using one_div_le_one_div_of_le zero_lt_one (hgap x hx)
  have h₂:zar (fun x=>(zlq 5 |L x*(1+2*B x)| (a/8))⁻¹):=by
    apply zNC 5 _ _ C₂ (fun _=>(a/8)⁻¹) hC₂
      (za4 (by positivity)) (fun _ _=>abs_nonneg _)
      (fun _ _=>by positivity)
    · intro x hx
      exact le_of_eq (abs_of_nonneg (hC₂.nonneg hx))
    · intro _ _
      exact le_rfl
  apply ZcQ h₁ h₂
  · intro x hx
    unfold zlq
    exact pow_pos (lt_min zero_lt_one (div_pos (zero_lt_one.trans_le (hgap x hx)) (by positivity))) _
  · intro x _
    unfold zlq
    exact pow_pos (lt_min zero_lt_one (div_pos (by positivity) (by positivity))) _
end SR.zbr
end
section
open scoped BigOperators ContDiff
namespace SR.RM
public def zNV (Γ:Finset (SM.Base→ ℝ)):
    Finset (SM.Base→ ℝ):=by
  classical
  exact Γ.image (fun f x=>2*f x) ∪
    (Γ.product Γ).image (fun p x=>p.1 x-p.2 x) ∪
    (Γ.product Γ).image (fun p x=>p.1 x+p.2 x)
lemma ZMN {ι:Type*} (Γ:Finset (SM.Base→ ℝ))
    (φ:ι→ SM.Base→ ℝ) (hφ: ∀ i,φ i∈ Γ) (l:zb4 ι):
    zgv φ l∈ zNV Γ:=by
  classical
  rcases l with i | ⟨i,j,b⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨φ i,hφ i,rfl⟩))
  · cases b with
    | false=>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(φ i,φ j),Finset.mem_product.mpr ⟨hφ i,hφ j⟩,rfl⟩)
    | true=>
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(φ i,φ j),Finset.mem_product.mpr ⟨hφ i,hφ j⟩,rfl⟩))
lemma ZMK (Γ:Finset (SM.Base→ ℝ))
    (hΓ: ∀ f∈ Γ,ContDiff ℝ ∞ f):
    ∀ f∈ zNV Γ,ContDiff ℝ ∞ f:=by
  classical
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hf
  · rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
      exact contDiff_const.mul (hΓ g hg)
    · obtain ⟨⟨g,h⟩,hp,rfl⟩:=Finset.mem_image.mp hf
      exact (hΓ g (Finset.mem_product.mp hp).1).sub (hΓ h (Finset.mem_product.mp hp).2)
  · obtain ⟨⟨g,h⟩,hp,rfl⟩:=Finset.mem_image.mp hf
    exact (hΓ g (Finset.mem_product.mp hp).1).add (hΓ h (Finset.mem_product.mp hp).2)
end SR.RM
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xi7:NormedAddCommGroup TF:=inferInstance
local instance Xi8:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xi5: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xi6: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xi9 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xja (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
    {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
    {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
local instance Xjb:DecidableEq (Σ i,ι i):=Classical.decEq _
public def ziN (i:A.centers) (j:ι i):M→ ℝ:=
  restore (i:M) (A.outer i) (φ i j)
public def ziM
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (i:A.centers) (j:ι i):M→ Fin 4→ ℂ:=
  restore (i:M) (A.outer i) ((d i j).zcj hρ δ q (A.zaw i u))
public def zjT
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    M→ RM.RVec 4:=
  ∑ a:Σ i,ι i,zdh τ (A.ziN (φ:=φ) a.1 a.2)
    (A.ziM d hρ δ q u a.1 a.2)
omit [CompactSpace M] in
lemma zK6
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞
      (A.zjT d hρ δ q u):=by
  have hh:=ContMDiff.sum (t:=Finset.univ) (fun (a:Σ i,ι i) _=>zqY τ
    (ze2 (a.1:M) (A.outer_smooth a.1) (A.outer_support a.1)
      (c a.1 a.2).smoothPhase)
    (ze2 (a.1:M) (A.outer_smooth a.1) (A.outer_support a.1)
      ((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff))
  have heq:A.zjT d hρ δ q u=
      fun x=> ∑ i:Σ i,ι i,
        zdh τ (restore (↑i.fst) (A.outer i.fst) (φ i.fst i.snd))
          (restore (↑i.fst) (A.outer i.fst) ⇑((d i.fst i.snd).zcj hρ δ q (A.zaw i.fst u))) x:=by
    funext x
    simp only [zjT,ziN,ziM,Finset.sum_apply]
  rw [heq]; exact hh
lemma ZxY
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zba (fun k x=>(A.zaY k x)^2 • RM.zfC τ
      (fun a:Σ i,ι i=>A.zab k (A.ziN (φ:=φ) a.1 a.2))
      (fun a:Σ i,ι i=>A.zab k
        (A.ziM d hρ δ q u a.1 a.2)) x)=
    A.zba (fun i=>RM.zfC τ
      (fun j=>zaB (φ i j))
      (fun j=>zcM ((d i j).zcj hρ δ q (A.zaw i u)))):=by
  classical
  let Z₀:=fun (a:Σ i,ι i)=>RM.zcz τ
    (zaB (φ a.1 a.2))
    (zcM ((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u)))
  let T:=fun (a:Σ i,ι i) (k:A.centers) (x:SM.Base)=>
    (A.zaY k x)^2 • RM.zcz τ
      (A.zab k (A.ziN (φ:=φ) a.1 a.2))
      (A.zab k (A.ziM d hρ δ q u a.1 a.2)) x
  have ht (a:Σ i,ι i):A.zba (T a)=
      A.zaL A.zap a.1 (fun y=>zaU (Z₀ a (pI y))):=by
    have hs:=(zwb
      ((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u))).trans (hK a.1 a.2)
    have hh:=A.zOB a.1 τ (zaB (φ a.1 a.2))
      (zcM ((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u)))
      ((c a.1 a.2).smoothPhase.comp pI.symm.contDiff)
      (((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff.comp
        pI.symm.contDiff) hs
    simpa only [T,Z₀,ziN,ziM,zaB,zcM,
      Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using hh
  have he:(fun k x=>(A.zaY k x)^2 • RM.zfC τ
      (fun a:Σ i,ι i=>A.zab k (A.ziN (φ:=φ) a.1 a.2))
      (fun a:Σ i,ι i=>A.zab k
        (A.ziM d hρ δ q u a.1 a.2)) x)= ∑ a:Σ i,ι i,T a:=by
    funext k x
    simp only [T,RM.zfC,Finset.smul_sum,Finset.sum_apply]
  rw [he,A.zPQ]
  simp_rw [ht]
  rw [Fintype.sum_sigma]
  funext p
  simp only [zba,RM.zfC,Z₀,Finset.sum_apply,
    zaL,map_sum,Finset.smul_sum]
lemma zW0
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    zaA (sC.symm ∘ A.zjT d hρ δ q u)=
      δ^2 • A.zba (fun i=>
        zlb (d i) hρ (A.zaw i u) +
        zez (d i) hρ δ q (A.zaw i u)) +
      A.zba (fun k x=>(A.zaY k x)^2 • RM.zgO τ
        (fun a:Σ i,ι i=>A.zab k (A.ziN (φ:=φ) a.1 a.2))
        (fun a:Σ i,ι i=>A.zab k
          (A.ziM d hρ δ q u a.1 a.2)) x):=by
  classical
  have hphase (a:Σ i,ι i):ContMDiff pM 𝓘(ℝ) ∞
      (A.ziN (φ:=φ) a.1 a.2):=
    ze2 (a.1:M) (A.outer_smooth a.1) (A.outer_support a.1) (c a.1 a.2).smoothPhase
  have hamp (a:Σ i,ι i):ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞
      (A.ziM d hρ δ q u a.1 a.2):=
    ze2 (a.1:M) (A.outer_smooth a.1) (A.outer_support a.1)
      ((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff
  have hm:=A.zLu τ
    (fun a:Σ i,ι i=>A.ziN (φ:=φ) a.1 a.2)
    (fun a:Σ i,ι i=>A.ziM d hρ δ q u a.1 a.2) hphase hamp
  rw [A.ZxY d hρ δ q u hK] at hm
  have hlocal (i:A.centers):RM.zfC τ
      (fun j=>zaB (φ i j))
      (fun j=>zcM ((d i j).zcj hρ δ q (A.zaw i u)))=
      δ^2 • (zlb (d i) hρ (A.zaw i u) +
        zez (d i) hρ δ q (A.zaw i u)):=by
    have hz:zhe (P i) 0 (G i) (φ i)
        (fun j=>(d i j).zcj hρ δ q (A.zaw i u)) τ 0=
        RM.zfC τ (fun j=>zaB (φ i j))
          (fun j=>zcM ((d i j).zcj hρ δ q (A.zaw i u))):=by
      ext x k
      simp [zhe,znK,zeK,conjugated]
    rw [← hz]
    exact zIK (d i) hρ hδ hτ q (A.zaw i u)
  have he:(fun i=>RM.zfC τ (fun j=>zaB (φ i j))
      (fun j=>zcM ((d i j).zcj hρ δ q (A.zaw i u))))=
      δ^2 • (fun i=>zlb (d i) hρ (A.zaw i u) +
        zez (d i) hρ δ q (A.zaw i u)):=funext hlocal
  rw [he,A.zx0] at hm
  exact hm
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold BigOperators
namespace SR.zai
public def ZXk (P:Finset zaT) (W:Finset ℝ):
    Finset SM.Base:=by
  classical
  exact P.biUnion fun Q=>W.biUnion fun w=>Finset.univ.image (fun j:Fin 3=>w • Q.ξ j)
lemma Xrt (P:Finset zaT) (W:Finset ℝ)
    {Q:zaT} (hQ:Q∈ P) {w:ℝ} (hw:w∈ W) (j:Fin 3):
    w • Q.ξ j∈ ZXk P W:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨Q,hQ,Finset.mem_biUnion.mpr
    ⟨w,hw,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩
end SR.zai
namespace SR.FS
open zai JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zn8 (V:Finset SM.Base):Finset (M→ ℝ):=by
  classical
  exact Finset.univ.biUnion fun i:A.centers=>V.image fun v=>
    restore (i:M) (A.outer i) (za5 v ∘ pI)
lemma zOz (V:Finset SM.Base)
    (i:A.centers) {v:SM.Base} (hv:v∈ V):
    restore (i:M) (A.outer i) (za5 v ∘ pI)∈
      A.zn8 V:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
lemma zEO (V:Finset SM.Base):
    ∀ f∈ A.zn8 V,ContMDiff pM 𝓘(ℝ) ∞ f:=by
  classical
  intro f hf
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hf
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hi
  exact ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    ((za5 v).contDiff.comp pI.contDiff)
lemma Xjp (V:Finset SM.Base)
    {ι:A.centers→ Type*} (φ: ∀ i,ι i→ JP.Base→ ℝ)
    (i:A.centers) (j:ι i) {v:SM.Base} (hv:v∈ V)
    (hφ:zaB (φ i j)=za5 v):
    A.ziN (φ:=φ) i j∈ A.zn8 V:=by
  have he:φ i j=za5 v ∘ pI:=by
    funext x
    have hh:=congrFun hφ (pI x)
    simpa only [zaB,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hh
  simpa only [ziN,he] using A.zOz V i hv
public def zL4 (V:Finset SM.Base) (k:A.centers):
    Finset (SM.Base→ ℝ):=by
  classical
  exact RM.zNV ((A.zn8 V).image (A.zab k))
lemma ZzU (V:Finset SM.Base)
    {ι:Type*} [Fintype ι] [DecidableEq ι] (φ:ι→ M→ ℝ)
    (hφ: ∀ a,φ a∈ A.zn8 V) (k:A.centers)
    (l:RM.zb4 ι):
    zaB (A.zc8 φ k l)∈ A.zL4 V k:=by
  classical
  have he:zaB (A.zc8 φ k l)=
      RM.zgv (fun a=>A.zab k (φ a)) l:=by
    funext x
    simp only [zaB,zc8,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  apply RM.ZMN
  intro a
  exact Finset.mem_image.mpr ⟨φ a,hφ a,rfl⟩
variable [CompactSpace M]
lemma ZDv (V:Finset SM.Base) (k:A.centers):
    ∀ f∈ A.zL4 V k,ContDiff ℝ ∞ f:=by
  classical
  apply RM.ZMK
  intro f hf
  obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
  exact A.zbl k (A.zEO V g hg)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDl (V:Finset SM.Base):
    ∃ P:ℕ→ ℝ,(∀ m,1≤ P m)∧
      ∀ φ∈ A.zn8 V,∀ k:A.centers,
      ∀ (s:ℝ),0 < s→ s≤ 1→ ∀ m v,‖v‖ ≤ 1→
        WE.WB univ s m (P m) (SM.zaa v (A.zab k φ)):=by
  classical
  choose C hC hc using fun (φ:A.zn8 V) m=>
    A.zp7 1 m (A.zEO V φ.val φ.property)
  choose D hD hd using fun (k:A.centers) m=>
    A.ZW3 (V:=ℝ) k m
  let C₀:=fun m=> ∑ φ:A.zn8 V,C φ m
  let D₀:=fun m=> ∑ k:A.centers,D k m
  have hC₀ (m:ℕ):0≤ C₀ m:=Finset.sum_nonneg (fun φ _=>hC φ m)
  have hD₀ (m:ℕ):0≤ D₀ m:=Finset.sum_nonneg (fun k _=>hD k m)
  refine ⟨fun m=>1+D₀ m*C₀ m,fun m=>le_add_of_nonneg_right
    (mul_nonneg (hD₀ m) (hC₀ m)),?_⟩
  intro φ hφ k s hs hs1 m v hv
  let f:A.zn8 V:=⟨φ,hφ⟩
  have hscale:A.za1 1 m s (C f m) φ:=by
    intro i j hj x
    have hh:=hc f m i j hj x
    simp only [one_pow,one_mul] at hh
    calc
      _≤ 1*‖iteratedFDeriv ℝ j (localize (i:M) (A.weight i) φ) x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs1) (norm_nonneg _)
      _≤ C f m:=by simpa only [one_mul] using hh
  have hc':C f m≤ C₀ m:=
    Finset.single_le_sum (fun g _=>hC g m) (Finset.mem_univ f)
  have hd':D k m≤ D₀ m:=
    Finset.single_le_sum (fun i _=>hD i m) (Finset.mem_univ k)
  apply (hd k m φ s (C f m) hs hs1 (hC f m)
    (A.zEO V φ hφ) hscale v hv).mono_const
  exact (mul_le_mul hd' hc' (hC f m) (hD₀ m)).trans
    (le_add_of_nonneg_left zero_le_one)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
    {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
    {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
lemma ZxE
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zjT d hρ δ q u=
      A.zff (fun i=>zgX (d i) hρ δ q (A.zaw i u)):=by
  classical
  have hj (i:A.centers) (j:ι i):
      restore (i:M) (A.outer i)
        ((d i j).displacement hρ δ q (A.zaw i u) ∘ pI)=
      zdh τ (A.ziN (φ:=φ) i j) (A.ziM d hρ δ q u i j):=by
    have hh:=A.zxC i τ (zaB (φ i j))
      (zcM ((d i j).zcj hρ δ q (A.zaw i u)))
      ((zwb _).trans (hK i j))
    simpa only [zbM.displacement,zau.zl0,
      zbM.zcj,ziN,ziM,
      zaB,zcM,Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using hh
  have hi (i:A.centers):
      restore (i:M) (A.outer i)
        (zgX (d i) hρ δ q (A.zaw i u) ∘ pI)=
      ∑ j:ι i,zdh τ (A.ziN (φ:=φ) i j)
        (A.ziM d hρ δ q u i j):=by
    calc
      _= ∑ j:ι i,restore (i:M) (A.outer i)
          ((d i j).displacement hρ δ q (A.zaw i u) ∘ pI):=by
        funext p
        by_cases hp:p∈ (chart (i:M)).source
        · simp only [restore,indicator_of_mem hp,Function.comp_apply,zyL,
            Finset.sum_apply,Finset.smul_sum]
        · simp only [restore,indicator_of_notMem hp,Finset.sum_apply,Finset.sum_const_zero]
      _=_:=Finset.sum_congr rfl (fun j _=>hj i j)
  rw [zjT,Fintype.sum_sigma]
  exact (Finset.sum_congr rfl (fun i _=>hi i)).symm
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae WE
local instance XwX:NormedAddCommGroup TF:=inferInstance
local instance XwY:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XwV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XwW: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XwZ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xw0 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zz0 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ A₀ B₀:ℝ,0≤ A₀→ 0≤ B₀→ ∀ (τ δ:ℝ),0 < τ→ τ≤ 1→ 0≤ δ→ δ≤ τ→
      ∀ (U V:M→ Space),ContMDiff pM sM ∞ U→
      ContMDiff pM sM ∞ V→
      A.WB τ (m+1) (A₀*(δ*τ)) U→
      A.WB τ (m+1) (B₀*δ^2) V→
      A.TW τ m (D*(2*A₀*B₀+B₀^2)*(δ^3/τ)) (zbN U V + zaA V):=by
  classical
  choose E hE he using fun i:A.centers=>A.ziW (V:=Space) i (m+1)
  choose Q hQ hq using fun i:A.centers=>A.zAU i m
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  let C:=fun i:A.centers=>L*E i
  let B:=fun i:A.centers=>4*2^m*(C i)^2
  let K:=fun i:A.centers=>2^m*Q i*B i
  have hC (i):0≤ C i:=mul_nonneg (norm_nonneg _) (hE i)
  have hB' (i):0≤ B i:=by
    have hc:=hC i
    dsimp [B]
    positivity
  have hK (i):0≤ K i:=by
    have hb:=hB' i
    have hqi:=hQ i
    dsimp [K]
    positivity
  have hsum:0≤ ∑ i,K i:=Finset.sum_nonneg (fun i _=>hK i)
  refine ⟨D*∑ i,K i,mul_nonneg hD (Finset.sum_nonneg (fun i _=>hK i)),?_⟩
  intro A₀ B₀ hA hB τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV
  let S:ℝ:=2*A₀*B₀+B₀^2
  have hS:0≤ S:=add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hB) (sq_nonneg _)
  have hreadU (i):=sC.contDiff.comp (A.zbl i hU)
  have hreadV (i):=sC.contDiff.comp (A.zbl i hV)
  have hbu (i):WE.WB univ τ (m+1) ((C i*A₀)*δ*τ)
      (sC ∘ A.zab i U):=by
    have hh:=(he i U τ (A₀*(δ*τ)) hτ hτ1 (by positivity) hU hbU).linear
      uniqueDiffOn_univ hτ.le (A.zbl i hU).contDiffOn
      sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  have hbv (i):WE.WB univ τ (m+1) ((C i*B₀)*δ^2)
      (sC ∘ A.zab i V):=by
    have hh:=(he i V τ (B₀*δ^2) hτ hτ1 (by positivity) hV hbV).linear
      uniqueDiffOn_univ hτ.le (A.zbl i hV).contDiffOn
      sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T:=fun i x=>RM.zbA
      (sC ∘ A.zab i U) (sC ∘ A.zab i V) x +
      RM.za7 (sC ∘ A.zab i V) x
  have hT (i):ContDiff ℝ ∞ (T i):=contDiffOn_univ.mp
    ((RM.zgJ isOpen_univ (hreadU i).contDiffOn
      (hreadV i).contDiffOn).add (RM.zlg isOpen_univ (hreadV i).contDiffOn))
  have hbT (i):WE.WB univ τ m (B i*S*(δ^3/τ)) (T i):=by
    convert RM.zB9 isOpen_univ hτ hδ hδτ
      (mul_nonneg (hC i) hA) (mul_nonneg (hC i) hB)
      (hreadU i).contDiffOn (hreadV i).contDiffOn (hbu i) (hbv i) using 1
    dsimp [B,S]
    ring
  have hprod (i):WE.WB univ τ m
      ((∑ j,K j)*S*(δ^3/τ)) (fun x=>(A.zaY i x)^2 • T i x):=by
    have hh:=(hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (mul_nonneg (hB' i) hS) (by positivity))
      ((A.zjy i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*S*(δ^3/τ))=K i*S*(δ^3/τ):=by dsimp [K]; ring
      _≤ (∑ j,K j)*S*(δ^3/τ):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i)) hS) (by positivity)
  have hout:=hd (fun i x=>(A.zaY i x)^2 • T i x) τ
    ((∑ i,K i)*S*(δ^3/τ)) hτ hτ1 (by positivity)
    (fun i=>((A.zjy i).pow 2).smul (hT i)) hprod
  have heq:A.zba (fun i x=>(A.zaY i x)^2 • T i x)=
      zbN U V + zaA V:=by
    have ht:(fun i x=>(A.zaY i x)^2 • T i x)=
        (fun i x=>(A.zaY i x)^2 • RM.zbA
          (sC ∘ A.zab i U) (sC ∘ A.zab i V) x) +
        (fun i x=>(A.zaY i x)^2 •
          RM.za7 (sC ∘ A.zab i V) x):=by
      funext i x
      exact smul_add _ _ _
    rw [ht,A.zh9,A.zz9 hU hV,A.zsp hV]
  rw [heq] at hout
  convert hout using 1
  dsimp [S]
  ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xjs:NormedAddCommGroup TF:=inferInstance
local instance Xjt:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xjq: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xjr: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xjv (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xjw (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
    {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
    {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
local instance Xju:DecidableEq (Σ i,ι i):=Classical.decEq _
public def zrZ
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ∀ x:M,CT x:=
  δ^2 • A.zba (fun i=>zlb (d i) hρ (A.zaw i u) +
    zez (d i) hρ δ q (A.zaw i u))
public noncomputable def zr0
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ∀ x:M,CT x:=by
  classical
  exact A.zba (fun k x=>(A.zaY k x)^2 • RM.zgO τ
    (fun a:Σ i,ι i=>A.zab k (A.ziN (φ:=φ) a.1 a.2))
    (fun a:Σ i,ι i=>A.zab k (A.ziM d hρ δ q u a.1 a.2)) x)
lemma ZxF
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zr0 d hρ δ q u x)):=by
  classical
  apply A.zmn
  intro k
  apply ((A.zjy k).pow 2).smul
  apply RM.zJE
  · intro a
    exact A.zbl k (ze2 (a.1:M) (A.outer_smooth a.1)
      (A.outer_support a.1) (c a.1 a.2).smoothPhase)
  · intro a
    exact A.zbl k (ze2 (a.1:M) (A.outer_smooth a.1)
      (A.outer_support a.1) ((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff)
lemma zW1
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    zaA (sC.symm ∘ A.zjT d hρ δ q u)=
      A.zrZ d hρ δ q u + A.zr0 d hρ δ q u:=
by
  simpa only [zrZ,zr0] using
    A.zW0 d hρ hδ hτ q u hK
end SmoothingAtlas
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZxV (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
      {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
      {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
      (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
      (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
      (_hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))
      (F V:M→ Space),ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ V→
      ∀ H: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      0 < τ→ τ≤ 1→ 0 < δ→ δ≤ τ→ ∀ A₀ B₀ C₁ C₂ C₃:ℝ,
      0≤ A₀→ 0≤ B₀→
      let U:=sC.symm ∘ A.zjT d hρ δ q u
      A.WB τ (m+1) (A₀*(δ*τ)) U→
      A.WB τ (m+1) (B₀*δ^2) V→
      A.TW τ m C₁ (zbN F U)→
      A.TW τ m C₂ (zbN F V + A.zr0 d hρ δ q u)→
      A.TW τ m C₃ (A.zrZ d hρ δ q u - δ^2 • H)→
      A.TW τ m (C₁+C₂+C₃+D*(2*A₀*B₀+B₀^2)*(δ^3/τ))
        (zaA (F+(U+V)) - zaA F - δ^2 • H):=by
  obtain ⟨D,hD,hd⟩:=A.Zz0 m
  refine ⟨D,hD,?_⟩
  intro ι _ n P G hG φ K τ s c r ρ R reference d hρ δ q u hK F V hF hV H hH hτ hτ1 hδ hδτ A₀ B₀ C₁ C₂ C₃ hA hB
  dsimp only
  intro hbU hbV h₁ h₂ h₃
  let U:=sC.symm ∘ A.zjT d hρ δ q u
  let T:=A.zrZ d hρ δ q u
  let O:=A.zr0 d hρ δ q u
  have hU:ContMDiff pM sM ∞ U:=
    sC.symm.contDiff.contMDiff.comp (A.zK6 d hρ δ q u)
  have hO:=A.ZxF d hρ δ q u
  have hm:zaA U=T+O:=A.zW1 d hρ hδ.ne' hτ.ne' q u hK
  have hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (T x)):=by
    have he:T=zaA U-O:=eq_sub_of_add_eq hm.symm
    rw [he]
    exact (A.zgL hU).sub_section hO
  have hs₁:=A.zn7 hF hU
  have hs₂:=(A.zn7 hF hV).add_section hO
  have hs₃:=hT.sub_section (hH.const_smul_section (a:=δ^2))
  have hs₄:=(A.zn7 hU hV).add_section (A.zgL hV)
  have hout:=A.zia ((hs₁.add_section hs₂).add_section hs₃) hs₄ hτ.le
    (A.zia (hs₁.add_section hs₂) hs₃ hτ.le
      (A.zia hs₁ hs₂ hτ.le h₁ h₂) h₃)
    (hd A₀ B₀ hA hB τ δ hτ hτ1 hδ.le hδτ U V hU hV hbU hbV)
  have he:zaA (F+(U+V))-zaA F-δ^2 • H=
      (zbN F U+(zbN F V+O)+(T-δ^2 • H))+
        (zbN U V+zaA V):=by
    funext x
    ext v w
    have hmean:=congrArg (fun t: ∀ x:M,CT x=>t x v w) hm
    have hid:=zYA ((hF x).mdifferentiableAt (by simp))
      ((hU x).mdifferentiableAt (by simp)) ((hV x).mdifferentiableAt (by simp)) v w (δ^2*H x v w)
    change zcy (F+(U+V)) x v w-zcy F x v w-δ^2*H x v w=
      (zg3 F U x v w+(zg3 F V x v w+O x v w)+(T x v w-δ^2*H x v w))+
        (zg3 U V x v w+zcy V x v w)
    change zcy U x v w=T x v w+O x v w at hmean
    linarith only [hid,hmean]
  rw [he]
  exact hout
end SmoothingAtlas
end SR.FS
end
section
namespace SR.FS
open RM
public def zeZ (n:ℝ):ℝ:=n+2*n^2
lemma zYf {n:ℝ} (hn:0≤ n):
    0≤ zeZ n:=by unfold zeZ; positivity
lemma zYe {n N:ℝ} (hn:0≤ n) (h:n≤ N):
    zeZ n≤ zeZ N:=by
  unfold zeZ
  gcongr
public def zYd (α β:ℕ→ ℝ→ ℝ) (H:ℝ→ ℝ) (m:ℕ) (x:ℝ):ℝ:=
  α m x*H x+β m x*zeZ (H x)
public def zYc (α β γ ζ T:ℕ→ ℝ→ ℝ) (D:ℕ→ ℝ) (H:ℝ→ ℝ)
    (m:ℕ) (x:ℝ):ℝ:=
  ζ m x*H x+γ m x*zeZ (H x)+T m x+
    D m*(2*(α (m+1) x*H x)*(β (m+1) x*zeZ (H x))+
      (β (m+1) x*zeZ (H x))^2)
lemma zYg {H:ℝ→ ℝ} (hH:zar H):
    zar (fun x=>zeZ (H x)):=
  hH.add ((za4 (by norm_num:(0:ℝ)≤ 2)).mul (hH.pow 2))
lemma ZAr (α β:ℕ→ ℝ→ ℝ) (H:ℝ→ ℝ)
    (hα: ∀ m,zar (α m)) (hβ: ∀ m,zar (β m))
    (hH:zar H) (m:ℕ):
    zar (zYd α β H m):=
  ((hα m).mul hH).add ((hβ m).mul (zYg hH))
lemma ZAp (α β γ ζ T:ℕ→ ℝ→ ℝ) (D:ℕ→ ℝ) (H:ℝ→ ℝ)
    (hα: ∀ m,zar (α m)) (hβ: ∀ m,zar (β m))
    (hγ: ∀ m,zar (γ m)) (hζ: ∀ m,zar (ζ m))
    (hT: ∀ m,zar (T m)) (hD: ∀ m,0≤ D m)
    (hH:zar H) (m:ℕ):
    zar (zYc α β γ ζ T D H m):=by
  have hN:=zYg hH
  exact ((((hζ m).mul hH).add ((hγ m).mul hN)).add (hT m)).add
    ((za4 (hD m)).mul
      ((((za4 (by norm_num:(0:ℝ)≤ 2)).mul ((hα (m+1)).mul hH)).mul
        ((hβ (m+1)).mul hN)).add (((hβ (m+1)).mul hN).pow 2)))
lemma ZAq {a b n N δ τ:ℝ}
    (ha:0≤ a) (hb:0≤ b) (hn:0≤ n) (hnN:n≤ N)
    (hδ:0≤ δ) (hτ:0≤ τ):
    (a*n+b*zeZ n)*(δ*τ)≤
      (a*N+b*zeZ N)*(δ*τ):=by
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ hτ)
  exact add_le_add (mul_le_mul_of_nonneg_left hnN ha)
    (mul_le_mul_of_nonneg_left (zYe hn hnN) hb)
lemma ZAo {a b c d t D n N δ τ η:ℝ}
    (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hd:0≤ d)
    (ht:0≤ t) (hD:0≤ D) (hn:0≤ n) (hnN:n≤ N)
    (hδ:0≤ δ) (hτ:0 < τ) (hδτ:δ≤ τ) (hτ1:τ≤ 1) (hη:0≤ η):
    η*(d*n*(δ*τ)+c*zeZ n*δ^2)+δ^2*t*η+
      D*(2*(a*n)*(b*zeZ n)+(b*zeZ n)^2)*(δ^3/τ)≤
    (d*N+c*zeZ N+t+
      D*(2*(a*N)*(b*zeZ N)+(b*zeZ N)^2)) *
      (δ*η+δ^3/τ):=by
  have hN:0≤ N:=hn.trans hnN
  have hnq:=zYf hn
  have hNq:=zYf hN
  have hq:=zYe hn hnN
  have hδ1:δ≤ 1:=hδτ.trans hτ1
  have hdt:δ*τ≤ δ:=mul_le_of_le_one_right hδ hτ1
  have hdsq:δ^2≤ δ:=by nlinarith
  have hdn:d*n≤ d*N:=mul_le_mul_of_nonneg_left hnN hd
  have hcq:c*zeZ n≤ c*zeZ N:=
    mul_le_mul_of_nonneg_left hq hc
  have hfirst:d*n*(δ*τ)+c*zeZ n*δ^2+δ^2*t≤
      (d*N+c*zeZ N+t)*δ:=by
    calc
      _≤ (d*N)*δ+(c*zeZ N)*δ+δ*t:=by
        apply add_le_add
        · exact add_le_add (mul_le_mul hdn hdt (mul_nonneg hδ hτ.le) (mul_nonneg hd hN))
            (mul_le_mul hcq hdsq (sq_nonneg δ) (mul_nonneg hc hNq))
        · exact mul_le_mul_of_nonneg_right hdsq ht
      _=_:=by ring
  have han:a*n≤ a*N:=mul_le_mul_of_nonneg_left hnN ha
  have hbn:b*zeZ n≤ b*zeZ N:=
    mul_le_mul_of_nonneg_left hq hb
  have hcubic:2*(a*n)*(b*zeZ n)+(b*zeZ n)^2≤
      2*(a*N)*(b*zeZ N)+(b*zeZ N)^2:=by
    gcongr
  let A:=d*N+c*zeZ N+t
  let B:=D*(2*(a*N)*(b*zeZ N)+(b*zeZ N)^2)
  have hA:0≤ A:=by dsimp [A]; positivity
  have hB:0≤ B:=by dsimp [B]; positivity
  have hv:0≤ δ^3/τ:=div_nonneg (pow_nonneg hδ 3) hτ.le
  calc
    _=η*(d*n*(δ*τ)+c*zeZ n*δ^2+δ^2*t)+
        D*(2*(a*n)*(b*zeZ n)+(b*zeZ n)^2)*(δ^3/τ):=by ring
    _≤ η*(A*δ)+B*(δ^3/τ):=add_le_add
      (mul_le_mul_of_nonneg_left hfirst hη)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcubic hD) hv)
    _=A*(δ*η)+B*(δ^3/τ):=by ring
    _≤ A*(δ*η+δ^3/τ)+B*(δ*η+δ^3/τ):=add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) hA)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hδ hη)) hB)
    _=_:=by dsimp [A,B]; ring
end SR.FS
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.WE
lemma WB.ZU3 {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U:Set E} {s C:ℝ} {m:ℕ}
    {f:E→ F} (hb:WB U s m C f) (hs:0 < s) (hs1:s≤ 1)
    (hC:0≤ C):WB U 1 m (C/s^m) f:=by
  intro j hj x hx
  simp only [one_pow,one_mul]
  exact (hb.zgn hs hj hx).trans (div_le_div_of_nonneg_left hC
    (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hj))
end SR.WE
namespace SR.zbj
open WE JP
public def zvf {K:Compacts Base} (f:zah (F:=ℝ) K)
    {a:Finset Index} {h:ℝ} (hh:0 < h) (hK:(K:Set Base) ⊆ zcN a h)
    (k:Index):zah (F:=ℝ) K:=by
  refine ⟨fun x=>f x * zd4 a h k x,?_,?_⟩
  · apply zoM (zDD a h)
      ((tsupport_mul_subset_left.trans f.tsupport_subset).trans hK)
    exact f.contDiff.contDiffOn.mul
      (zFb hh (fun y hy=>znO a h hy) k)
  · intro x hx
    change f x * zd4 a h k x=0
    simp only [f.zero_on_compl hx,Pi.zero_apply,zero_mul]
@[simp] lemma XFy {K:Compacts Base}
    (f:zah (F:=ℝ) K) {a:Finset Index} {h:ℝ}
    (hh:0 < h) (hK:(K:Set Base) ⊆ zcN a h) (k:Index) (x:Base):
    zvf f hh hK k x=f x * zd4 a h k x:=rfl
lemma ZgS:
    ∃ C:ℕ→ ℝ,(∀ m,1≤ C m)∧
    ∀ {K:Compacts Base} (f:zah (F:=ℝ) K)
      {a:Finset Index} {h:ℝ} (hh:0 < h) (_hh1:h≤ 1)
      (hK:(K:Set Base) ⊆ zcN a h) (P:ℕ→ ℝ),
      (∀ m,0≤ P m)→ (∀ m,SR.WE.WB univ 1 m (P m) f)→
      ∀ k m,SR.WE.WB univ 1 m (C m*P m/h^m)
        (zvf f hh hK k):=by
  obtain ⟨C,hC,hb⟩:=Za2
  refine ⟨fun m=>2^m*C m,fun m=>one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (hC m),?_⟩
  intro K f a h hh hh1 hK P hP hf k m
  let U:=zcN a h
  have hU:IsOpen U:=zDD a h
  have hnorm:=hb h hh a U hU (fun x hx=>znO a h hx) k m
  have hsm:=zFb hh (fun x hx=>znO a h hx) k
  have hprod:=((hf m).zdg hh.le hh1).zcr hU
  have hmul:=hprod.zuZ hU.uniqueDiffOn hh.le (hP m)
    (zero_le_one.trans (hC m)) f.contDiff.contDiffOn hsm hnorm
  have hd:WB U h m (2^m*P m*C m) (zvf f hh hK k):=
    hmul
  have hprod:0≤ 2^m*P m*C m:=
    mul_nonneg (mul_nonneg (by positivity) (hP m)) (zero_le_one.trans (hC m))
  have hall:=hd.zeO hU
    ((zvf f hh hK k).tsupport_subset.trans hK) hprod
  convert hall.ZU3 hh hh1 hprod using 1
  ring
end SR.zbj
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR
open WE
namespace RM
open SM
lemma zOe {U:Set Base} (hU:IsOpen U)
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {s C:ℝ} {m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb: ∀ j≤ m + 2,WB U 1 j (C / s ^ (j - 2)) F):
    WB U s m C (zbY F):=by
  have hfirst (v:Base) (hv:‖v‖ =1) (j:ℕ) (hj:j≤ m + 1):
      WB U 1 j (C / s ^ (j - 1)) (zaa v F):=by
    have hh:=(hb (j + 1) (by omega)).directional hU zero_lt_one hF.contDiffOn v
    change WB U 1 j (C / s ^ (j - 1)) (fun x=>fderiv ℝ F x v)
    have he:j + 1 - 2=j - 1:=by omega
    simpa only [hv,one_mul,div_one,he] using hh
  have hfirst' (v:Base) (hv:‖v‖ =1):
      WB U s m C (zaa v F):=by
    apply zDU hU hF hs hC _ v hv.le
    intro j hj
    apply (hb j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hsecond (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      WB U s m C (zaa v (zaa w F)):=
    zDU hU (zbK hF w) hs hC (hfirst w hw) v hv.le
  have hx:‖dx‖ =1:=by simp [dx]
  have hy:‖dy‖ =1:=by simp [dy]
  change WB U s m C (fun x i=>zbY F x i)
  apply WB.pi hU.uniqueDiffOn hs hC
  · intro i
    fin_cases i <;> first
      | exact (zbK hF _).contDiffOn
      | exact (zbK (zbK hF _) _).contDiffOn
  · intro i
    fin_cases i
    · exact hfirst' dx hx
    · exact hfirst' dy hy
    · exact hsecond dx dx hx hx
    · exact hsecond dx dy hx hy
    · exact hsecond dy dy hy hy
end RM
namespace JP.Perturbation
open RM zai
lemma ZDE
    {T:SM.Base→ Base} (hT:ContDiff ℝ ∞ T)
    (K:Compacts SM.Base) {V:Set SM.Base} (hV:IsOpen V)
    (hVK:V ⊆ K) {U₀:Set Base} (hU₀:IsOpen U₀)
    (hTU:MapsTo T V U₀) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (G:Base→ Space),ContDiff ℝ ∞ G→ ∀ s C:ℝ,
      0 < s→ s≤ 1→ 0≤ C→
      (∀ j≤ m + 2,WB U₀ 1 j (C / s ^ (j - 2)) G)→
      WB V s m (D * C) (zbY (G ∘ T)):=by
  obtain ⟨B,hB,hb⟩:=zeX hV isOpen_univ K.isCompact hVK
    (subset_univ _) hT.contDiffOn (m + 2)
  let D:ℝ:=((m + 2).factorial:ℝ) * B ^ (m + 2)
  have hD:1≤ D:=one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m + 2))) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro G hG s C hs hs1 hC hp
  apply zOe hV (hG.comp hT) hs hs1
    (mul_nonneg (zero_le_one.trans hD) hC)
  intro j hj
  have hc (k:ℕ) (_:1≤ k) (hkj:k≤ j) (x:SM.Base) (hx:x∈ V):
      ‖iteratedFDerivWithin ℝ k T V x‖ ≤ B:=by
    simpa only [one_pow,one_mul] using hb 1 zero_le_one le_rfl k (hkj.trans hj) x hx
  have hh:=(hp j hj).zgY hV.uniqueDiffOn hU₀.uniqueDiffOn zero_lt_one le_rfl
    hB (div_nonneg hC (pow_nonneg hs.le _)) hT.contDiffOn hG.contDiffOn hTU hc
  apply hh.mono_const
  calc
    (j.factorial:ℝ) * (C / s ^ (j - 2)) * B ^ j=
        ((j.factorial:ℝ) * B ^ j) * C / s ^ (j - 2):=by ring
    _≤ D * C / s ^ (j - 2):=by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
      apply mul_le_mul_of_nonneg_right _ hC
      dsimp [D]
      gcongr
lemma Xqz {ι:Type*}
    (ξ:ι→ SM.Base) (hξ: ∀ i,ξ i≠ 0)
    (U:ι→ Set SM.Base) (hU: ∀ i,IsOpen (U i))
    (K:ι→ Compacts SM.Base) (hUK: ∀ i,U i ⊆ K i)
    {U₀:Set Base} (hU₀:IsOpen U₀)
    (hinto: ∀ i x,x∈ U i→ pI.symm x∈ U₀)
    (Pjet:ℕ→ ℝ) (hPjet: ∀ m,0≤ Pjet m):
    ∃ H:ι→ ℕ→ ℝ,(∀ i m,1≤ H i m)∧
      ∀ (G:Base→ Space),ContDiff ℝ ∞ G→ ∀ s:ℝ,0 < s→ s≤ 1→
      (∀ m j,j≤ m + 2→ WB U₀ 1 j (Pjet m / s ^ (j - 2)) G)→
      ∀ i m,WB (zby (ξ i) (hξ i) (U i) (hU i)).target
        s m (H i m) (zbY ((G ∘ pI.symm) ∘
          (zby (ξ i) (hξ i) (U i) (hU i)).symm)):=by
  classical
  let e:=fun i=>zby (ξ i) (hξ i) (U i) (hU i)
  let T:=fun i=>pI.symm ∘ (e i).symm
  let KV:=fun i=>(K i).map (e i) (zh3 (ξ i) (hξ i) (U i) (hU i)).1.continuous
  have hT (i:ι):ContDiff ℝ ∞ (T i):=
    pI.symm.contDiff.comp
      (zh3 (ξ i) (hξ i) (U i) (hU i)).2
  have hVK (i:ι):(e i).target ⊆ KV i:=by
    exact image_mono (hUK i)
  have hTU (i:ι):MapsTo (T i) (e i).target U₀:=by
    intro x hx
    exact hinto i ((e i).symm x) ((e i).map_target hx)
  choose D hD hd using fun i m=>ZDE (hT i)
    (KV i) (e i).open_target (hVK i) hU₀ (hTU i) m
  let H:=fun i m=>1 + D i m * Pjet m
  refine ⟨H,?_,?_⟩
  · intro i m
    exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hD i m)) (hPjet m))
  · intro G hG s hs hs1 hp i m
    have hh:=hd i m G hG s (Pjet m) hs hs1 (hPjet m) (hp m)
    apply (show WB (e i).target s m (D i m * Pjet m)
      (zbY ((G ∘ pI.symm) ∘ (e i).symm)) from hh).mono_const
    exact le_add_of_nonneg_left zero_le_one
end JP.Perturbation
end SR
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM WE
lemma ZFJ (V:RVec 4):‖V‖ ≤ Real.sqrt (V ⬝ᵥ V):=by
  have hd:0≤ V ⬝ᵥ V:=Finset.sum_nonneg fun i _=>mul_self_nonneg (V i)
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hd,Real.norm_eq_abs,sq_abs]
  simpa only [pow_two,dotProduct] using
    (Finset.single_le_sum (fun j _=>mul_self_nonneg (V j)) (Finset.mem_univ i))
lemma zMy {V:RVec 4} {b:ℝ} (hb:0 < b) (hV:b≤ ‖V‖):
    ‖(V ⬝ᵥ V)⁻¹‖ ≤ (b^2)⁻¹:=by
  have hd:0≤ V ⬝ᵥ V:=Finset.sum_nonneg fun i _=>mul_self_nonneg (V i)
  have hs:b≤ Real.sqrt (V ⬝ᵥ V):=hV.trans (ZFJ V)
  have hsq:b^2≤ V ⬝ᵥ V:=by
    nlinarith [Real.sq_sqrt hd]
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd)]
  exact (inv_le_inv₀ ((sq_pos_of_pos hb).trans_le hsq) (sq_pos_of_pos hb)).mpr hsq
lemma Xky (m:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧
      ∀ {U:Set Base} {F:RField 4},ContDiff ℝ ∞ F→ zb6 F U→
      ∀ {s B c b:ℝ},0 < s→ 1≤ B→ 0 < c→ 0 < b→
      c⁻¹≤ B→ (b^2)⁻¹≤ B→ WB U s m B (zbY F)→
      (∀ x∈ U,c≤ NF.gramDet (zaa dx F x) (zaa dy F x))→
      (∀ x∈ U,b≤ ‖zgw F x‖)→
      zbX (fun x=>complexify (F x)) U s m (A*B^d)∧
      WB U s m (A*B^d) (zdb F):=by
  obtain ⟨d,A,hA,hbound⟩:=zNw m
  refine ⟨d,A,hA,?_⟩
  intro U F hF hU s B c b hs hB hc hb hcB hbB hjet hG hN
  apply hbound hF hU hs hB hjet
  · intro x hx
    have hg:=hc.trans_le (hG x hx)
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg)]
    exact ((inv_le_inv₀ hg hc).mpr (hG x hx)).trans hcB
  · intro x hx
    exact (zMy hb (hN x hx)).trans hbB
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM zai
lemma zNo {ξ:Base} {C:ℝ} (hC:0≤ C) (hξ:‖ξ‖ ≤ C):
    ξ.1^2+ξ.2^2≤ 2*C^2:=by
  have h1: |ξ.1| ≤ C:=by
    exact (show |ξ.1| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_fst_le ξ).trans hξ
  have h2: |ξ.2| ≤ C:=by
    exact (show |ξ.2| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_snd_le ξ).trans hξ
  have hs1:=(sq_le_sq₀ (abs_nonneg ξ.1) hC).mpr h1
  have hs2:=(sq_le_sq₀ (abs_nonneg ξ.2) hC).mpr h2
  rw [sq_abs] at hs1 hs2
  linarith
lemma ZAh {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {ξ:Base} (hξ:ξ≠ 0) (p:Base):
    NF.gramDet (zaa dx (F ∘ (zbf ξ hξ).symm) p)
      (zaa dy (F ∘ (zbf ξ hξ).symm) p)=
      ((ξ.1^2+ξ.2^2)⁻¹)^2 * NF.gramDet
        (zaa dx F ((zbf ξ hξ).symm p))
        (zaa dy F ((zbf ξ hξ).symm p)):=by
  have hdet:((zbf ξ hξ).symm dx).1 * ((zbf ξ hξ).symm dy).2 -
      ((zbf ξ hξ).symm dx).2 * ((zbf ξ hξ).symm dy).1=
      (ξ.1^2+ξ.2^2)⁻¹:=by
    have hn:=(ztP hξ).ne'
    simp only [zNc,dx,dy]
    field_simp
    ring
  have hh:=ZAe hF (zbf ξ hξ).symm.toContinuousLinearMap p
  simp only [ContinuousLinearEquiv.coe_coe] at hh
  exact hh.trans (by rw [hdet])
lemma ZB1 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {ξ:Base} (hξ:ξ≠ 0) {C K:ℝ} (hC:0≤ C) (hK:0≤ K)
    (hξC:‖ξ‖ ≤ C) (p:Base)
    (hG:‖(NF.gramDet (zaa dx F ((zbf ξ hξ).symm p))
      (zaa dy F ((zbf ξ hξ).symm p)))⁻¹‖ ≤ K):
    ‖(NF.gramDet (zaa dx (F ∘ (zbf ξ hξ).symm) p)
      (zaa dy (F ∘ (zbf ξ hξ).symm) p))⁻¹‖ ≤ 4*C^4*K:=by
  rw [ZAh hF hξ,mul_inv_rev,inv_pow,inv_inv,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _≤ K*(2*C^2)^2:=mul_le_mul hG
      (pow_le_pow_left₀ (by positivity) (zNo hC hξC) 2) (sq_nonneg _) hK
    _=_:=by ring
lemma ZB4 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {ξ:Base} (hξ:ξ≠ 0) {C K:ℝ} (hC:0≤ C) (_hK:0≤ K)
    (hξC:‖ξ‖ ≤ C) (p:Base)
    (hImm:Function.Injective (fderiv ℝ F ((zbf ξ hξ).symm p)))
    (hS:zaF (zak F ((zbf ξ hξ).symm p)) (-ξ.2,ξ.1)≠ 0)
    (hN:‖zaF (zak F ((zbf ξ hξ).symm p)) (-ξ.2,ξ.1)‖⁻¹≤ K):
    ‖(zgw (F ∘ (zbf ξ hξ).symm) p ⬝ᵥ
      zgw (F ∘ (zbf ξ hξ).symm) p)⁻¹‖ ≤ 16*C^8*K^2:=by
  let S:=zaF (zak F ((zbf ξ hξ).symm p)) (-ξ.2,ξ.1)
  have hSn:0 < ‖S‖ :=norm_pos_iff.mpr hS
  have hSi:‖(S ⬝ᵥ S)⁻¹‖ ≤ K^2:=by
    have hh:=zMy hSn le_rfl
    rw [← inv_pow] at hh
    exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr hSn.le) hN 2)
  rw [Zed hF hξ p hImm,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,mul_inv_rev,inv_pow,inv_inv,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _≤ K^2*((2*C^2)^2)*((2*C^2)^2):=by
      gcongr
      · exact zNo hC hξC
      · exact zNo hC hξC
    _=_:=by ring
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR
namespace WE
open SM
lemma WB.Zob {E:Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {f:Base→ E} {s C D:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    (L:Base ≃L[ℝ] Base) (hD:1≤ D) (hL:‖L.toContinuousLinearMap‖ ≤ D)
    (hb:WB U s m C f):
    WB (L ⁻¹' U) s m (C*D^m) (f ∘ L):=by
  intro j hj x hx
  rw [L.iteratedFDerivWithin_comp_right f hU hx j]
  have hn:=(iteratedFDerivWithin ℝ j f U (L x)).norm_compContinuousLinearMap_le
    (fun _=>L.toContinuousLinearMap)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hn
  calc
    _≤ s^j*(‖iteratedFDerivWithin ℝ j f U (L x)‖*‖L.toContinuousLinearMap‖^j):=
      mul_le_mul_of_nonneg_left hn (pow_nonneg hs _)
    _=(s^j*‖iteratedFDerivWithin ℝ j f U (L x)‖)*‖L.toContinuousLinearMap‖^j:=by ring
    _≤ C*D^m:=mul_le_mul (hb j hj (L x) hx)
      ((pow_le_pow_left₀ (norm_nonneg _) hL j).trans (pow_le_pow_right₀ hD hj))
      (pow_nonneg (norm_nonneg _) _) hC
end WE
namespace RM
open SM WE
lemma ZNP {U:Set Base} (hU:IsOpen U)
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {s C D:ℝ} {m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (L:Base ≃L[ℝ] Base) (hD:1≤ D) (hL:‖L.toContinuousLinearMap‖ ≤ D)
    (hb: ∀ j≤ m+2,WB U 1 j (C/s^(j-2)) F):
    WB (L ⁻¹' U) s m (C*D^(m+2)) (zbY (F ∘ L)):=by
  apply zOe (hU.preimage L.continuous) (hF.comp L.contDiff) hs hs1
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) _))
  intro j hj
  have hh:=(hb j hj).Zob hU.uniqueDiffOn zero_le_one
    (div_nonneg hC (pow_nonneg hs.le _)) L hD hL
  apply hh.mono_const
  calc
    C/s^(j-2)*D^j=(C*D^j)/s^(j-2):=by ring
    _≤ (C*D^(m+2))/s^(j-2):=by
      gcongr
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM zai WE
public def zFu (m:ℕ) (B:ℝ):ℝ:=
  1+B*B^(m+2)+4*B^5+16*B^10
lemma ZIz (m:ℕ):
    zar (zFu m):=by
  unfold zFu
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma ZcU (m:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧
    ∀ {F:RField 4} {U:Set Base},ContDiff ℝ ∞ F→ IsOpen U→
    ∀ {ξ:Base} (hξ:ξ≠ 0) {s B:ℝ},0 < s→ s≤ 1→ 1≤ B→
      ‖ξ‖ ≤ B→ ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B→
      (∀ j≤ m+2,WB U 1 j (B/s^(j-2)) F)→
      (∀ x∈ U,Function.Injective (fderiv ℝ F x))→
      (∀ x∈ U,Good (zak F x) ξ)→
      (∀ x∈ U,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B)→
      (∀ x∈ U,‖zaF (zak F x) (-ξ.2,ξ.1)‖⁻¹≤ B)→
      zbX
        (fun x=>complexify ((F ∘ (zbf ξ hξ).symm) x))
        ((zbf ξ hξ).symm ⁻¹' U) s m (A*B^d)∧
      WB ((zbf ξ hξ).symm ⁻¹' U) s m (A*B^d)
        (zdb (F ∘ (zbf ξ hξ).symm)):=by
  obtain ⟨q,C,hC,hframe⟩:=zNw m
  obtain ⟨d,A,hA,hpoly⟩:=(za4 (zero_le_one.trans hC)).mul
    ((ZIz m).pow q)
  refine ⟨d,A,hA,?_⟩
  intro F U hF hU ξ hξ s B hs hs1 hB hξB heB hprefix hImm hgood hG hN
  have hB0:=zero_le_one.trans hB
  let S:=zFu m B
  have hterms:1≤ S∧B*B^(m+2)≤ S∧4*B^5≤ S∧16*B^10≤ S:=by
    have h1:0≤ B*B^(m+2):=by positivity
    have h2:0≤ 4*B^5:=by positivity
    have h3:0≤ 16*B^10:=by positivity
    dsimp [S,zFu]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hjet:=(ZNP hU hF hs hs1 hB0
    (zbf ξ hξ).symm hB heB hprefix).mono_const hterms.2.1
  have hset:(zbf ξ hξ) '' U=(zbf ξ hξ).symm ⁻¹' U:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(zbf ξ hξ).symm x,hx,(zbf ξ hξ).apply_symm_apply x⟩
  have hdomain:=zBf hF hU hξ hImm hgood
  rw [hset] at hdomain
  obtain ⟨hcoeff,hfree⟩:=hframe (hF.comp (zbf ξ hξ).symm.contDiff)
    hdomain hs hterms.1 hjet
    (fun x hx=>(ZB1 hF hξ hB0 hB0 hξB x (hG _ hx)).trans
      (by linarith [hterms.2.2.1]))
    (fun x hx=>(ZB4 hF hξ hB0 hB0 hξB x (hImm _ hx)
      (hgood _ hx).2 (hN _ hx)).trans
      (by linarith [hterms.2.2.2]))
  have hout:C*S^q≤ A*B^d:=(hpoly B hB).2
  exact ⟨hcoeff.mono_const hout,hfree.mono_const hout⟩
end SR.RM
end
section
open Set
namespace SR.zai
open SM
lemma Zb6 (ξ:Base) (hξ:ξ≠ 0):
    ‖(zbf ξ hξ).toContinuousLinearMap‖ ≤ 2*‖ξ‖ :=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖zbf ξ hξ v‖ ≤ 2*‖ξ‖*‖v‖
  rw [Zb5,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have hξ1: |ξ.1| ≤ ‖ξ‖ :=by simpa only [Real.norm_eq_abs] using norm_fst_le ξ
  have hξ2: |ξ.2| ≤ ‖ξ‖ :=by simpa only [Real.norm_eq_abs] using norm_snd_le ξ
  have hv1: |v.1| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hv2: |v.2| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_snd_le v
  constructor
  · calc
      _≤ |ξ.1*v.1|+|ξ.2*v.2| :=abs_add_le _ _
      _≤ ‖ξ‖*‖v‖+‖ξ‖*‖v‖ :=by rw [abs_mul,abs_mul]; gcongr
      _=_:=by ring
  · calc
      _≤ |(-ξ.2)*v.1|+|ξ.1*v.2| :=abs_add_le _ _
      _≤ ‖ξ‖*‖v‖+‖ξ‖*‖v‖ :=by rw [abs_mul,abs_neg,abs_mul]; gcongr
      _=_:=by ring
lemma zNB (L:Base→L[ℝ] Base)
    {U:Set Base} (hU:IsOpen U) {j:ℕ} (hj:1≤ j) {x:Base} (hx:x∈ U):
    ‖iteratedFDerivWithin ℝ j L U x‖ ≤ ‖L‖ :=by
  rw [iteratedFDerivWithin_of_isOpen j hU hx]
  cases j with
  | zero=>omega
  | succ j=>
    rw [← norm_iteratedFDeriv_fderiv]
    have he:fderiv ℝ L=fun _=>L:=funext fun _=>L.fderiv
    rw [he]
    cases j with
    | zero=>rw [norm_iteratedFDeriv_zero]
    | succ j=>
      rw [iteratedFDeriv_succ_const]
      simpa only [Pi.zero_apply,norm_zero] using norm_nonneg L
lemma zZE {ξ:Base} (hξ:ξ≠ 0)
    {U:Set Base} (hU:IsOpen U) {j:ℕ} (hj:1≤ j) {x:Base} (hx:x∈ U):
    ‖iteratedFDerivWithin ℝ j (zby ξ hξ U hU) U x‖ ≤ 2*‖ξ‖ :=
  (zNB (zbf ξ hξ).toContinuousLinearMap hU hj hx).trans
    (Zb6 ξ hξ)
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP
open WE zai RM
public def zm6 (m:ℕ) (C J W:ℝ):ℝ:=W*((m.factorial:ℝ)*C*J^m)
lemma ZIw (m:ℕ) {C J W:ℝ→ ℝ}
    (hC:zar C) (hJ:zar J) (hW:zar W):
    zar (fun x=>zm6 m (C x) (J x) (W x)):=
  hW.mul (((za4 (Nat.cast_nonneg m.factorial)).mul hC).mul (hJ.pow m))
lemma zZI {U:Set SM.Base} (hU:IsOpen U)
    {ξ:SM.Base} (hξ:ξ≠ 0) (K:Compacts SM.Base)
    (hK:(K:Set SM.Base) ⊆ U) {s:ℝ≥0} {C J W w:ℝ} {m:ℕ}
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hC:0≤ C) (hJ:1≤ J)
    (hi:‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ J) (hw: |w⁻¹| ≤ W)
    (f:zah (F:=ℝ) K) (hf:SR.WE.WB univ s m C f):
    SR.WE.WB univ s m (zm6 m C J W)
      (w⁻¹ • zla (zby ξ hξ U hU)
        (zh3 ξ hξ U hU).2.contDiffOn K hK f):=by
  let e:=zby ξ hξ U hU
  let g:=zla e (zh3 ξ hξ U hU).2.contDiffOn K hK f
  have hj (j:ℕ) (hj:1≤ j) (_hjm:j≤ m) (y:SM.Base) (hy:y∈ e.target):
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J:=
    (zNB (zbf ξ hξ).symm.toContinuousLinearMap
      e.open_target hj hy).trans hi
  have hseminorm:=ZmJ e
    (zh3 ξ hξ U hU).2.contDiffOn K hK hs hs1 hJ hj f
  have hpush:SR.WE.WB univ s m ((m.factorial:ℝ)*C*J^m) g:=by
    apply (zdl s m g).mono_const
    exact hseminorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (zdL hs hC f hf)
        (Nat.cast_nonneg _)) (pow_nonneg (zero_le_one.trans hJ) _))
  have hscale:=hpush.const_smul uniqueDiffOn_univ g.contDiff.contDiffOn (w⁻¹)
  apply hscale.mono_const
  exact mul_le_mul_of_nonneg_right hw
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (pow_nonneg (zero_le_one.trans hJ) _))
end SR.JP
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.zbj
open WE JP zai
public def zEv (K:Compacts Base) (h:ℝ) (k:Index):Compacts Base:=
  ⟨(K:Set Base) ∩ tsupport (cutoff h k),
    K.isCompact.of_isClosed_subset (K.isCompact.isClosed.inter (isClosed_tsupport _))
      inter_subset_left⟩
public def zhB {K:Compacts Base} (f:zah (F:=ℝ) K)
    {a:Finset Index} {h:ℝ} (hh:0 < h) (hK:(K:Set Base) ⊆ zcN a h)
    (k:Index):zah (F:=ℝ) (zEv K h k):=
  ContDiffMapSupportedIn.of_support_subset (zvf f hh hK k).contDiff
    (fun x hx=>by
      have ht:x∈ tsupport (fun y=>f y * zd4 a h k y):=
        subset_tsupport _ hx
      exact ⟨f.tsupport_subset (tsupport_mul_subset_left ht),
        zl4 a h k (tsupport_mul_subset_right ht)⟩)
@[simp] lemma zPd {K:Compacts Base}
    (f:zah (F:=ℝ) K) {a:Finset Index} {h:ℝ}
    (hh:0 < h) (hK:(K:Set Base) ⊆ zcN a h) (k:Index) (x:Base):
    zhB f hh hK k x=f x * zd4 a h k x:=rfl
lemma Xmu:
    ∃ C:ℕ→ ℝ,(∀ m,1≤ C m)∧
    ∀ {K:Compacts Base} (f:zah (F:=ℝ) K)
      {a:Finset Index} {z:ℝ} (hz:0 < z),z≤ 1→
      ∀ hK:(K:Set Base) ⊆ zcN a (z^6),
      ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→
      (∀ m,SR.WE.WB univ 1 m (P m) f)→
      ∀ (k:Index) {U:Set Base} (hU:IsOpen U) {ξ:Base} (hξ:ξ≠ 0)
        (hKU:(zEv K (z^6) k:Set Base) ⊆ U)
        {s:ℝ≥0},0 < (s:ℝ)→ s≤ 1→
      ∀ {J w:ℝ},1≤ J→ ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ J→
        1≤ w→ ∀ m,
      SR.WE.WB univ s m (C m*P m*J^m/z^(6*m))
        (w⁻¹ • zla (zby ξ hξ U hU)
          (zh3 ξ hξ U hU).2.contDiffOn
          (zEv K (z^6) k) hKU
          (zhB f (pow_pos hz 6) hK k)):=by
  obtain ⟨C,hC,hb⟩:=ZgS
  refine ⟨fun m=>(m.factorial:ℝ)*C m,fun m=>
    one_le_mul_of_one_le_of_one_le (by
      exact_mod_cast (show 1≤ m.factorial from Nat.factorial_pos m)) (hC m),?_⟩
  intro K f a z hz hz1 hK P hP hf k U hU ξ hξ hKU s hs hs1 J w hJ hi hw m
  have hb':SR.WE.WB univ s m (C m*P m/z^(6*m))
      (zhB f (pow_pos hz 6) hK k):=by
    have hh:=(hb f (pow_pos hz 6) (pow_le_one₀ hz.le hz1) hK P hP hf k m).zdg
      s.coe_nonneg hs1
    have hh':SR.WE.WB univ s m (C m*P m/z^(6*m))
        (zvf f (pow_pos hz 6) hK k):=by
      simpa only [pow_mul] using hh
    exact hh'.congr (fun _ _=>rfl)
  have hw': |w⁻¹| ≤ 1:=by
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw))]
    exact inv_le_one_of_one_le₀ hw
  have hp:=zZI hU hξ (zEv K (z^6) k) hKU
    hs hs1 (div_nonneg (mul_nonneg (zero_le_one.trans (hC m)) (hP m))
      (pow_nonneg hz.le _)) hJ hi hw' (zhB f (pow_pos hz 6) hK k) hb'
  convert hp using 1
  unfold zm6
  ring
end SR.zbj
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma Zmh (i:A.centers) (a:Finset Index) (h:ℝ) (k:Index):
    A.zab i (zds (i:M) (A.weight i) a h k)=
      fun y=>A.zaY i y * zd4 a h k y:=by
  funext y
  change (chart (i:M)).target.indicator (fun x=>
      (A.outer i ((chart (i:M)).symm x))^2 *
        zds (i:M) (A.weight i) a h k ((chart (i:M)).symm x))
      (pI.symm y)=_
  by_cases hy:pI.symm y∈ (chart (i:M)).target
  · have he:ziE (i:M)
        ((chart (i:M)).symm (pI.symm y))=y:=by
      change pI ((chart (i:M))
        ((chart (i:M)).symm (pI.symm y)))=y
      rw [(chart (i:M)).right_inv hy,LinearIsometryEquiv.apply_symm_apply]
    simp only [zds,he,zaY,Function.comp_apply,
      zbk,indicator_of_mem hy]
    by_cases hw:A.weight i ((chart (i:M)).symm (pI.symm y))=0
    · simp only [hw,zero_mul,mul_zero]
    · rw [A.outer_one i _ (subset_tsupport _ hw),one_pow,one_mul]
  · simp only [zaY,Function.comp_apply,zbk,
      indicator_of_notMem hy,zero_mul]
public def zif (i:A.centers) (a:Finset Index) (h:ℝ) (k:Index):
    TopologicalSpace.Compacts JP.Base:=
  ⟨(chart (i:M)) '' tsupport (zds (i:M) (A.weight i) a h k),
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono ((zj8
        (i:M) (A.weight i) a h k).trans (A.weight_support i)))⟩
lemma zyG (i:A.centers) (a:Finset Index) (h:ℝ) (k:Index):
    (A.zif i a h k:Set JP.Base) ⊆ A.zan i:=
  Set.image_mono (zj8 (i:M) (A.weight i) a h k)
lemma zRL (i:A.centers) {a:Finset Index} {h:ℝ}
    (hh:0 < h)
    (hcover:(zad (A.zan i):Set SM.Base) ⊆ zcN a h)
    (k:Index):
    tsupport (zhB (A.zer i) hh hcover k) ⊆
      (zad (A.zif i a h k):Set SM.Base):=by
  let f:=zhB (A.zer i) hh hcover k
  have he:(f:SM.Base→ ℝ)=
      A.zab i (zds (i:M) (A.weight i) a h k):=by
    rw [A.Zmh]
    rfl
  intro y hy
  have hK:y∈ (zad (A.zan i):Set SM.Base):=
    (f.tsupport_subset hy).1
  have hr:=A.zvq i
    (zds (i:M) (A.weight i) a h k) hK (by simpa only [← he] using hy)
  obtain ⟨x,⟨p,hp,rfl⟩,rfl⟩:=hK
  refine ⟨chart (i:M) p,⟨p,?_,rfl⟩,rfl⟩
  simpa only [LinearIsometryEquiv.symm_apply_apply,
    (chart (i:M)).left_inv (A.weight_support i hp)] using hr
public def ztY (i:A.centers) {a:Finset Index} {h:ℝ}
    (hh:0 < h)
    (hcover:(zad (A.zan i):Set SM.Base) ⊆ zcN a h)
    (k:Index):zah (F:=ℝ) (zad (A.zif i a h k)):=
  ContDiffMapSupportedIn.of_support_subset
    (zhB (A.zer i) hh hcover k).contDiff
    ((subset_tsupport _).trans (A.zRL i hh hcover k))
@[simp] lemma XhB (i:A.centers) {a:Finset Index} {h:ℝ}
    (hh:0 < h)
    (hcover:(zad (A.zan i):Set SM.Base) ⊆ zcN a h)
    (k:Index) (x:SM.Base):
    A.ztY i hh hcover k x=A.zaY i x * zd4 a h k x:=rfl
lemma ZPg {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i:A.centers) (a:Finset Index) (h:ℝ) (k:Index)
    (f:JP.Base→ V)
    (hf:tsupport f ⊆ (A.zif i a h k:Set JP.Base)):
    tsupport (restore (i:M) (A.outer i) f) ⊆
      tsupport (zds (i:M) (A.weight i) a h k):=by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_cases hs:p∈ (chart (i:M)).source
  · have hn:f (chart (i:M) p)≠ 0:=by
      intro hz
      apply hp
      simp only [restore,indicator_of_mem hs,hz,smul_zero]
    obtain ⟨q,hq,he⟩:=hf (subset_tsupport f hn)
    have hqs:=A.weight_support i
      (zj8 (i:M) (A.weight i) a h k hq)
    have hqp:q=p:=(chart (i:M)).injOn hqs hs he
    simpa only [hqp] using hq
  · exfalso
    apply hp
    simp only [restore,indicator_of_notMem hs]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] {ι:Type*} [Fintype ι]
lemma ZxX (p:ι→ M) (ψ:ι→ M→ ℝ)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact: ∀ i,HasCompactSupport (ψ i)) {ε:ℝ} (hε:0 < ε):
    ∃ e:ℝ,0 < e∧ ∀ (h:ℝ) (s:ι→ Finset Index)
      (ξ:zcQ (ι:=ι)→ SM.Base)
      (G:M→ Space),ContMDiff pM sM ∞ G→
      (∀ a q,zhb p ψ s h a q→
        zk9 G (p a.1) q≠ 0∧zcc G (p a.1) q≠ 0∧
        ε*‖zcc G (p a.1) q‖ ≤
          ‖zaF (zcc G (p a.1) q) (-(ξ a).2,(ξ a).1)‖)→
      ∀ a j q,zhb p ψ s h a q→ q∈ tsupport (ψ j)→
        e*‖zcc G (p j) q‖ ≤
          ‖zaF (zcc G (p j) q)
            (-(zcE (p a.1) (p j) (ξ a) q).2,
              (zcE (p a.1) (p j) (ξ a) q).1)‖ :=by
  obtain ⟨d,L,hd,hL,hbound⟩:=zW2 p ψ hsource hcompact
  let e:=d^2*ε/(4*L^2)
  have he:0 < e:=div_pos (mul_pos (sq_pos_of_pos hd) hε)
    (mul_pos (by norm_num) (sq_pos_of_pos hL))
  refine ⟨e,he,?_⟩
  intro h s ξ G hG hlocal a j q ha hq
  have hqa:q∈ tsupport (ψ a.1):=
    zj8 (p a.1) (ψ a.1) (s a.1) h a.2.1 ha.2
  have hap:q∈ (ccV (p a.1)).source:=by
    rw [zcD]
    exact hsource a.1 hqa
  have hjp:q∈ (ccV (p j)).source:=by
    rw [zcD]
    exact hsource j hq
  have hc:=hbound j a.1 (ccV (p j) q) ⟨q,⟨hq,hqa⟩,rfl⟩
  have hl:=hlocal a q ha
  exact (zQ1 hG (p a.1) (p j) hjp hap (ξ a)
    hd hL hε hl.1 hc.1 hc.2 hl.2.1 hl.2.2).2.1
lemma zRn (q p:M) (ξ:SM.Base) (w:ℝ) {a:M}
    (hap:a∈ (ccV p).source) (haq:a∈ (ccV q).source):
    zcE q p (w • ξ) a=w • zcE q p ξ a:=by
  have he:zdH q (w • ξ)=w • zdH q ξ:=by
    funext z
    simp only [zdH,Function.comp_apply,zg6,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,Pi.smul_apply]
    ring
  unfold zcE
  rw [he]
  change zaz (w • (zdH q ξ ∘ (ccV p).symm))
    (ccV p a)=_
  exact zqB (zvF q p ξ hap haq) w
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZPk (i k:A.centers) (ξ:SM.Base)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    {p:M} (hpi:p∈ tsupport (A.weight i)) (hpk:p∈ tsupport (A.weight k)):
    zaz (A.zab k
      (restore (i:M) (A.outer i) (za5 ξ ∘ pI)))
      (ccV (k:M) p)=zcE (i:M) (k:M) ξ p:=by
  have hi:restore (i:M) (A.outer i) (za5 ξ ∘ pI)=ᶠ[𝓝 p]
      zdH (i:M) ξ:=by
    filter_upwards [houter i p hpi,
      (chart (i:M)).open_source.mem_nhds (A.weight_support i hpi)] with x ho hx
    rw [restore,indicator_of_mem hx,ho,one_smul]
    rfl
  have hpK:p∈ (ccV (k:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support k hpk
  have hc:=(ccV (k:M)).continuousAt_symm
    ((ccV (k:M)).map_source hpK)
  have ht:Tendsto (ccV (k:M)).symm
      (𝓝 (ccV (k:M) p)) (𝓝 p):=by
    simpa only [ContinuousAt,(ccV (k:M)).left_inv hpK] using hc
  have he:=(A.ZiI
    (restore (i:M) (A.outer i) (za5 ξ ∘ pI)) k
      (houter k) hpk).trans (hi.comp_tendsto ht)
  unfold zaz zcE
  rw [he.fderiv_eq (𝕜:=ℝ)]
  rfl
variable [CompactSpace M]
lemma ZPr {ι:Type*} [Fintype ι] [DecidableEq ι]
    (i:ι→ A.centers) (ξ:ι→ SM.Base) (S:ι→ Set M)
    (hS: ∀ a,IsClosed (S a)) (hSi: ∀ a,S a ⊆ tsupport (A.weight (i a)))
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (F:M→ Space) {ε:ℝ}
    (hpure: ∀ a k p,p∈ S a→ p∈ tsupport (A.weight k)→
      ε*‖zak (sC ∘ A.zab k F) (ccV (k:M) p)‖ ≤
        ‖zaF
          (zak (sC ∘ A.zab k F) (ccV (k:M) p))
          (-(zcE (i a:M) (k:M) (ξ a) p).2,
            (zcE (i a:M) (k:M) (ξ a) p).1)‖)
    (hpairs: ∀ a b k p,a≠ b→ p∈ S a→ p∈ S b→ p∈ tsupport (A.weight k)→
      let B:=zak (sC ∘ A.zab k F) (ccV (k:M) p)
      let u:=zcE (i a:M) (k:M) (ξ a) p
      let v:=zcE (i b:M) (k:M) (ξ b) p
      ε*‖B‖ ≤ ‖zaF B (-(u+v).2,(u+v).1)‖ ∧
      ε*‖B‖ ≤ ‖zaF B (-(u-v).2,(u-v).1)‖):
    let φ:=fun a=>restore (i a:M) (A.outer (i a)) (za5 (ξ a) ∘ pI)
    ∀ k l y,y∈ (zad (A.zcT S hS k l):Set SM.Base)→
      ε*‖zak (sC ∘ A.zab k F) y‖ ≤
        ‖zaF (zak (sC ∘ A.zab k F) y)
          (-(zaz (zaB (A.zc8 φ k l)) y).2,
            (zaz (zaB (A.zc8 φ k l)) y).1)‖ :=by
  intro φ k l y hy
  change y∈ pI '' ((chart (k:M)) ''
    (tsupport (A.weight k) ∩ zr6 S l)) at hy
  rcases hy with ⟨_,⟨p,⟨hpk,hpl⟩,rfl⟩,rfl⟩
  have he:zaB (A.zc8 φ k l)=
      zgv (fun a=>A.zab k (φ a)) l:=by
    funext x
    simp only [zaB,zc8,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  change ε*‖zak (sC ∘ A.zab k F)
    (ccV (k:M) p)‖ ≤
    ‖zaF (zak (sC ∘ A.zab k F)
      (ccV (k:M) p))
      (-(zaz (zgv (fun a=>A.zab k (φ a)) l)
          (ccV (k:M) p)).2,
        (zaz (zgv (fun a=>A.zab k (φ a)) l)
          (ccV (k:M) p)).1)‖
  have hd (a:ι):DifferentiableAt ℝ (A.zab k (φ a))
      (ccV (k:M) p):=by
    have hs:=A.zbl k (ze2 (i a:M) (A.outer_smooth (i a))
      (A.outer_support (i a)) ((za5 (ξ a)).contDiff.comp pI.contDiff))
    exact hs.differentiable (by simp) _
  have hder (a:ι) (ha:p∈ S a):
      zaz (A.zab k (φ a)) (ccV (k:M) p)=
        zcE (i a:M) (k:M) (ξ a) p:=
    A.ZPk (i a) k (ξ a) houter (hSi a ha) hpk
  rcases l with a | ⟨a,b,c⟩
  · change ε*‖_‖ ≤ ‖zaF _
      (-(zaz ((2:ℝ) • A.zab k (φ a)) _).2,
        (zaz ((2:ℝ) • A.zab k (φ a)) _).1)‖
    rw [zqB (hd a) 2,hder a hpl,zAq]
    have hh:=hpure a k p hpl hpk
    nlinarith [norm_nonneg (zaF
      (zak (sC ∘ A.zab k F) (ccV (k:M) p))
      (-(zcE (i a:M) (k:M) (ξ a) p).2,
        (zcE (i a:M) (k:M) (ξ a) p).1))]
  · have hh:=hpairs a b.1 k p b.2.symm hpl.1 hpl.2 hpk
    cases c
    · change ε*‖_‖ ≤ ‖zaF _
        (-(zaz (A.zab k (φ a)+A.zab k (φ b.1)) _).2,
          (zaz (A.zab k (φ a)+A.zab k (φ b.1)) _).1)‖
      rw [zM9 (hd a) (hd b.1),hder a hpl.1,hder b.1 hpl.2]
      exact hh.1
    · change ε*‖_‖ ≤ ‖zaF _
        (-(zaz (A.zab k (φ a)-A.zab k (φ b.1)) _).2,
          (zaz (A.zab k (φ a)-A.zab k (φ b.1)) _).1)‖
      rw [zNb (hd a) (hd b.1),hder a hpl.1,hder b.1 hpl.2]
      exact hh.2
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai zbj JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public abbrev zem (s:A.centers→ Finset Index):=Σ i:A.centers,(s i) × Fin 3
public def zhK {s:A.centers→ Finset Index} (a:A.zem s):
    zcQ (ι:=A.centers):=(a.1,a.2.1.val,a.2.2)
omit [CompactSpace M] in
lemma ZAt (s:A.centers→ Finset Index):
    Function.Injective (A.zhK (s:=s)):=by
  rintro ⟨i,a,j⟩ ⟨k,b,l⟩ h
  have hik:i=k:=congrArg Prod.fst h
  subst k
  have hab:a=b:=Subtype.ext (congrArg (fun x=>x.2.1) h)
  have hjl:j=l:=congrArg (fun x=>x.2.2) h
  subst b
  subst l
  rfl
public def zo1 (h:ℝ) {s:A.centers→ Finset Index} (a:A.zem s):Set M:=
  tsupport (zds (a.1:M) (A.weight a.1) (s a.1) h a.2.1.val)
public def zn1 {s:A.centers→ Finset Index}
    (ξ:zcQ (ι:=A.centers)→ SM.Base)
    (w:zcQ (ι:=A.centers)→ ℝ) (a:A.zem s):M→ ℝ:=
  restore (a.1:M) (A.outer a.1)
    (za5 (w (A.zhK a) • ξ (A.zhK a)) ∘ pI)
lemma ZAD
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    {ε κ:ℝ} (hε:0 < ε) (hκ:0 < κ):
    ∃ e:ℝ,0 < e∧ ∀ (h:ℝ) (s:A.centers→ Finset Index)
      (ξ:zcQ (ι:=A.centers)→ SM.Base)
      (w:zcQ (ι:=A.centers)→ ℝ),(∀ a,1≤ w a)→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      (∀ a p,zhb (fun i:A.centers=>(i:M)) A.weight s h a p→
        zk9 G (a.1:M) p≠ 0∧zcc G (a.1:M) p≠ 0∧
        ε*‖zcc G (a.1:M) p‖ ≤
          ‖zaF (zcc G (a.1:M) p) (-(ξ a).2,(ξ a).1)‖)→
      zk5 (fun i:A.centers=>(i:M)) A.weight s h κ ξ w G→
      ∀ k l y,y∈ (zad (A.zcT
        (A.zo1 h (s:=s)) (fun _=>isClosed_tsupport _) k l):Set SM.Base)→
        e*‖zak (sC ∘ A.zab k G) y‖ ≤
          ‖zaF (zak (sC ∘ A.zab k G) y)
            (-(zaz (zaB
              (A.zc8 (A.zn1 ξ w (s:=s)) k l)) y).2,
              (zaz (zaB
                (A.zc8 (A.zn1 ξ w (s:=s)) k l)) y).1)‖ :=by
  classical
  have hsource (i:A.centers):tsupport (A.weight i) ⊆ (chartAt Plane (i:M)).source:=
    by simpa only [chart_source] using A.weight_support i
  obtain ⟨e,he,htransfer⟩:=ZxX
    (fun i:A.centers=>(i:M)) A.weight hsource
    (fun i=>HasCompactSupport.of_compactSpace (A.weight i)) hε
  refine ⟨min e κ,lt_min he hκ,?_⟩
  intro h s ξ w hw G hG hlocal hpairs
  have hlocalw (a:zcQ (ι:=A.centers)) (p:M)
      (ha:zhb (fun i:A.centers=>(i:M)) A.weight s h a p):
      zk9 G (a.1:M) p≠ 0∧zcc G (a.1:M) p≠ 0∧
      ε*‖zcc G (a.1:M) p‖ ≤
        ‖zaF (zcc G (a.1:M) p)
          (-(w a • ξ a).2,(w a • ξ a).1)‖ :=by
    obtain ⟨hg,hb,hm⟩:=hlocal a p ha
    refine ⟨hg,hb,?_⟩
    rw [zAq]
    have hw2:1≤ (w a)^2:=by nlinarith [hw a]
    have hn:=norm_nonneg
      (zaF (zcc G (a.1:M) p) (-(ξ a).2,(ξ a).1))
    nlinarith
  have hS (a:A.zem s):A.zo1 h a ⊆ tsupport (A.weight a.1):=
    zj8 (a.1:M) (A.weight a.1) (s a.1) h a.2.1.val
  have hactive (a:A.zem s) (p:M) (ha:p∈ A.zo1 h a):
      zhb (fun i:A.centers=>(i:M)) A.weight s h (A.zhK a) p:=
    ⟨a.2.1.property,ha⟩
  have hB (k:A.centers) (p:M) (hp:p∈ tsupport (A.weight k)):
      zak (sC ∘ A.zab k G) (ccV (k:M) p)=
        zcc G (k:M) p:=
    (zg8
      (A.zki G k (houter k) hp)).eq_of_nhds
  apply A.ZPr (fun a:A.zem s=>a.1)
    (fun a=>w (A.zhK a) • ξ (A.zhK a))
    (A.zo1 h) (fun _=>isClosed_tsupport _) hS houter G
  · intro a k p ha hp
    rw [hB k p hp]
    exact (mul_le_mul_of_nonneg_right (min_le_left e κ) (norm_nonneg _)).trans
      (htransfer h s (fun a=>w a • ξ a) G hG hlocalw (A.zhK a) k p
        (hactive a p ha) hp)
  · intro a b k p hab ha hb hp
    have has:=hsource a.1 (hS a ha)
    have hbs:=hsource b.1 (hS b hb)
    have hks:=hsource k hp
    have has':p∈ (ccV (a.1:M)).source:=by
      simpa only [zcD] using has
    have hbs':p∈ (ccV (b.1:M)).source:=by
      simpa only [zcD] using hbs
    have hks':p∈ (ccV (k:M)).source:=by
      simpa only [zcD] using hks
    dsimp only
    rw [hB k p hp,
      zRn (a.1:M) (k:M) _ _ hks' has',
      zRn (b.1:M) (k:M) _ _ hks' hbs']
    have hh:=hpairs (A.zhK a) (A.zhK b) k p
      (fun heq=>hab (A.ZAt s heq)) (hactive a p ha) (hactive b p hb) hp
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right e κ) (norm_nonneg _)).trans hh.1,
      (mul_le_mul_of_nonneg_right (min_le_right e κ) (norm_nonneg _)).trans hh.2.1⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology NNReal
namespace SR.FS
open JP JP.Perturbation zae zbj zai
local instance Xl1:NormedAddCommGroup TF:=inferInstance
local instance Xl2:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XlZ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xl0: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xl3 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xl4 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZxI
    {a:A.centers→ Finset Index} {h:ℝ}
    {G:A.centers→ JP.Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,((a i) × Fin 3)→ JP.Base→ ℝ} {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau za8 0 (G i) (hG i) (φ i j)
      (A.zif i (a i) h j.1.val) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (i:A.centers) (j:(a i) × Fin 3):
    tsupport (A.ziM d hρ δ q u i j) ⊆
      A.zo1 h ⟨i,j⟩:=by
  exact A.ZPg i (a i) h j.1.val
    ((d i j).zcj hρ δ q (A.zaw i u))
    ((d i j).zcj hρ δ q (A.zaw i u)).tsupport_subset
omit [CompactSpace M] in
lemma ZxJ
    {a:A.centers→ Finset Index}
    (φ: ∀ i,((a i) × Fin 3)→ JP.Base→ ℝ)
    (ξ:zcQ (ι:=A.centers)→ SM.Base)
    (w:zcQ (ι:=A.centers)→ ℝ)
    (hφ: ∀ i j,φ i j=za5 (w (i,j.1.val,j.2) • ξ (i,j.1.val,j.2)) ∘
      pI) (i:A.centers) (j:(a i) × Fin 3):
    A.ziN (ι:=fun i=>(a i) × Fin 3) (φ:=φ) i j=A.zn1 (s:=a) ξ w ⟨i,j⟩:=by
  simp only [ziN,hφ,zn1,zhK]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XqC:NormedAddCommGroup TF:=inferInstance
local instance XqD:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XqA: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XqB: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XqE (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XqF (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVX:
    ∃ Dv Dt:ℕ→ ℝ,(∀ m,0≤ Dv m)∧(∀ m,0≤ Dt m)∧
      ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)],
      ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F)
        (φ:(i:A.centers)→ ι i→ SM.Base→ ℝ)
        (_hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
        (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts SM.Base),
      (∀ i j,(K i j:Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ τ:ℝ,0 < τ→ τ≤ 1→
      ∀ (X:(i:A.centers)→ ι i→ RM.RField 4),
      (∀ i j,ContDiff ℝ ∞ (X i j))→ (∀ i j,tsupport (X i j) ⊆ K i j)→
      ∀ (target: ∀ i j,zah (F:=zbg) (K i j))
        (Cv Ct:(i:A.centers)→ ι i→ ℕ→ ℝ),
      (∀ i j m,0≤ Cv i j m)→ (∀ i j m,0≤ Ct i j m)→
      (∀ i j m,WE.WB univ τ m (Cv i j m) (X i j))→
      (∀ i j m,WE.WB univ τ m (Ct i j m)
        (RM.zbA (sC ∘ A.zab i F) (X i j) +
          zav.displacement τ (φ i j) (target i j)))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (Dv m*∑ i:A.centers,∑ j,Cv i j m) W)∧
        (∀ m,A.TW τ m (Dt m*∑ i:A.centers,∑ j,Ct i j m)
          (zbN F (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (φ i j) (target i j) x))):=by
  classical
  choose Dv hDv hv using fun m=>A.ztf (V:=RM.RVec 4) m
  choose Dt hDt ht using fun m=>A.zEq m
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst F hF φ hφ K hK τ hτ hτ1 X hX hsp target Cv Ct hCv hCt hsize hres
  let Y:A.centers→ RM.RField 4:=fun i x=> ∑ j,X i j x
  have hY (i:A.centers):ContDiff ℝ ∞ (Y i):=ContDiff.sum (fun j _=>hX i j)
  have hYs (i:A.centers):tsupport (Y i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    apply closure_minimal _ (zad (A.zan i)).isCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hj=>hn (hK i j (hsp i j hj)))
  let T:A.centers→ SM.Base→ Tensor:=fun i x=> ∑ j,
    zav.displacement τ (φ i j) (target i j) x
  have htarget (i:A.centers) (j:ι i):ContDiff ℝ ∞
      (zav.displacement τ (φ i j) (target i j)):=
    contDiffOn_univ.mp (RM.zjq (hφ i j).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hT (i:A.centers):ContDiff ℝ ∞ (T i):=ContDiff.sum (fun j _=>htarget i j)
  have hvn (i:A.centers) (m:ℕ):0≤ ∑ j,Cv i j m:=
    Finset.sum_nonneg (fun j _=>hCv i j m)
  have htn (i:A.centers) (m:ℕ):0≤ ∑ j,Ct i j m:=
    Finset.sum_nonneg (fun j _=>hCt i j m)
  have hyv (i:A.centers) (m:ℕ):WE.WB univ τ m
      (∑ j,Cv i j m) (Y i):=
    WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _=>(hX i j).contDiffOn) (fun j _=>hsize i j m)
  have hlin (i:A.centers):
      RM.zbA (sC ∘ A.zab i F) (Y i)=
        fun x=> ∑ j,RM.zbA
          (sC ∘ A.zab i F) (X i j) x:=by
    simpa only [zpW,A.zei] using
      ztK za8 0 (A.zaj i F)
        Finset.univ (X i) (hX i)
  have hyr (i:A.centers) (m:ℕ):WE.WB univ τ m
      (∑ j,Ct i j m)
      (RM.zbA (sC ∘ A.zab i F) (Y i)+T i):=by
    have he:(RM.zbA (sC ∘ A.zab i F) (Y i)+T i)=
        fun x=> ∑ j,(RM.zbA
          (sC ∘ A.zab i F) (X i j) x+
            zav.displacement τ (φ i j) (target i j) x):=by
      funext x
      rw [Pi.add_apply,hlin]
      exact Finset.sum_add_distrib.symm
    rw [he]
    exact WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _=>(RM.zgJ isOpen_univ
        (sC.contDiff.comp (A.zbl i hF)).contDiffOn
        (hX i j).contDiffOn).add (htarget i j).contDiffOn)
      (fun j _=>hres i j m)
  refine ⟨A.zff Y,A.ztg Y hY,?_,?_⟩
  · intro m
    apply hv m Y τ (∑ i:A.centers,∑ j,Cv i j m) hτ hτ1
      (Finset.sum_nonneg (fun i _=>hvn i m)) hY
    intro i
    exact (hyv i m).mono_const
      (Finset.single_le_sum (fun k _=>hvn k m) (Finset.mem_univ i))
  · intro m
    apply ht m F hF Y hY hYs T hT τ (∑ i:A.centers,∑ j,Ct i j m) hτ hτ1
      (Finset.sum_nonneg (fun i _=>htn i m))
    intro i
    exact (hyr i m).mono_const
      (Finset.single_le_sum (fun k _=>htn k m) (Finset.mem_univ i))
end SmoothingAtlas
end SR.FS
end
section
open scoped BigOperators
namespace SR.SM
open RM
lemma zXE (n L:ℕ) (B D:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hD: ∀ m,zar (D m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q m:ℕ):
    zar (fun x=>zmN n L (fun r=>B r x) (fun r=>D r x) q m):=by
  let κ:=fun r x=>max (zcO r (B r x))
    (D r x * zb7 n (r+L) (B (r+L) x))
  let κ₀:=fun r x=>max (zck n r (B r x))
    (D r x * zb7 n (r+L) (B (r+L) x))
  have hκ (r:ℕ):zar (κ r):=
    ((zD1 r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((zwJ n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hκ₀ (r:ℕ):zar (κ₀ r):=
    ((zLo n r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((zwJ n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hi:=(zwJ n m).comp (hB m) (hB1 m)
  have hsum:=zar.sum (Finset.range q)
    (fun i x=>zb7 n m (B m x)*
      zch.zdi (L+1) (fun r=>κ r x) (fun r=>κ₀ r x) i (m+(L+1)))
    (fun i _=>hi.mul (zch.zCJ (L+1) κ κ₀ hκ hκ₀ i (m+(L+1))))
  exact hsum.add ((zH1 n m).comp (hB m) (hB1 m))
lemma Zzq (n L:ℕ) (B D:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hD: ∀ m,zar (D m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q m:ℕ):
    zar (fun x=>zoX n L (fun r=>B r x) (fun r=>D r x) q m):=by
  have hA:=zXE n L B D hB hD hB1 q (m+1)
  have h2A:=(za4 (show (0:ℝ)≤ 2 by norm_num)).mul hA
  have h1:=(za4 zero_le_one).add h2A
  have h2:=(za4 (show (0:ℝ)≤ 2 by norm_num)).add h2A
  exact ((za4 (Nat.cast_nonneg n)).mul
    (za4 (show (0:ℝ)≤ 2^m by positivity))).mul ((h1.mul h2).add h1)
end SR.SM
namespace SR.RM
open SM
lemma Zsr (L:ℕ) (B D:ℕ→ ℝ→ ℝ) (N:ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hD: ∀ m,zar (D m))
    (hN:zar N) (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q m:ℕ):
    zar (fun x=>zi1 L (fun r=>B r x) (fun r=>D r x) q m (N x)):=by
  exact ((za4 zero_le_one).add
    (zXE 4 L B D hB hD hB1 q m)).mul
      (((za4 (Real.sqrt_nonneg 2)).mul
        (za4 (show (0:ℝ)≤ 2^(m+(q+1)*(L+1)) by positivity))).mul hN)
lemma Xt1 (L:ℕ) (B D:ℕ→ ℝ→ ℝ) (N:ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hD: ∀ m,zar (D m))
    (hN:zar N) (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q m:ℕ):
    zar (fun x=>zl5 L (fun r=>B r x) (fun r=>D r x) q m (N x)):=by
  exact (Zzq 4 L B D hB hD hB1 q m).mul
    ((((za4 (Real.sqrt_nonneg 2)).mul
      (za4 (show (0:ℝ)≤ 2^(m+1+(q+1)*(L+1)) by positivity))).mul hN).pow 2)
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open RM SM
public def zsm (C J N:ℕ→ ℝ) (q m:ℕ):ℝ:=
  (m.factorial:ℝ)*(2^m*(zoW 4 0 C (fun _=>0) q m*N (m+q+1)))*J m^m
public def zuu (C J N:ℕ→ ℝ) (q m:ℕ):ℝ:=
  zd6 m (J m) (J (m+1)) * (2^m *
    zch.zdi 1 (fun r=>zcO r (C r))
      (fun r=>zcO r (C r)*N (r+1)) q m)
lemma ZES (C J N:ℕ→ ℝ→ ℝ)
    (hC: ∀ m,zar (C m)) (hJ: ∀ m,zar (J m))
    (hN: ∀ m,zar (N m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x) (q m:ℕ):
    zar (fun x=>zsm
      (fun r=>C r x) (fun r=>J r x) (fun r=>N r x) q m):=by
  have hz: ∀ m:ℕ,zar (fun _:ℝ=>(0:ℝ)):=
    fun _=>za4 le_rfl
  exact ((za4 (Nat.cast_nonneg m.factorial)).mul
    ((za4 (show (0:ℝ)≤ 2^m by positivity)).mul
      ((Zzh 4 0 C (fun _ _=>0) hC hz hC1 q m).mul
        (hN (m+q+1))))).mul ((hJ m).pow m)
lemma ZER (C J N:ℕ→ ℝ→ ℝ)
    (hC: ∀ m,zar (C m)) (hJ: ∀ m,zar (J m))
    (hN: ∀ m,zar (N m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x) (q m:ℕ):
    zar (fun x=>zuu
      (fun r=>C r x) (fun r=>J r x) (fun r=>N r x) q m):=by
  have he (r:ℕ):=(zD1 r).comp (hC r) (hC1 r)
  have hb:=zch.zCJ 1
    (fun r x=>zcO r (C r x))
    (fun r x=>zcO r (C r x)*N (r+1) x) he
    (fun r=>(he r).mul (hN (r+1))) q m
  have ht:zar (fun x=>zd6 m (J m x) (J (m+1) x)):=by
    unfold zd6
    exact (za4 (show (0:ℝ)≤ 4 by norm_num)).mul
      (((za4 (show (0:ℝ)≤ 2^m by positivity)).mul
        (((za4 (show (0:ℝ)≤ 2^m by positivity)).mul
          ((za4 (Nat.cast_nonneg m.factorial)).mul ((hJ m).pow m))).mul
            (hJ (m+1)))).mul (hJ (m+1)))
  exact ht.mul ((za4 (show (0:ℝ)≤ 2^m by positivity)).mul hb)
namespace zau
variable {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
lemma Xs7 (c:zau za8 0 G hG φ K τ s)
    (hD: ∀ m,c.D m=0)
    (f:zah (F:=zae.zbg) (zad K)) (q m:ℕ):
    c.size f q m=zsm c.C c.J (c.norm f) q m:=by
  have hD':c.D=(fun _=>0):=funext hD
  simp only [size,zsm,zk2,hD',
    Nat.zero_add,mul_one]
  congr 2
lemma Xs6 (c:zau za8 0 G hG φ K τ s)
    (hD: ∀ m,c.D m=0)
    (f:zah (F:=zae.zbg) (zad K)) (q m:ℕ):
    c.residual f q m=(τ/s)^(q+1)*zuu c.C c.J (c.norm f) q m:=by
  have hκ:c.κ=fun r=>zcO r (c.C r):=by
    funext r
    simp only [κ,hD r,zero_mul,max_eq_left (zhv r (c.nonnegC r))]
  simp only [residual,zuu,hκ,zk2,
    Nat.zero_add,zero_div,add_zero]
  ring
end zau
end SR.JP.Perturbation
end
section
open scoped ContDiff NNReal BigOperators
namespace SR.RM
lemma Zme (ι:Type*) [Fintype ι] [DecidableEq ι]:
    Fintype.card (zb4 ι)≤ Fintype.card ι + 2*(Fintype.card ι)^2:=by
  change Fintype.card (ι ⊕ (Σ i:ι,{j:ι // j≠ i} × Bool))≤ _
  rw [Fintype.card_sum,Fintype.card_sigma]
  apply Nat.add_le_add_left
  calc
    (∑ i:ι,Fintype.card ({j:ι // j≠ i} × Bool))≤
        ∑ _i:ι,Fintype.card ι*2:=by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_prod,Fintype.card_bool]
      exact Nat.mul_le_mul_right 2 (Fintype.card_subtype_le _)
    _=2*(Fintype.card ι)^2:=by simp; ring
end SR.RM
namespace SR.JP.Perturbation.zau
open SM RM
variable {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:TopologicalSpace.Compacts Base} {τ:ℝ} {s:ℝ≥0}
lemma ZFg (c:zau za8 0 G hG φ K τ s)
    (hD: ∀ m,c.D m=0) (q m:ℕ):
    c.zfO q m=zsm c.C c.J (fun _=>1) q m:=by
  have hD':c.D=(fun _=>0):=funext hD
  simp only [zfO,zsm,zk2,hD',mul_one]
  ring
lemma ZFf (c:zau za8 0 G hG φ K τ s)
    (hD: ∀ m,c.D m=0) (q m:ℕ):
    c.zjE q m=zuu c.C c.J (fun _=>1) q m:=by
  have hκ:c.κ=fun r=>zcO r (c.C r):=by
    funext r
    simp only [κ,hD r,zero_mul,max_eq_left (zhv r (c.nonnegC r))]
  simp only [zjE,zuu,hκ,zk2,
    Nat.zero_add,mul_one]
  ring
end SR.JP.Perturbation.zau
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
 public def splitInputBudget (q m:ℕ) (I S:ℕ→ ℝ):ℝ:=
  let k:=zau.za0 (P:=za8) q m
  zd6 k (I k) (I (k+1))*S k
 public def splitSizeBudget (q m:ℕ) (C J I S:ℕ→ ℝ):ℝ:=
  max 1 (zsm C J (fun _=>1) q m)*splitInputBudget q m I S
 public def splitResidualBudget (q m:ℕ) (C J I S:ℕ→ ℝ):ℝ:=
  max 1 (zuu C J (fun _=>1) q m)*splitInputBudget q m I S
 theorem explicit_finite_split_cancellation {ι:Type*} [Fintype ι]
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (φ:JP.Base→ ℝ) (K:Compacts SM.Base)
    (L:ι→ Compacts JP.Base)
    (T:(i:ι)→ zah (F:=zbg) K→ₗ[ℝ]
      zah (F:=zbg) (zad (L i)))
    {τ:ℝ} {s:ℝ≥0}
    (c:(i:ι)→ zau za8 0 G hG φ (L i) τ s)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hLK: ∀ i,(zad (L i):Set SM.Base) ⊆ K)
    (C J I S:ℕ→ ℝ) (hI: ∀ m,1≤ I m) (hS: ∀ m,1≤ S m)
    (hc: ∀ i,(c i).C=C∧(c i).D=(fun _=>0)∧(c i).J=J)
    (hi: ∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (c i).e.target,
      ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I m)
    (hT: ∀ m i A,zal (zad (L i)) s m (T i A)≤
      S m * zal K s m A)
    (hsum: ∀ A x,∑ i,T i A x=A x) (q:ℕ)
    (A:zah (F:=zbg) K):
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
      (∀ m,SR.WE.WB univ τ m
        ((Fintype.card ι:ℝ)*splitSizeBudget q m C J I S *
          zal K s (zau.za0
            (P:=za8) q m) A) X)∧
      (∀ m,SR.WE.WB univ τ m
        ((τ/s)^(q+1)*(Fintype.card ι:ℝ)*splitResidualBudget q m C J I S *
          zal K s (zau.za0
            (P:=za8) q m) A)
        (RM.zbA (G ∘ pI.symm) X +
          zav.displacement τ (zaB φ) A)):=by
  classical
  have hsmall:τ/s+(0:ℝ)/τ^zaK za8≤ 1:=by
    simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
  obtain ⟨X,hX,hsp,hb,hr⟩:=zt3 za8 0 hG
    (fun _:ι=>φ) L c hτ hs hτs hs1 le_rfl hsmall (fun i=>T i A) q
  have hn (i:ι) (m:ℕ):(c i).norm (T i A) m≤
      (zd6 m (I m) (I (m+1))*S m)*zal K s m A:=by
    have hh:=(c i).zAp hs hs1 I hI (hi i) m
      (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
      ((zdl s m (T i A)).mono_const (hT m i A))
    simpa only [mul_assoc] using hh
  have hsize (i:ι) (m:ℕ):(c i).size (T i A) q m≤
      splitSizeBudget q m C J I S * zal K s
        (zau.za0 (P:=za8) q m) A:=by
    rw [(c i).zxM]
    calc
      _≤ (c i).zfO q m * (splitInputBudget q m I S *
          zal K s
            (zau.za0 (P:=za8) q m) A):=
        mul_le_mul_of_nonneg_left (hn i _) ((c i).zsV q m)
      _≤ max 1 (zsm C J (fun _=>1) q m) *
          (splitInputBudget q m I S * zal K s
            (zau.za0 (P:=za8) q m) A):=by
        have hf:(c i).zfO q m≤
            max 1 (zsm C J (fun _=>1) q m):=by
          rw [(c i).ZFg (fun r=>congrFun (hc i).2.1 r),
            (hc i).1,(hc i).2.2]
          exact le_max_right _ _
        apply mul_le_mul_of_nonneg_right hf
        exact mul_nonneg (mul_nonneg (zjc _
          (zero_le_one.trans (hI _)) (zero_le_one.trans (hI _)))
            (zero_le_one.trans (hS _))) (apply_nonneg _ _)
      _=_:=by unfold splitSizeBudget; ring
  have hres (i:ι) (m:ℕ):(c i).residual (T i A) q m≤
      (τ/s)^(q+1)*splitResidualBudget q m C J I S * zal K s
        (zau.za0 (P:=za8) q m) A:=by
    rw [(c i).zxA]
    simp only [zero_div,add_zero]
    calc
      _≤ (τ/s)^(q+1)*(c i).zjE q m * (splitInputBudget q m I S *
          zal K s
            (zau.za0 (P:=za8) q m) A):=
        mul_le_mul_of_nonneg_left (hn i _) (mul_nonneg
          (pow_nonneg (div_nonneg hτ.le hs.le) _) ((c i).zBr q m))
      _≤ (τ/s)^(q+1)*max 1 (zuu C J (fun _=>1) q m) *
          (splitInputBudget q m I S * zal K s
            (zau.za0 (P:=za8) q m) A):=by
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hτ.le hs.le) _)
          rw [(c i).ZFf (fun r=>congrFun (hc i).2.1 r),
            (hc i).1,(hc i).2.2]
          exact le_max_right _ _
        · exact mul_nonneg (mul_nonneg (zjc _
            (zero_le_one.trans (hI _)) (zero_le_one.trans (hI _)))
              (zero_le_one.trans (hS _))) (apply_nonneg _ _)
      _=_:=by unfold splitResidualBudget; ring
  have hdisp (x:SM.Base):
      ∑ i,zav.displacement τ (zaB φ) (T i A) x=
        zav.displacement τ (zaB φ) A x:=by
    simp only [zav.displacement]
    rw [← zav.zBg,hsum A x]
  refine ⟨X,hX,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hsp hx)
    exact hLK i hi
  · intro m
    apply (hb m).mono_const
    calc
      _≤ ∑ _i:ι,splitSizeBudget q m C J I S * zal K s
          (zau.za0 (P:=za8) q m) A:=
        Finset.sum_le_sum (fun i _=>hsize i m)
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  · intro m
    have hsumres:(∑ i,(c i).residual (T i A) q m)≤
        (τ/s)^(q+1)*(Fintype.card ι:ℝ)*splitResidualBudget q m C J I S *
          zal K s (zau.za0
            (P:=za8) q m) A:=by
      calc
        _≤ ∑ _i:ι,(τ/s)^(q+1)*splitResidualBudget q m C J I S *
            zal K s (zau.za0
              (P:=za8) q m) A:=
          Finset.sum_le_sum (fun i _=>hres i m)
        _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
    simpa only [zpW,hdisp,Pi.add_def] using
      (hr m).mono_const hsumres
end SR.zai
end
section
namespace SR.zai
open JP JP.Perturbation RM
lemma ZT1 (m:ℕ) (I J:ℝ→ ℝ)
    (hI:zar I) (hJ:zar J):
    zar (fun x=>zd6 m (I x) (J x)):=by
  unfold zd6
  repeat first
    | exact hI
    | exact hJ
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma Zgx (q m:ℕ) (I S:ℕ→ ℝ→ ℝ)
    (hI: ∀ j,zar (I j)) (hS: ∀ j,zar (S j)):
    zar (fun x=>splitInputBudget q m (fun j=>I j x) (fun j=>S j x)):=by
  unfold splitInputBudget
  exact (ZT1 _ _ _ (hI _) (hI _)).mul (hS _)
lemma ZSx (q m:ℕ) (C J I S:ℕ→ ℝ→ ℝ)
    (hC: ∀ j,zar (C j)) (hJ: ∀ j,zar (J j))
    (hI: ∀ j,zar (I j)) (hS: ∀ j,zar (S j))
    (hC1: ∀ j x,1≤ x→ 1≤ C j x):
    zar (fun x=>splitSizeBudget q m
      (fun j=>C j x) (fun j=>J j x) (fun j=>I j x) (fun j=>S j x)):=by
  exact ((za4 zero_le_one).max
    (ZES C J (fun _ _=>1) hC hJ
      (fun _=>za4 zero_le_one) hC1 q m)).mul
        (Zgx q m I S hI hS)
lemma ZSw (q m:ℕ) (C J I S:ℕ→ ℝ→ ℝ)
    (hC: ∀ j,zar (C j)) (hJ: ∀ j,zar (J j))
    (hI: ∀ j,zar (I j)) (hS: ∀ j,zar (S j))
    (hC1: ∀ j x,1≤ x→ 1≤ C j x):
    zar (fun x=>splitResidualBudget q m
      (fun j=>C j x) (fun j=>J j x) (fun j=>I j x) (fun j=>S j x)):=by
  exact ((za4 zero_le_one).max
    (ZER C J (fun _ _=>1) hC hJ
      (fun _=>za4 zero_le_one) hC1 q m)).mul
        (Zgx q m I S hI hS)
end SR.zai
end
section
open Set Filter TopologicalSpace
open scoped ContDiff Topology
namespace SR.zai
open SM
public structure zys (φ:Base→ ℝ) where
  chart:OpenPartialHomeomorph Base Base
  phase: ∀ x,(chart x).1=φ x
  smooth:ContDiff ℝ ∞ chart
  smoothInverse:ContDiff ℝ ∞ chart.symm
  sourceCompact:Compacts Base
  targetCompact:Compacts Base
  sourceBound:chart.source ⊆ sourceCompact
  targetBound:chart.target ⊆ targetCompact
 theorem exists_noncriticalPhaseChart {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {p:Base} (hp:zaz φ p≠ 0):
    ∃ c:zys φ,p∈ c.chart.source:=by
  obtain ⟨e,hep,hphase,he,hi⟩:=zWt hφ hp
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp e.open_source p hep
  let V:=Metric.ball p (r/2)
  let KE:=Metric.closedBall p (r/2)
  have hKE:IsCompact KE:=isCompact_closedBall p (r/2)
  let KV:=e '' KE
  have hKV:IsCompact KV:=hKE.image he.continuous
  let d:=e.restrOpen V Metric.isOpen_ball
  refine ⟨⟨d,hphase,he,hi,⟨KE,hKE⟩,⟨KV,hKV⟩,?_,?_⟩,?_⟩
  · intro x hx
    exact Metric.ball_subset_closedBall hx.2
  · intro y hy
    refine ⟨d.symm y,Metric.ball_subset_closedBall (d.map_target hy).2,?_⟩
    exact d.right_inv hy
  · exact ⟨hep,Metric.mem_ball_self (by linarith)⟩
 theorem finite_noncritical_phase_cover {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) (hφK: ∀ p∈ (K:Set Base),zaz φ p≠ 0):
    ∃ (t:Finset K) (c:t→ zys φ),
      (K:Set Base) ⊆ ⋃ i:t,(c i).chart.source:=by
  classical
  choose c hc using fun p:K=>exists_noncriticalPhaseChart hφ (hφK p p.property)
  have hcover:(K:Set Base) ⊆ ⋃ p:K,(c p).chart.source:=by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hc ⟨p,hp⟩⟩
  obtain ⟨t,ht⟩:=K.isCompact.elim_finite_subcover (fun p:K=>(c p).chart.source)
    (fun p=>(c p).chart.open_source) hcover
  refine ⟨t,fun i=>c i.val,?_⟩
  intro p hp
  obtain ⟨i,hit,hi⟩:=mem_iUnion₂.mp (ht hp)
  exact mem_iUnion.mpr ⟨⟨i,hit⟩,hi⟩
end SR.zai
end
section
open scoped ContDiff
namespace SR.RM
open SM
public def zl8 (A:Base→L[ℝ] Base):Base→L[ℝ] Base:=
  (((A dy).2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (A dy).1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(A dx).2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (A dx).1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
lemma zFE (A:Base→L[ℝ] Base) (v:Base):
    zl8 A v=((A dy).2*v.1-(A dy).1*v.2,
      -(A dx).2*v.1+(A dx).1*v.2):=rfl
lemma ZJr (A:Base→L[ℝ] Base):
    (zl8 A).comp A=zbJ A • ContinuousLinearMap.id ℝ Base:=by
  apply ContinuousLinearMap.ext
  intro v
  change zl8 A (A v)=zbJ A • v
  rw [zFE,zEP A v]
  apply Prod.ext <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zbJ] <;> ring
lemma ZcA (A:Base→L[ℝ] Base):‖zl8 A‖ ≤ 2*‖A‖ :=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [zFE,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have hdx:‖A dx‖ ≤ ‖A‖ :=by simpa [dx] using A.le_opNorm dx
  have hdy:‖A dy‖ ≤ ‖A‖ :=by simpa [dy] using A.le_opNorm dy
  have ha:=(norm_fst_le (A dx)).trans hdx
  have hb:=(norm_snd_le (A dx)).trans hdx
  have hc:=(norm_fst_le (A dy)).trans hdy
  have hd:=(norm_snd_le (A dy)).trans hdy
  have hv1:=norm_fst_le v
  have hv2:=norm_snd_le v
  simp only [Real.norm_eq_abs] at ha hb hc hd hv1 hv2
  constructor
  · calc
      _≤ |(A dy).2*v.1|+|(A dy).1*v.2| :=abs_sub _ _
      _≤ ‖A‖*‖v‖+‖A‖*‖v‖ :=by rw [abs_mul,abs_mul]; gcongr
      _=_:=by ring
  · calc
      _≤ |-(A dx).2*v.1|+|(A dx).1*v.2| :=abs_add_le _ _
      _≤ ‖A‖*‖v‖+‖A‖*‖v‖ :=by rw [abs_mul,abs_neg,abs_mul]; gcongr
      _=_:=by ring
public def zFD:(Base→L[ℝ] Base)→L[ℝ] (Base→L[ℝ] Base):=
  LinearMap.mkContinuous
    { toFun:=zl8
      map_add':=by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        change zl8 (A+B) v=zl8 A v + zl8 B v
        simp only [zFE,add_apply,Prod.fst_add,Prod.snd_add]
        ext <;> dsimp <;> ring
      map_smul':=by
        intro c A
        apply ContinuousLinearMap.ext
        intro v
        change zl8 (c • A) v=c • zl8 A v
        simp only [zFE,smul_apply,Prod.smul_fst,
          Prod.smul_snd,smul_eq_mul,Prod.smul_mk]
        ext <;> dsimp <;> ring }
    2 ZcA
lemma ZJq:‖zFD‖ ≤ 2:=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ZcA
lemma ZB2 (A:Base→L[ℝ] Base) (hA:zbJ A≠ 0):
    ((zbJ A)⁻¹ • zl8 A).comp A=ContinuousLinearMap.id ℝ Base:=by
  rw [ContinuousLinearMap.smul_comp,ZJr,smul_smul,inv_mul_cancel₀ hA,one_smul]
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM WE
public def zzZ (A:Base→ Base→L[ℝ] Base) (x:Base):Base→L[ℝ] Base:=
  (zbJ (A x))⁻¹ • zl8 (A x)
lemma zJy {U:Set Base} {A:Base→ Base→L[ℝ] Base}
    (hA:ContDiffOn ℝ ∞ A U):ContDiffOn ℝ ∞ (fun x=>zbJ (A x)) U:=by
  have hx:ContDiffOn ℝ ∞ (fun x=>A x dx) U:=hA.clm_apply contDiffOn_const
  have hy:ContDiffOn ℝ ∞ (fun x=>A x dy) U:=hA.clm_apply contDiffOn_const
  exact (hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)
lemma ZqV {U:Set Base} {A:Base→ Base→L[ℝ] Base}
    (hA:ContDiffOn ℝ ∞ A U) (hne: ∀ x∈ U,zbJ (A x)≠ 0):
    ContDiffOn ℝ ∞ (zzZ A) U:=
  ((zJy hA).inv hne).smul
    (zFD.contDiff.comp_contDiffOn hA)
lemma ZXs {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {A:Base→ Base→L[ℝ] Base} (hA:ContDiffOn ℝ ∞ A U)
    {s C:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    (hb:WB U s m C A):
    WB U s m (2^(m+1)*C^2) (fun x=>zbJ (A x)):=by
  have he (v:Base) (hv:‖v‖ ≤ 1) (π:Base→L[ℝ] ℝ) (hπ:‖π‖ ≤ 1):
      WB U s m C (fun x=>π (A x v)):=by
    have hh:=(hb.zIS hU hs hA v).linear hU hs
      (hA.clm_apply contDiffOn_const) π
    apply hh.mono_const
    calc
      ‖π‖*(‖v‖*C)≤ 1*(1*C):=by gcongr
      _=C:=by ring
  have hdx:‖dx‖ ≤ (1:ℝ):=by simp [dx]
  have hdy:‖dy‖ ≤ (1:ℝ):=by simp [dy]
  have ha:=he dx hdx (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
  have hb':=he dy hdy (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
  have hc:=he dx hdx (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..)
  have hd:=he dy hdy (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..)
  have hx:ContDiffOn ℝ ∞ (fun x=>A x dx) U:=hA.clm_apply contDiffOn_const
  have hy:ContDiffOn ℝ ∞ (fun x=>A x dy) U:=hA.clm_apply contDiffOn_const
  have had:=ha.mul_real hU hs hC hC hx.fst hy.snd hd
  have hcb:=hc.mul_real hU hs hC hC hx.snd hy.fst hb'
  have hh:=had.sub hU hs (hx.fst.mul hy.snd) (hx.snd.mul hy.fst) hcb
  exact (hh.congr (fun _ _=>rfl)).mono_const (by rw [pow_succ]; linarith)
public def zuf (m:ℕ) (C K:ℝ):ℝ:=
  2^m*((m.factorial:ℝ)^2*K^(m+1)*(1+2^(m+1)*C^2)^m)*(2*C)
lemma ZXH {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {A:Base→ Base→L[ℝ] Base} (hA:ContDiffOn ℝ ∞ A U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    (hb:WB U s m C A)
    (hne: ∀ x∈ U,zbJ (A x)≠ 0)
    (hinv: ∀ x∈ U,‖(zbJ (A x))⁻¹‖ ≤ K):
    WB U s m (zuf m C K) (zzZ A):=by
  have hC0:=zero_le_one.trans hC
  have hd:=ZXs hU hA hs.le hC0 hb
  have hD:0≤ 2^(m+1)*C^2:=by positivity
  have hd':=hd.mono_const (le_add_of_nonneg_left zero_le_one)
  have hi:=hd'.zwN hU hs (by linarith:1≤ 1+2^(m+1)*C^2) hK
    (zJy hA) hne hinv
  have ha:=(hb.linear hU hs.le hA zFD).mono_const
    (mul_le_mul_of_nonneg_right ZJq hC0)
  exact hi.smul_real hU hs.le (by positivity) (by positivity)
    ((zJy hA).inv hne) (zFD.contDiff.comp_contDiffOn hA) ha
lemma ZBW (m:ℕ) (C K:ℝ→ ℝ)
    (hC:zar C) (hK:zar K):
    zar (fun x=>zuf m (C x) (K x)):=by
  unfold zuf
  repeat first
    | exact hC
    | exact hK
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM RM
public def zqk:ℕ→ ℝ→ ℝ
  | 0,_=>1
  | n+1,B=>zqk n B +
      (n.factorial:ℝ)*B*(zqk n B)^n
lemma zLM (n:ℕ) {B:ℝ} (hB:0≤ B):
    1≤ zqk n B:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have hpos:0≤ (n.factorial:ℝ)*B*(zqk n B)^n:=by
      have hb:=zero_le_one.trans ih
      positivity
    exact ih.trans (le_add_of_nonneg_right hpos)
lemma ZBS (n:ℕ) {B:ℝ} (hB:0≤ B):
    zqk n B≤ zqk (n+1) B:=by
  have hb:=zero_le_one.trans (zLM n hB)
  change _≤ _ + _
  exact le_add_of_nonneg_right (by positivity)
lemma ZBT (n:ℕ):
    zar (zqk n):=by
  induction n with
  | zero=>exact za4 zero_le_one
  | succ n ih=>
    exact ih.add (((za4 (Nat.cast_nonneg n.factorial)).mul
      zga).mul (ih.pow n))
lemma ZBY
    (e:OpenPartialHomeomorph Base Base)
    (hi:ContDiff ℝ ∞ e.symm) (J:Base→ Base→L[ℝ] Base)
    (hJ:ContDiffOn ℝ ∞ J e.source)
    (heq: ∀ y∈ e.target,fderiv ℝ e.symm y=J (e.symm y))
    {m:ℕ} {B:ℝ} (hB:0≤ B)
    (hjets: ∀ k≤ m,∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ k J e.source x‖ ≤ B):
    ∀ j,1≤ j→ j≤ m+1→ ∀ y∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ zqk (m+1) B:=by
  have hstep: ∀ n≤ m+1,∀ j,1≤ j→ j≤ n→ ∀ y∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ zqk n B:=by
    intro n
    induction n with
    | zero=>intro hn j hj hjn; omega
    | succ n ih=>
      intro hn j hj hjn y hy
      by_cases hjold:j≤ n
      · exact (ih (by omega) j hj hjold y hy).trans (ZBS n hB)
      have hjnew:j=n+1:=by omega
      subst j
      have hcomp:=norm_iteratedFDerivWithin_comp_le hJ hi.contDiffOn
        (WithTop.coe_le_coe.mpr le_top) e.open_source.uniqueDiffOn
        e.open_target.uniqueDiffOn (fun x hx=>e.map_target hx) hy
        (fun k hk=>hjets k (by omega) _ (e.map_target hy))
        (fun k hk hkn=>(ih (by omega) k hk hkn y hy).trans
          (by
            simpa only [pow_one] using
              pow_le_pow_right₀ (zLM n hB) hk))
      have heq':EqOn (fderivWithin ℝ e.symm e.target) (J ∘ e.symm) e.target:=by
        intro x hx
        rw [fderivWithin_of_isOpen e.open_target hx]
        exact heq x hx
      rw [← norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hy,
        iteratedFDerivWithin_congr heq' hy]
      exact hcomp.trans (le_add_of_nonneg_left
        (zero_le_one.trans (zLM n hB)))
  exact hstep (m+1) le_rfl
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM RM WE
lemma ZBX
    (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target):
    fderiv ℝ e.symm y=zzZ (fderiv ℝ e) (e.symm y):=by
  have hdet:=zkz e.open_source e.open_target
    he.contDiffOn hi.contDiffOn (fun x hx=>e.map_source hx)
    (fun x hx=>e.left_inv hx) (e.map_target hy)
  have hleft:=ZB2 (fderiv ℝ e (e.symm y)) hdet
  have hright:=zLP e he hi hy
  change fderiv ℝ e.symm y=
    (zbJ (fderiv ℝ e (e.symm y)))⁻¹ • zl8 (fderiv ℝ e (e.symm y))
  rw [← ContinuousLinearMap.id_comp (fderiv ℝ e.symm y),← hleft,
    ContinuousLinearMap.comp_assoc,hright,ContinuousLinearMap.comp_id]
lemma ZKa (m:ℕ):
    ∃ d:ℕ,∃ C:ℝ,1≤ C∧
    ∀ (e:OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ e→ ContDiff ℝ ∞ e.symm→
    ∀ B:ℝ,1≤ B→
      (∀ j,1≤ j→ j≤ m+1→ ∀ x∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B)→
      (∀ x∈ e.source,‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ B)→
      ∀ j,1≤ j→ j≤ m+1→ ∀ y∈ e.target,
        ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ C*B^d:=by
  have hpoly:=(ZBT (m+1)).comp
    ((za4 zero_le_one).add
      (ZBW m (fun x=>x) (fun x=>x)
        zga zga))
    (fun B hB=>le_add_of_nonneg_right (by
      dsimp [zuf]
      have hB0:=zero_le_one.trans hB
      positivity))
  obtain ⟨d,C,hC,hpoly⟩:=hpoly
  refine ⟨d,C,hC,?_⟩
  intro e he hi B hB hfwd hdet j hj hjm y hy
  have hB0:=zero_le_one.trans hB
  have hA:ContDiffOn ℝ ∞ (fderiv ℝ e) e.source:=
    (he.fderiv_right (m:= ∞) (by simp)).contDiffOn
  have hbA:WB e.source 1 m B (fderiv ℝ e):=by
    intro k hk x hx
    simp only [one_pow,one_mul]
    have hsame:=iteratedFDerivWithin_congr
      (fun z hz=>fderivWithin_of_isOpen e.open_source hz
        (𝕜:=ℝ) (f:=(e:Base→ Base))) hx (𝕜:=ℝ) (n:=k)
    rw [← hsame,norm_iteratedFDerivWithin_fderivWithin e.open_source.uniqueDiffOn hx]
    exact hfwd (k+1) (by omega) (by omega) x hx
  have hne: ∀ x∈ e.source,zbJ (fderiv ℝ e x)≠ 0:=fun x hx=>
    zkz e.open_source e.open_target
      he.contDiffOn hi.contDiffOn (fun z hz=>e.map_source hz) (fun z hz=>e.left_inv hz) hx
  have hbJ:=ZXH e.open_source.uniqueDiffOn hA
    zero_lt_one hB hB hbA hne hdet
  have hJ:=ZqV hA hne
  have hbound: ∀ k≤ m,∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ k (zzZ (fderiv ℝ e)) e.source x‖ ≤
        1+zuf m B B:=by
    intro k hk x hx
    have hh:=hbJ k hk x hx
    simp only [one_pow,one_mul] at hh
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  have hJB:0≤ 1+zuf m B B:=by
    dsimp [zuf]
    positivity
  exact (ZBY e hi (zzZ (fderiv ℝ e)) hJ
    (fun z hz=>ZBX e he hi hz) hJB hbound j hj hjm y hy).trans
      (hpoly B hB).2
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM RM
lemma zLQ (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target):
    (zbJ (fderiv ℝ e.symm y))⁻¹=zbJ (fderiv ℝ e (e.symm y)):=by
  have hd:=congrArg zbJ (zLP e he hi hy)
  rw [zza,zJH] at hd
  have hn:zbJ (fderiv ℝ e.symm y)≠ 0:=by
    intro hz
    rw [hz,mul_zero] at hd
    exact zero_ne_one hd
  have hh:=congrArg (fun t=>t*(zbJ (fderiv ℝ e.symm y))⁻¹) hd
  simpa only [mul_assoc,mul_inv_cancel₀ hn,mul_one,one_mul] using hh.symm
lemma ZNM {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) (hphase: ∀ x,(e x).1=φ x)
    {y:Base} (hy:y∈ e.target)
    (hImm:Function.Injective (fderiv ℝ F (e.symm y))):
    zgw (F ∘ e.symm) y=(zbJ (fderiv ℝ e.symm y))^2 •
      zaF (zak F (e.symm y))
        (-(zaz φ (e.symm y)).2,(zaz φ (e.symm y)).1):=by
  have hdet:=zkz e.open_target e.open_source
    hi.contDiffOn he.contDiffOn (fun z hz=>e.map_target hz) (fun z hz=>e.right_inv hz) hy
  have hh:=zNn hF hi (zaz φ (e.symm y)) y
    (zfX _ hImm) hdet
  rw [zY3 hφ e hi hphase hy] at hh
  have hdx:(-(dx:Base).2,(dx:Base).1)=dy:=by simp [dx,dy]
  rw [hdx] at hh
  change zaF (zak (F ∘ e.symm) y) dy=_ at hh
  change zaf (F ∘ e.symm) dy dy y=_
  rw [zsP (hF.comp hi)]
  exact hh
lemma ZB0 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target)
    {D K:ℝ} (_hD:0≤ D) (hK:0≤ K)
    (hdet: |zbJ (fderiv ℝ e (e.symm y))| ≤ D)
    (hG:‖(NF.gramDet (zaa dx F (e.symm y))
      (zaa dy F (e.symm y)))⁻¹‖ ≤ K):
    ‖(NF.gramDet (zaa dx (F ∘ e.symm) y)
      (zaa dy (F ∘ e.symm) y))⁻¹‖ ≤ K*D^2:=by
  have hg:=zX6 hF hi y
  change _=(zbJ (fderiv ℝ e.symm y))^2 * _ at hg
  rw [hg,mul_inv_rev,← inv_pow,norm_mul,norm_pow,zLQ e he hi hy,
    Real.norm_eq_abs]
  exact mul_le_mul hG (pow_le_pow_left₀ (abs_nonneg _) hdet 2) (by positivity) hK
lemma ZB3 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) (hphase: ∀ x,(e x).1=φ x)
    {y:Base} (hy:y∈ e.target) {D K:ℝ} (_hD:0≤ D)
    (hdet: |zbJ (fderiv ℝ e (e.symm y))| ≤ D)
    (hImm:Function.Injective (fderiv ℝ F (e.symm y)))
    (hgood:Good (zak F (e.symm y)) (zaz φ (e.symm y)))
    (hN:‖zaF (zak F (e.symm y))
      (-(zaz φ (e.symm y)).2,(zaz φ (e.symm y)).1)‖⁻¹≤ K):
    ‖(zgw (F ∘ e.symm) y ⬝ᵥ zgw (F ∘ e.symm) y)⁻¹‖ ≤ K^2*D^4:=by
  let S:=zaF (zak F (e.symm y))
    (-(zaz φ (e.symm y)).2,(zaz φ (e.symm y)).1)
  have hSn:0 < ‖S‖ :=norm_pos_iff.mpr hgood.2
  have hSi:‖(S ⬝ᵥ S)⁻¹‖ ≤ K^2:=by
    have hh:=zMy hSn le_rfl
    rw [← inv_pow] at hh
    exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr hSn.le) hN 2)
  rw [ZNM hF hφ e he hi hphase hy hImm,
    smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,mul_inv_rev,← inv_pow,norm_mul,norm_pow,
    zLQ e he hi hy]
  calc
    _≤ K^2*D^2*D^2:=by
      gcongr
      · simpa only [Real.norm_eq_abs] using hdet
      · simpa only [Real.norm_eq_abs] using hdet
    _=K^2*D^4:=by ring
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM RM
lemma zUh (A:Base→L[ℝ] Base): |zbJ A| ≤ 2*‖A‖^2:=by
  have hx:‖A dx‖ ≤ ‖A‖ :=by simpa [dx] using A.le_opNorm dx
  have hy:‖A dy‖ ≤ ‖A‖ :=by simpa [dy] using A.le_opNorm dy
  have ha:=(norm_fst_le (A dx)).trans hx
  have hb:=(norm_snd_le (A dx)).trans hx
  have hc:=(norm_fst_le (A dy)).trans hy
  have hd:=(norm_snd_le (A dy)).trans hy
  simp only [Real.norm_eq_abs] at ha hb hc hd
  calc
    |zbJ A| ≤ |(A dx).1*(A dy).2|+|(A dx).2*(A dy).1| :=abs_sub _ _
    _≤ ‖A‖*‖A‖+‖A‖*‖A‖ :=by rw [abs_mul,abs_mul]; gcongr
    _=2*‖A‖^2:=by ring
lemma ZmR (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {J:ℝ}
    (_hJ:0≤ J)
    (hf: ∀ x∈ e.source,‖fderiv ℝ e x‖ ≤ J)
    (hb: ∀ x∈ e.target,‖fderiv ℝ e.symm x‖ ≤ J):
    ∀ x∈ e.source,|zbJ (fderiv ℝ e x)| ≤ 2*J^2∧
      ‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ 2*J^2:=by
  intro x hx
  constructor
  · exact (zUh _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2)
        (by norm_num))
  · have hh:=zLQ e.symm hi he hx
    change (zbJ (fderiv ℝ e x))⁻¹=zbJ (fderiv ℝ e.symm (e x)) at hh
    rw [hh,Real.norm_eq_abs]
    exact (zUh _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hb (e x) (e.map_source hx)) 2) (by norm_num))
lemma ZPt (e:OpenPartialHomeomorph Base Base)
    (U:Set Base) (hU:IsOpen U) (J:ℕ→ ℝ)
    (hb: ∀ m j,j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m):
    ∀ m j,j≤ m→ ∀ x∈ (e.restrOpen U hU).source,
      ‖iteratedFDerivWithin ℝ j (e.restrOpen U hU)
        (e.restrOpen U hU).source x‖ ≤ J m:=by
  intro m j hj x hx
  have hh:=hb m j hj x hx.1
  rw [iteratedFDerivWithin_of_isOpen j e.open_source hx.1] at hh
  simpa only [OpenPartialHomeomorph.coe_restrOpen,
    iteratedFDerivWithin_of_isOpen j (e.restrOpen U hU).open_source hx] using hh
lemma ZPu (e:OpenPartialHomeomorph Base Base)
    (U:Set Base) (hU:IsOpen U) (J:ℕ→ ℝ)
    (hb: ∀ m j,j≤ m→ ∀ x∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ J m):
    ∀ m j,j≤ m→ ∀ x∈ (e.restrOpen U hU).target,
      ‖iteratedFDerivWithin ℝ j (e.restrOpen U hU).symm
        (e.restrOpen U hU).target x‖ ≤ J m:=by
  intro m j hj x hx
  have hh:=hb m j hj x hx.1
  rw [iteratedFDerivWithin_of_isOpen j e.open_target hx.1] at hh
  simpa only [OpenPartialHomeomorph.coe_restrOpen_symm,
    iteratedFDerivWithin_of_isOpen j (e.restrOpen U hU).open_target hx] using hh
end SR.zai
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM RM
lemma Zrb {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (x:Base)
    (hD:NF.gramDet (zaa dx F x) (zaa dy F x)≠ 0):
    ContinuousAt (fun y=>zaF (zak F y)
      (-(zaz φ y).2,(zaz φ y).1)) x:=by
  have hb:=(zv4 hF x hD).continuousAt
  have hp:=(zv7 hφ).continuousAt (x:=x)
  have hh:ContinuousAt (fun y:Base=>(zak F y,
      (-(zaz φ y).2,(zaz φ y).1))) x:=
    hb.prodMk (hp.snd.neg.prodMk hp.fst)
  have hc:ContinuousAt (fun z:(Fin 3→ RVec 4) × Base=>zaF z.1 z.2)
      (zak F x,(-(zaz φ x).2,(zaz φ x).1)):=
    (ztH (n:=4)).continuousAt
  exact hc.comp (f:=fun y:Base=>(zak F y,
    (-(zaz φ y).2,(zaz φ y).1))) hh
lemma ZvH {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (x:Base) {B:ℝ} (hB:0 < B)
    (hD:NF.gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    (h:‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B):
    ∀ᶠ y in 𝓝 x,
      ‖(NF.gramDet (zaa dx F y) (zaa dy F y))⁻¹‖ < 2*B:=by
  have hc:=((zy7 hF).continuousAt (x:=x)).inv₀ hD
  exact hc.norm.eventually (Iio_mem_nhds (lt_of_le_of_lt h (by linarith)))
lemma ZvK {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (x:Base) {B:ℝ} (hB:0 < B)
    (hD:NF.gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    (hn:zaF (zak F x)
      (-(zaz φ x).2,(zaz φ x).1)≠ 0)
    (h:‖zaF (zak F x)
      (-(zaz φ x).2,(zaz φ x).1)‖⁻¹≤ B):
    ∀ᶠ y in 𝓝 x,‖zaF (zak F y)
      (-(zaz φ y).2,(zaz φ y).1)‖⁻¹ < 2*B:=by
  have hc:=(Zrb hF hφ x hD).norm.inv₀ (norm_ne_zero_iff.mpr hn)
  exact hc.eventually (Iio_mem_nhds (lt_of_le_of_lt h (by linarith)))
lemma Zcq {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Set Base) {B:ℝ} (hB:0 < B)
    (hImm: ∀ x∈ K,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ K,Good (zak F x) (zaz φ x))
    (hgram: ∀ x∈ K,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B)
    (hnormal: ∀ x∈ K,‖zaF (zak F x)
      (-(zaz φ x).2,(zaz φ x).1)‖⁻¹≤ B):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧ ∀ x∈ U,
      Function.Injective (fderiv ℝ F x)∧Good (zak F x) (zaz φ x)∧
      ‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ 2*B∧
      ‖zaF (zak F x)
        (-(zaz φ x).2,(zaz φ x).1)‖⁻¹≤ 2*B:=by
  let S:Set Base:={x | Function.Injective (fderiv ℝ F x)∧
    Good (zak F x) (zaz φ x)∧
    ‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ 2*B∧
    ‖zaF (zak F x)
      (-(zaz φ x).2,(zaz φ x).1)‖⁻¹≤ 2*B}
  refine ⟨interior S,isOpen_interior,?_,fun x hx=>(show x∈ S from interior_subset hx)⟩
  intro x hx
  have hD:=zfX (fderiv ℝ F x) (hImm x hx)
  have hge:=ZvH hF x hB hD (hgram x hx)
  have hne:=ZvK hF hφ x hB hD (hgood x hx).2
    (hnormal x hx)
  have hb:=(zv4 hF x hD).continuousAt
  have hp:=(zv7 hφ).continuousAt (x:=x)
  have hgood':=zua hb hp (hgood x hx)
  have hD':=(zy7 hF).continuousAt.eventually_ne hD
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hD',hgood',hge,hne] with y hyD hyg hyG hyN
  exact ⟨zmP _ hyD,hyg,hyG.le,hyN.le⟩
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM WE zai
lemma ZNO
    {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V) (hTU:MapsTo T V U)
    {m:ℕ} {s C D:ℝ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C) (hD:1≤ D)
    (hTd: ∀ j,1≤ j→ j≤ m+2→ ∀ x∈ V,
      ‖iteratedFDerivWithin ℝ j T V x‖ ≤ D)
    {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (hb: ∀ j≤ m+2,WB U 1 j (C/s^(j-2)) F):
    WB V s m (((m+2).factorial:ℝ)*D^(m+2)*C) (zbY (F ∘ T)):=by
  apply zOe hV (hF.comp hT) hs hs1 (by positivity)
  intro j hj
  have hc (k:ℕ) (hk:1≤ k) (hkj:k≤ j) (x:Base) (hx:x∈ V):
      ‖iteratedFDerivWithin ℝ k T V x‖ ≤ D:=hTd k hk (hkj.trans hj) x hx
  have hh:=(hb j hj).zgY hV.uniqueDiffOn hU.uniqueDiffOn zero_lt_one le_rfl
    hD (div_nonneg hC (pow_nonneg hs.le _)) hT.contDiffOn hF.contDiffOn hTU hc
  apply hh.mono_const
  calc
    (j.factorial:ℝ)*(C/s^(j-2))*D^j=((j.factorial:ℝ)*D^j)*C/s^(j-2):=by ring
    _≤ (((m+2).factorial:ℝ)*D^(m+2)*C)/s^(j-2):=by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
      apply mul_le_mul_of_nonneg_right _ hC
      gcongr
lemma ZKb (m:ℕ):
    ∃ d:ℕ,∃ C:ℝ,1≤ C∧
    ∀ (F:RField 4) (e:OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ F→ ContDiff ℝ ∞ e→ ContDiff ℝ ∞ e.symm→
    ∀ s B:ℝ,0 < s→ s≤ 1→ 1≤ B→
      (∀ j≤ m+2,WB e.source 1 j (B/s^(j-2)) F)→
      (∀ j,1≤ j→ j≤ m+2→ ∀ x∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B)→
      (∀ x∈ e.source,‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ B)→
      WB e.target s m (C*B^d) (zbY (F ∘ e.symm)):=by
  obtain ⟨d₀,C₀,hC₀,hInv⟩:=ZKa (m+1)
  have hp:=((za4 (Nat.cast_nonneg (m+2).factorial)).mul
    (((za4 (zero_le_one.trans hC₀)).mul (zga.pow d₀)).pow
      (m+2))).mul zga
  obtain ⟨d,C,hC,hpoly⟩:=hp
  refine ⟨d,C,hC,?_⟩
  intro F e hF he hi s B hs hs1 hB hFjet hejet hdet
  have hD:1≤ C₀*B^d₀:=one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hB)
  have hb:=ZNO hi e.open_source e.open_target
    (fun x hx=>e.map_target hx) hs hs1 (zero_le_one.trans hB) hD
    (fun j hj hjm x hx=>hInv e he hi B hB hejet hdet j hj (by omega) x hx) hF hFjet
  exact hb.mono_const (hpoly B hB).2
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM zai WE
lemma ZKn (m:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧
    ∀ (F:RField 4) (φ:Base→ ℝ) (e:OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ F→ ContDiff ℝ ∞ φ→ ContDiff ℝ ∞ e→ ContDiff ℝ ∞ e.symm→
      (∀ x,(e x).1=φ x)→
    ∀ s B:ℝ,0 < s→ s≤ 1→ 1≤ B→
      (∀ j≤ m+2,WB e.source 1 j (B/s^(j-2)) F)→
      (∀ j,1≤ j→ j≤ m+2→ ∀ x∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B)→
      (∀ x∈ e.source,‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ B)→
      (∀ x∈ e.source,|zbJ (fderiv ℝ e x)| ≤ B)→
      (∀ x∈ e.source,Function.Injective (fderiv ℝ F x))→
      (∀ x∈ e.source,Good (zak F x) (zaz φ x))→
      (∀ x∈ e.source,
        ‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B)→
      (∀ x∈ e.source,‖zaF (zak F x)
        (-(zaz φ x).2,(zaz φ x).1)‖⁻¹≤ B)→
      zbX (fun x=>complexify ((F ∘ e.symm) x))
        e.target s m (A*B^d)∧
      WB e.target s m (A*B^d) (zdb (F ∘ e.symm)):=by
  obtain ⟨d₀,A₀,hA₀,hjet⟩:=ZKb m
  obtain ⟨q,C,hC,hframe⟩:=zNw m
  let S:ℝ→ ℝ:=fun B=>1+A₀*B^d₀+B^3+B^6
  have hp:zar S:=by
    dsimp [S]
    repeat first
      | exact zga
      | apply zar.add
      | apply zar.mul
      | apply zar.pow
      | (apply za4; positivity)
  obtain ⟨d,A,hA,hpoly⟩:=(za4 (zero_le_one.trans hC)).mul (hp.pow q)
  refine ⟨d,A,hA,?_⟩
  intro F φ e hF hφ he hi hphase s B hs hs1 hB hFj hej heinv hedet hImm hgood hG hN
  have hB0:=zero_le_one.trans hB
  have hterms:1≤ S B∧A₀*B^d₀≤ S B∧B^3≤ S B∧B^6≤ S B:=by
    have h0:0≤ A₀*B^d₀:=mul_nonneg (zero_le_one.trans hA₀) (pow_nonneg hB0 _)
    have h3:0≤ B^3:=pow_nonneg hB0 _
    have h6:0≤ B^6:=pow_nonneg hB0 _
    dsimp [S]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hj:=(hjet F e hF he hi s B hs hs1 hB hFj hej heinv).mono_const hterms.2.1
  have hdomain:=zN7 hF hφ e he hi hphase hImm hgood
  obtain ⟨hc,hf⟩:=hframe (hF.comp hi) hdomain hs hterms.1 hj
    (fun y hy=>(ZB0 hF e he hi hy hB0 hB0
      (hedet _ (e.map_target hy)) (hG _ (e.map_target hy))).trans (by linarith [hterms.2.2.1]))
    (fun y hy=>(ZB3 hF hφ e he hi hphase hy hB0
      (hedet _ (e.map_target hy)) (hImm _ (e.map_target hy))
      (hgood _ (e.map_target hy)) (hN _ (e.map_target hy))).trans (by linarith [hterms.2.2.2]))
  exact ⟨hc.mono_const (hpoly B hB).2,hf.mono_const (hpoly B hB).2⟩
end SR.RM
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae RM
public noncomputable def Zix
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (hdom:zb6 ((G ∘ pI.symm) ∘ e.symm) e.target)
    (τ:ℝ) (s:ℝ≥0) (C J:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (hJ: ∀ m,1≤ J m)
    (hc: ∀ m,SM.zbX
      (fun p=>complexify (G (pI.symm (e.symm p)))) e.target s (m+1) (C m))
    (hj: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m):
    zau za8 0 G hG φ K τ s where
  U:=univ
  O:=univ
  openU:=isOpen_univ
  openO:=isOpen_univ
  smoothP:=fun _ l=>Fin.elim0 l
  mapsG:=mapsTo_univ _ _
  supportU:=subset_univ _
  smoothPhase:=hφ
  e:=e
  smoothForward:=he.contDiffOn
  smoothInverse:=hi.contDiffOn
  supportChart:=hKe
  phase:=hphase
  smoothMap:=(hG.comp pI.symm.contDiff).comp hi
  domain:=hdom.zet ((hG.comp pI.symm.contDiff).comp hi)
  C:=C
  D:=fun _=>0
  J:=J
  nonnegC:=hC
  nonnegD:=fun _=>le_rfl
  oneLEJ:=hJ
  coordinates:=hj
  coefficients:=hc
  polynomial:=by
    intro m Z
    rw [zuH]
    simp
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae RM zai
lemma ZKo:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
      {φ:Base→ ℝ} (_hφ:ContDiff ℝ ∞ φ)
      (e:OpenPartialHomeomorph SM.Base SM.Base)
      (_he:ContDiff ℝ ∞ e) (_hi:ContDiff ℝ ∞ e.symm),
      (∀ x,(e x).1=zaB φ x)→
      (zad K:Set SM.Base) ⊆ e.source→
      (∀ x∈ e.source,Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ e.source,Good (zak (G ∘ pI.symm) x)
        (zaz (zaB φ) x))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m,
        (∀ j≤ m+3,WB e.source 1 j (B m/(s:ℝ)^(j-2))
          (G ∘ pI.symm))∧
        (∀ j,1≤ j→ j≤ m+3→ ∀ x∈ e.source,
          ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B m)∧
        (∀ x∈ e.source,‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ B m)∧
        (∀ x∈ e.source,|zbJ (fderiv ℝ e x)| ≤ B m)∧
        (∀ x∈ e.source,‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ B m)∧
        (∀ x∈ e.source,‖zaF (zak (G ∘ pI.symm) x)
          (-(zaz (zaB φ) x).2,
            (zaz (zaB φ) x).1)‖⁻¹≤ B m))→
      ∃ c:zau za8 0 G hG φ K τ s,
        c.e=e∧(∀ m,c.C m=A m*(B m)^(p m))∧
        (∀ m,c.D m=0)∧(∀ m,c.J m=B m):=by
  classical
  choose p A hA hframe using fun m=>ZKn (m+1)
  refine ⟨p,A,hA,?_⟩
  intro G hG K φ hφ e he hi hphase hKe hImm hgood τ s hs hs1 B hB hb
  have hF:ContDiff ℝ ∞ (G ∘ pI.symm):=
    hG.comp pI.symm.contDiff
  have hφ':ContDiff ℝ ∞ (zaB φ):=hφ.comp pI.symm.contDiff
  have hdom:=zN7 hF hφ' e he hi hphase hImm hgood
  have hc (m:ℕ):SM.zbX
      (fun x=>complexify (G (pI.symm (e.symm x))))
      e.target s (m+1) (A m*(B m)^(p m)):=by
    obtain ⟨hFj,hej,hei,hed,hgram,hnormal⟩:=hb m
    have hh:=(hframe m _ _ e hF hφ' he hi hphase s (B m) hs hs1 (hB m)
      (fun j hj=>hFj j (by omega))
      (fun j hj hjm x hx=>hej j hj (by omega) x hx)
      hei hed hImm hgood hgram hnormal).1
    exact hh
  have hC (m:ℕ):0≤ A m*(B m)^(p m):=
    mul_nonneg (zero_le_one.trans (hA m)) (pow_nonneg (zero_le_one.trans (hB m)) _)
  let c:=Zix hG K hφ e he hi hKe (fun x _=>hphase x)
    hdom τ s (fun m=>A m*(B m)^(p m)) B hC hB hc
      (fun m j hj hjm x hx=>(hb m).2.1 j hj (by omega) x hx)
  exact ⟨c,rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae RM zai
public def zgp (J B:ℕ→ ℝ) (D:ℝ) (m:ℕ):ℝ:=
  1+B m+J (m+3)+2*(J 1)^2+2*D
lemma Zy1 (J:ℕ→ ℝ) (B:ℕ→ ℝ→ ℝ)
    {D:ℝ} (hJ: ∀ m,0≤ J m) (hD:0≤ D)
    (hB: ∀ m,zar (B m)) (m:ℕ):
    zar (fun x=>zgp J (fun j=>B j x) D m):=by
  exact ((((za4 zero_le_one).add (hB m)).add
    (za4 (hJ (m+3)))).add
      (za4 (mul_nonneg (by norm_num) (sq_nonneg (J 1))))).add
        (za4 (mul_nonneg (by norm_num) hD))
lemma Zy6:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
      {φ:Base→ ℝ} (_hφ:ContDiff ℝ ∞ φ)
      (e:zys (zaB φ)),
      (zad K:Set SM.Base) ⊆ e.chart.source→
      ∀ J:ℕ→ ℝ,(∀ m,1≤ J m)→
      (∀ m j,j≤ m→ ∀ x∈ e.chart.source,
        ‖iteratedFDerivWithin ℝ j e.chart e.chart.source x‖ ≤ J m)→
      (∀ m j,j≤ m→ ∀ x∈ e.chart.target,
        ‖iteratedFDerivWithin ℝ j e.chart.symm e.chart.target x‖ ≤ J m)→
      ∀ D:ℝ,1≤ D→
      (∀ x∈ (zad K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (zad K:Set SM.Base),
        Good (zak (G ∘ pI.symm) x)
          (zaz (zaB φ) x))→
      (∀ x∈ (zad K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      (∀ x∈ (zad K:Set SM.Base),
        ‖zaF (zak (G ∘ pI.symm) x)
          (-(zaz (zaB φ) x).2,
            (zaz (zaB φ) x).1)‖⁻¹≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m j,j≤ m+3→ WB e.chart.source 1 j
        (B m/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∃ c:zau za8 0 G hG φ K τ s,
        (∀ m,c.C m=A m*(zgp J B D m)^(p m))∧
        (∀ m,c.D m=0)∧(∀ m,c.J m=zgp J B D m)∧
        (∀ m j,j≤ m→ ∀ x∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ J m):=by
  obtain ⟨p,A,hA,hsolve⟩:=ZKo
  refine ⟨p,A,hA,?_⟩
  intro G hG K φ hφ e hKe J hJ hf hi D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  have hF:=hG.comp pI.symm.contDiff
  have hφ':=hφ.comp pI.symm.contDiff
  obtain ⟨U,hU,hKU,hgeom⟩:=Zcq hF hφ' (zad K)
    (zero_lt_one.trans_le hD) hImm hgood hgram hnormal
  let d:=e.chart.restrOpen U hU
  have hd:ContDiff ℝ ∞ d:=e.smooth
  have hdi:ContDiff ℝ ∞ d.symm:=e.smoothInverse
  have hf':=ZPt e.chart U hU J hf
  have hi':=ZPu e.chart U hU J hi
  have hdf (x:SM.Base) (hx:x∈ e.chart.source):
      ‖fderiv ℝ e.chart x‖ ≤ J 1:=by
    have hh:=hf 1 1 le_rfl x hx
    rwa [iteratedFDerivWithin_of_isOpen 1 e.chart.open_source hx,norm_iteratedFDeriv_one] at hh
  have hdb (x:SM.Base) (hx:x∈ e.chart.target):
      ‖fderiv ℝ e.chart.symm x‖ ≤ J 1:=by
    have hh:=hi 1 1 le_rfl x hx
    rwa [iteratedFDerivWithin_of_isOpen 1 e.chart.open_target hx,norm_iteratedFDeriv_one] at hh
  have hjac:=ZmR e.chart e.smooth e.smoothInverse
    (zero_le_one.trans (hJ 1)) hdf hdb
  let E:=zgp J B D
  have heach (m:ℕ):1≤ E m∧B m≤ E m∧J (m+3)≤ E m∧
      2*(J 1)^2≤ E m∧2*D≤ E m:=by
    have hb0:=zero_le_one.trans (hB m)
    have hj0:=zero_le_one.trans (hJ (m+3))
    have hd0:=zero_le_one.trans hD
    have hs0:=sq_nonneg (J 1)
    dsimp [E,zgp]
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨c,he,hC,hzero,hcj⟩:=hsolve hG K hφ d hd hdi e.phase
    (fun x hx=>⟨hKe hx,hKU hx⟩)
    (fun x hx=>(hgeom x hx.2).1) (fun x hx=>(hgeom x hx.2).2.1)
    τ s hs hs1 E (fun m=>(heach m).1) (by
      intro m
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro j hj
        have hh:WB d.source 1 j (B m/(s:ℝ)^(j-2))
            (G ∘ pI.symm):=by
          intro k hk x hx
          rw [iteratedFDerivWithin_of_isOpen k d.open_source hx]
          have hv:=hFj m j hj k hk x hx.1
          rwa [iteratedFDerivWithin_of_isOpen k e.chart.open_source hx.1] at hv
        exact hh.mono_const (div_le_div_of_nonneg_right (heach m).2.1 (pow_nonneg hs.le _))
      · intro j _ hj x hx
        exact (hf' (m+3) j hj x hx).trans (heach m).2.2.1
      · intro x hx
        exact (hjac x hx.1).2.trans (heach m).2.2.2.1
      · intro x hx
        exact (hjac x hx.1).1.trans (heach m).2.2.2.1
      · intro x hx
        exact (hgeom x hx.2).2.2.1.trans (heach m).2.2.2.2
      · intro x hx
        exact (hgeom x hx.2).2.2.2.trans (heach m).2.2.2.2)
  refine ⟨c,hC,hzero,hcj,?_⟩
  intro m j hj x hx
  rw [he] at hx ⊢
  exact hi' m j hj x hx
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace SR.zai
open SM WE
lemma ZaC {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) (hφK: ∀ x∈ (K:Set Base),zaz φ x≠ 0):
    ∃ (t:Finset K) (c:t→ zys φ) (J:ℕ→ ℝ),
      (K:Set Base) ⊆ ⋃ i:t,(c i).chart.source∧(∀ m,1≤ J m)∧
      (∀ i m j,j≤ m→ ∀ x∈ (c i).chart.source,
        ‖iteratedFDerivWithin ℝ j (c i).chart (c i).chart.source x‖ ≤ J m)∧
      (∀ i m j,j≤ m→ ∀ x∈ (c i).chart.target,
        ‖iteratedFDerivWithin ℝ j (c i).chart.symm (c i).chart.target x‖ ≤ J m):=by
  classical
  obtain ⟨t,c,hcover⟩:=finite_noncritical_phase_cover hφ K hφK
  choose D hD hd using fun (i:t) m=>zeX
    (c i).chart.open_source isOpen_univ (c i).sourceCompact.isCompact (c i).sourceBound
    (subset_univ _) (c i).smooth.contDiffOn m
  choose E hE he using fun (i:t) m=>zeX
    (c i).chart.open_target isOpen_univ (c i).targetCompact.isCompact (c i).targetBound
    (subset_univ _) (c i).smoothInverse.contDiffOn m
  let J:=fun m=>1+∑ i:t,(D i m+E i m)
  have hJ (m):1≤ J m:=by
    have hh:0≤ ∑ i:t,(D i m+E i m):=
      Finset.sum_nonneg (fun i _=>add_nonneg (zero_le_one.trans (hD i m)) (zero_le_one.trans (hE i m)))
    exact le_add_of_nonneg_right hh
  have hDE (i:t) (m):D i m≤ J m∧E i m≤ J m:=by
    have hh:=Finset.single_le_sum (s:=Finset.univ) (f:=fun i:t=>D i m+E i m)
      (fun i _=>add_nonneg (zero_le_one.trans (hD i m)) (zero_le_one.trans (hE i m))) (Finset.mem_univ i)
    have hs:D i m+E i m≤ J m:=hh.trans (le_add_of_nonneg_left zero_le_one)
    exact ⟨(le_add_of_nonneg_right (zero_le_one.trans (hE i m))).trans hs,
      (le_add_of_nonneg_left (zero_le_one.trans (hD i m))).trans hs⟩
  refine ⟨t,c,J,hcover,hJ,?_,?_⟩
  · intro i m j hj x hx
    have hh:=hd i m 1 zero_le_one le_rfl j hj x hx
    simpa only [one_pow,one_mul] using hh.trans (hDE i m).1
  · intro i m j hj x hx
    have hh:=he i m 1 zero_le_one le_rfl j hj x hx
    simpa only [one_pow,one_mul] using hh.trans (hDE i m).2
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR.zlK.zes
open SM
variable {ι:Type*} [Fintype ι] {K:Compacts Base} {U:ι→ Set Base}
public def restrictTarget (P:zes ι (K:Set Base) U)
    (L:Compacts Base) (hL:(L:Set Base) ⊆ K):
    zes ι (L:Set Base) U where
  weight:=P.weight
  smooth:=P.smooth
  nonneg:=P.nonneg
  le_one:=P.le_one
  compact_support:=P.compact_support
  subordinate:=P.subordinate
  sum_eq_one:=fun x hx=>P.sum_eq_one x (hL hx)
lemma XDp (P:zes ι (K:Set Base) U)
    (L:Compacts Base) (hL:(L:Set Base) ⊆ K) (m:ℕ):
    (P.restrictTarget L hL).zqV m=P.zqV m:=rfl
end SR.zlK.zes
end
section
open Set TopologicalSpace
open scoped ContDiff Topology
namespace SR.zai
open SM RM
public def zsG {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) (ε:ℝ):Compacts Base:=
  ⟨(K:Set Base) ∩ {x | ε≤ 4*‖zaz φ x‖^2},
    K.isCompact.inter_right (isClosed_le continuous_const
      (continuous_const.mul ((zv7 hφ).norm.pow 2)))⟩
lemma Zb8 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) {ε:ℝ} (hε:0 < ε) {x:Base}
    (hx:x∈ (zsG hφ K ε:Set Base)):zaz φ x≠ 0:=by
  intro hz
  have hh:ε≤ 4*‖zaz φ x‖^2:=hx.2
  rw [hz,norm_zero] at hh
  norm_num at hh
  exact (not_le_of_gt hε) hh
lemma ZEO {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) {ε:ℝ} {x:Base} (hx:x∈ (K:Set Base))
    (B:Fin 3→ RVec 4) (hB:B≠ 0)
    (hm:ε*‖B‖ ≤ ‖zaF B (-(zaz φ x).2,(zaz φ x).1)‖):
    x∈ (zsG hφ K ε:Set Base):=
  ⟨hx,Zew B (zaz φ x) hB hm⟩
lemma Xj4 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) {ε:ℝ} (hε:0 < ε):
    ∃ (t:Finset (zsG hφ K ε)) (c:t→ zys φ)
      (J:ℕ→ ℝ),
      (∀ m,1≤ J m)∧
      (∀ i m j,j≤ m→ ∀ x∈ (c i).chart.source,
        ‖iteratedFDerivWithin ℝ j (c i).chart (c i).chart.source x‖ ≤ J m)∧
      (∀ i m j,j≤ m→ ∀ x∈ (c i).chart.target,
        ‖iteratedFDerivWithin ℝ j (c i).chart.symm (c i).chart.target x‖ ≤ J m)∧
      Nonempty (zlK.zes t
        (zsG hφ K ε:Set Base) (fun i=>(c i).chart.source)):=by
  obtain ⟨t,c,J,hcover,hJ,hf,hi⟩:=ZaC hφ
    (zsG hφ K ε) (fun _ hx=>Zb8 hφ K hε hx)
  exact ⟨t,c,J,hJ,hf,hi,zlK.zzz
    (zsG hφ K ε).isCompact _ (fun i=>(c i).chart.open_source) hcover⟩
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
lemma Zy8
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K₀:Compacts SM.Base)
    (hnoncritical: ∀ x∈ (K₀:Set SM.Base),
      zaz (zaB φ) x≠ 0):
    ∃ (t:Finset K₀) (J S:ℕ→ ℝ) (p:ℕ→ ℕ) (A:ℕ→ ℝ),
      (∀ m,1≤ J m)∧(∀ m,1≤ S m)∧(∀ m,1≤ A m)∧
      ∀ {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
        (K:Compacts SM.Base),(K:Set SM.Base) ⊆ K₀→
      ∀ D:ℝ,1≤ D→
      (∀ x∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (K:Set SM.Base),
        Good (RM.zak (G ∘ pI.symm) x)
          (zaz (zaB φ) x))→
      (∀ x∈ (K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      (∀ x∈ (K:Set SM.Base),
        ‖zaF (RM.zak (G ∘ pI.symm) x)
          (-(zaz (zaB φ) x).2,
            (zaz (zaB φ) x).1)‖⁻¹≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j
        (B m/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∃ (L:t→ Compacts JP.Base)
        (T:(i:t)→ zah (F:=zbg) K→ₗ[ℝ]
          zah (F:=zbg) (zad (L i)))
        (c:(i:t)→ zau za8 0 G hG φ (L i) τ s),
        (∀ i,(zad (L i):Set SM.Base) ⊆ K)∧
        (∀ i m,(c i).C m=A m*(zgp J B D m)^(p m))∧
        (∀ i m,(c i).D m=0)∧
        (∀ i m,(c i).J m=zgp J B D m)∧
        (∀ i m j,j≤ m→ ∀ x∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ J m)∧
        (∀ m i f,zal (zad (L i)) s m (T i f)≤
          S m * zal K s m f)∧
        (∀ f x,∑ i,T i f x=f x):=by
  classical
  have hφ':=hφ.comp pI.symm.contDiff
  obtain ⟨t,e,J,hcover,hJ,hf,hi⟩:=ZaC hφ' K₀ hnoncritical
  obtain ⟨P⟩:=zlK.zzz K₀.isCompact
    (fun i:t=>(e i).chart.source) (fun i=>(e i).chart.open_source) hcover
  obtain ⟨p,A,hA,hsolver⟩:=Zy6
  refine ⟨t,J,P.zqV,p,A,hJ,P.zMP,hA,?_⟩
  intro G hG K hK D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  let Q:zlK.zes t (K:Set SM.Base)
      (fun i=>(e i).chart.source):=P.restrictTarget K hK
  let L:t→ Compacts JP.Base:=fun i=>zmS (Q.zj7 i)
  let T:(i:t)→ zah (F:=zbg) K→ₗ[ℝ]
      zah (F:=zbg) (zad (L i)):=
    fun i=>(Zbe (Q.zj7 i)).comp (Q.Zgy i)
  have hLK (i:t):(zad (L i):Set SM.Base) ⊆ K:=by
    simpa only [L,zAn] using Q.zNq i
  have hLe (i:t):(zad (L i):Set SM.Base) ⊆ (e i).chart.source:=by
    simpa only [L,zAn] using Q.zFC i
  have hc (i:t):=hsolver hG (L i) hφ (e i) (hLe i) J hJ (hf i) (hi i) D hD
    (fun x hx=>hImm x (hLK i hx)) (fun x hx=>hgood x (hLK i hx))
    (fun x hx=>hgram x (hLK i hx)) (fun x hx=>hnormal x (hLK i hx))
    τ s hs hs1 B hB (fun m j hj=>(hFj m j hj).ZeQ
      isOpen_univ (e i).chart.open_source (subset_univ _))
  choose c hC hzero hCJ hInv using hc
  refine ⟨L,T,c,hLK,hC,hzero,hCJ,hInv,?_,?_⟩
  · intro m i f
    change zal (zad (zmS (Q.zj7 i))) s m
      (zuC (Q.zj7 i) (Q.znm f i))≤ _
    rw [Zbf _ s hs]
    exact Q.Zgz m i s hs hs1 f
  · intro f x
    exact Q.zGU f x
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
lemma Zy7
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K₀:Compacts SM.Base)
    (hnoncritical: ∀ x∈ (K₀:Set SM.Base),
      zaz (zaB φ) x≠ 0):
    ∃ (N:ℕ) (J S:ℕ→ ℝ) (p:ℕ→ ℕ) (A:ℕ→ ℝ),
      (∀ m,1≤ J m)∧(∀ m,1≤ S m)∧(∀ m,1≤ A m)∧
      ∀ {G:JP.Base→ JP.Space} (_hG:ContDiff ℝ ∞ G)
        (K:Compacts SM.Base),(K:Set SM.Base) ⊆ K₀→
      ∀ D:ℝ,1≤ D→
      (∀ x∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (K:Set SM.Base),
        Good (RM.zak (G ∘ pI.symm) x)
          (zaz (zaB φ) x))→
      (∀ x∈ (K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      (∀ x∈ (K:Set SM.Base),
        ‖zaF (RM.zak (G ∘ pI.symm) x)
          (-(zaz (zaB φ) x).2,
            (zaz (zaB φ) x).1)‖⁻¹≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j
        (B m/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∀ q:ℕ,∀ f:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          ((N:ℝ)*splitSizeBudget q m
            (fun r=>A r*(zgp J B D r)^(p r))
            (zgp J B D) J S * zal K s
              (zau.za0 (P:=za8) q m) f) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ/s)^(q+1)*(N:ℝ)*splitResidualBudget q m
            (fun r=>A r*(zgp J B D r)^(p r))
            (zgp J B D) J S * zal K s
              (zau.za0 (P:=za8) q m) f)
          (RM.zbA (G ∘ pI.symm) X +
            zav.displacement τ (zaB φ) f)):=by
  obtain ⟨t,J,S,p,A,hJ,hS,hA,hfamily⟩:=
    Zy8 hφ K₀ hnoncritical
  refine ⟨Fintype.card t,J,S,p,A,hJ,hS,hA,?_⟩
  intro G hG K hK D hD hImm hgood hgram hnormal τ s hτ hs hτs hs1 B hB hFj q f
  obtain ⟨L,T,c,hLK,hC,hzero,hCJ,hi,hT,hsum⟩:=
    hfamily hG K hK D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  exact explicit_finite_split_cancellation hG φ K L T c hτ hs hτs hs1 hLK
    (fun r=>A r*(zgp J B D r)^(p r))
    (zgp J B D) J S hJ hS
    (fun i=>⟨funext (hC i),funext (hzero i),funext (hCJ i)⟩)
    (fun i m j _ hj=>hi i m j hj) hT hsum q f
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
lemma ZOz
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K₀:Compacts SM.Base)
    {ε b:ℝ} (hε:0 < ε) (hb:0 < b):
    ∃ (N:ℕ) (J S:ℕ→ ℝ) (p:ℕ→ ℕ) (A:ℕ→ ℝ),
      (∀ m,1≤ J m)∧(∀ m,1≤ S m)∧(∀ m,1≤ A m)∧
      ∀ {G:JP.Base→ JP.Space} (_hG:ContDiff ℝ ∞ G)
        (K:Compacts SM.Base),(K:Set SM.Base) ⊆ K₀→
      ∀ D:ℝ,1≤ D→ (ε*b)⁻¹≤ D→
      (∀ x∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (K:Set SM.Base),
        b≤ ‖RM.zak (G ∘ pI.symm) x‖)→
      (∀ x∈ (K:Set SM.Base),
        ε*‖RM.zak (G ∘ pI.symm) x‖ ≤
          ‖zaF (RM.zak (G ∘ pI.symm) x)
            (-(zaz (zaB φ) x).2,
              (zaz (zaB φ) x).1)‖)→
      (∀ x∈ (K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j
        (B m/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∀ q:ℕ,∀ f:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          ((N:ℝ)*splitSizeBudget q m
            (fun r=>A r*(zgp J B D r)^(p r))
            (zgp J B D) J S * zal K s
              (zau.za0 (P:=za8) q m) f) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ/s)^(q+1)*(N:ℝ)*splitResidualBudget q m
            (fun r=>A r*(zgp J B D r)^(p r))
            (zgp J B D) J S * zal K s
              (zau.za0 (P:=za8) q m) f)
          (RM.zbA (G ∘ pI.symm) X +
            zav.displacement τ (zaB φ) f)):=by
  have hφ':=hφ.comp pI.symm.contDiff
  obtain ⟨N,J,S,p,A,hJ,hS,hA,hcancel⟩:=Zy7 hφ
    (zsG hφ' K₀ ε)
    (fun x hx=>Zb8 hφ' K₀ hε hx)
  refine ⟨N,J,S,p,A,hJ,hS,hA,?_⟩
  intro G hG K hK D hD hDB hImm hB hrel hgram τ s hτ hs hτs hs1 B hBP hFj q f
  have hn (x:SM.Base) (hx:x∈ (K:Set SM.Base)):
      RM.zak (G ∘ pI.symm) x≠ 0:=
    norm_pos_iff.mp (hb.trans_le (hB x hx))
  have hKK:(K:Set SM.Base) ⊆ zsG hφ' K₀ ε:=by
    intro x hx
    exact ZEO hφ' K₀ (hK hx) _ (hn x hx) (hrel x hx)
  have hgood (x:SM.Base) (hx:x∈ (K:Set SM.Base)):
      Good (RM.zak (G ∘ pI.symm) x)
        (zaz (zaB φ) x):=
    zr7 _ _ ((mul_pos hε (hb.trans_le (hB x hx))).trans_le (hrel x hx))
  have hnormal (x:SM.Base) (hx:x∈ (K:Set SM.Base)):
      ‖zaF (RM.zak (G ∘ pI.symm) x)
        (-(zaz (zaB φ) x).2,
          (zaz (zaB φ) x).1)‖⁻¹≤ D:=
    (Zej _ _ hε hb (hB x hx) (hrel x hx)).trans hDB
  exact hcancel hG K hKK D hD hImm hgood hgram hnormal τ s hτ hs hτs hs1 B hBP hFj q f
end SR.zai
end
section
namespace SR.zai
open RM JP JP.Perturbation
lemma Zy5 (N q m:ℕ)
    (J S A:ℕ→ ℝ) (p:ℕ→ ℕ) (B:ℕ→ ℝ→ ℝ) {D:ℝ}
    (hJ: ∀ r,1≤ J r) (hS: ∀ r,1≤ S r) (hA: ∀ r,1≤ A r) (hD:1≤ D)
    (hB: ∀ r,zar (B r)) (hB1: ∀ r x,1≤ x→ 1≤ B r x):
    zar (fun x=>(N:ℝ)*splitSizeBudget q m
      (fun r=>A r*(zgp J (fun j=>B j x) D r)^(p r))
      (zgp J (fun j=>B j x) D) J S)∧
    zar (fun x=>(N:ℝ)*splitResidualBudget q m
      (fun r=>A r*(zgp J (fun j=>B j x) D r)^(p r))
      (zgp J (fun j=>B j x) D) J S):=by
  let E:ℕ→ ℝ→ ℝ:=fun r x=>zgp J (fun j=>B j x) D r
  have hE (r:ℕ):zar (E r):=
    Zy1 J B (fun r=>zero_le_one.trans (hJ r))
      (zero_le_one.trans hD) hB r
  have hE1 (r:ℕ) (x:ℝ) (hx:1≤ x):1≤ E r x:=by
    have hb0:=zero_le_one.trans (hB1 r x hx)
    have hj0:=zero_le_one.trans (hJ (r+3))
    have hd0:=zero_le_one.trans hD
    have hs0:=sq_nonneg (J 1)
    dsimp [E,zgp]
    linarith
  have hC (r:ℕ):zar (fun x=>A r*(E r x)^(p r)):=
    (za4 (zero_le_one.trans (hA r))).mul ((hE r).pow (p r))
  have hC1 (r:ℕ) (x:ℝ) (hx:1≤ x):1≤ A r*(E r x)^(p r):=
    one_le_mul_of_one_le_of_one_le (hA r) (one_le_pow₀ (hE1 r x hx))
  have hJp (r:ℕ):zar (fun _:ℝ=>J r):=
    za4 (zero_le_one.trans (hJ r))
  have hSp (r:ℕ):zar (fun _:ℝ=>S r):=
    za4 (zero_le_one.trans (hS r))
  exact ⟨(za4 (Nat.cast_nonneg N)).mul
    (ZSx q m (fun r x=>A r*(E r x)^(p r)) E
      (fun r _=>J r) (fun r _=>S r) hC hE hJp hSp hC1),
    (za4 (Nat.cast_nonneg N)).mul
    (ZSw q m (fun r x=>A r*(E r x)^(p r)) E
      (fun r _=>J r) (fun r _=>S r) hC hE hJp hSp hC1)⟩
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE RM
lemma zUu (φ:SM.Base→ ℝ):
    zaB (φ ∘ pI)=φ:=by
  funext x
  simp only [zaB,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
lemma Zx1
    (Γ:Finset (SM.Base→ ℝ)) (hΓ: ∀ φ∈ Γ,ContDiff ℝ ∞ φ)
    (K₀:Compacts SM.Base) {ε b D:ℝ}
    (hε:0 < ε) (hb:0 < b) (hD:1≤ D) (hDB:(ε*b)⁻¹≤ D)
    (B:ℕ→ ℝ→ ℝ) (hB: ∀ m,zar (B m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ):
    ∃ (d:ℕ→ ℕ) (E:ℕ→ ℝ),(∀ m,1≤ E m)∧
      ∀ x:ℝ,1≤ x→ ∀ φ∈ Γ,
      ∀ {G:JP.Base→ JP.Space} (_hG:ContDiff ℝ ∞ G)
        (K:Compacts SM.Base),(K:Set SM.Base) ⊆ K₀→
      (∀ y∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) y))→
      (∀ y∈ (K:Set SM.Base),b≤ ‖zak (G ∘ pI.symm) y‖)→
      (∀ y∈ (K:Set SM.Base),
        ε*‖zak (G ∘ pI.symm) y‖ ≤
          ‖zaF (zak (G ∘ pI.symm) y)
            (-(zaz φ y).2,(zaz φ y).1)‖)→
      (∀ y∈ (K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) y)
          (SM.zaa SM.dy (G ∘ pI.symm) y))⁻¹‖ ≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j
        (B m x/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∀ f:zah (F:=zbg) K,
      ∃ X:RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          (E m*x^(d m)*zal K s
            (zau.za0 (P:=za8) q m) f) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ/s)^(q+1)*(E m*x^(d m))*zal K s
            (zau.za0 (P:=za8) q m) f)
          (zbA (G ∘ pI.symm) X +
            zav.displacement τ φ f)):=by
  classical
  have hsmooth (φ:Γ):ContDiff ℝ ∞ (φ.val ∘ pI):=
    (hΓ φ.val φ.property).comp pI.contDiff
  choose N J S p A hJ hS hA hc using fun φ:Γ=>
    ZOz (hsmooth φ) K₀ hε hb
  let C:=fun (φ:Γ) m x=>(N φ:ℝ)*splitSizeBudget q m
    (fun r=>A φ r*(zgp (J φ) (fun j=>B j x) D r)^(p φ r))
    (zgp (J φ) (fun j=>B j x) D) (J φ) (S φ)
  let R:=fun (φ:Γ) m x=>(N φ:ℝ)*splitResidualBudget q m
    (fun r=>A φ r*(zgp (J φ) (fun j=>B j x) D r)^(p φ r))
    (zgp (J φ) (fun j=>B j x) D) (J φ) (S φ)
  have hpoly (φ:Γ) (m:ℕ):zar (C φ m)∧zar (R φ m):=
    Zy5 (N φ) q m (J φ) (S φ) (A φ) (p φ) B
      (hJ φ) (hS φ) (hA φ) hD hB hB1
  let H:=fun m x=> ∑ φ:Γ,(C φ m x+R φ m x)
  have hH (m:ℕ):zar (H m):=
    zar.sum Finset.univ (fun φ:Γ=>fun x=>C φ m x+R φ m x)
      (fun φ _=>(hpoly φ m).1.add (hpoly φ m).2)
  choose d E hE hbound using hH
  have hnonneg (φ:Γ) (m:ℕ) (x:ℝ) (hx:1≤ x):0≤ C φ m x∧0≤ R φ m x:=by
    obtain ⟨_,_,_,h⟩:=(hpoly φ m).1
    obtain ⟨_,_,_,h'⟩:=(hpoly φ m).2
    exact ⟨(h x hx).1,(h' x hx).1⟩
  have hmajor (φ:Γ) (m:ℕ) (x:ℝ) (hx:1≤ x):
      C φ m x≤ E m*x^(d m)∧R φ m x≤ E m*x^(d m):=by
    have hh:C φ m x+R φ m x≤ H m x:=
      Finset.single_le_sum (fun ψ _=>add_nonneg (hnonneg ψ m x hx).1 (hnonneg ψ m x hx).2)
        (Finset.mem_univ φ)
    exact ⟨((le_add_of_nonneg_right (hnonneg φ m x hx).2).trans hh).trans (hbound m x hx).2,
      ((le_add_of_nonneg_left (hnonneg φ m x hx).1).trans hh).trans (hbound m x hx).2⟩
  refine ⟨d,E,hE,?_⟩
  intro x hx φ hφ G hG K hK hImm hBnorm hrel hgram τ s hτ hs hτs hs1 hFj f
  let γ:Γ:=⟨φ,hφ⟩
  have hrel': ∀ y∈ (K:Set SM.Base),
      ε*‖zak (G ∘ pI.symm) y‖ ≤
        ‖zaF (zak (G ∘ pI.symm) y)
          (-(zaz (zaB (γ.val ∘ pI)) y).2,
            (zaz (zaB (γ.val ∘ pI)) y).1)‖ :=by
    simpa only [zUu] using hrel
  obtain ⟨X,hX,hsp,hv,hr⟩:=hc γ hG K hK D hD hDB hImm hBnorm hrel' hgram
    τ s hτ hs hτs hs1 (fun j=>B j x) (fun j=>hB1 j x hx) hFj q f
  refine ⟨X,hX,hsp,?_,?_⟩
  · intro m
    exact (hv m).mono_const (mul_le_mul_of_nonneg_right (hmajor γ m x hx).1 (apply_nonneg _ _))
  · intro m
    have hh:=hr m
    simp only [zUu] at hh
    apply hh.mono_const
    have hm:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmajor γ m x hx).2
        (pow_nonneg (div_nonneg hτ.le hs.le) (q+1)))
      (show 0≤ zal K s
        (zau.za0 (P:=za8) q m) f from apply_nonneg _ _)
    simpa only [R,mul_assoc] using hm
end SR.zai
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XcA:NormedAddCommGroup TF:=inferInstance
local instance XcB:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xcy: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xcz: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XcC (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XcD (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zx0
    (Γ:A.centers→ Finset (SM.Base→ ℝ))
    (hΓ: ∀ i φ,φ∈ Γ i→ ContDiff ℝ ∞ φ)
    {ε b D:ℝ} (hε:0 < ε) (hb:0 < b) (hD:1≤ D) (hDB:(ε*b)⁻¹≤ D)
    (B:ℕ→ ℝ→ ℝ) (hB: ∀ m,RM.zar (B m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ):
    ∃ (d:ℕ→ ℕ) (E:ℕ→ ℝ),(∀ m,1≤ E m)∧
      ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)],
      ∀ x:ℝ,1≤ x→
      ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F)
        (φ:(i:A.centers)→ ι i→ SM.Base→ ℝ),
      (∀ i j,φ i j∈ Γ i)→
      ∀ K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts SM.Base,
      (∀ i j,(K i j:Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      (∀ i j y,y∈ (K i j:Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i F) y))→
      (∀ i j y,y∈ (K i j:Set SM.Base)→
        b≤ ‖RM.zak (sC ∘ A.zab i F) y‖)→
      (∀ i j y,y∈ (K i j:Set SM.Base)→
        ε*‖RM.zak (sC ∘ A.zab i F) y‖ ≤
          ‖zai.zaF
            (RM.zak (sC ∘ A.zab i F) y)
            (-(zaz (φ i j) y).2,(zaz (φ i j) y).1)‖)→
      (∀ i j y,y∈ (K i j:Set SM.Base)→
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab i F) y)
          (SM.zaa SM.dy (sC ∘ A.zab i F) y))⁻¹‖ ≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ i m j,j≤ m+3→ WE.WB univ 1 j
        (B m x/(s:ℝ)^(j-2)) (sC ∘ A.zab i F))→
      ∀ target: ∀ i j,zah (F:=zbg) (K i j),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (E m*x^(d m)*(∑ i:A.centers,∑ j,zal (K i j) s
            (zau.za0 (P:=za8) q m) (target i j))) W)∧
        (∀ m,A.TW τ m
          ((τ/s)^(q+1)*(E m*x^(d m))*(∑ i:A.centers,∑ j,
            zal (K i j) s
              (zau.za0 (P:=za8) q m) (target i j)))
          (zbN F (sC.symm ∘ W) +
            A.zba (fun i y=> ∑ j,
              zav.displacement τ (φ i j) (target i j) y))):=by
  classical
  choose e C hC solve using fun i:A.centers=>
    zai.Zx1 (Γ i) (hΓ i)
      (zad (A.zan i)) hε hb hD hDB B hB hB1 q
  obtain ⟨Dv,Dt,hDv,hDt,assemble⟩:=A.ZVX
  let S:=fun m x=> ∑ i:A.centers,C i m*x^(e i m)
  have hS (m:ℕ):RM.zar (S m):=
    RM.zar.sum Finset.univ
      (fun i:A.centers=>fun x=>C i m*x^(e i m)) (fun i _=>
        (RM.za4 (zero_le_one.trans (hC i m))).mul
          (RM.zga.pow (e i m)))
  let H:=fun m x=>(Dv m+Dt m+1)*S m x
  have hH (m:ℕ):RM.zar (H m):=
    (RM.za4 (by linarith [hDv m,hDt m])).mul (hS m)
  choose d E hE hpoly using hH
  have hSn (m:ℕ) (x:ℝ) (hx:1≤ x):0≤ S m x:=
    Finset.sum_nonneg (fun i _=>mul_nonneg (zero_le_one.trans (hC i m))
      (pow_nonneg (zero_le_one.trans hx) _))
  have hlocal (i:A.centers) (m:ℕ) (x:ℝ) (hx:1≤ x):C i m*x^(e i m)≤ S m x:=
    Finset.single_le_sum (fun j _=>mul_nonneg (zero_le_one.trans (hC j m))
      (pow_nonneg (zero_le_one.trans hx) (e j m))) (Finset.mem_univ i)
  have hrestore (m:ℕ) (x:ℝ) (hx:1≤ x):
      Dv m*S m x≤ E m*x^(d m)∧Dt m*S m x≤ E m*x^(d m):=by
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith [hDt m]:Dv m≤ Dv m+Dt m+1)
        (hSn m x hx)).trans (hpoly m x hx).2
    · exact (mul_le_mul_of_nonneg_right (by linarith [hDv m]:Dt m≤ Dv m+Dt m+1)
        (hSn m x hx)).trans (hpoly m x hx).2
  refine ⟨d,E,hE,?_⟩
  intro ι inst x hx F hF φ hφ K hK hImm hnormal hrel hgram τ s hτ hs hτs hs1 hFj target
  have hsolve (i:A.centers) (j:ι i):=solve i x hx (φ i j) (hφ i j)
    (A.za3 i hF) (K i j) (hK i j)
    (by simpa only [A.zei] using hImm i j)
    (by simpa only [A.zei] using hnormal i j)
    (by simpa only [A.zei] using hrel i j)
    (by simpa only [A.zei] using hgram i j)
    τ s hτ hs hτs hs1 (by simpa only [A.zei] using hFj i) (target i j)
  choose X hX hsp hv hr using hsolve
  let N:=fun i (j:ι i) m=>zal (K i j) s
    (zau.za0 (P:=za8) q m) (target i j)
  let Cv:=fun i (j:ι i) m=>S m x*N i j m
  let Ct:=fun i (j:ι i) m=>(τ/s)^(q+1)*S m x*N i j m
  have hη:0≤ (τ/(s:ℝ))^(q+1):=pow_nonneg (div_nonneg hτ.le hs.le) _
  have hnv (i:A.centers) (j:ι i) (m:ℕ):0≤ Cv i j m:=
    mul_nonneg (hSn m x hx) (apply_nonneg _ _)
  have hnt (i:A.centers) (j:ι i) (m:ℕ):0≤ Ct i j m:=
    mul_nonneg (mul_nonneg hη (hSn m x hx)) (apply_nonneg _ _)
  obtain ⟨W,hW,hvW,hrW⟩:=assemble F hF φ (fun i j=>hΓ i _ (hφ i j)) K hK
    τ hτ (hτs.trans hs1) X hX hsp target Cv Ct hnv hnt
    (fun i j m=>(hv i j m).mono_const
      (mul_le_mul_of_nonneg_right (hlocal i m x hx) (apply_nonneg _ _)))
    (fun i j m=>(by
      have hh:=hr i j m
      simp only [A.zei] at hh
      exact hh.mono_const (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlocal i m x hx) hη) (apply_nonneg _ _))))
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    apply (hvW m k).mono_const
    have he:(∑ i:A.centers,∑ j,Cv i j m)=S m x*(∑ i:A.centers,∑ j,N i j m):=by
      simp only [Cv,Finset.mul_sum]
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrestore m x hx).1
      (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>apply_nonneg _ _)))
  · intro m k
    apply (hrW m k).mono_const
    have he:(∑ i:A.centers,∑ j,Ct i j m)=
        ((τ/s)^(q+1)*S m x)*(∑ i:A.centers,∑ j,N i j m):=by
      simp only [Ct,Finset.mul_sum]
    rw [he]
    have hh:=mul_le_mul_of_nonneg_left (hrestore m x hx).2 hη
    have hnorm:0≤ ∑ i:A.centers,∑ j:ι i,N i j m:=
      Finset.sum_nonneg (fun (i:A.centers) _=>
        Finset.sum_nonneg (fun (j:ι i) _=>(show 0≤ N i j m from apply_nonneg _ _)))
    linarith [mul_le_mul_of_nonneg_right hh hnorm]
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff NNReal
namespace SR.JP
open WE
public def zpj (m:ℕ) (D A P:ℝ):ℝ:=
  2^m*D*(4*2^m*((1+2^m*P)*A)^2)
lemma ZtY {ι:Type*} {K:TopologicalSpace.Compacts SM.Base}
    (χ:zah (F:=ℝ) K) (m:ℕ) {D:ℝ} (hD:0≤ D)
    (hd: ∀ s:ℝ,0 < s→ s≤ 1→
      SR.WE.WB univ s m D (fun x=>((χ x * χ x:ℝ):ℂ)))
    (A P:ℝ):
    ∀ (τ s δ:ℝ)
      (φ:ι→ SM.Base→ ℝ) (Z:ι→ SM.Field 4),
      (∀ a,ContDiff ℝ ∞ (φ a))→ (∀ a,ContDiff ℝ ∞ (Z a))→
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ δ→ 0≤ A→ 0≤ P→
      (∀ a,SR.WE.WB univ s (m+1) (A*(δ*τ)) (Z a))→
      (∀ a v,‖v‖ ≤ 1→ SR.WE.WB univ s m P (SM.zaa v (φ a)))→
      ∀ l:RM.zb4 ι,
      SR.WE.WB univ s m (zpj m D A P*δ^2)
        (fun x=>(χ x)^2 • RM.zeD τ φ Z l x):=by
  let C:=4 * 2^m * ((1+2^m*P)*A)^2
  intro τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hb hp l
  have hquad:SR.WE.WB univ s m (δ^2*C) (RM.zeD τ φ Z l):=
    RM.Zfl isOpen_univ (fun a=>(hφ a).contDiffOn)
      (fun a=>(hZ a).contDiffOn) hτ hs hτs hδ hA hP m hb hp l
  have hcs:ContDiffOn ℝ ∞ (fun x=>((χ x * χ x:ℝ):ℂ)) univ:=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (χ.contDiff.contDiffOn.mul χ.contDiff.contDiffOn)
  have hqs:ContDiffOn ℝ ∞ (RM.zeD τ φ Z l) univ:=
    (RM.zqH hφ hZ τ l).contDiffOn
  have hout:SR.WE.WB univ s m (2^m*D*(δ^2*C))
      (fun x=>((χ x * χ x:ℝ):ℂ) • RM.zeD τ φ Z l x):=
    SM.zvx isOpen_univ.uniqueDiffOn hs hD
      (by dsimp [C]; positivity) hcs hqs (hd s hs hs1) hquad
  have he:(fun x=>(χ x)^2 • RM.zeD τ φ Z l x)=
      (fun x=>((χ x * χ x:ℝ):ℂ) • RM.zeD τ φ Z l x):=by
    funext x j
    rw [Pi.smul_apply,Pi.smul_apply,pow_two]
    rfl
  rw [he]
  convert hout using 1
  dsimp [zpj,C]
  ring
lemma ZMO (m:ℕ) (D A P:ℝ→ ℝ)
    (hD:RM.zar D) (hA:RM.zar A)
    (hP:RM.zar P):
    RM.zar (fun x=>zpj m (D x) (A x) (P x)):=by
  unfold zpj
  repeat first
    | exact hD
    | exact hA
    | exact hP
    | apply RM.zar.add
    | apply RM.zar.mul
    | apply RM.zar.pow
    | (apply RM.za4; positivity)
end SR.JP
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XG7:NormedAddCommGroup TF:=inferInstance
local instance XG8:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XG5: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XG6: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XG9 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHa (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVQ
    {n:A.centers→ ℕ}
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression):
    ∃ Dv Dt:ℕ→ ℝ,(∀ m,0≤ Dv m)∧(∀ m,0≤ Dt m)∧
      ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)],
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
        (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
        (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
        {τ:ℝ} {s:ℝ≥0}
        (c: ∀ i j,zau (P i) 0 (A.zaj i F)
          (A.za3 i hF) (φ i j) (K i j) τ s),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ i j,(zad (K i j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),∀ q:ℕ,
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (Dv m * ∑ i:A.centers,∑ j,(c i j).size (target i j) q m) W)∧
        (∀ m,A.TW τ m
          (Dt m * ∑ i:A.centers,∑ j,(c i j).residual (target i j) q m)
          (zbN F (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  choose Dv hDv hv using fun m=>A.ztf (V:=RM.RVec 4) m
  choose Dt hDt ht using fun m=>A.zEq m
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst F hF φ K τ s c hτ hs hτs hs1 hK target q
  have hsmall (i:A.centers):τ/s + (0:ℝ)/τ^zaK (P i)≤ 1:=by
    simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
  choose X hX hsupport hsize hres using fun i:A.centers=>
    zt3 (P i) 0 (A.za3 i hF) (φ i) (K i) (c i)
      hτ hs hτs hs1 (le_refl 0) (hsmall i) (target i) q
  have hsp (i:A.centers):tsupport (X i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hsupport i hx)
    exact hK i j hj
  let T:A.centers→ SM.Base→ Tensor:=fun i x=> ∑ j,
    zav.displacement τ (zaB (φ i j)) (target i j) x
  have hT (i:A.centers):ContDiff ℝ ∞ (T i):=by
    apply ContDiff.sum
    intro j _
    exact contDiffOn_univ.mp (RM.zjq
      ((c i j).smoothPhase.comp pI.symm.contDiff).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hsz (i:A.centers) (m:ℕ):0≤ ∑ j,(c i j).size (target i j) q m:=
    Finset.sum_nonneg (fun j _=>(c i j).zxN (target i j) q m)
  have hrr (i:A.centers) (m:ℕ):0≤ ∑ j,(c i j).residual (target i j) q m:=
    Finset.sum_nonneg (fun j _=>(c i j).zOt
      (by simpa only [zero_div,add_zero] using (div_nonneg hτ.le hs.le)) (target i j) q m)
  refine ⟨A.zff X,A.ztg X hX,?_,?_⟩
  · intro m
    apply hv m X τ (∑ i:A.centers,∑ j,(c i j).size (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _=>hsz i m)) hX
    intro i
    exact (hsize i m).mono_const (Finset.single_le_sum (fun k _=>hsz k m) (Finset.mem_univ i))
  · intro m
    apply ht m F hF X hX hsp T hT τ (∑ i:A.centers,∑ j,(c i j).residual (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _=>hrr i m))
    intro i
    have hr:=hres i m
    simp_rw [zpW,A.zei] at hr
    exact hr.mono_const (Finset.single_le_sum (fun k _=>hrr k m) (Finset.mem_univ i))
end SmoothingAtlas
end SR.FS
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
namespace OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    ∀ (F:M → Space) (a b:ℝ), a ≤ b → A.WB 1 1 a F → A.WB 1 1 b F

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
    (∀ (F:M → Space) (a b:ℝ), a ≤ b → A.WB 1 1 a F → A.WB 1 1 b F) →
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hp h M _ _ _ _ _ _ g A p2 p3 p4 p5 => h M g A p2 p3 p4 p5 (hp M g A)

end OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
