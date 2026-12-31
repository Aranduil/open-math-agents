import OMAReductions.R_mo_78026_R3_H1_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zdV
open SR.WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuN:Set (Fin 2→ ℝ):={p | 0 < p 0∧0 < p 1}
end zdV
end SR
end
section
open scoped ContDiff
namespace SR
namespace WE
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zcw:List A→ (A→ E)→ A→ E
  | [],f=>f
  | v::vs,f=>fun x=>fderiv ℝ (zcw vs f) x v
lemma znH {U:Set A} (hU:IsOpen U) {f:A→ E}
    (hf:ContDiffOn ℝ ∞ f U) (vs:List A):
    ContDiffOn ℝ ∞ (zcw vs f) U:=by
  induction vs with
  | nil=>exact hf
  | cons v vs ih=>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
end WE
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE
public abbrev Space:=Fin 4→ ℝ
public abbrev zlI:=Fin 2 ⊕ (Fin 7 × Fin 4)
public abbrev LowJet:=zlI→ ℝ
public def cvV (v:Fin 2):Base:=Pi.single v 1
public def lowWord:Fin 7→ List (Fin 2):=
  ![[],[0],[1],[0,0],[0,1],[1,0],[1,1]]
public def jet (G:Base→ Space) (w:List (Fin 2)) (a:Fin 4) (p:Base):ℝ:=
  zcw (w.map cvV) (fun q=>G q a) p
public def lowJet (G:Base→ Space) (p:Base):LowJet
  | Sum.inl i=>p i
  | Sum.inr (w,a)=>jet G (lowWord w) a p
lemma zim {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (w:List (Fin 2)) (a:Fin 4):
    ContDiff ℝ ∞ (jet G w a):=by
  have h:=znH isOpen_univ (contDiff_pi.mp hG a).contDiffOn
    (w.map cvV)
  exact contDiffOn_univ.mp h
lemma zep {G:Base→ Space} (hG:ContDiff ℝ ∞ G):ContDiff ℝ ∞ (lowJet G):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>exact (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).contDiff
  | inr i=>exact zim hG (lowWord i.1) i.2
end JP
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zbT
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def zit (f:ℝ→ E) (x:ℝ):E:= ∫ t in 0..x,f t
lemma zBb {f:ℝ→ E} (hf:Continuous f) (x:ℝ):
    HasDerivAt (zit f) (f x) x:=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
lemma ZdR {f:ℝ→ E} (hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (zit f):=by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x=>(zBb hf.continuous x).differentiableAt,?_⟩
  have he:deriv (zit f)=f:=by
    funext x
    exact (zBb hf.continuous x).deriv
  rwa [he]
end zbT
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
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
public def zam (O:Set LowJet):Expression→ Prop
  | .coeff c=>ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)
  | .atom _ _ e=>e.zam O
  | .add e f=>e.zam O∧f.zam O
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
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
open WE
lemma zkN {O:Set LowJet} {U:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    {e:Expression} (he:e.zam O) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>e.eval G (p,t)) U:=
  (zmJ hG hQ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp=>⟨hp,Set.mem_univ t⟩)
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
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
end zbi
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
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
end zbi
end JP
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zIE {f:Base→ PT 3}
    (a v:Base):
    zci f a (a+v)=
      f a+fderiv ℝ f a v+(1/2:ℝ) • fderiv ℝ (fderiv ℝ f) a v v:=by
  have hfirst:fderiv ℝ (zib f a)=fun y=>fderiv ℝ f (y+a):=by
    funext y
    exact fderiv_comp_add_right a
  unfold zci zgc zvg
  rw [hfirst,fderiv_comp_add_right]
  simp only [zib,zero_add,add_sub_cancel_left]
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
lemma ZuR (K:(Base × Base)→L[ℝ] PT 3)
    (hK:Function.Surjective K):
    ∃ ℓ:(Base × Base)→L[ℝ] ℝ,Function.Bijective (K.prod ℓ):=by
  have hdim:Module.finrank ℝ K.ker=1:=by
    have h:=K.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hK,finrank_top] at h
    have hE:Module.finrank ℝ (Base × Base)=4:=by simp [Base]
    have hF:Module.finrank ℝ (PT 3)=3:=by simp [PT]
    rw [hE,hF] at h
    omega
  let e:K.ker ≃L[ℝ] ℝ:=ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨P,hP⟩:=K.ker.exists_isCompl
  let π:(Base × Base)→L[ℝ] K.ker:=(K.ker.projectionOnto P hP).toContinuousLinearMap
  let ℓ:(Base × Base)→L[ℝ] ℝ:=e.toContinuousLinearMap.comp π
  have hzero (x:Base × Base) (hx:K x=0) (hℓ:ℓ x=0):x=0:=by
    have hmem:x∈ K.ker:=hx
    have hπ:π x=⟨x,hmem⟩:=by
      exact Submodule.projectionOnto_apply_of_mem_left hP hmem
    have he:e (⟨x,hmem⟩:K.ker)=e 0:=by
      simpa only [ℓ,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hπ,map_zero] using hℓ
    exact congrArg Subtype.val (e.injective he)
  have hi:Function.Injective (K.prod ℓ):=by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
  refine ⟨ℓ,hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(K.prod ℓ).toLinearMap) _).mp hi
  simp [Base,PT]
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zKC {f:Base × Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (p:Base × Base)
    (hsurj:Function.Surjective (fderiv ℝ f p)):
    ∃ e:OpenPartialHomeomorph (Base × Base) (PT 3 × ℝ),p∈ e.source∧
      (∀ x,(e x).1=f x)∧ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=by
  obtain ⟨ℓ,hℓ⟩:=ZuR (fderiv ℝ f p) hsurj
  let L:=ContinuousLinearEquiv.ofBijective ((fderiv ℝ f p).prod ℓ)
    (LinearMap.ker_eq_bot.mpr hℓ.1) (LinearMap.range_eq_top.mpr hℓ.2)
  let g:Base × Base→ PT 3 × ℝ:=fun x=>(f x,ℓ x)
  have hg:ContDiff ℝ ∞ g:=hf.prodMk ℓ.contDiff
  have hd:HasFDerivAt g L.toContinuousLinearMap p:=
    (hf.differentiable (by simp) p).hasFDerivAt.prodMk ℓ.hasFDerivAt
  let e₀:=hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  let W:Set (Base × Base):={x | IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g x))}
  have hcont:Continuous (fun x=>L.symm.toContinuousLinearMap.comp (fderiv ℝ g x)):=
    continuous_const.clm_comp (hg.continuous_fderiv (by simp))
  have hW:IsOpen W:=Units.isOpen.preimage hcont
  have hpW:p∈ W:=by
    change IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g p))
    rw [hd.fderiv]
    have heq:L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=
        ContinuousLinearMap.id ℝ (Base × Base):=by
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply v
    rw [heq]
    exact isUnit_one
  let e:=e₀.restrOpen W hW
  have he:(e:Base × Base→ PT 3 × ℝ)=g:=rfl
  refine ⟨e,⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),hpW⟩,
    (fun _=>rfl),?_,?_⟩
  · simpa only [he] using hg
  · intro y hy
    have hunit:IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g (e.symm y))):=
      (e.map_target hy).2
    obtain ⟨u,hu⟩:=hunit
    let D:=(ContinuousLinearEquiv.ofUnit u).trans L
    have heq:D.toContinuousLinearMap=fderiv ℝ g (e.symm y):=by
      apply ContinuousLinearMap.ext
      intro v
      change L ((u:(Base × Base)→L[ℝ] (Base × Base)) v)=_
      rw [hu]
      exact L.apply_symm_apply _
    have hdy:HasFDerivAt e D.toContinuousLinearMap (e.symm y):=by
      rw [he,heq]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hg.contDiffAt)).contDiffWithinAt
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
lemma zDH (b:Bool) (t:ℝ) (x:Base):
    zrO b t x=x 0 • zdp b + x 1 • zbb b t:=rfl
lemma zzp (b:Bool) (t:ℝ) (x:Base):
    zpt b t (zrO b t x)=x 0∧
      zml b (zrO b t x)=x 1:=by
  cases b <;> simp [zDH,zpt,
    zml,zdp,zbb] <;> ring
lemma zUZ (b:Bool) (t:ℝ):
    Function.Bijective (zrO b t):=by
  constructor
  · intro x y h
    have h0:=congrArg (zpt b t) h
    have h1:=congrArg (zml b) h
    rw [(zzp b t x).1,
      (zzp b t y).1] at h0
    rw [(zzp b t x).2,
      (zzp b t y).2] at h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro x
    refine ⟨![zpt b t x,zml b x],?_⟩
    simpa only [zDH,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (zG6 b t x).symm
public def zUY (b:Bool) (t:ℝ):Base ≃L[ℝ] Base:=
  ContinuousLinearEquiv.ofBijective (zrO b t)
    (LinearMap.ker_eq_bot.mpr (zUZ b t).1)
    (LinearMap.range_eq_top.mpr (zUZ b t).2)
public def zwm (b:Bool) (t:ℝ):
    (Base × ℝ)→L[ℝ] (Base × ℝ):=
  (((ContinuousLinearMap.proj (0:Fin 2)).comp (ContinuousLinearMap.fst ℝ Base ℝ)).smulRight
      (zdp b) +
    ((1/2:ℝ) • ((ContinuousLinearMap.proj (1:Fin 2)).comp
      (ContinuousLinearMap.fst ℝ Base ℝ))).smulRight (zbb b t)).prod
    (ContinuousLinearMap.snd ℝ Base ℝ)
lemma zDG (b:Bool) (t:ℝ) (z:Base × ℝ):
    zwm b t z=
      (z.1 0 • zdp b + (z.1 1/2) • zbb b t,z.2):=by
  change (z.1 0 • zdp b + ((1/2:ℝ)*z.1 1) • zbb b t,z.2)=_
  congr 2
  congr 1
  ring
lemma zUX (b:Bool) (t:ℝ):
    Function.Bijective (zwm b t):=by
  have hcoord (z:Base × ℝ):
      zpt b t (zwm b t z).1=z.1 0∧
      zml b (zwm b t z).1=z.1 1/2:=by
    have h:=zzp b t (![z.1 0,z.1 1/2]:Base)
    simpa only [zDG,zDH,
      Matrix.cons_val_zero,Matrix.cons_val_one] using h
  constructor
  · intro z w h
    have he:=congrArg Prod.fst h
    have h0:=congrArg (zpt b t) he
    have h1:=congrArg (zml b) he
    rw [(hcoord z).1,(hcoord w).1] at h0
    rw [(hcoord z).2,(hcoord w).2] at h1
    apply Prod.ext
    · ext i
      fin_cases i
      · exact h0
      · change z.1 1=w.1 1
        linarith
    · simpa only [zDG] using congrArg Prod.snd h
  · intro z
    refine ⟨(![zpt b t z.1,2*zml b z.1],z.2),?_⟩
    rw [zDG]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_div_cancel_left₀ _ (by norm_num:(2:ℝ)≠ 0)]
    apply Prod.ext
    · convert (zG6 b t z.1).symm using 1
    · rfl
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
lemma ZAV {h:ℝ→ ℝ} (hh:ContDiff ℝ ∞ h)
    (a:ℝ) (ha:0 < deriv h a):
    ∃ (g:ℝ→ ℝ) (K:Set ℝ),ContDiff ℝ ∞ g∧StrictMono g∧
      g=ᶠ[𝓝 a] h∧(∀ x,0 < deriv g x)∧IsCompact K∧
      ∀ x ∉ K,deriv g x=1:=by
  have hd:ContDiff ℝ ∞ (deriv h):=(contDiff_infty_iff_deriv.mp hh).2
  let U:={x | 0 < deriv h x}
  have hU:IsOpen U:=isOpen_lt continuous_const hd.continuous
  obtain ⟨W,hW,haW,hWU,φ,χ,hφ,hχ,hφc,hχc,hφr,hχr,hχs,hφs,hφone,hχone⟩:=
    zax.zE3 (isCompact_singleton (x:=a)) hU
      (singleton_subset_iff.mpr ha)
  let v:ℝ→ ℝ:=fun x=>φ x * deriv h x + (1-φ x)
  have hv:ContDiff ℝ ∞ v:=(hφ.mul hd).add (contDiff_const.sub hφ)
  have hvpos: ∀ x,0 < v x:=by
    intro x
    by_cases hx:x∈ U
    · have hdpos:0 < deriv h x:=hx
      have hφnonneg:=(hφr x).1
      have hφle:=(hφr x).2
      by_cases hzero:φ x=0
      · simp [v,hzero]
      · have hφpos:0 < φ x:=lt_of_le_of_ne hφnonneg (Ne.symm hzero)
        have hmul:=mul_pos hφpos hdpos
        dsimp [v]
        linarith
    · have hz:φ x=0:=image_eq_zero_of_notMem_tsupport (fun hin=>hx (hφs hin))
      simp [v,hz]
  let g:ℝ→ ℝ:=fun x=>h a +
    zbT.zit v x - zbT.zit v a
  have hg:ContDiff ℝ ∞ g:=
    (contDiff_const.add (zbT.ZdR hv)).sub contDiff_const
  have hgder: ∀ x,deriv g x=v x:=by
    intro x
    exact (((zbT.zBb hv.continuous x).const_add (h a)).sub_const _).deriv
  have hag:g a=h a:=by dsimp [g]; ring
  obtain ⟨r,hr,hrW⟩:=Metric.isOpen_iff.mp hW a (haW (by simp))
  have heq:EqOn g h (Metric.ball a r):=by
    apply isOpen_ball.eqOn_of_deriv_eq (convex_ball a r).isPreconnected
      (hg.differentiable (by simp)).differentiableOn (hh.differentiable (by simp)).differentiableOn
    · intro x hx
      rw [hgder]
      dsimp [v]
      rw [hφone x (hrW hx)]
      ring
    · exact Metric.mem_ball_self hr
    · exact hag
  refine ⟨g,tsupport φ,hg,strictMono_of_deriv_pos (fun x=>(hgder x) ▸ hvpos x),
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
    fun x=>(hgder x) ▸ hvpos x,hφc,?_⟩
  intro x hx
  rw [hgder]
  have hz:=image_eq_zero_of_notMem_tsupport hx
  simp [v,hz]
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
lemma Zj6 {g:ℝ→ ℝ} (hg:ContDiff ℝ ∞ g)
    {K:Set ℝ} (hK:IsCompact K) (hd: ∀ x ∉ K,deriv g x=1):
    ∃ R cPos cNeg:ℝ,(∀ x,R < x→ g x=x+cPos)∧
      ∀ x,x < -R→ g x=x+cNeg:=by
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn (continuous_id:Continuous (id:ℝ→ ℝ)).continuousOn
  let R:= |C|+1
  have hout: ∀ x,R < |x| → x ∉ K:=by
    intro x hx hin
    have hb:=hC x hin
    change ‖x‖ ≤ C at hb
    rw [Real.norm_eq_abs] at hb
    have hc:=le_abs_self C
    dsimp [R] at hx
    linarith
  have hplus:EqOn g (fun x=>x+(g (R+1)-(R+1))) (Ioi R):=by
    apply isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi R).isPreconnected
      (hg.differentiable (by simp)).differentiableOn
      (differentiable_id.add_const _).differentiableOn
    · intro x hx
      rw [hd x (hout x (lt_of_lt_of_le hx (le_abs_self x)))]
      simp
    · change R < R+1
      linarith
    · dsimp only [id]
      ring
  have hminus:EqOn g (fun x=>x+(g (-R-1)-(-R-1))) (Iio (-R)):=by
    apply isOpen_Iio.eqOn_of_deriv_eq (convex_Iio (-R)).isPreconnected
      (hg.differentiable (by simp)).differentiableOn
      (differentiable_id.add_const _).differentiableOn
    · intro x hx
      have hxr:x < -R:=hx
      have habs:R < |x| :=by linarith [neg_le_abs x]
      rw [hd x (hout x habs)]
      simp
    · change -R-1 < -R
      linarith
    · dsimp only [id]
      ring
  exact ⟨R,g (R+1)-(R+1),g (-R-1)-(-R-1),fun x hx=>hplus hx,fun x hx=>hminus hx⟩
lemma ZTQ {g:ℝ→ ℝ} (hg:ContDiff ℝ ∞ g)
    {K:Set ℝ} (hK:IsCompact K) (hd: ∀ x ∉ K,deriv g x=1):
    Function.Surjective g:=by
  obtain ⟨R,cPos,cNeg,hplus,hminus⟩:=Zj6 hg hK hd
  have htop:Tendsto g atTop atTop:=by
    apply (tendsto_atTop_add_const_right atTop cPos tendsto_id).congr'
    filter_upwards [eventually_gt_atTop R] with x hx
    exact (hplus x hx).symm
  have hbot:Tendsto g atBot atBot:=by
    apply (tendsto_atBot_add_const_right atBot cNeg tendsto_id).congr'
    filter_upwards [eventually_lt_atBot (-R)] with x hx
    exact (hminus x hx).symm
  exact hg.continuous.surjective htop hbot
lemma zzS {h:ℝ→ ℝ} (hh:ContDiff ℝ ∞ h)
    (a:ℝ) (ha:0 < deriv h a):
    ∃ e:ℝ ≃ₜ ℝ,ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
      StrictMono e∧e=ᶠ[𝓝 a] h:=by
  obtain ⟨g,K,hg,hmono,he,hpos,hK,hd⟩:=ZAV hh a ha
  have hsurj:=ZTQ hg hK hd
  let e:=(hmono.orderIsoOfSurjective g hsurj).toHomeomorph
  have heq:(e:ℝ→ ℝ)=g:=rfl
  refine ⟨e,by simpa only [heq] using hg,?_,by simpa only [heq] using hmono,by simpa only [heq] using he⟩
  apply e.contDiff_symm_deriv (f':=deriv g)
  · intro x
    exact ne_of_gt (hpos x)
  · intro x
    change HasDerivAt g (deriv g x) x
    exact (hg.differentiable (by simp) x).hasDerivAt
  · simpa only [heq] using hg
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
lemma zZN {h:ℝ→ ℝ} {U:Set ℝ}
    (hU:IsOpen U) (hh:ContDiffOn ℝ ∞ h U) {a:ℝ}
    (haU:a∈ U) (ha:0 < deriv h a):
    ∃ e:ℝ ≃ₜ ℝ,ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
      StrictMono e∧e=ᶠ[𝓝 a] h:=by
  obtain ⟨W,hW,haW,hWU,H,hH,heq⟩:=zax.zfT
    (isCompact_singleton (x:=a)) hU (singleton_subset_iff.mpr haU) hh
  have he:H=ᶠ[𝓝 a] h:=heq.eventuallyEq_of_mem (hW.mem_nhds (haW (by simp)))
  have hd:0 < deriv H a:=by rw [he.deriv_eq]; exact ha
  obtain ⟨e,hes,hei,hem,hee⟩:=zzS hH a hd
  exact ⟨e,hes,hei,hem,hee.trans he⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*}
public def ze6 (a:ℝ) (γ δ:ℝ→ M) (t:ℝ):M:=if t≤ a then γ t else δ t
lemma zz6 (a:ℝ) (γ δ:ℝ→ M) {t:ℝ} (ht:t < a):
    ze6 a γ δ=ᶠ[𝓝 t] γ:=by
  filter_upwards [eventually_lt_nhds ht] with s hs
  simp only [ze6,if_pos hs.le]
lemma zwP (a:ℝ) (γ δ:ℝ→ M) {t:ℝ} (ht:a < t):
    ze6 a γ δ=ᶠ[𝓝 t] δ:=by
  filter_upwards [eventually_gt_nhds ht] with s hs
  simp only [ze6,if_neg (not_le.mpr hs)]
lemma zZk (a:ℝ) {γ δ:ℝ→ M} (he:γ=ᶠ[𝓝 a] δ):
    ze6 a γ δ=ᶠ[𝓝 a] γ:=by
  filter_upwards [he] with s hs
  dsimp only [ze6]
  split_ifs
  · rfl
  · exact hs.symm
section Smooth
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
lemma zZm (a:ℝ) {γ δ:ℝ→ M} {U:Set ℝ}
    (hγ: ∀ t∈ U,t≤ a→ ContMDiffAt 𝓘(ℝ) I ∞ γ t)
    (hδ: ∀ t∈ U,a≤ t→ ContMDiffAt 𝓘(ℝ) I ∞ δ t)
    (he:γ=ᶠ[𝓝 a] δ):
    ContMDiffOn 𝓘(ℝ) I ∞ (ze6 a γ δ) U:=by
  intro t ht
  rcases lt_trichotomy t a with h | heq | h
  · exact ((hγ t ht h.le).congr_of_eventuallyEq (zz6 a γ δ h)).contMDiffWithinAt
  · subst t
    exact ((hγ a ht le_rfl).congr_of_eventuallyEq (zZk a he)).contMDiffWithinAt
  · exact ((hδ t ht h.le).congr_of_eventuallyEq (zwP a γ δ h)).contMDiffWithinAt
lemma zZl (a:ℝ) {γ δ:ℝ→ M} {U:Set ℝ}
    (hγ: ∀ t∈ U,t≤ a→ Function.Injective (mfderiv 𝓘(ℝ) I γ t))
    (hδ: ∀ t∈ U,a≤ t→ Function.Injective (mfderiv 𝓘(ℝ) I δ t))
    (he:γ=ᶠ[𝓝 a] δ):
    ∀ t∈ U,Function.Injective (mfderiv 𝓘(ℝ) I (ze6 a γ δ) t):=by
  intro t ht
  rcases lt_trichotomy t a with h | heq | h
  · rw [(zz6 a γ δ h).mfderiv_eq]
    exact hγ t ht h.le
  · subst t
    rw [(zZk a he).mfderiv_eq]
    exact hγ a ht le_rfl
  · rw [(zwP a γ δ h).mfderiv_eq]
    exact hδ t ht h.le
end Smooth
lemma ZCN (a:ℝ) (γ δ:ℝ→ M) (U:Set ℝ)
    (hγ:(U ∩ Iic a).InjOn γ) (hδ:(U ∩ Ioi a).InjOn δ)
    (hcross: ∀ s∈ U,s≤ a→ ∀ t∈ U,a < t→ γ s≠ δ t):
    U.InjOn (ze6 a γ δ):=by
  intro s hs t ht he
  by_cases hsa:s≤ a <;> by_cases hta:t≤ a
  · exact hγ ⟨hs,hsa⟩ ⟨ht,hta⟩ (by simpa [ze6,hsa,hta] using he)
  · exact False.elim (hcross s hs hsa t ht (lt_of_not_ge hta) (by simpa [ze6,hsa,hta] using he))
  · exact False.elim (hcross t ht hta s hs (lt_of_not_ge hsa) (by simpa [ze6,hsa,hta] using he.symm))
  · exact hδ ⟨hs,lt_of_not_ge hsa⟩ ⟨ht,lt_of_not_ge hta⟩ (by simpa [ze6,hsa,hta] using he)
end FS
end SR
end
section
open Set
open scoped Topology
namespace SR
namespace FS
variable {N:Type*}
lemma ZCL (γ δ:ℝ→ N) (e:ℝ ≃ₜ ℝ)
    (he:StrictMono e) {l a d:ℝ} (hla:l≤ a) (had:e a < d)
    (hpoint:γ a=δ (e a)):
    ze6 a γ (δ ∘ e) '' Icc l (e.symm d)=
      γ '' Icc l a ∪ δ '' Icc (e a) d:=by
  have haw:a < e.symm d:=by
    apply he.lt_iff_lt.mp
    simpa only [e.apply_symm_apply] using had
  apply Set.Subset.antisymm
  · rintro y ⟨t,ht,rfl⟩
    by_cases hta:t≤ a
    · exact Or.inl ⟨t,⟨ht.1,hta⟩,by simp only [ze6,if_pos hta]⟩
    · refine Or.inr ⟨e t,⟨he.monotone (le_of_not_ge hta),?_⟩,?_⟩
      · simpa only [e.apply_symm_apply] using he.monotone ht.2
      · simp only [ze6,if_neg hta,Function.comp_apply]
  · rintro y (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact ⟨t,⟨ht.1,ht.2.trans haw.le⟩,by simp only [ze6,if_pos ht.2]⟩
    · have hlow:a≤ e.symm t:=by
        apply he.le_iff_le.mp
        simpa only [e.apply_symm_apply] using ht.1
      have hhigh:e.symm t≤ e.symm d:=(he.le_iff_le).mp (by simpa using ht.2)
      refine ⟨e.symm t,⟨hla.trans hlow,hhigh⟩,?_⟩
      by_cases hta:e.symm t≤ a
      · have hta':e.symm t=a:=le_antisymm hta hlow
        have ht':t=e a:=by simpa only [e.apply_symm_apply] using congrArg e hta'
        rw [hta',ht']
        simpa only [ze6,le_refl,ite_true] using hpoint
      · simp only [ze6,if_neg hta,Function.comp_apply,e.apply_symm_apply]
lemma ZCM (γ δ:ℝ→ N) (e:ℝ ≃ₜ ℝ)
    (he:StrictMono e) {l a d:ℝ}
    (hγ:(Icc l a).InjOn γ) (hδ:(Icc (e a) d).InjOn δ)
    (hcross: ∀ s∈ Icc l a,∀ t∈ Ioc (e a) d,γ s≠ δ t):
    (Icc l (e.symm d)).InjOn (ze6 a γ (δ ∘ e)):=by
  apply ZCN
  · intro x hx y hy hxy
    exact hγ ⟨hx.1.1,hx.2⟩ ⟨hy.1.1,hy.2⟩ hxy
  · intro x hx y hy hxy
    apply e.injective
    apply hδ _ _ hxy
    · exact ⟨(he hx.2).le,by simpa only [e.apply_symm_apply] using he.monotone hx.1.2⟩
    · exact ⟨(he hy.2).le,by simpa only [e.apply_symm_apply] using he.monotone hy.1.2⟩
  · intro x hx hxa y hy hay
    exact hcross x ⟨hx.1,hxa⟩ (e y)
      ⟨he hay,by simpa only [e.apply_symm_apply] using he.monotone hy.2⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
  (N:Type*) [TopologicalSpace N] [ChartedSpace H N]
namespace zbF
variable {I N}
lemma ZCK (P Q:zbF I N) (e:ℝ ≃ₜ ℝ)
    (hes:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm) (hem:StrictMono e)
    (hea:e P.finish=Q.start)
    (hmatch:P.curve=ᶠ[𝓝 P.finish] Q.curve ∘ e)
    (hcross: ∀ s∈ Icc P.start P.finish,∀ t∈ Ioc Q.start Q.finish,
      P.curve s≠ Q.curve t):
    ∃ R:zbF I N,
      R.start=P.start∧R.finish=e.symm Q.finish∧
      R.curve=ze6 P.finish P.curve (Q.curve ∘ e)∧
      R.curve '' Icc R.start R.finish=
        P.curve '' Icc P.start P.finish ∪ Q.curve '' Icc Q.start Q.finish:=by
  have haw:P.finish < e.symm Q.finish:=by
    apply hem.lt_iff_lt.mp
    rw [e.apply_symm_apply,hea]
    exact Q.start_lt_finish
  let V:=e ⁻¹' Q.domain
  let U:=(P.domain ∩ Iio P.finish) ∪ (V ∩ Ioi P.finish) ∪ (P.domain ∩ V)
  have hV:IsOpen V:=Q.domain_open.preimage e.continuous
  have hU:IsOpen U:=(P.domain_open.inter isOpen_Iio).union (hV.inter isOpen_Ioi) |>.union (P.domain_open.inter hV)
  have hleft: ∀ t∈ U,t≤ P.finish→ t∈ P.domain:=by
    intro t ht hta
    rcases ht with (ht | ht) | ht
    · exact ht.1
    · exact False.elim (not_lt_of_ge hta ht.2)
    · exact ht.1
  have hright: ∀ t∈ U,P.finish≤ t→ e t∈ Q.domain:=by
    intro t ht hat
    rcases ht with (ht | ht) | ht
    · exact False.elim (not_lt_of_ge hat ht.2)
    · exact ht.1
    · exact ht.2
  have hsub:Icc P.start (e.symm Q.finish) ⊆ U:=by
    intro t ht
    rcases lt_trichotomy t P.finish with h | rfl | h
    · exact Or.inl (Or.inl ⟨P.interval_subset ⟨ht.1,h.le⟩,h⟩)
    · exact Or.inr ⟨P.interval_subset (right_mem_Icc.mpr P.start_lt_finish.le),by
        change e P.finish∈ Q.domain
        rw [hea]
        exact Q.interval_subset (left_mem_Icc.mpr Q.start_lt_finish.le)⟩
    · refine Or.inl (Or.inr ⟨?_,h⟩)
      apply Q.interval_subset
      refine ⟨?_,?_⟩
      · rw [← hea]; exact (hem h).le
      · simpa only [e.apply_symm_apply] using hem.monotone ht.2
  have hdif:e.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ) 𝓘(ℝ):=
    ⟨hes.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn,
      hei.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn⟩
  have hsmooth:ContMDiffOn 𝓘(ℝ) I ∞ (ze6 P.finish P.curve (Q.curve ∘ e)) U:=by
    apply zZm
    · intro t ht hta
      exact P.smooth.contMDiffAt (P.domain_open.mem_nhds (hleft t ht hta))
    · intro t ht hat
      exact (Q.smooth.contMDiffAt (Q.domain_open.mem_nhds (hright t ht hat))).comp t hes.contMDiff.contMDiffAt
    · exact hmatch
  have hregular: ∀ t∈ U,Function.Injective
      (mfderiv 𝓘(ℝ) I (ze6 P.finish P.curve (Q.curve ∘ e)) t):=by
    apply zZl
    · intro t ht hta
      exact P.regular t (hleft t ht hta)
    · intro t ht hat
      rw [mfderiv_comp t
        ((Q.smooth.contMDiffAt (Q.domain_open.mem_nhds (hright t ht hat))).mdifferentiableAt (by simp))
        (hes.contMDiff.mdifferentiable (by simp) t)]
      exact (Q.regular _ (hright t ht hat)).comp (hdif.mfderiv_injective (mem_univ t))
    · exact hmatch
  have hinj:=ZCM P.curve Q.curve e hem P.injective
    (by simpa only [hea] using Q.injective) (by simpa only [hea] using hcross)
  let R:zbF I N:=⟨_,P.start,e.symm Q.finish,
    P.start_lt_finish.trans haw,U,hU,hsub,hsmooth,hregular,hinj⟩
  refine ⟨R,rfl,rfl,rfl,?_⟩
  exact (ZCL P.curve Q.curve e hem P.start_lt_finish.le
    (by rw [hea]; exact Q.start_lt_finish) hmatch.eq_of_nhds).trans (by rw [hea])
lemma join (P Q:zbF I N) {h:ℝ→ ℝ} {V:Set ℝ}
    (hV:IsOpen V) (hh:ContDiffOn ℝ ∞ h V) (haV:P.finish∈ V)
    (hpos:0 < deriv h P.finish) (hea:h P.finish=Q.start)
    (hmatch:P.curve=ᶠ[𝓝 P.finish] Q.curve ∘ h)
    (hcross: ∀ s∈ Icc P.start P.finish,∀ t∈ Ioc Q.start Q.finish,
      P.curve s≠ Q.curve t):
    ∃ (R:zbF I N) (e:ℝ ≃ₜ ℝ),
      ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧StrictMono e∧
      e P.finish=Q.start∧R.start=P.start∧R.finish=e.symm Q.finish∧
      R.curve=ze6 P.finish P.curve (Q.curve ∘ e)∧
      R.curve '' Icc R.start R.finish=
        P.curve '' Icc P.start P.finish ∪ Q.curve '' Icc Q.start Q.finish:=by
  obtain ⟨e,hes,hei,hem,he⟩:=zZN hV hh haV hpos
  have he':e P.finish=Q.start:=he.eq_of_nhds.trans hea
  have hm:P.curve=ᶠ[𝓝 P.finish] Q.curve ∘ e:=by
    filter_upwards [hmatch,he] with t ht ht'
    exact ht.trans (congrArg Q.curve ht'.symm)
  obtain ⟨R,hR⟩:=P.ZCK Q e hes hei hem he' hm hcross
  exact ⟨R,e,hes,hei,hem,he',hR⟩
end zbF
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance:NormedAddCommGroup (Base × ℝ):=inferInstance
local instance:NormedSpace ℝ (Base × ℝ):=inferInstance
public def zrP (β:Base × ℝ) (z:Base × ℝ):Base × ℝ:=
  z + z.2^2 • β
lemma zU0 (β:Base × ℝ):
    ContDiff ℝ ∞ (zrP β):=by
  exact contDiff_id.add ((contDiff_snd.pow 2).smul contDiff_const)
lemma Zs4 (β:Base × ℝ):
    fderiv ℝ (zrP β) 0=ContinuousLinearMap.id ℝ (Base × ℝ):=by
  have h:=(hasFDerivAt_id (0:Base × ℝ)).add
    (((hasFDerivAt_snd (𝕜:=ℝ) (p:=(0:Base × ℝ))).pow 2).smul_const β)
  have he:(id + fun z:Base × ℝ=>z.2^2 • β)=zrP β:=by
    funext z
    rfl
  rw [he] at h
  simpa using h.fderiv
lemma ZMS {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a:Base) (b:Bool) (t:ℝ)
    (hz:zbn f b (a,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn f b) (a,t))):
    ∃ (R:(Base × ℝ) ≃L[ℝ] PT 3) (β:Base × ℝ),
      ∀ x,zci f a (a+zUY b t x)=
        f a + R (zrP β (zcW x)):=by
  let H:=fderiv ℝ (zbn f b) (a,t)
  let R:(Base × ℝ) ≃L[ℝ] PT 3:=
    ContinuousLinearEquiv.ofBijective (H.comp (zwm b t))
      (LinearMap.ker_eq_bot.mpr (hreg.comp (zUX b t)).1)
      (LinearMap.range_eq_top.mpr (hreg.comp (zUX b t)).2)
  let v:=zdp b
  let k:=zbb b t
  let B:=fderiv ℝ (fderiv ℝ f) a
  let β:=R.symm ((1/2:ℝ) • B v v)
  have hsym:B k v=B v k:=hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤ ⊤)) k v
  have hker:fderiv ℝ f a k=0:=hz
  refine ⟨R,β,?_⟩
  intro x
  have hR:R (zcW x)=
      x 0 • fderiv ℝ f a v + (x 0*x 1) • B v k + ((x 1)^2/2) • B k k:=by
    change H (zwm b t (zcW x))=_
    rw [zDG]
    simp only [zcW,Matrix.cons_val_zero,Matrix.cons_val_one]
    dsimp only [H]
    rw [(zqX hf b (a,t)).fderiv]
    change fderiv ℝ f a (x 0 • v) + B ((x 0*x 1) • v + ((x 1)^2/2) • k) k=_
    simp only [map_smul,map_add,add_apply,smul_apply]
    abel
  have hβ:R β=(1/2:ℝ) • B v v:=R.apply_symm_apply _
  rw [zIE]
  change f a + fderiv ℝ f a (zrO b t x) +
      (1/2:ℝ) • B (zrO b t x) (zrO b t x)=_
  rw [zDH]
  change f a + fderiv ℝ f a (x 0 • v+x 1 • k) +
      (1/2:ℝ) • B (x 0 • v+x 1 • k) (x 0 • v+x 1 • k)=_
  simp only [map_add,map_smul,smul_apply,add_apply,hker,smul_zero,add_zero,hsym]
  rw [zrP,map_add,map_smul,hR,hβ]
  simp only [zcW]
  module
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance:NormedAddCommGroup Base:=inferInstance
local instance:NormedSpace ℝ Base:=inferInstance
local instance:NormedAddCommGroup (Base × ℝ):=inferInstance
local instance:NormedSpace ℝ (Base × ℝ):=inferInstance
lemma ZSG {x y:Base} (hne:x≠ y):
    zcW x=zcW y↔
      x 0=0∧y 0=0∧x 1= -y 1∧x 1≠ 0:=by
  constructor
  · intro he
    have h0:x 0=y 0:=congrArg Prod.snd he
    have h1:x 0*x 1=y 0*y 1:=congrFun (congrArg Prod.fst he) 0
    have h2:(x 1)^2=(y 1)^2:=congrFun (congrArg Prod.fst he) 1
    have hxy1:x 1≠ y 1:=by
      intro h
      apply hne
      ext i
      fin_cases i
      · exact h0
      · exact h
    have hx0:x 0=0:=by
      by_contra h
      apply hxy1
      rw [← h0] at h1
      exact mul_left_cancel₀ h h1
    have hneg:x 1= -y 1:=(sq_eq_sq_iff_eq_or_eq_neg.mp h2).resolve_left hxy1
    refine ⟨hx0,h0 ▸ hx0,hneg,?_⟩
    intro hx1
    apply hxy1
    linarith
  · rintro ⟨hx,hy,hneg,_⟩
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [zcW,hx,hy,hneg]
    · exact hx.trans hy.symm
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance XtX:NormedAddCommGroup (Base × ℝ):=inferInstance
local instance XtY:NormedSpace ℝ (Base × ℝ):=inferInstance
lemma ZMU {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a:Base) (b:Bool) (t:ℝ)
    (hz:zbn f b (a,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn f b) (a,t))):
    ∃ (S:Base ≃L[ℝ] Base) (e:OpenPartialHomeomorph (Base × ℝ) (PT 3)),
      0∈ e.source∧e 0=f a∧ContDiff ℝ ∞ e∧
      ContDiffOn ℝ ∞ e.symm e.target∧
      ∀ x,zci f a (a+S x)=e (zcW x):=by
  obtain ⟨R,β,hfactor⟩:=ZMS hf a b t hz hreg
  let g:Base × ℝ→ PT 3:=fun z=>f a + R (zrP β z)
  have hg:ContDiff ℝ ∞ g:=contDiff_const.add (R.contDiff.comp (zU0 β))
  have hd:HasFDerivAt g R.toContinuousLinearMap 0:=by
    have hs:=((zU0 β).differentiable (by simp) 0).hasFDerivAt
    rw [Zs4] at hs
    exact ((R.hasFDerivAt.comp 0 hs).const_add (f a)).congr_fderiv (ContinuousLinearMap.ext fun _=>rfl)
  let e₀:=hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  let W:Set (Base × ℝ):={z | IsUnit (R.symm.toContinuousLinearMap.comp (fderiv ℝ g z))}
  have hcont:Continuous (fun z=>R.symm.toContinuousLinearMap.comp (fderiv ℝ g z)):=
    continuous_const.clm_comp (hg.continuous_fderiv (by simp))
  have hW:IsOpen W:=Units.isOpen.preimage hcont
  have h0W:(0:Base × ℝ)∈ W:=by
    change IsUnit (R.symm.toContinuousLinearMap.comp (fderiv ℝ g 0))
    rw [hd.fderiv]
    have heq:R.symm.toContinuousLinearMap.comp R.toContinuousLinearMap=
        ContinuousLinearMap.id ℝ (Base × ℝ):=by
      apply ContinuousLinearMap.ext
      intro z
      exact R.symm_apply_apply z
    rw [heq]
    exact isUnit_one
  let e:=e₀.restrOpen W hW
  have he:(e:Base × ℝ→ PT 3)=g:=rfl
  refine ⟨zUY b t,e,
    ⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),h0W⟩,?_,?_,?_,?_⟩
  · change f a+R (zrP β 0)=f a
    simp [zrP]
  · simpa only [he] using hg
  · intro y hy
    obtain ⟨u,hu⟩:=(e.map_target hy).2
    let D:=(ContinuousLinearEquiv.ofUnit u).trans R
    have hD:D.toContinuousLinearMap=fderiv ℝ g (e.symm y):=by
      apply ContinuousLinearMap.ext
      intro z
      change R ((u:(Base × ℝ)→L[ℝ] (Base × ℝ)) z)=_
      rw [hu]
      exact R.apply_symm_apply _
    have hdy:HasFDerivAt e D.toContinuousLinearMap (e.symm y):=by
      rw [he,hD]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hg.contDiffAt)).contDiffWithinAt
  · exact hfactor
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zhd (F:M→ PT 3) (p q:M)
    (hp:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∃ (c:OpenPartialHomeomorph M Base)
      (e:OpenPartialHomeomorph (Base × ℝ) (PT 3)),
      p∈ c.source∧c p=0∧0∈ e.source∧e 0=F p∧
      ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source∧
      ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target∧
      ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target∧
      (∀ x∈ c.source,zcW (c x)∈ e.source∧F x=e (zcW (c x))):=by
  let a:=chart q p
  obtain ⟨S,e,h0e,he0,heS,heI,hfactor⟩:=ZMU hφ a b t hz hreg
  let h:Base ≃ₜ Base:=(Homeomorph.addRight (-a)).trans S.symm.toHomeomorph
  let c₀:=(chart q).transHomeomorph h
  have hc₀:(c₀:M→ Base)=fun x=>S.symm (chart q x-a):=rfl
  have hc₀i:(c₀.symm:Base→ M)=fun x=>(chart q).symm (S x+a):=by
    funext x
    change (chart q).symm (S x - -a)=_
    rw [sub_neg_eq_add]
  have hpc:p∈ c₀.source:=hp
  have hcp:c₀ p=0:=by rw [hc₀]; simp [a]
  have hcS:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c₀ c₀.source:=by
    rw [hc₀]
    exact S.symm.contDiff.contMDiff.comp_contMDiffOn ((chart_smooth q).sub contMDiffOn_const)
  have hcI:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c₀.symm c₀.target:=by
    rw [hc₀i]
    apply (zd1 q).comp
      (S.contDiff.contMDiff.add contMDiff_const).contMDiffOn
    intro x hx
    change S x - -a∈ (chart q).target at hx
    change S x+a∈ (chart q).target
    simpa only [sub_neg_eq_add] using hx
  have hpval:F p=φ a:=by
    have hh:=he.eq_of_nhds
    change F p=zci φ a a at hh
    have ha:=zIE (f:=φ) a 0
    have ha':zci φ a a=φ a:=by
      simpa only [add_zero,map_zero,smul_zero] using ha
    exact hh.trans ha'
  obtain ⟨U,hEq,hU,hpU⟩:=eventually_nhds_iff.mp he
  let W:=U ∩ (c₀.source ∩ c₀ ⁻¹' (zcW ⁻¹' e.source))
  have hW:IsOpen W:=hU.inter (c₀.isOpen_inter_preimage
    (e.open_source.preimage zve.continuous))
  have hstd:zcW (0:Base)=0:=by
    apply Prod.ext
    · ext i
      fin_cases i <;> norm_num [zcW]
    · rfl
  have hpW:p∈ W:=⟨hpU,hpc,by simpa only [mem_preimage,hcp,hstd] using h0e⟩
  let c:=c₀.restrOpen W hW
  refine ⟨c,e,⟨hpc,hpW⟩,hcp,h0e,he0.trans hpval.symm,
    hcS.mono (fun _ hx=>hx.1),?_,heS,heI,?_⟩
  · exact hcI.mono (fun x hx=>hx.1)
  · intro x hx
    refine ⟨hx.2.2.2,?_⟩
    have hEqx:=hEq x hx.2.1
    change F x=zci φ a (chart q x) at hEqx
    rw [hEqx]
    have hfac:=hfactor (c₀ x)
    have hcoord:a+S (c₀ x)=chart q x:=by
      rw [hc₀,S.apply_symm_apply]
      abel
    rw [hcoord] at hfac
    exact hfac
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
namespace zc2
lemma ZuS (c:zc2 f p) {x y:M}
    (hx:x∈ c.source.source) (hy:y∈ c.source.source)
    (hne:x≠ y) (heq:f x=f y):
    c.source x 0=0∧c.source y 0=0∧
      c.source x 1= -c.source y 1∧c.source x 1≠ 0:=by
  have hcne:c.source x≠ c.source y:=fun h=>hne (c.source.injOn hx hy h)
  apply (ZSG hcne).mp
  apply c.target.injOn (c.model_mem x hx) (c.model_mem y hy)
  rw [← c.model_eq x hx,← c.model_eq y hy]
  exact heq
end zc2
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zUV:Function.Injective zaJ:=by
  intro x y he
  simpa only [zdN,Matrix.cons_val_one,Matrix.cons_val_zero] using congrFun he 1
lemma zUW (t:ℝ):
    Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) zaJ t):=by
  have hd:HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ,Base) zaJ t zaJ:=
    zaJ.hasFDerivAt.hasMFDerivAt
  exact hd.mfderiv.symm ▸ zUV
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
namespace zc2
lemma zRA (c:zc2 f p):
    ∃ U:Set ℝ,IsOpen U∧0∈ U∧
      ContMDiffOn 𝓘(ℝ) pM ∞ c.zd9 U∧
      (∀ t∈ U,Function.Injective (mfderiv 𝓘(ℝ) pM c.zd9 t))∧
      c.zd9 0=p∧
      (∀ t∈ U,c.zd9 t∈ c.source.source∧c.source (c.zd9 t)= ![0,t]):=by
  let U:=zaJ ⁻¹' c.source.target
  have hU:IsOpen U:=c.source.open_target.preimage zaJ.continuous
  have h0:(0:ℝ)∈ U:=by
    change zaJ 0∈ c.source.target
    rw [map_zero,← c.source_center]
    exact c.source.map_source c.source_mem
  have hk:ContMDiff 𝓘(ℝ) 𝓘(ℝ,Base) ∞ zaJ:=zaJ.contDiff.contMDiff
  have hs:ContMDiffOn 𝓘(ℝ) pM ∞ c.zd9 U:=
    c.source_inverse_smooth.comp hk.contMDiffOn (fun _ ht=>ht)
  have hdif:c.source.symm.MDifferentiable 𝓘(ℝ,Base) pM:=
    ⟨c.source_inverse_smooth.mdifferentiableOn (by simp),c.source_smooth.mdifferentiableOn (by simp)⟩
  refine ⟨U,hU,h0,hs,?_,?_,?_⟩
  · intro t ht
    change Function.Injective (mfderiv 𝓘(ℝ) pM (c.source.symm ∘ zaJ) t)
    rw [mfderiv_comp t
      ((c.source_inverse_smooth.contMDiffAt (c.source.open_target.mem_nhds ht)).mdifferentiableAt (by simp))
      (hk.mdifferentiable (by simp) t)]
    exact (hdif.mfderiv_injective ht).comp (zUW t)
  · change c.source.symm (zaJ 0)=p
    rw [map_zero,← c.source_center,c.source.left_inv c.source_mem]
  · intro t ht
    exact ⟨c.source.map_target ht,(c.source.right_inv ht).trans (zdN t)⟩
end zc2
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
lemma ZFD {h:ℝ→ ℝ} (hh:ContDiff ℝ ∞ h)
    (a:ℝ) (ha:deriv h a≠ 0):
    ∃ e:ℝ ≃ₜ ℝ,ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
      (StrictMono e ∨ StrictAnti e)∧e=ᶠ[𝓝 a] h:=by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hn:ContDiff ℝ ∞ (fun x=> -h x):=hh.neg
    have hd:0 < deriv (fun x=> -h x) a:=by
      rw [show (fun x=> -h x)= -h from rfl,deriv.neg]
      exact neg_pos.mpr hneg
    obtain ⟨e,hes,hei,hem,he⟩:=zzS hn a hd
    let E:=e.trans (Homeomorph.neg ℝ)
    have hEs:ContDiff ℝ ∞ E:=contDiff_neg.comp hes
    have hEi:ContDiff ℝ ∞ E.symm:=hei.comp contDiff_neg
    have hEm:StrictAnti E:=by
      intro x y hxy
      exact neg_lt_neg (hem hxy)
    refine ⟨E,hEs,hEi,Or.inr hEm,?_⟩
    filter_upwards [he] with x hx
    change -e x=h x
    rw [hx,neg_neg]
  · obtain ⟨e,hes,hei,hem,he⟩:=zzS hh a hpos
    exact ⟨e,hes,hei,Or.inl hem,he⟩
lemma ZaH {h:ℝ→ ℝ} {U:Set ℝ}
    (hU:IsOpen U) (hh:ContDiffOn ℝ ∞ h U) {a:ℝ}
    (haU:a∈ U) (ha:deriv h a≠ 0):
    ∃ e:ℝ ≃ₜ ℝ,ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
      (StrictMono e ∨ StrictAnti e)∧e=ᶠ[𝓝 a] h:=by
  obtain ⟨W,hW,haW,_,H,hH,hEH⟩:=zax.zfT
    (isCompact_singleton (x:=a)) hU (singleton_subset_iff.mpr haU) hh
  have he:H=ᶠ[𝓝 a] h:=hEH.eventuallyEq_of_mem (hW.mem_nhds (haW (by simp)))
  have hd:deriv H a≠ 0:=by rw [he.deriv_eq]; exact ha
  obtain ⟨e,hes,hei,hem,hee⟩:=ZFD hH a hd
  exact ⟨e,hes,hei,hem,hee.trans he⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
  {N:Type*} [TopologicalSpace N] [ChartedSpace H N]
namespace zbF
lemma ZOL (P:zbF I N) {γ:ℝ→ N} {U:Set ℝ}
    (hU:IsOpen U) (hsU:P.start∈ U)
    (hsmooth:ContMDiffOn 𝓘(ℝ) I ∞ γ U)
    (hregular: ∀ t∈ U,Function.Injective (mfderiv 𝓘(ℝ) I γ t))
    (hEq:EqOn γ P.curve (U ∩ Icc P.start P.finish)):
    ∃ R:zbF I N,R.start=P.start∧R.finish=P.finish∧
      EqOn R.curve P.curve (Icc P.start P.finish)∧
      R.curve=ᶠ[𝓝 P.start] γ∧R.curve=ᶠ[𝓝 P.finish] P.curve:=by
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU P.start hsU
  let d:=min (r/2) ((P.finish-P.start)/2)
  have hd:0 < d:=lt_min (half_pos hr) (half_pos (sub_pos.mpr P.start_lt_finish))
  let b:=P.start+d
  have hsb:P.start < b:=by dsimp [b]; linarith
  have hbf:b < P.finish:=by
    have h:=min_le_right (r/2) ((P.finish-P.start)/2)
    dsimp [b,d]; linarith
  have hbr:b-P.start < r:=by
    have h:=min_le_left (r/2) ((P.finish-P.start)/2)
    dsimp [b,d]; linarith
  have hBU:Icc P.start b ⊆ U:=by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hbU:=hBU (right_mem_Icc.mpr hsb.le)
  have hmatch:γ=ᶠ[𝓝 b] P.curve:=by
    filter_upwards [hU.mem_nhds hbU,Ioo_mem_nhds hsb hbf] with t htU ht
    exact hEq ⟨htU,ht.1.le,ht.2.le⟩
  let W:=(U ∩ Iio b) ∪ (P.domain ∩ Ioi b) ∪ (U ∩ P.domain)
  have hW:IsOpen W:=((hU.inter isOpen_Iio).union
    (P.domain_open.inter isOpen_Ioi)).union (hU.inter P.domain_open)
  have hleft: ∀ t∈ W,t≤ b→ t∈ U:=by
    intro t ht htb
    rcases ht with (ht | ht) | ht
    · exact ht.1
    · exact False.elim (not_lt_of_ge htb ht.2)
    · exact ht.1
  have hright: ∀ t∈ W,b≤ t→ t∈ P.domain:=by
    intro t ht hbt
    rcases ht with (ht | ht) | ht
    · exact False.elim (not_lt_of_ge hbt ht.2)
    · exact ht.1
    · exact ht.2
  have hsub:Icc P.start P.finish ⊆ W:=by
    intro t ht
    rcases lt_trichotomy t b with h | rfl | h
    · exact Or.inl (Or.inl ⟨hBU ⟨ht.1,h.le⟩,h⟩)
    · exact Or.inr ⟨hbU,P.interval_subset ⟨hsb.le,hbf.le⟩⟩
    · exact Or.inl (Or.inr ⟨P.interval_subset ht,h⟩)
  have hs:ContMDiffOn 𝓘(ℝ) I ∞ (ze6 b γ P.curve) W:=by
    apply zZm
    · intro t ht htb
      exact hsmooth.contMDiffAt (hU.mem_nhds (hleft t ht htb))
    · intro t ht hbt
      exact P.smooth.contMDiffAt (P.domain_open.mem_nhds (hright t ht hbt))
    · exact hmatch
  have hr': ∀ t∈ W,Function.Injective (mfderiv 𝓘(ℝ) I (ze6 b γ P.curve) t):=by
    apply zZl
    · intro t ht htb
      exact hregular t (hleft t ht htb)
    · intro t ht hbt
      exact P.regular t (hright t ht hbt)
    · exact hmatch
  have he:EqOn (ze6 b γ P.curve) P.curve (Icc P.start P.finish):=by
    intro t ht
    by_cases htb:t≤ b
    · simp only [ze6,if_pos htb]
      exact hEq ⟨hBU ⟨ht.1,htb⟩,ht⟩
    · simp only [ze6,if_neg htb]
  have hi:(Icc P.start P.finish).InjOn (ze6 b γ P.curve):=by
    intro s hs t ht hst
    apply P.injective hs ht
    rw [← he hs,← he ht]
    exact hst
  let R:zbF I N:=⟨_,P.start,P.finish,P.start_lt_finish,W,hW,hsub,hs,hr',hi⟩
  exact ⟨R,rfl,rfl,he,zz6 b γ P.curve hsb,
    zwP b γ P.curve hbf⟩
end zbF
end FS
end SR
end
section
open Set Filter
open scoped Topology
namespace SR
namespace FS
lemma Zup {g:ℝ→ ℝ} {a b t:ℝ}
    (hab:a < b) (ht:t∈ Icc a b) (hg:DifferentiableAt ℝ g t)
    (he:g=ᶠ[𝓝[Icc a b] t] fun _=>0):deriv g t=0:=by
  have hz:HasDerivWithinAt g 0 (Icc a b) t:=
    (hasDerivWithinAt_const t (Icc a b) (0:ℝ)).congr_of_eventuallyEq_of_mem he ht
  exact ((uniqueDiffOn_Icc hab) t ht).eq_deriv (Icc a b) hg.hasDerivAt.hasDerivWithinAt hz
end FS
end SR
end
section
open Set unitInterval
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [T2Space M]
lemma ZoG {γ:I→ M} (hγ:Continuous γ)
    {p:M} (hunique: ∀ t,γ t=p→ t=0)
    {K:Set M} (hK:IsCompact K) (hpK:p ∉ K)
    {ε:ℝ} (hε:0 < ε):
    ∃ V:Set M,IsOpen V∧p∈ V∧
      ∀ x∈ V,x∈ range γ ∪ K→ ∃ t:I,(t:ℝ) < ε∧γ t=x:=by
  let A:Set I:={t | ε≤ (t:ℝ)}
  have hA:IsCompact A:=(isClosed_le continuous_const continuous_subtype_val).isCompact
  have hL:IsCompact (γ '' A ∪ K):=(hA.image hγ).union hK
  have hpL:p ∉ γ '' A ∪ K:=by
    rintro (⟨t,ht,he⟩ | ht)
    · have hz:=hunique t he
      subst t
      change ε≤ 0 at ht
      exact (not_le_of_gt hε) ht
    · exact hpK ht
  refine ⟨(γ '' A ∪ K)ᶜ,hL.isClosed.isOpen_compl,hpL,?_⟩
  intro x hx hxi
  rcases hxi with ⟨t,rfl⟩ | hxi
  · refine ⟨t,?_,rfl⟩
    by_contra hn
    exact hx (Or.inl ⟨t,le_of_not_gt hn,rfl⟩)
  · exact False.elim (hx (Or.inr hxi))
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
 theorem crosscap_arc_endpoint (c:zc2 f p)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hzero:Γ 0=(p,p))
    (heq: ∀ t,f (Γ t).1=f (Γ t).2)
    (hne: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ (Γ t).1≠ (Γ t).2):
    ∃ ε:ℝ,0 < ε∧ε < 1/3∧ ∀ t:I,(t:ℝ)≤ ε→
      (Γ t).1∈ c.source.source∧(Γ t).2∈ c.source.source∧
      c.source (Γ t).1 0=0∧c.source (Γ t).2 0=0∧
      c.source (Γ t).1 1= -c.source (Γ t).2 1∧
      (0 < (t:ℝ)→ c.source (Γ t).1 1≠ 0):=by
  let Θ:ℝ→ M × M:=Γ ∘ projIcc 0 1 zero_le_one
  have hΘ:Continuous Θ:=hΓ.comp continuous_projIcc
  have hΘ0:Θ 0=(p,p):=by
    change Γ (projIcc 0 1 zero_le_one 0)=_
    have hp:projIcc 0 1 zero_le_one 0=(0:I):=Subtype.ext (by simp [projIcc_left])
    rw [hp]
    exact hzero
  have hU:IsOpen (Θ ⁻¹' (c.source.source ×ˢ c.source.source)):=
    (c.source.open_source.prod c.source.open_source).preimage hΘ
  have h0:(0:ℝ)∈ Θ ⁻¹' (c.source.source ×ˢ c.source.source):=by
    change (Θ 0).1∈ c.source.source∧(Θ 0).2∈ c.source.source
    rw [hΘ0]
    exact ⟨c.source_mem,c.source_mem⟩
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ε:ℝ:=min (r/2) (1/4)
  have hε:0 < ε:=lt_min (half_pos hr) (by norm_num)
  have hεsmall:ε < 1/3:=(min_le_right _ _).trans_lt (by norm_num)
  have hε1:ε < 1:=hεsmall.trans (by norm_num)
  have hεr:ε < r:=(min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨ε,hε,hεsmall,?_⟩
  intro t ht
  have hmem:Θ (t:ℝ)∈ c.source.source ×ˢ c.source.source:=by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact ht.trans_lt hεr
  have hΘt:Θ (t:ℝ)=Γ t:=by
    change Γ (projIcc 0 1 zero_le_one (t:ℝ))=Γ t
    rw [projIcc_val]
  rw [hΘt] at hmem
  refine ⟨hmem.1,hmem.2,?_⟩
  by_cases ht0:(t:ℝ)=0
  · have htz:t=0:=Subtype.ext ht0
    rw [htz,hzero]
    simp [c.source_center]
  · have hp:=c.ZuS hmem.1 hmem.2
      (hne t (lt_of_le_of_ne t.property.1 (Ne.symm ht0)) (ht.trans_lt hε1)) (heq t)
    exact ⟨hp.1,hp.2.1,hp.2.2.1,fun _=>hp.2.2.2⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zOg {γ δ:ℝ→ M} {t:ℝ}
    (hγ:ContMDiffAt 𝓘(ℝ) pM ∞ γ t) (he:δ=ᶠ[𝓝 t] γ)
    (hi:Function.Injective (mfderiv 𝓘(ℝ) pM γ t)):
    Function.Injective (mfderiv 𝓘(ℝ) pM δ t):=by
  have hD:mfderiv 𝓘(ℝ) pM δ t=mfderiv 𝓘(ℝ) pM γ t:=he.mfderiv_eq
  exact hD.symm ▸ hi
lemma zOh {γ:ℝ→ M} (e:ℝ ≃ₜ ℝ)
    (hes:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm) {t:ℝ}
    (hγ:ContMDiffAt 𝓘(ℝ) pM ∞ γ (e t))
    (hi:Function.Injective (mfderiv 𝓘(ℝ) pM γ (e t))):
    Function.Injective (mfderiv 𝓘(ℝ) pM (γ ∘ e) t):=by
  have heD:e.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ) 𝓘(ℝ):=
    ⟨hes.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn,
      hei.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn⟩
  rw [mfderiv_comp t (hγ.mdifferentiableAt (by simp)) (hes.contMDiff.mdifferentiable (by simp) t)]
  exact hi.comp (heD.mfderiv_injective (mem_univ t))
variable [IsManifold pM ∞ M]
lemma ZOn {γ:ℝ→ M} {U:Set ℝ}
    (hU:IsOpen U) (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ U) {t:ℝ}
    (ht:t∈ U) (hi:Function.Injective (mfderiv 𝓘(ℝ) pM γ t)):
    ∃ V:Set ℝ,IsOpen V∧t∈ V∧V ⊆ U∧
      ∀ s∈ V,Function.Injective (mfderiv 𝓘(ℝ) pM γ s):=by
  obtain ⟨c,V,hV,htV,hVU,hcs,hci,hcoord⟩:=zG4 hU hγ ht hi
  have hdif:c.symm.MDifferentiable 𝓘(ℝ,JP.Base) pM:=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  refine ⟨V,hV,htV,hVU,?_⟩
  intro s hs
  have htarget:zaJ s∈ c.target:=by
    rw [zdN,← (hcoord s hs).2]
    exact c.map_source (hcoord s hs).1
  let δ:ℝ→ M:=c.symm ∘ zaJ
  have hk:ContMDiff 𝓘(ℝ) 𝓘(ℝ,JP.Base) ∞ zaJ:=zaJ.contDiff.contMDiff
  have hδ:ContMDiffAt 𝓘(ℝ) pM ∞ δ s:=
    (hci.contMDiffAt (c.open_target.mem_nhds htarget)).comp s hk.contMDiffAt
  have hδi:Function.Injective (mfderiv 𝓘(ℝ) pM δ s):=by
    rw [mfderiv_comp s
      ((hci.contMDiffAt (c.open_target.mem_nhds htarget)).mdifferentiableAt (by simp))
      (hk.mdifferentiable (by simp) s)]
    exact (hdif.mfderiv_injective htarget).comp (zUW s)
  apply zOg hδ _ hδi
  filter_upwards [hV.mem_nhds hs] with r hr
  change γ r=c.symm (zaJ r)
  rw [zdN,← (hcoord r hr).2,c.left_inv (hcoord r hr).1]
lemma ZtM {γ:ℝ→ M} {U:Set ℝ}
    (hU:IsOpen U) (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ U):
    IsOpen {t | t∈ U∧Function.Injective (mfderiv 𝓘(ℝ) pM γ t)}:=by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨V,hV,htV,hVU,hreg⟩:=ZOn hU hγ ht.1 ht.2
  apply mem_of_superset (hV.mem_nhds htV)
  exact fun s hs=>⟨hVU hs,hreg s hs⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zvj {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (p:Base) (hp:Function.Injective (fderiv ℝ f p)):
    ∃ U:Set Base,IsOpen U∧p∈ U∧U.InjOn f:=by
  obtain ⟨L,hL⟩:=(fderiv ℝ f p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hp)
  let R:=L.toContinuousLinearMap
  let g:Base→ Base:=R ∘ f
  have hg:ContDiff ℝ ∞ g:=R.contDiff.comp hf
  have hcomp:R.comp (fderiv ℝ f p)=ContinuousLinearMap.id ℝ Base:=by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun hL v
  have hd:HasFDerivAt g (ContinuousLinearEquiv.refl ℝ Base).toContinuousLinearMap p:=by
    have h:=R.hasFDerivAt.comp p (hf.differentiable (by simp) p).hasFDerivAt
    rw [hcomp] at h
    exact h
  let e:=hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  refine ⟨e.source,e.open_source,hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),?_⟩
  intro x hx y hy hxy
  exact e.injOn hx hy (congrArg R hxy)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZTI {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) (p:M)
    (hp:Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)):
    ∃ U:Set M,IsOpen U∧p∈ U∧U.InjOn f:=by
  let a:=chart p p
  have hps:p∈ (chart p).source:=by simpa only [chart_source] using mem_chart_source Plane p
  have haT:a∈ (chart p).target:=(chart p).map_source hps
  have hlocal:ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target:=
    (hf.comp_contMDiffOn (zd1 p)).contDiffOn
  obtain ⟨W,hW,haW,_hWT,φ,hφ,hmatch⟩:=
    zax.zfT (isCompact_singleton:IsCompact ({a}:Set Base))
      (chart p).open_target (by simpa using haT) hlocal
  have hpmodel:f=ᶠ[𝓝 p] φ ∘ chart p:=by
    have ho:=(chart p).isOpen_inter_preimage hW
    have haW':chart p p∈ W:=haW (by rfl)
    filter_upwards [ho.mem_nhds ⟨hps,haW'⟩] with x hx
    have hm:=(hmatch hx.2).symm
    change f ((chart p).symm (chart p x))=φ (chart p x) at hm
    simpa only [Function.comp_apply,(chart p).left_inv hx.1] using hm
  have hi:Function.Injective (fderiv ℝ φ a):=
    (zrq p hps hφ hpmodel).mp hp
  obtain ⟨O,hO,haO,hφI⟩:=Zvj hφ a hi
  let U:=(chart p).source ∩ (chart p) ⁻¹' (O ∩ W)
  refine ⟨U,(chart p).isOpen_inter_preimage (hO.inter hW),⟨hps,haO,haW (by rfl)⟩,?_⟩
  intro x hx y hy hxy
  have hxφ:f x=φ (chart p x):=by
    have hh:=hmatch hx.2.2
    simpa only [Function.comp_apply,(chart p).left_inv hx.1] using hh.symm
  have hyφ:f y=φ (chart p y):=by
    have hh:=hmatch hy.2.2
    simpa only [Function.comp_apply,(chart p).left_inv hy.1] using hh.symm
  apply (chart p).injOn hx.1 hy.1
  apply hφI hx.2.1 hy.2.1
  exact hxφ.symm.trans (hxy.trans hyφ)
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
public def zcC (f:M→ PT 3):Set (M × M):=
  {z | z.1≠ z.2∧f z.1=f z.2}
lemma zwq {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) (p:M)
    (hp:(p,p)∈ closure (zcC f)):
    ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p):=by
  intro hreg
  obtain ⟨U,hU,hpU,hI⟩:=ZTI hf p hreg
  obtain ⟨z,hzU,hzD⟩:=(_root_.mem_closure_iff.mp hp) (U ×ˢ U) (hU.prod hU) ⟨hpU,hpU⟩
  exact hzD.1 (hI hzU.1 hzU.2 hzD.2)
omit [ChartedSpace Plane M] [IsManifold pM ∞ M] in
lemma zDW {f:M→ PT 3}
    (hf:Continuous f):closure (zcC f) ⊆ {z | f z.1=f z.2}:=
  closure_minimal (fun _ hz=>hz.2)
    (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd))
end FS
end SR
end
section
open Set
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
namespace zc2
lemma zIe (c:zc2 f p) {x:M}
    (hx:x∈ c.source.source) (hzero:c.source x 0=0):
    c.zd9 (c.source x 1)=x:=by
  have he:zaJ (c.source x 1)=c.source x:=by
    rw [zdN]
    ext i
    fin_cases i
    · exact hzero.symm
    · rfl
  change c.source.symm (zaJ (c.source x 1))=x
  rw [he,c.source.left_inv hx]
lemma zIg (c:zc2 f p) {x y:M}
    (hx:x∈ c.source.source) (hy:y∈ c.source.source)
    (h0x:c.source x 0=0) (h0y:c.source y 0=0)
    (hopp:c.source x 1= -c.source y 1):
    (x,y)=(c.zd9 (c.source x 1),c.zd9 (-c.source x 1)):=by
  apply Prod.ext
  · exact (c.zIe hx h0x).symm
  · have he: -c.source x 1=c.source y 1:=by linarith
    rw [he,c.zIe hy h0y]
lemma ZlC (c:zc2 f p)
    {Γ:ℝ→ M × M} {K:Set ℝ} (hΓ:K.InjOn Γ)
    (hsource: ∀ t∈ K,(Γ t).1∈ c.source.source∧(Γ t).2∈ c.source.source)
    (haxis: ∀ t∈ K,c.source (Γ t).1 0=0∧c.source (Γ t).2 0=0∧
      c.source (Γ t).1 1= -c.source (Γ t).2 1):
    K.InjOn (fun t=>c.source (Γ t).1 1):=by
  intro t ht u hu he
  apply hΓ ht hu
  have ht':=c.zIg (hsource t ht).1 (hsource t ht).2
    (haxis t ht).1 (haxis t ht).2.1 (haxis t ht).2.2
  have hu':=c.zIg (hsource u hu).1 (hsource u hu).2
    (haxis u hu).1 (haxis u hu).2.1 (haxis u hu).2.2
  change ((Γ t).1,(Γ t).2)=((Γ u).1,(Γ u).2)
  dsimp only at he
  rw [ht',hu',he]
end zc2
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
namespace zc2
lemma ZlB (c:zc2 f p) {u:ℝ} (hu:u≠ 0)
    (hplus:zaJ u∈ c.source.target) (hminus:zaJ (-u)∈ c.source.target):
    (c.zd9 u,c.zd9 (-u))∈ zcC f:=by
  have hp:c.zd9 u∈ c.source.source:=c.source.map_target hplus
  have hm:c.zd9 (-u)∈ c.source.source:=c.source.map_target hminus
  have hpc:c.source (c.zd9 u)=zaJ u:=c.source.right_inv hplus
  have hmc:c.source (c.zd9 (-u))=zaJ (-u):=c.source.right_inv hminus
  constructor
  · intro he
    have hv:=congrArg (fun x=>c.source x 1) he
    rw [hpc,hmc,zdN,zdN] at hv
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero] at hv
    exact hu (by linarith)
  · rw [c.model_eq _ hp,c.model_eq _ hm,hpc,hmc]
    congr 1
    rw [zdN,zdN]
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [zcW]
    · simp [zcW]
end zc2
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
lemma Ztb (c:zc2 f p)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hinj:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (heq: ∀ t,f (Γ t).1=f (Γ t).2)
    (hne: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ (Γ t).1≠ (Γ t).2):
    ∃ (ε s d:ℝ),0 < ε∧ε < 1/3∧(s=1 ∨ s= -1)∧0 < d∧
      (fun t=>(c.zd9 (s*t),c.zd9 (-(s*t)))) '' Icc 0 d=
        Γ '' {t:I | (t:ℝ)≤ ε}∧
      (∀ t∈ Icc 0 d,zaJ (s*t)∈ c.source.target∧
        zaJ (-(s*t))∈ c.source.target)∧
      (∀ u:I,(u:ℝ)=ε→ (c.zd9 (s*d),c.zd9 (-(s*d)))=Γ u):=by
  obtain ⟨ε,hε,hεsmall,hcoords⟩:=crosscap_arc_endpoint c hΓ hzero heq hne
  have hε1:ε < 1:=hεsmall.trans (by norm_num)
  let θ:ℝ→ I:=projIcc 0 1 zero_le_one
  let A:ℝ→ M × M:=Γ ∘ θ
  let v:ℝ→ ℝ:=fun t=>c.source (A t).1 1
  have hθ:Continuous θ:=continuous_projIcc
  have hA:Continuous A:=hΓ.comp hθ
  have hθval: ∀ t∈ Icc 0 ε,(θ t:ℝ)=t:=by
    intro t ht
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨ht.1,ht.2.trans hε1.le⟩)
  have hdata: ∀ t∈ Icc 0 ε,
      (A t).1∈ c.source.source∧(A t).2∈ c.source.source∧
      c.source (A t).1 0=0∧c.source (A t).2 0=0∧
      c.source (A t).1 1= -c.source (A t).2 1:=by
    intro t ht
    have h:=hcoords (θ t) (by rw [hθval t ht]; exact ht.2)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have hAi:InjOn A (Icc 0 ε):=by
    intro t ht u hu he
    have hh:=congrArg Subtype.val (hinj he)
    change (θ t:ℝ)=(θ u:ℝ) at hh
    rwa [hθval t ht,hθval u hu] at hh
  have hvi:InjOn v (Icc 0 ε):=c.ZlC hAi
    (fun t ht=>⟨(hdata t ht).1,(hdata t ht).2.1⟩)
    (fun t ht=>⟨(hdata t ht).2.2.1,(hdata t ht).2.2.2.1,(hdata t ht).2.2.2.2⟩)
  have hvc:ContinuousOn v (Icc 0 ε):=(continuous_apply 1).comp_continuousOn
    (c.source.continuousOn.comp hA.fst.continuousOn (fun t ht=>(hdata t ht).1))
  have hv0:v 0=0:=by
    have hz:θ 0=0:=Subtype.ext (hθval 0 (left_mem_Icc.mpr hε.le))
    change c.source (Γ (θ 0)).1 1=0
    rw [hz,hzero]
    exact congrFun c.source_center 1
  have hs: ∃ s:ℝ,(s=1 ∨ s= -1)∧StrictMonoOn (fun t=>s*v t) (Icc 0 ε):=by
    rcases hvc.strictMonoOn_of_injOn_Icc' hε.le hvi with hm | hm
    · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using hm⟩
    · refine ⟨-1,Or.inr rfl,?_⟩
      intro x hx y hy hxy
      simpa only [neg_one_mul,neg_lt_neg_iff] using hm hx hy hxy
  obtain ⟨s,hs,hm⟩:=hs
  have hss:s*s=1:=by rcases hs with rfl | rfl <;> norm_num
  let d:=s*v ε
  have hd:0 < d:=by
    have h:=hm (left_mem_Icc.mpr hε.le) (right_mem_Icc.mpr hε.le) hε
    simpa only [hv0,mul_zero] using h
  have himage:(fun t=>s*v t) '' Icc 0 ε=Icc 0 d:=by
    have hc:ContinuousOn (fun t=>s*v t) (Icc 0 ε):=continuousOn_const.mul hvc
    simpa only [hv0,mul_zero] using hc.image_Icc_of_monotoneOn hε.le hm.monotoneOn
  have hpair: ∀ t∈ Icc 0 ε,A t=(c.zd9 (v t),c.zd9 (-(v t))):=by
    intro t ht
    exact c.zIg (hdata t ht).1 (hdata t ht).2.1
      (hdata t ht).2.2.1 (hdata t ht).2.2.2.1 (hdata t ht).2.2.2.2
  have hAiimage:A '' Icc 0 ε=Γ '' {t:I | (t:ℝ)≤ ε}:=by
    apply Set.Subset.antisymm
    · rintro y ⟨t,ht,rfl⟩
      refine ⟨θ t,?_,rfl⟩
      change (θ t:ℝ)≤ ε
      rw [hθval t ht]
      exact ht.2
    · rintro y ⟨t,ht,rfl⟩
      refine ⟨(t:ℝ),⟨t.property.1,ht⟩,?_⟩
      change Γ (θ (t:ℝ))=Γ t
      congr 1
      exact Subtype.ext (hθval t ⟨t.property.1,ht⟩)
  refine ⟨ε,s,d,hε,hεsmall,hs,hd,?_,?_,?_⟩
  · rw [← hAiimage]
    apply Set.Subset.antisymm
    · rintro y ⟨t,ht,rfl⟩
      obtain ⟨u,hu,rfl⟩:=himage.symm.subset ht
      refine ⟨u,hu,?_⟩
      dsimp only
      rw [← mul_assoc,hss,one_mul]
      exact hpair u hu
    · rintro y ⟨u,hu,rfl⟩
      refine ⟨s*v u,himage.subset ⟨u,hu,rfl⟩,?_⟩
      dsimp only
      rw [← mul_assoc,hss,one_mul]
      exact (hpair u hu).symm
  · intro t ht
    obtain ⟨u,hu,rfl⟩:=himage.symm.subset ht
    dsimp only
    rw [← mul_assoc,hss,one_mul]
    have hx:zaJ (v u)=c.source (A u).1:=by
      rw [zdN]
      ext i
      fin_cases i
      · exact (hdata u hu).2.2.1.symm
      · rfl
    have hy:zaJ (-(v u))=c.source (A u).2:=by
      rw [zdN]
      ext i
      fin_cases i
      · exact (hdata u hu).2.2.2.1.symm
      · have h:=(hdata u hu).2.2.2.2
        change -(c.source (A u).1 1)=c.source (A u).2 1
        linarith
    rw [hx,hy]
    exact ⟨c.source.map_source (hdata u hu).1,c.source.map_source (hdata u hu).2.1⟩
  · intro u hu
    change (c.zd9 (s*(s*v ε)),c.zd9 (-(s*(s*v ε))))=Γ u
    rw [← mul_assoc,hss,one_mul,← hpair ε (right_mem_Icc.mpr hε.le)]
    change Γ (θ ε)=Γ u
    apply congrArg Γ
    apply Subtype.ext
    exact (hθval ε (right_mem_Icc.mpr hε.le)).trans hu.symm
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
namespace zc2
lemma zOV (c:zc2 f p) {s:ℝ} (hs:s≠ 0):
    ContMDiffOn 𝓘(ℝ) pM ∞ (fun t=>c.zd9 (s*t))
      {t | zaJ (s*t)∈ c.source.target}∧
    (∀ t,zaJ (s*t)∈ c.source.target→
      Function.Injective (mfderiv 𝓘(ℝ) pM (fun t=>c.zd9 (s*t)) t))∧
    ({t | zaJ (s*t)∈ c.source.target}).InjOn (fun t=>c.zd9 (s*t)):=by
  let L:ℝ→L[ℝ] Base:=zaJ.comp (s • ContinuousLinearMap.id ℝ ℝ)
  have hL: ∀ t,L t=zaJ (s*t):=fun _=>rfl
  have hLi:Function.Injective L:=by
    intro x y he
    exact mul_left_cancel₀ hs (zUV he)
  have hLs:ContMDiff 𝓘(ℝ) 𝓘(ℝ,Base) ∞ L:=L.contDiff.contMDiff
  have hLd (t:ℝ):Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) L t):=by
    have hd:HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ,Base) L t L:=L.hasFDerivAt.hasMFDerivAt
    exact hd.mfderiv.symm ▸ hLi
  have hdif:c.source.symm.MDifferentiable 𝓘(ℝ,Base) pM:=
    ⟨c.source_inverse_smooth.mdifferentiableOn (by simp),c.source_smooth.mdifferentiableOn (by simp)⟩
  refine ⟨?_,?_,?_⟩
  · change ContMDiffOn 𝓘(ℝ) pM ∞ (c.source.symm ∘ L) (L ⁻¹' c.source.target)
    exact c.source_inverse_smooth.comp hLs.contMDiffOn (fun _ ht=>ht)
  · intro t ht
    change Function.Injective (mfderiv 𝓘(ℝ) pM (c.source.symm ∘ L) t)
    rw [mfderiv_comp t
      ((c.source_inverse_smooth.contMDiffAt (c.source.open_target.mem_nhds ht)).mdifferentiableAt (by simp))
      (hLs.mdifferentiable (by simp) t)]
    exact (hdif.mfderiv_injective ht).comp (hLd t)
  · intro x hx y hy he
    apply hLi
    exact c.source.symm.injOn hx hy he
end zc2
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
lemma zU5 (c:zc2 f p)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hinj:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (heq: ∀ t,f (Γ t).1=f (Γ t).2)
    (hne: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ (Γ t).1≠ (Γ t).2):
    ∃ (ε:ℝ) (P:zbF (pM.prod pM) (M × M)),
      0 < ε∧ε < 1/3∧P.start=0∧
      P.curve '' Icc P.start P.finish=Γ '' {t:I | (t:ℝ)≤ ε}∧
      P.curve P.start=(p,p)∧
      (∀ u:I,(u:ℝ)=ε→ P.curve P.finish=Γ u)∧
      (∀ t∈ P.domain,t≠ P.start→ P.curve t∈ zcC f)∧
      ∀ t∈ P.domain,
        Function.Injective (mfderiv 𝓘(ℝ) pM (fun u=>(P.curve u).1) t)∧
        Function.Injective (mfderiv 𝓘(ℝ) pM (fun u=>(P.curve u).2) t):=by
  obtain ⟨ε,s,d,hε,hε1,hs,hd,himage,htarget,hend⟩:=
    Ztb c hΓ hinj hzero heq hne
  have hs0:s≠ 0:=by rcases hs with rfl | rfl <;> norm_num
  let A:ℝ→ M:=fun t=>c.zd9 (s*t)
  let B:ℝ→ M:=fun t=>c.zd9 (-(s*t))
  let V:Set ℝ:={t | zaJ (s*t)∈ c.source.target}
  let W:Set ℝ:={t | zaJ (-(s*t))∈ c.source.target}
  let U:=V ∩ W
  have hV:IsOpen V:=c.source.open_target.preimage
    (zaJ.continuous.comp (continuous_const.mul continuous_id))
  have hW:IsOpen W:=c.source.open_target.preimage
    (zaJ.continuous.comp ((continuous_const.mul continuous_id).neg))
  obtain ⟨hAs,hAi,hAj⟩:=c.zOV hs0
  have hBs:ContMDiffOn 𝓘(ℝ) pM ∞ B W:=by
    simpa only [neg_mul] using (c.zOV (neg_ne_zero.mpr hs0)).1
  have hBi: ∀ t∈ W,Function.Injective (mfderiv 𝓘(ℝ) pM B t):=by
    intro t ht
    change zaJ (-(s*t))∈ c.source.target at ht
    have hb:=(c.zOV (neg_ne_zero.mpr hs0)).2.1 t (by simpa only [neg_mul] using ht)
    have he:(fun u=>c.zd9 (-s*u))=B:=by
      funext u
      dsimp only [B]
      rw [neg_mul]
    rw [he] at hb
    exact hb
  have hpair: ∀ t∈ U,Function.Injective
      (mfderiv 𝓘(ℝ) (pM.prod pM) (fun u=>(A u,B u)) t):=by
    intro t ht
    have hAt:=hAs.contMDiffAt (hV.mem_nhds ht.1)
    have hBt:=hBs.contMDiffAt (hW.mem_nhds ht.2)
    have he:=mfderiv_prodMk (hAt.mdifferentiableAt (by simp)) (hBt.mdifferentiableAt (by simp))
    have hj:Function.Injective
        ((mfderiv 𝓘(ℝ) pM A t).prod (mfderiv 𝓘(ℝ) pM B t)):=by
      intro x y hxy
      exact hAi t ht.1 (congrArg Prod.fst hxy)
    exact he.symm ▸ hj
  have hPi:InjOn (fun t=>(A t,B t)) (Icc 0 d):=by
    intro x hx y hy hxy
    exact hAj (htarget x hx).1 (htarget y hy).1 (congrArg Prod.fst hxy)
  let P:zbF (pM.prod pM) (M × M):=
    ⟨(fun t=>(A t,B t)),0,d,hd,U,hV.inter hW,htarget,
      (hAs.mono inter_subset_left).prodMk (hBs.mono inter_subset_right),hpair,hPi⟩
  obtain ⟨_,_,_,_,_,hK0,_⟩:=c.zRA
  refine ⟨ε,P,hε,hε1,rfl,himage,?_,hend,?_,?_⟩
  · change (c.zd9 (s*0),c.zd9 (-(s*0)))=(p,p)
    simp only [mul_zero,neg_zero,hK0]
  · intro t ht htn
    exact c.ZlB (mul_ne_zero hs0 htn) ht.1 ht.2
  · intro t ht
    exact ⟨hAi t ht.1,hBi t ht.2⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
  {N:Type*} [TopologicalSpace N] [ChartedSpace H N]
namespace zbF
lemma zOC (P:zbF I N):
    ∃ R:zbF I N,
      R.start= -P.finish∧R.finish= -P.start∧
      R.domain=(fun t:ℝ=> -t) ⁻¹' P.domain∧
      R.curve=(fun t=>P.curve (-t))∧
      R.curve '' Icc R.start R.finish=P.curve '' Icc P.start P.finish:=by
  let e:ℝ ≃ₜ ℝ:=Homeomorph.neg ℝ
  have hes:ContDiff ℝ ∞ e:=contDiff_neg
  have hei:ContDiff ℝ ∞ e.symm:=contDiff_neg
  have heD:e.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ) 𝓘(ℝ):=
    ⟨hes.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn,
      hei.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn⟩
  let U:=e ⁻¹' P.domain
  have hsub:Icc (-P.finish) (-P.start) ⊆ U:=by
    intro t ht
    apply P.interval_subset
    change P.start≤ -t∧ -t≤ P.finish
    constructor <;> linarith [ht.1,ht.2]
  have hs:ContMDiffOn 𝓘(ℝ) I ∞ (P.curve ∘ e) U:=
    P.smooth.comp hes.contMDiff.contMDiffOn (fun _ ht=>ht)
  have hr: ∀ t∈ U,Function.Injective (mfderiv 𝓘(ℝ) I (P.curve ∘ e) t):=by
    intro t ht
    rw [mfderiv_comp t
      ((P.smooth.contMDiffAt (P.domain_open.mem_nhds ht)).mdifferentiableAt (by simp))
      (hes.contMDiff.mdifferentiable (by simp) t)]
    exact (P.regular _ ht).comp (heD.mfderiv_injective (mem_univ t))
  have hi:InjOn (P.curve ∘ e) (Icc (-P.finish) (-P.start)):=by
    intro t ht u hu heq
    have ht': -t∈ Icc P.start P.finish:=by constructor <;> linarith [ht.1,ht.2]
    have hu': -u∈ Icc P.start P.finish:=by constructor <;> linarith [hu.1,hu.2]
    exact neg_injective (P.injective ht' hu' heq)
  let R:zbF I N:=⟨P.curve ∘ e,-P.finish,-P.start,
    neg_lt_neg P.start_lt_finish,U,P.domain_open.preimage e.continuous,hsub,hs,hr,hi⟩
  refine ⟨R,rfl,rfl,rfl,rfl,?_⟩
  apply Set.Subset.antisymm
  · rintro y ⟨t,ht,rfl⟩
    refine ⟨-t,?_,rfl⟩
    constructor <;> linarith [ht.1,ht.2]
  · rintro y ⟨t,ht,rfl⟩
    refine ⟨-t,?_,?_⟩
    · constructor <;> linarith [ht.1,ht.2]
    · change P.curve (- -t)=P.curve t
      rw [neg_neg]
end zbF
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p q:M}
lemma zU4 (cp:zc2 f p) (cq:zc2 f q)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hinj:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ t,f (Γ t).1=f (Γ t).2)
    (hne: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ (Γ t).1≠ (Γ t).2):
    ∃ (a b:ℝ) (P Q:zbF (pM.prod pM) (M × M)),
      0 < a∧a < b∧b < 1∧
      P.curve '' Icc P.start P.finish=Γ '' {t:I | (t:ℝ)≤ a}∧
      Q.curve '' Icc Q.start Q.finish=Γ '' {t:I | b≤ (t:ℝ)}∧
      P.curve P.start=(p,p)∧Q.curve Q.finish=(q,q)∧
      (∀ u:I,(u:ℝ)=a→ P.curve P.finish=Γ u)∧
      (∀ u:I,(u:ℝ)=b→ Q.curve Q.start=Γ u)∧
      (∀ᶠ t in 𝓝 P.finish,P.curve t∈ zcC f)∧
      (∀ᶠ t in 𝓝 Q.start,Q.curve t∈ zcC f)∧
      Function.Injective (mfderiv 𝓘(ℝ) pM (fun t=>(P.curve t).1) P.start)∧
      Function.Injective (mfderiv 𝓘(ℝ) pM (fun t=>(Q.curve t).1) Q.finish):=by
  obtain ⟨a,P,ha,ha3,hPstart,hPi,hP0,hPa,hPg,hPreg⟩:=
    zU5 cp hΓ hinj hzero heq hne
  have hrev:Continuous (Γ ∘ unitInterval.symm):=hΓ.comp continuous_symm
  have hrevInj:Function.Injective (Γ ∘ unitInterval.symm):=hinj.comp symm_bijective.injective
  have hrev0:(Γ ∘ unitInterval.symm) 0=(q,q):=by simpa using hone
  have hrevEq: ∀ t,f ((Γ ∘ unitInterval.symm) t).1=f ((Γ ∘ unitInterval.symm) t).2:=
    fun t=>heq (unitInterval.symm t)
  have hrevNe: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→
      ((Γ ∘ unitInterval.symm) t).1≠ ((Γ ∘ unitInterval.symm) t).2:=by
    intro t ht0 ht1
    apply hne
    · change 0 < 1-(t:ℝ)
      linarith
    · change 1-(t:ℝ) < 1
      linarith
  obtain ⟨d,R,hd,hd3,hRstart,hRi,hR0,hRd,hRg,hRreg⟩:=
    zU5 cq hrev hrevInj hrev0 hrevEq hrevNe
  obtain ⟨Q,hQs,hQf,hQdom,hQc,hQi⟩:=R.zOC
  have hQimage:Q.curve '' Icc Q.start Q.finish=Γ '' {t:I | 1-d≤ (t:ℝ)}:=by
    rw [hQi,hRi]
    apply Set.Subset.antisymm
    · rintro y ⟨t,ht,rfl⟩
      refine ⟨unitInterval.symm t,?_,rfl⟩
      change (t:ℝ)≤ d at ht
      change 1-d≤ 1-(t:ℝ)
      linarith
    · rintro y ⟨t,ht,rfl⟩
      refine ⟨unitInterval.symm t,?_,?_⟩
      · change 1-d≤ (t:ℝ) at ht
        change 1-(t:ℝ)≤ d
        linarith
      · change Γ (unitInterval.symm (unitInterval.symm t))=Γ t
        rw [symm_symm]
  have hQend:Q.curve Q.finish=(q,q):=by
    rw [hQc,hQf]
    dsimp only
    rw [neg_neg]
    exact hR0
  have hQbegin: ∀ u:I,(u:ℝ)=1-d→ Q.curve Q.start=Γ u:=by
    intro u hu
    rw [hQc,hQs]
    dsimp only
    rw [neg_neg]
    have hd':(unitInterval.symm u:ℝ)=d:=by change 1-(u:ℝ)=d; linarith
    have hh:=hRd (unitInterval.symm u) hd'
    simpa only [Function.comp_apply,symm_symm] using hh
  have hPgood: ∀ᶠ t in 𝓝 P.finish,P.curve t∈ zcC f:=by
    filter_upwards [P.domain_open.mem_nhds (P.interval_subset (right_mem_Icc.mpr P.start_lt_finish.le)),
      eventually_ne_nhds (ne_of_gt P.start_lt_finish)] with t ht htn
    exact hPg t ht htn
  have hRgood: ∀ᶠ t in 𝓝 R.finish,R.curve t∈ zcC f:=by
    filter_upwards [R.domain_open.mem_nhds (R.interval_subset (right_mem_Icc.mpr R.start_lt_finish.le)),
      eventually_ne_nhds (ne_of_gt R.start_lt_finish)] with t ht htn
    exact hRg t ht htn
  have hQgood: ∀ᶠ t in 𝓝 Q.start,Q.curve t∈ zcC f:=by
    rw [hQc,hQs]
    have ht:Tendsto (fun t:ℝ=> -t) (𝓝 (-R.finish)) (𝓝 R.finish):=by
      simpa only [ContinuousAt,neg_neg] using (continuous_neg.continuousAt (x:= -R.finish))
    exact ht.eventually hRgood
  refine ⟨a,1-d,P,Q,ha,by linarith,by linarith,hPi,hQimage,hP0,hQend,hPa,hQbegin,hPgood,hQgood,?_,?_⟩
  · exact (hPreg _ (P.interval_subset (left_mem_Icc.mpr P.start_lt_finish.le))).1
  · have hfun:(fun t=>(Q.curve t).1)=(fun t=>(R.curve t).1) ∘ Homeomorph.neg ℝ:=by
      funext t
      rw [hQc]
      rfl
    rw [hfun,hQf]
    have ht:=R.interval_subset (left_mem_Icc.mpr R.start_lt_finish.le)
    apply zOh (Homeomorph.neg ℝ) contDiff_neg contDiff_neg
    · change ContMDiffAt 𝓘(ℝ) pM ∞ (fun t=>(R.curve t).1) (- -R.start)
      rw [neg_neg]
      exact contMDiffAt_fst.comp R.start (R.smooth.contMDiffAt (R.domain_open.mem_nhds ht))
    · change Function.Injective (mfderiv 𝓘(ℝ) pM (fun t=>(R.curve t).1) (- -R.start))
      rw [neg_neg]
      exact (hRreg R.start ht).1
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZHH
    {A B:ℝ→ M} {θ:ℝ→ Base × Base} (x y:M) (t:ℝ)
    (hA:ContMDiffAt 𝓘(ℝ) pM ∞ A t)
    (hB:ContMDiffAt 𝓘(ℝ) pM ∞ B t)
    (hAx:A t∈ (chart x).source) (hBy:B t∈ (chart y).source)
    (hθ:ContDiffAt ℝ ∞ θ t)
    (he:θ=ᶠ[𝓝 t] fun s=>(chart x (A s),chart y (B s)))
    (hinj:Function.Injective (fderiv ℝ θ t)):
    Function.Injective ((mfderiv 𝓘(ℝ) pM A t).prod (mfderiv 𝓘(ℝ) pM B t)):=by
  have hx:=((chart_smooth x) (A t) hAx).contMDiffAt ((chart x).open_source.mem_nhds hAx)
  have hy:=((chart_smooth y) (B t) hBy).contMDiffAt ((chart y).open_source.mem_nhds hBy)
  have heA:(fun s=>(θ s).1)=ᶠ[𝓝 t] (chart x) ∘ A:=he.mono fun _ hs=>congrArg Prod.fst hs
  have heB:(fun s=>(θ s).2)=ᶠ[𝓝 t] (chart y) ∘ B:=he.mono fun _ hs=>congrArg Prod.snd hs
  have hdA:fderiv ℝ (fun s=>(θ s).1) t=
      (mfderiv pM 𝓘(ℝ,Base) (chart x) (A t)).comp (mfderiv 𝓘(ℝ) pM A t):=by
    have h:mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) (fun s=>(θ s).1) t=
        mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) ((chart x) ∘ A) t:=heA.mfderiv_eq
    rw [mfderiv_eq_fderiv,mfderiv_comp t (hx.mdifferentiableAt (by simp))
      (hA.mdifferentiableAt (by simp))] at h
    exact h
  have hdB:fderiv ℝ (fun s=>(θ s).2) t=
      (mfderiv pM 𝓘(ℝ,Base) (chart y) (B t)).comp (mfderiv 𝓘(ℝ) pM B t):=by
    have h:mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) (fun s=>(θ s).2) t=
        mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) ((chart y) ∘ B) t:=heB.mfderiv_eq
    rw [mfderiv_eq_fderiv,mfderiv_comp t (hy.mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp))] at h
    exact h
  have hfst:fderiv ℝ (fun s=>(θ s).1) t=((ContinuousLinearMap.fst ℝ Base Base).comp (fderiv ℝ θ t)):=
    (hθ.differentiableAt (by simp)).hasFDerivAt.fst.fderiv
  have hsnd:fderiv ℝ (fun s=>(θ s).2) t=((ContinuousLinearMap.snd ℝ Base Base).comp (fderiv ℝ θ t)):=
    (hθ.differentiableAt (by simp)).hasFDerivAt.snd.fderiv
  intro a b hab
  apply hinj
  apply Prod.ext
  · change ((ContinuousLinearMap.fst ℝ Base Base).comp (fderiv ℝ θ t)) a=((ContinuousLinearMap.fst ℝ Base Base).comp (fderiv ℝ θ t)) b
    rw [← hfst,hdA]
    exact congrArg (mfderiv pM 𝓘(ℝ,Base) (chart x) (A t)) (congrArg Prod.fst hab)
  · change ((ContinuousLinearMap.snd ℝ Base Base).comp (fderiv ℝ θ t)) a=((ContinuousLinearMap.snd ℝ Base Base).comp (fderiv ℝ θ t)) b
    rw [← hsnd,hdB]
    exact congrArg (mfderiv pM 𝓘(ℝ,Base) (chart y) (B t)) (congrArg Prod.snd hab)
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
lemma zEX (e:OpenPartialHomeomorph X Y)
    (S:Set X) (T:Set Y) (p:X) (hp:p∈ e.source) (hpS:p∈ S)
    (hmatch: ∀ x∈ e.source,x∈ S↔e x∈ T):
    ∃ c:OpenPartialHomeomorph S T,
      (⟨p,hpS⟩:S)∈ c.source∧c.source=((↑) ⁻¹' e.source)∧
      c.target=((↑) ⁻¹' e.target)∧
      (∀ x∈ c.source,(c x).val=e x.val)∧
      (∀ y∈ c.target,(c.symm y).val=e.symm y.val):=by
  classical
  have hpT:e p∈ T:=(hmatch p hp).mp hpS
  have hback (y:T) (hy:y.val∈ e.target):e.symm y.val∈ S:=by
    apply (hmatch _ (e.map_target hy)).mpr
    rw [e.right_inv hy]
    exact y.property
  let F:S→ T:=fun x=>if hx:x.val∈ e.source then
      ⟨e x.val,(hmatch x.val hx).mp x.property⟩ else ⟨e p,hpT⟩
  let G:T→ S:=fun y=>if hy:y.val∈ e.target then
      ⟨e.symm y.val,hback y hy⟩ else ⟨p,hpS⟩
  have hF (x:S) (hx:x.val∈ e.source):(F x).val=e x.val:=by simp [F,hx]
  have hG (y:T) (hy:y.val∈ e.target):(G y).val=e.symm y.val:=by simp [G,hy]
  let c:OpenPartialHomeomorph S T:={
    toFun:=F
    invFun:=G
    source:=(↑) ⁻¹' e.source
    target:=(↑) ⁻¹' e.target
    map_source':=by
      intro x hx
      change (F x).val∈ e.target
      rw [hF x hx]
      exact e.map_source hx
    map_target':=by
      intro y hy
      change (G y).val∈ e.source
      rw [hG y hy]
      exact e.map_target hy
    left_inv':=by
      intro x hx
      apply Subtype.ext
      have hy:(F x).val∈ e.target:=by rw [hF x hx]; exact e.map_source hx
      rw [hG _ hy,hF x hx,e.left_inv hx]
    right_inv':=by
      intro y hy
      apply Subtype.ext
      have hx:(G y).val∈ e.source:=by rw [hG y hy]; exact e.map_target hy
      rw [hF _ hx,hG y hy,e.right_inv hy]
    open_source:=e.open_source.preimage continuous_subtype_val
    open_target:=e.open_target.preimage continuous_subtype_val
    continuousOn_toFun:=by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx=>hx)).congr hF
    continuousOn_invFun:=by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (e.continuousOn_symm.comp continuous_subtype_val.continuousOn (fun _ hy=>hy)).congr hG }
  exact ⟨c,hp,rfl,rfl,hF,hG⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X E:Type*} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
public def zQK:{z:E × ℝ // z.1=0} ≃ₜ ℝ where
  toFun:=fun z=>z.val.2
  invFun:=fun t=>⟨(0,t),rfl⟩
  left_inv:=by
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact z.property.symm
    · rfl
  right_inv:=fun _=>rfl
  continuous_toFun:=continuous_subtype_val.snd
  continuous_invFun:=(continuous_const.prodMk continuous_id).subtype_mk _
lemma ZEu (e:OpenPartialHomeomorph X (E × ℝ))
    (S:Set X) (p:X) (hp:p∈ e.source) (hpS:p∈ S)
    (hmatch: ∀ x∈ e.source,x∈ S↔(e x).1=0):
    ∃ c:OpenPartialHomeomorph S ℝ,(⟨p,hpS⟩:S)∈ c.source:=by
  obtain ⟨a,ha,_,_,_,_⟩:=zEX e S {z | z.1=0} p hp hpS hmatch
  let h:=(zQK (E:=E)).toOpenPartialHomeomorph
  refine ⟨a.trans h,?_⟩
  change (⟨p,hpS⟩:S)∈ a.source∧a ⟨p,hpS⟩∈ h.source
  exact ⟨ha,mem_univ _⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X E:Type*} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
lemma ZEv (e:OpenPartialHomeomorph X (E × ℝ))
    (S:Set X) (p:X) (hp:p∈ e.source) (hpS:p∈ S)
    (hmatch: ∀ x∈ e.source,x∈ S↔(e x).1=0):
    ∃ c:OpenPartialHomeomorph S ℝ,
      (⟨p,hpS⟩:S)∈ c.source∧
      c.source=((↑) ⁻¹' e.source)∧
      c.target={t | (0,t)∈ e.target}∧
      (∀ x∈ c.source,c x=(e x.val).2)∧
      (∀ t∈ c.target,(c.symm t).val=e.symm (0,t)):=by
  obtain ⟨a,ha,has,hat,haf,hag⟩:=
    zEX e S {z | z.1=0} p hp hpS hmatch
  let h:=(zQK (E:=E)).toOpenPartialHomeomorph
  let c:=a.trans h
  have hcs:c.source=a.source:=by
    ext x
    simp [c,h]
  have hct:c.target={t | (0,t)∈ e.target}:=by
    ext t
    simp [c,h,hat,zQK]
  refine ⟨c,?_,hcs.trans has,hct,?_,?_⟩
  · rw [hcs]
    exact ha
  · intro x hx
    change (a x).val.2=(e x.val).2
    rw [haf x (hcs ▸ hx)]
  · intro t ht
    change (a.symm ⟨(0,t),rfl⟩).val=e.symm (0,t)
    apply hag
    rw [hat]
    change (0,t)∈ e.target
    rw [hct] at ht
    exact ht
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma Zgk {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (x y:M) (hxy:x≠ y) (heq:f x=f y)
    (hreg:Function.Surjective (zcX f x y)):
    ∃ c:OpenPartialHomeomorph (zcC f) ℝ,
      (⟨(x,y),hxy,heq⟩:zcC f)∈ c.source∧
      ContMDiffOn 𝓘(ℝ) pM ∞ (fun t=>(c.symm t).val.1) c.target∧
      ContMDiffOn 𝓘(ℝ) pM ∞ (fun t=>(c.symm t).val.2) c.target∧
      (∀ t∈ c.target,Function.Injective
        ((mfderiv 𝓘(ℝ) pM (fun s=>(c.symm s).val.1) t).prod
          (mfderiv 𝓘(ℝ) pM (fun s=>(c.symm s).val.2) t)))∧
      ∃ C:Base × Base→ ℝ,ContDiff ℝ ∞ C∧
        ∀ z∈ c.source,z.val.1∈ (chart x).source∧z.val.2∈ (chart y).source∧
          c z=C (chart x z.val.1,chart y z.val.2):=by
  obtain ⟨U,F,hU,hxU,hUs,hF,heF⟩:=zmk hf x
  obtain ⟨V,G,hV,hyV,hVs,hG,heG⟩:=zmk hf y
  let H:Base × Base→ PT 3:=fun z=>F z.1-G z.2
  have hH:ContDiff ℝ ∞ H:=(hF.comp contDiff_fst).sub (hG.comp contDiff_snd)
  have hD:Function.Surjective (fderiv ℝ H (chart x x,chart y y)):=
    (zq1 x y (hUs hxU) (hVs hyV) hF hG
      (heF.eventuallyEq_of_mem (hU.mem_nhds hxU))
      (heG.eventuallyEq_of_mem (hV.mem_nhds hyV))).mp hreg
  obtain ⟨b,hb,hbf,hbSmooth,hbInv⟩:=zKC hH (chart x x,chart y y) hD
  let R:Set (M × M):=(U ×ˢ V) ∩ {z | z.1≠ z.2}
  have hR:IsOpen R:=(hU.prod hV).inter isClosed_diagonal.isOpen_compl
  let a:=((chart x).prod (chart y)).restrOpen R hR
  let e:=a.trans b
  have hp:(x,y)∈ e.source:=by
    exact ⟨⟨⟨hUs hxU,hVs hyV⟩,⟨⟨hxU,hyV⟩,hxy⟩⟩,hb⟩
  have hmatch: ∀ z∈ e.source,z∈ zcC f↔(e z).1=0:=by
    intro z hz
    have hsrc:z∈ (U ×ˢ V) ∩ {z | z.1≠ z.2}:=hz.1.2
    have hfirst:(e z).1=f z.1-f z.2:=by
      change (b (chart x z.1,chart y z.2)).1=_
      rw [hbf]
      change F (chart x z.1)-G (chart y z.2)=_
      change (F ∘ chart x) z.1-(G ∘ chart y) z.2=_
      rw [← heF hsrc.1.1,← heG hsrc.1.2]
    rw [hfirst,sub_eq_zero]
    exact and_iff_right hsrc.2
  obtain ⟨c,hpc,hcs,hct,hcf,hci⟩:=
    ZEv e (zcC f) (x,y) hp ⟨hxy,heq⟩ hmatch
  let θ:ℝ→ Base × Base:=fun t=>b.symm (0,t)
  let A:ℝ→ M:=fun t=>(chart x).symm (θ t).1
  let B:ℝ→ M:=fun t=>(chart y).symm (θ t).2
  have htE (t:ℝ) (ht:t∈ c.target):(0,t)∈ e.target:=by
    rw [hct] at ht
    exact ht
  have htB (t:ℝ) (ht:t∈ c.target):(0,t)∈ b.target:=(htE t ht).1
  have htA (t:ℝ) (ht:t∈ c.target):θ t∈ a.target:=(htE t ht).2
  have hmapA:MapsTo (fun t=>(θ t).1) c.target (chart x).target:=by
    intro t ht
    exact (htA t ht).1.1
  have hmapB:MapsTo (fun t=>(θ t).2) c.target (chart y).target:=by
    intro t ht
    exact (htA t ht).1.2
  have hθ:ContDiffOn ℝ ∞ θ c.target:=
    hbInv.comp (contDiff_const.prodMk contDiff_id).contDiffOn htB
  have hA:ContMDiffOn 𝓘(ℝ) pM ∞ A c.target:=
    (zd1 x).comp hθ.fst.contMDiffOn hmapA
  have hB:ContMDiffOn 𝓘(ℝ) pM ∞ B c.target:=
    (zd1 y).comp hθ.snd.contMDiffOn hmapB
  have hAB (t:ℝ) (ht:t∈ c.target):(c.symm t).val=(A t,B t):=hci t ht
  have hAeq:EqOn (fun t=>(c.symm t).val.1) A c.target:=
    fun t ht=>congrArg Prod.fst (hAB t ht)
  have hBeq:EqOn (fun t=>(c.symm t).val.2) B c.target:=
    fun t ht=>congrArg Prod.snd (hAB t ht)
  refine ⟨c,hpc,hA.congr hAeq,hB.congr hBeq,?_⟩
  constructor
  · intro t ht
    have hEA:(fun s=>(c.symm s).val.1)=ᶠ[𝓝 t] A:=
      hAeq.eventuallyEq_of_mem (c.open_target.mem_nhds ht)
    have hEB:(fun s=>(c.symm s).val.2)=ᶠ[𝓝 t] B:=
      hBeq.eventuallyEq_of_mem (c.open_target.mem_nhds ht)
    rw [hEA.mfderiv_eq,hEB.mfderiv_eq]
    apply ZHH x y t
      (hA.contMDiffAt (c.open_target.mem_nhds ht))
      (hB.contMDiffAt (c.open_target.mem_nhds ht))
      ((chart x).map_target (hmapA ht)) ((chart y).map_target (hmapB ht))
      (hθ.contDiffAt (c.open_target.mem_nhds ht))
    · filter_upwards [c.open_target.mem_nhds ht] with s hs
      apply Prod.ext
      · exact ((chart x).right_inv (hmapA hs)).symm
      · exact ((chart y).right_inv (hmapB hs)).symm
    · let g:Base × Base→ ℝ:=fun z=>(b z).2
      have hg:ContDiff ℝ ∞ g:=hbSmooth.snd
      have heqθ:g ∘ θ=ᶠ[𝓝 t] id:=by
        filter_upwards [c.open_target.mem_nhds ht] with s hs
        exact congrArg Prod.snd (b.right_inv (htB s hs))
      have hθt:=hθ.differentiableOn (by simp) t ht
      have hd:(fderiv ℝ g (θ t)).comp (fderiv ℝ θ t)=ContinuousLinearMap.id ℝ ℝ:=by
        rw [← fderiv_comp t (hg.differentiable (by simp) _)
          (hθt.differentiableAt (c.open_target.mem_nhds ht)),heqθ.fderiv_eq,fderiv_id]
      intro u v huv
      have hh:=congrArg (fderiv ℝ g (θ t)) huv
      change ((fderiv ℝ g (θ t)).comp (fderiv ℝ θ t)) u=
        ((fderiv ℝ g (θ t)).comp (fderiv ℝ θ t)) v at hh
      simpa only [hd,ContinuousLinearMap.id_apply] using hh
  · refine ⟨(fun z=>(b z).2),hbSmooth.snd,?_⟩
    intro z hz
    have hzs:z.val∈ e.source:=by rw [hcs] at hz; exact hz
    exact ⟨hzs.1.1.1,hzs.1.1.2,hcf z hz⟩
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
public structure zey (f:M→ PT 3) where
  left:M
  right:M
  coord:OpenPartialHomeomorph (zcC f) ℝ
  expression:Base × Base→ ℝ
  expression_smooth:ContDiff ℝ ∞ expression
  source_formula: ∀ z∈ coord.source,
    z.val.1∈ (chart left).source∧z.val.2∈ (chart right).source∧
      coord z=expression (chart left z.val.1,chart right z.val.2)
  inverse_left_smooth:ContMDiffOn 𝓘(ℝ) pM ∞ (fun t=>(coord.symm t).val.1) coord.target
  inverse_right_smooth:ContMDiffOn 𝓘(ℝ) pM ∞ (fun t=>(coord.symm t).val.2) coord.target
  inverse_regular: ∀ t∈ coord.target,Function.Injective
    ((mfderiv 𝓘(ℝ) pM (fun s=>(coord.symm s).val.1) t).prod
      (mfderiv 𝓘(ℝ) pM (fun s=>(coord.symm s).val.2) t))
lemma zKY {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (p:zcC f)
    (hreg:Function.Surjective (zcX f p.val.1 p.val.2)):
    ∃ c:zey f,p∈ c.coord.source:=by
  obtain ⟨c,hp,hA,hB,hpair,C,hC,hform⟩:=Zgk hf
    p.val.1 p.val.2 p.property.1 p.property.2 hreg
  exact ⟨⟨p.val.1,p.val.2,c,C,hC,hform,hA,hB,hpair⟩,hp⟩
namespace zey
variable {f:M→ PT 3}
public def overlap (a b:zey f):Set ℝ:=
  b.coord.target ∩ b.coord.symm ⁻¹' a.coord.source
public def transition (a b:zey f):ℝ→ ℝ:=a.coord ∘ b.coord.symm
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zAz (a b:zey f):IsOpen (a.overlap b):=
  b.coord.continuousOn_symm.isOpen_inter_preimage b.coord.open_target a.coord.open_source
omit [T2Space M] in
lemma zjd (a b:zey f):
    ContDiffOn ℝ ∞ (a.transition b) (a.overlap b):=by
  have hA:=(chart_smooth a.left).comp (b.inverse_left_smooth.mono inter_subset_left)
    (fun t (ht:t∈ a.overlap b)=>(a.source_formula (b.coord.symm t) ht.2).1)
  have hB:=(chart_smooth a.right).comp (b.inverse_right_smooth.mono inter_subset_left)
    (fun t (ht:t∈ a.overlap b)=>(a.source_formula (b.coord.symm t) ht.2).2.1)
  have hC:=a.expression_smooth.comp_contDiffOn (hA.contDiffOn.prodMk hB.contDiffOn)
  apply hC.congr
  intro t ht
  exact (a.source_formula (b.coord.symm t) ht.2).2.2
end zey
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
namespace zey
variable {f:M→ PT 3}
lemma ZtK (c:zey f) {γ:ℝ→ zcC f} {x:ℝ}
    (hc:ContinuousAt γ x) (hx:γ x∈ c.coord.source)
    (hA:ContMDiffAt 𝓘(ℝ) pM ∞ (fun t=>(γ t).val.1) x)
    (hB:ContMDiffAt 𝓘(ℝ) pM ∞ (fun t=>(γ t).val.2) x)
    (hpair:Function.Injective
      ((mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.1) x).prod
        (mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.2) x))):
    ∃ h:ℝ→ ℝ,ContDiffAt ℝ ∞ h x∧deriv h x≠ 0∧
      h x=c.coord (γ x)∧γ=ᶠ[𝓝 x] c.coord.symm ∘ h:=by
  let h:ℝ→ ℝ:=fun t=>c.expression
    (chart c.left (γ t).val.1,chart c.right (γ t).val.2)
  have hsource:=c.source_formula (γ x) hx
  have hleft:=((chart_smooth c.left).contMDiffAt
    ((chart c.left).open_source.mem_nhds hsource.1)).comp x hA
  have hright:=((chart_smooth c.right).contMDiffAt
    ((chart c.right).open_source.mem_nhds hsource.2.1)).comp x hB
  have hh:ContDiffAt ℝ ∞ h x:=c.expression_smooth.contDiffAt.comp x
    (hleft.contDiffAt.prodMk hright.contDiffAt)
  have hnear: ∀ᶠ t in 𝓝 x,γ t∈ c.coord.source:=hc.eventually (c.coord.open_source.mem_nhds hx)
  have he:h=ᶠ[𝓝 x] c.coord ∘ γ:=by
    filter_upwards [hnear] with t ht
    exact (c.source_formula (γ t) ht).2.2.symm
  have hval:h x=c.coord (γ x):=he.eq_of_nhds
  have hinv:γ=ᶠ[𝓝 x] c.coord.symm ∘ h:=by
    filter_upwards [hnear,he] with t ht ht'
    change γ t=c.coord.symm (h t)
    rw [ht']
    exact (c.coord.left_inv ht).symm
  have htarget:h x∈ c.coord.target:=hval ▸ c.coord.map_source hx
  have hDA:=c.inverse_left_smooth.contMDiffAt (c.coord.open_target.mem_nhds htarget)
  have hDB:=c.inverse_right_smooth.contMDiffAt (c.coord.open_target.mem_nhds htarget)
  have heA:(fun t=>(γ t).val.1)=ᶠ[𝓝 x] (fun t=>(c.coord.symm t).val.1) ∘ h:=
    hinv.mono fun _ ht=>congrArg (fun p=>p.val.1) ht
  have heB:(fun t=>(γ t).val.2)=ᶠ[𝓝 x] (fun t=>(c.coord.symm t).val.2) ∘ h:=
    hinv.mono fun _ ht=>congrArg (fun p=>p.val.2) ht
  have hDiffeo:=hh.contMDiffAt.mdifferentiableAt (by simp)
  have hAD:=heA.mfderiv_eq (I:=𝓘(ℝ)) (I':=pM)
  have hBD:=heB.mfderiv_eq (I:=𝓘(ℝ)) (I':=pM)
  rw [mfderiv_comp x (hDA.mdifferentiableAt (by simp)) hDiffeo] at hAD
  rw [mfderiv_comp x (hDB.mdifferentiableAt (by simp)) hDiffeo] at hBD
  refine ⟨h,hh,?_,hval,hinv⟩
  intro hz
  have hhz:HasDerivAt h 0 x:=by
    simpa only [hz] using (hh.differentiableAt (by simp)).hasDerivAt
  have hmf:HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) h x (0:ℝ→L[ℝ] ℝ):=by
    simpa using hhz.hasFDerivAt.hasMFDerivAt
  have hDz:=hmf.mfderiv
  rw [hDz] at hAD hBD
  have hA1:=congrArg (fun L=>L (1:ℝ)) hAD
  have hB1:=congrArg (fun L=>L (1:ℝ)) hBD
  change (mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.1) x) 1=
    (mfderiv 𝓘(ℝ) pM (fun t=>(c.coord.symm t).val.1) (h x)) 0 at hA1
  change (mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.2) x) 1=
    (mfderiv 𝓘(ℝ) pM (fun t=>(c.coord.symm t).val.2) (h x)) 0 at hB1
  rw [map_zero] at hA1 hB1
  have h10:
      ((mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.1) x).prod
        (mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.2) x)) 1=
      ((mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.1) x).prod
        (mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.2) x)) 0:=by
    apply Prod.ext
    · exact hA1.trans (map_zero _).symm
    · exact hB1.trans (map_zero _).symm
  have hn:=hpair h10
  change (1:ℝ)=0 at hn
  exact one_ne_zero hn
end zey
end FS
end SR
end
section
open Set Filter
open scoped Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M]
variable {f:M→ PT 3}
lemma ZDz {C:ℝ→ M × M} {x:ℝ}
    (hC:ContinuousAt C x) (p:zcC f) (hp:p.val=C x)
    (hgood: ∀ᶠ t in 𝓝 x,C t∈ zcC f):
    ∃ γ:ℝ→ zcC f,ContinuousAt γ x∧γ x=p∧
      (fun t=>(γ t).val)=ᶠ[𝓝 x] C:=by
  classical
  let γ:ℝ→ zcC f:=fun t=>
    if ht:C t∈ zcC f then ⟨C t,ht⟩ else p
  have he:(fun t=>(γ t).val)=ᶠ[𝓝 x] C:=by
    filter_upwards [hgood] with t ht
    dsimp only [γ]
    rw [dif_pos ht]
  have hcont:ContinuousAt (fun t=>(γ t).val) x:=hC.congr_of_eventuallyEq he
  have hγ:ContinuousAt γ x:=(Topology.IsInducing.subtypeVal.continuousAt_iff).mpr hcont
  refine ⟨γ,hγ,?_,he⟩
  apply Subtype.ext
  exact he.eq_of_nhds.trans hp.symm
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
namespace zey
variable {f:M→ PT 3}
lemma ZHF (c:zey f) {C:ℝ→ M × M} {x:ℝ}
    (p:zcC f) (hp:p.val=C x) (hpc:p∈ c.coord.source)
    (hA:ContMDiffAt 𝓘(ℝ) pM ∞ (fun t=>(C t).1) x)
    (hB:ContMDiffAt 𝓘(ℝ) pM ∞ (fun t=>(C t).2) x)
    (hpair:Function.Injective
      ((mfderiv 𝓘(ℝ) pM (fun t=>(C t).1) x).prod
        (mfderiv 𝓘(ℝ) pM (fun t=>(C t).2) x)))
    (hgood: ∀ᶠ t in 𝓝 x,C t∈ zcC f):
    ∃ h:ℝ→ ℝ,ContDiffAt ℝ ∞ h x∧deriv h x≠ 0∧
      h x=c.coord p∧C=ᶠ[𝓝 x] (fun t=>(c.coord.symm (h t)).val):=by
  have hC:ContinuousAt C x:=hA.continuousAt.prodMk hB.continuousAt
  obtain ⟨γ,hγ,hγx,he⟩:=ZDz hC p hp hgood
  have heA:(fun t=>(γ t).val.1)=ᶠ[𝓝 x] (fun t=>(C t).1):=
    he.mono fun _ ht=>congrArg Prod.fst ht
  have heB:(fun t=>(γ t).val.2)=ᶠ[𝓝 x] (fun t=>(C t).2):=
    he.mono fun _ ht=>congrArg Prod.snd ht
  have hγA:=hA.congr_of_eventuallyEq heA
  have hγB:=hB.congr_of_eventuallyEq heB
  have hDA:=heA.mfderiv_eq (I:=𝓘(ℝ)) (I':=pM)
  have hDB:=heB.mfderiv_eq (I:=𝓘(ℝ)) (I':=pM)
  have hγpair:Function.Injective
      ((mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.1) x).prod
        (mfderiv 𝓘(ℝ) pM (fun t=>(γ t).val.2) x)):=by
    rw [hDA,hDB]
    exact hpair
  obtain ⟨h,hhs,hhn,hval,hinv⟩:=c.ZtK hγ (hγx ▸ hpc) hγA hγB hγpair
  refine ⟨h,hhs,hhn,by simpa only [hγx] using hval,?_⟩
  filter_upwards [he,hinv] with t ht ht'
  exact ht.symm.trans (congrArg Subtype.val ht')
end zey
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
namespace zey
variable {f:M→ PT 3}
lemma Zgh (c:zey f) {C:ℝ→ M × M}
    {W:Set ℝ} (hW:IsOpen W) (hC:ContMDiffOn 𝓘(ℝ) (pM.prod pM) ∞ C W)
    {x:ℝ} (hx:x∈ W) (p:zcC f) (hp:p.val=C x) (hpc:p∈ c.coord.source)
    (hpair:Function.Injective
      ((mfderiv 𝓘(ℝ) pM (fun t=>(C t).1) x).prod
        (mfderiv 𝓘(ℝ) pM (fun t=>(C t).2) x)))
    (hgood: ∀ᶠ t in 𝓝 x,C t∈ zcC f):
    ∃ (U:Set ℝ) (h:ℝ→ ℝ),IsOpen U∧x∈ U∧U ⊆ W∧
      ContDiffOn ℝ ∞ h U∧deriv h x≠ 0∧h x=c.coord p∧
      C=ᶠ[𝓝 x] (fun t=>(c.coord.symm (h t)).val):=by
  have hA:ContMDiffOn 𝓘(ℝ) pM ∞ (fun t=>(C t).1) W:=
    contMDiff_fst.comp_contMDiffOn hC
  have hB:ContMDiffOn 𝓘(ℝ) pM ∞ (fun t=>(C t).2) W:=
    contMDiff_snd.comp_contMDiffOn hC
  obtain ⟨g,hg,hgn,hgv,hginv⟩:=c.ZHF p hp hpc
    (hA.contMDiffAt (hW.mem_nhds hx)) (hB.contMDiffAt (hW.mem_nhds hx)) hpair hgood
  let U:=W ∩ C ⁻¹' ((chart c.left).source ×ˢ (chart c.right).source)
  have hU:IsOpen U:=hC.continuousOn.isOpen_inter_preimage hW
    ((chart c.left).open_source.prod (chart c.right).open_source)
  have hxU:x∈ U:=by
    refine ⟨hx,?_⟩
    change C x∈ (chart c.left).source ×ˢ (chart c.right).source
    rw [← hp]
    exact ⟨(c.source_formula p hpc).1,(c.source_formula p hpc).2.1⟩
  let h:ℝ→ ℝ:=fun t=>c.expression (chart c.left (C t).1,chart c.right (C t).2)
  have hleft:=(chart_smooth c.left).comp (hA.mono (show U ⊆ W from inter_subset_left)) (fun t (ht:t∈ U)=>ht.2.1)
  have hright:=(chart_smooth c.right).comp (hB.mono (show U ⊆ W from inter_subset_left)) (fun t (ht:t∈ U)=>ht.2.2)
  have hs:ContDiffOn ℝ ∞ h U:=c.expression_smooth.comp_contDiffOn
    (hleft.contDiffOn.prodMk hright.contDiffOn)
  have hgtarget: ∀ᶠ t in 𝓝 x,g t∈ c.coord.target:=
    hg.continuousAt.eventually (c.coord.open_target.mem_nhds (hgv ▸ c.coord.map_source hpc))
  have he:h=ᶠ[𝓝 x] g:=by
    filter_upwards [hginv,hgtarget] with t ht ht'
    change c.expression (chart c.left (C t).1,chart c.right (C t).2)=g t
    rw [ht]
    exact (c.source_formula (c.coord.symm (g t)) (c.coord.map_target ht')).2.2.symm.trans
      (c.coord.right_inv ht')
  refine ⟨U,h,hU,hxU,inter_subset_left,hs,?_,he.eq_of_nhds.trans hgv,?_⟩
  · rw [he.deriv_eq]
    exact hgn
  · filter_upwards [hginv,he] with t ht ht'
    rw [ht']
    exact ht
end zey
end FS
end SR
end
section
open Set Filter
open scoped Topology
namespace SR
namespace FS
variable {N:Type*}
lemma zRj {γ δ:ℝ→ N} {h:ℝ→ ℝ} {l a c d:ℝ}
    (hla:l < a) (hcd:c < d) (hh:DifferentiableAt ℝ h a)
    (hne:deriv h a≠ 0) (ha:h a=c)
    (he:γ=ᶠ[𝓝 a] δ ∘ h)
    (hcross: ∀ s∈ Icc l a,∀ t∈ Ioc c d,γ s≠ δ t):
    0 < deriv h a:=by
  have hsmall: ∀ᶠ t in 𝓝 a,l < t∧h t < d:=
    (eventually_gt_nhds hla).and (hh.continuousAt.eventually (gt_mem_nhds (ha ▸ hcd)))
  have hslope: ∀ᶠ t in 𝓝[<] a,0≤ slope h a t:=by
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht heq hta
    have hc:h t≤ c:=by
      by_contra hc
      exact hcross t ⟨ht.1.le,hta.le⟩ (h t) ⟨lt_of_not_ge hc,ht.2.le⟩ heq
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (ha ▸ hc)) (sub_nonpos.mpr hta.le)
  have hlim:=(hasDerivAt_iff_tendsto_slope_left_right.mp hh.hasDerivAt).1
  exact lt_of_le_of_ne (ge_of_tendsto hlim hslope) hne.symm
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace zey
variable {f:M→ PT 3}
omit [IsManifold pM ∞ M] in
lemma ZU8 (a b:zey f) {t:ℝ} (ht:t∈ a.overlap b):
    a.transition b t∈ b.overlap a:=by
  refine ⟨a.coord.map_source ht.2,?_⟩
  change a.coord.symm (a.coord (b.coord.symm t))∈ b.coord.source
  rw [a.coord.left_inv ht.2]
  exact b.coord.map_target ht.1
omit [IsManifold pM ∞ M] in
lemma ZU7 (a b:zey f) {t:ℝ} (ht:t∈ a.overlap b):
    b.transition a (a.transition b t)=t:=by
  change b.coord (a.coord.symm (a.coord (b.coord.symm t)))=t
  rw [a.coord.left_inv ht.2,b.coord.right_inv ht.1]
lemma ZU6 (a b:zey f) {t:ℝ}
    (ht:t∈ a.overlap b):
    deriv (b.transition a) (a.transition b t) * deriv (a.transition b) t=1:=by
  have hF:DifferentiableAt ℝ (a.transition b) t:=
    ((a.zjd b).contDiffAt ((a.zAz b).mem_nhds ht)).differentiableAt (by simp)
  have hG:DifferentiableAt ℝ (b.transition a) (a.transition b t):=
    ((b.zjd a).contDiffAt ((b.zAz a).mem_nhds
      (a.ZU8 b ht))).differentiableAt (by simp)
  have he:(b.transition a) ∘ (a.transition b)=ᶠ[𝓝 t] id:=by
    filter_upwards [(a.zAz b).mem_nhds ht] with s hs
    exact a.ZU7 b hs
  have hd:=deriv_comp t hG hF
  rw [he.deriv_eq,deriv_id] at hd
  exact hd.symm
lemma ZU5 (a b:zey f) {t:ℝ}
    (ht:t∈ a.overlap b):deriv (a.transition b) t≠ 0:=by
  intro hz
  have h:=a.ZU6 b ht
  rw [hz,mul_zero] at h
  norm_num at h
end zey
end FS
end SR
end
section
open Set Filter
open scoped Topology
namespace SR
namespace FS
variable {N:Type*} [TopologicalSpace N]
lemma ZHu (c:OpenPartialHomeomorph N ℝ) {γ:ℝ→ N}
    {a b:ℝ} (hab:a < b) (hγ:ContinuousOn γ (Icc a b))
    (hinj:InjOn γ (Icc a b)) (hsource:MapsTo γ (Icc a b) c.source):
    ∃ s:ℝ,(s=1 ∨ s= -1)∧
      let u:=s * c (γ a)
      let v:=s * c (γ b)
      u < v∧
      (∀ t∈ Icc u v,s * t∈ c.target)∧
      (fun t=>c.symm (s * t)) '' Icc u v=γ '' Icc a b∧
      (Icc u v).InjOn (fun t=>c.symm (s * t))∧
      c.symm (s * u)=γ a∧c.symm (s * v)=γ b:=by
  have ha:a∈ Icc a b:=left_mem_Icc.mpr hab.le
  have hb:b∈ Icc a b:=right_mem_Icc.mpr hab.le
  have hc:ContinuousOn (fun t=>c (γ t)) (Icc a b):=
    c.continuousOn.comp hγ hsource
  have hi:InjOn (fun t=>c (γ t)) (Icc a b):=
    c.injOn.comp hinj hsource
  have hs: ∃ s:ℝ,(s=1 ∨ s= -1)∧
      StrictMonoOn (fun t=>s * c (γ t)) (Icc a b):=by
    rcases hc.strictMonoOn_of_injOn_Icc' hab.le hi with hm | hm
    · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using hm⟩
    · refine ⟨-1,Or.inr rfl,?_⟩
      intro x hx y hy hxy
      simpa only [neg_one_mul,neg_lt_neg_iff] using hm hx hy hxy
  obtain ⟨s,hs,hm⟩:=hs
  have hss:s*s=1:=by rcases hs with rfl | rfl <;> norm_num
  have hs0:s≠ 0:=by rcases hs with rfl | rfl <;> norm_num
  have himage:(fun t=>s * c (γ t)) '' Icc a b=
      Icc (s*c (γ a)) (s*c (γ b)):=
    (continuousOn_const.mul hc).image_Icc_of_monotoneOn hab.le hm.monotoneOn
  have htarget: ∀ t∈ Icc (s*c (γ a)) (s*c (γ b)),s*t∈ c.target:=by
    intro t ht
    obtain ⟨x,hx,rfl⟩:=himage.symm.subset ht
    simpa only [← mul_assoc,hss,one_mul] using c.map_source (hsource hx)
  refine ⟨s,hs,hm ha hb hab,htarget,?_,?_,?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro y ⟨t,ht,rfl⟩
      obtain ⟨x,hx,rfl⟩:=himage.symm.subset ht
      refine ⟨x,hx,?_⟩
      dsimp only
      rw [← mul_assoc,hss,one_mul,c.left_inv (hsource hx)]
    · rintro y ⟨x,hx,rfl⟩
      refine ⟨s*c (γ x),himage.subset ⟨x,hx,rfl⟩,?_⟩
      dsimp only
      rw [← mul_assoc,hss,one_mul,c.left_inv (hsource hx)]
  · intro x hx y hy he
    exact mul_left_cancel₀ hs0 (c.symm.injOn (htarget x hx) (htarget y hy) he)
  · rw [← mul_assoc,hss,one_mul,c.left_inv (hsource ha)]
  · rw [← mul_assoc,hss,one_mul,c.left_inv (hsource hb)]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
namespace zey
variable {f:M→ PT 3}
lemma zMX (c:zey f) {γ:ℝ→ zcC f}
    {a b:ℝ} (hab:a < b) (hγ:ContinuousOn γ (Icc a b))
    (hinj:InjOn γ (Icc a b)) (hsource:MapsTo γ (Icc a b) c.coord.source):
    ∃ (P:zbF (pM.prod pM) (M × M)) (s:ℝ),
      (s=1 ∨ s= -1)∧
      P.curve=(fun t=>(c.coord.symm (s*t)).val)∧
      P.start=s*c.coord (γ a)∧P.finish=s*c.coord (γ b)∧
      P.curve '' Icc P.start P.finish=(fun t=>(γ t).val) '' Icc a b∧
      P.curve P.start=(γ a).val∧P.curve P.finish=(γ b).val:=by
  obtain ⟨s,hs,hab',htarget,himage,hi,hleft,hright⟩:=
    ZHu c.coord hab hγ hinj hsource
  have hs0:s≠ 0:=by rcases hs with rfl | rfl <;> norm_num
  let V:Set ℝ:=(fun t:ℝ=>s*t) ⁻¹' c.coord.target
  have hV:IsOpen V:=c.coord.open_target.preimage (continuous_const.mul continuous_id)
  have hVsub:Icc (s*c.coord (γ a)) (s*c.coord (γ b)) ⊆ V:=htarget
  have hlin:ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t:ℝ=>s*t):=
    (contDiff_const.mul contDiff_id).contMDiff
  have hA:ContMDiffOn 𝓘(ℝ) pM ∞
      (fun t=>(c.coord.symm (s*t)).val.1) V:=
    c.inverse_left_smooth.comp hlin.contMDiffOn (fun _ ht=>ht)
  have hB:ContMDiffOn 𝓘(ℝ) pM ∞
      (fun t=>(c.coord.symm (s*t)).val.2) V:=
    c.inverse_right_smooth.comp hlin.contMDiffOn (fun _ ht=>ht)
  have hregular: ∀ t∈ V,Function.Injective
      (mfderiv 𝓘(ℝ) (pM.prod pM) (fun t=>(c.coord.symm (s*t)).val) t):=by
    intro t ht
    have hAt:=c.inverse_left_smooth.contMDiffAt (c.coord.open_target.mem_nhds ht)
    have hBt:=c.inverse_right_smooth.contMDiffAt (c.coord.open_target.mem_nhds ht)
    have hDt:=hlin.mdifferentiable (by simp) t
    let e:=Homeomorph.mulLeft₀ s hs0
    have hei:ContDiff ℝ ∞ e.symm:=by
      change ContDiff ℝ ∞ (fun t:ℝ=>s⁻¹*t)
      exact contDiff_const.mul contDiff_id
    have he:e.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ) 𝓘(ℝ):=
      ⟨hlin.mdifferentiable (by simp) |>.mdifferentiableOn,
        hei.contMDiff.mdifferentiable (by simp) |>.mdifferentiableOn⟩
    have hD:Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t:ℝ=>s*t) t):=
      he.mfderiv_injective (mem_univ t)
    have hdA:=(hAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hDt.hasMFDerivAt
    have hdB:=(hBt.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hDt.hasMFDerivAt
    have hd:=(hdA.prodMk hdB).mfderiv
    have hj:Function.Injective
        (((mfderiv 𝓘(ℝ) pM (fun t=>(c.coord.symm t).val.1) (s*t)).comp
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t:ℝ=>s*t) t)).prod
          ((mfderiv 𝓘(ℝ) pM (fun t=>(c.coord.symm t).val.2) (s*t)).comp
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t:ℝ=>s*t) t))):=by
      intro x y hxy
      apply hD
      exact c.inverse_regular (s*t) ht hxy
    exact hd.symm ▸ hj
  let P:zbF (pM.prod pM) (M × M):=
    ⟨_,s*c.coord (γ a),s*c.coord (γ b),hab',V,hV,hVsub,
      hA.prodMk hB,hregular,fun _ hx _ hy he=>hi hx hy (Subtype.val_injective he)⟩
  refine ⟨P,s,hs,rfl,rfl,rfl,?_,?_,?_⟩
  · change (Subtype.val ∘ (fun t=>c.coord.symm (s*t))) ''
      Icc (s*c.coord (γ a)) (s*c.coord (γ b))=(Subtype.val ∘ γ) '' Icc a b
    rw [Set.image_comp,himage,← Set.image_comp]
  · exact congrArg Subtype.val hleft
  · exact congrArg Subtype.val hright
end zey
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
lemma Zgi (e:ℝ ≃ₜ ℝ)
    (hes:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm) (x:ℝ):deriv e x≠ 0:=by
  have heq:e.symm ∘ e=id:=by funext x; exact e.symm_apply_apply x
  have hd:=deriv_comp x ((hei.differentiable (by simp)) (e x)) ((hes.differentiable (by simp)) x)
  rw [heq,deriv_id] at hd
  intro hz
  rw [hz,mul_zero] at hd
  norm_num at hd
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace zey
variable {f:M→ PT 3}
lemma ZOJ (c d:zey f)
    {s t:ℝ} (hs:s=1 ∨ s= -1) (ht:t=1 ∨ t= -1)
    (e:ℝ ≃ₜ ℝ) (hes:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm)
    {x:ℝ} (hx:s*e x∈ d.overlap c):
    ∃ (U:Set ℝ) (h:ℝ→ ℝ),IsOpen U∧x∈ U∧
      ContDiffOn ℝ ∞ h U∧deriv h x≠ 0∧
      h x=t*d.coord (c.coord.symm (s*e x))∧
      (fun u=>c.coord.symm (s*e u))=ᶠ[𝓝 x] (fun u=>d.coord.symm (t*h u)):=by
  let k:ℝ→ ℝ:=fun u=>s*e u
  let U:=k ⁻¹' d.overlap c
  let h:ℝ→ ℝ:=fun u=>t*d.transition c (k u)
  have hk:ContDiff ℝ ∞ k:=contDiff_const.mul hes
  have hU:IsOpen U:=(d.zAz c).preimage hk.continuous
  have hxU:x∈ U:=hx
  have hhs:ContDiffOn ℝ ∞ h U:=contDiffOn_const.mul
    ((d.zjd c).comp hk.contDiffOn (fun _ hu=>hu))
  have hs0:s≠ 0:=by rcases hs with rfl | rfl <;> norm_num
  have ht0:t≠ 0:=by rcases ht with rfl | rfl <;> norm_num
  have htt:t*t=1:=by rcases ht with rfl | rfl <;> norm_num
  have hcD:=((d.zjd c).contDiffAt ((d.zAz c).mem_nhds hx)).differentiableAt (by simp)
  have hd:=((hcD.hasDerivAt.comp x (((hes.differentiable (by simp)) x).hasDerivAt.const_mul s)).const_mul t).deriv
  have hn:deriv h x≠ 0:=by
    change deriv (fun u=>t*d.transition c (s*e u)) x≠ 0
    dsimp only [Function.comp_def] at hd
    rw [hd]
    exact mul_ne_zero ht0 (mul_ne_zero (d.ZU5 c hx)
      (mul_ne_zero hs0 (Zgi e hes hei x)))
  refine ⟨U,h,hU,hxU,hhs,hn,rfl,?_⟩
  filter_upwards [hU.mem_nhds hxU] with u hu
  change c.coord.symm (s*e u)=d.coord.symm (t*(t*d.coord (c.coord.symm (s*e u))))
  rw [← mul_assoc,htt,one_mul,d.coord.left_inv hu.2]
end zey
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
lemma ZDC {h k:ℝ→ ℝ} {U V:Set ℝ} {a b:ℝ}
    (hU:IsOpen U) (hV:IsOpen V) (ha:a∈ U) (hb:b∈ V)
    (hh:ContDiffOn ℝ ∞ h U) (hk:ContDiffOn ℝ ∞ k V)
    (hhn:deriv h a≠ 0) (hkn:deriv k b≠ 0) (heq:h a=k b):
    ∃ H:ℝ→ ℝ,ContDiffOn ℝ ∞ H U∧H a=b∧deriv H a≠ 0∧
      h=ᶠ[𝓝 a] k ∘ H:=by
  have hs: ∃ s:ℝ,(s=1 ∨ s= -1)∧0 < deriv (fun t=>s*k t) b:=by
    by_cases hp:0 < deriv k b
    · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using hp⟩
    · refine ⟨-1,Or.inr rfl,?_⟩
      have hn:=lt_of_le_of_ne (le_of_not_gt hp) hkn
      simpa only [neg_one_mul,deriv.fun_neg] using neg_pos.mpr hn
  obtain ⟨s,hs,hpos⟩:=hs
  have hs0:s≠ 0:=by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨e,hes,hei,hem,heg⟩:=zZN hV
    (contDiffOn_const.mul hk) hb hpos
  have heb:e b=s*k b:=heg.eq_of_nhds
  let H:ℝ→ ℝ:=fun t=>e.symm (s*h t)
  have hHs:ContDiffOn ℝ ∞ H U:=hei.comp_contDiffOn (contDiffOn_const.mul hh)
  have hHa:H a=b:=by
    change e.symm (s*h a)=b
    rw [heq,← heb,e.symm_apply_apply]
  have hD:=((hei.differentiable (by simp) (s*h a)).hasDerivAt.comp a
    (((hh.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasDerivAt.const_mul s)).deriv
  dsimp only [Function.comp_def] at hD
  have hHn:deriv H a≠ 0:=by
    rw [hD]
    exact mul_ne_zero (Zgi e.symm hei hes (s*h a))
      (mul_ne_zero hs0 hhn)
  have hHt:Tendsto H (𝓝 a) (𝓝 b):=hHa ▸ (hHs.continuousOn.continuousAt (hU.mem_nhds ha))
  have hcomp:=heg.comp_tendsto hHt
  refine ⟨H,hHs,hHa,hHn,?_⟩
  filter_upwards [hcomp] with t ht
  change h t=k (H t)
  apply mul_left_cancel₀ hs0
  exact (e.apply_symm_apply (s*h t)).symm.trans ht
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3}
lemma zJd
    (P:zbF (pM.prod pM) (M × M)) {x:ℝ} (hx:x∈ P.domain):
    Function.Injective
      ((mfderiv 𝓘(ℝ) pM (fun t=>(P.curve t).1) x).prod
        (mfderiv 𝓘(ℝ) pM (fun t=>(P.curve t).2) x)):=by
  have hP:=P.smooth.contMDiffAt (P.domain_open.mem_nhds hx)
  have he:=mfderiv_prodMk ((contMDiffAt_fst.comp x hP).mdifferentiableAt (by simp))
    ((contMDiffAt_snd.comp x hP).mdifferentiableAt (by simp))
  exact he ▸ P.regular x hx
variable [IsManifold pM ∞ M] [T2Space M]
lemma zZj
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (P Q:zbF (pM.prod pM) (M × M))
    (p:zcC f) (hp:p.val=P.curve P.finish) (hq:p.val=Q.curve Q.start)
    (hPgood: ∀ᶠ t in 𝓝 P.finish,P.curve t∈ zcC f)
    (hQgood: ∀ᶠ t in 𝓝 Q.start,Q.curve t∈ zcC f)
    (hcross: ∀ u∈ Icc P.start P.finish,∀ v∈ Ioc Q.start Q.finish,P.curve u≠ Q.curve v):
    ∃ (R:zbF (pM.prod pM) (M × M)) (e:ℝ ≃ₜ ℝ),
      ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧StrictMono e∧
      R.start=P.start∧R.finish=e.symm Q.finish∧
      R.curve '' Icc R.start R.finish=P.curve '' Icc P.start P.finish ∪ Q.curve '' Icc Q.start Q.finish∧
      R.curve R.start=P.curve P.start∧R.curve R.finish=Q.curve Q.finish∧
      R.curve=ᶠ[𝓝 R.start] P.curve∧R.curve=ᶠ[𝓝 R.finish] Q.curve ∘ e:=by
  obtain ⟨c,hpc⟩:=zKY hf p (hreg _ _ p.property.1 p.property.2)
  have hxP:P.finish∈ P.domain:=P.interval_subset (right_mem_Icc.mpr P.start_lt_finish.le)
  have hxQ:Q.start∈ Q.domain:=Q.interval_subset (left_mem_Icc.mpr Q.start_lt_finish.le)
  obtain ⟨U,h,hU,haU,_,hhs,hhn,hval,hPinv⟩:=c.Zgh P.domain_open P.smooth
    hxP p hp hpc (zJd P hxP) hPgood
  obtain ⟨V,k,hV,hbV,_,hks,hkn,kval,hQinv⟩:=c.Zgh Q.domain_open Q.smooth
    hxQ p hq hpc (zJd Q hxQ) hQgood
  obtain ⟨H,hHs,hHa,hHn,htrans⟩:=ZDC hU hV haU hbV hhs hks hhn hkn (hval.trans kval.symm)
  have hHt:Tendsto H (𝓝 P.finish) (𝓝 Q.start):=by
    rw [← hHa]
    exact (hHs.contDiffAt (hU.mem_nhds haU)).continuousAt
  have hQcomp:=hQinv.comp_tendsto hHt
  have hmatch:P.curve=ᶠ[𝓝 P.finish] Q.curve ∘ H:=by
    filter_upwards [hPinv,hQcomp,htrans] with t ht ht' he
    change P.curve t=Q.curve (H t)
    rw [ht,he]
    exact ht'.symm
  have hpos:=zRj P.start_lt_finish Q.start_lt_finish
    ((hHs.contDiffAt (hU.mem_nhds haU)).differentiableAt (by simp)) hHn hHa hmatch hcross
  obtain ⟨R,e,hes,hei,hem,hea,hRs,hRf,hRc,hRi⟩:=
    P.join Q hU hHs haU hpos hHa hmatch hcross
  have hcut:P.finish < R.finish:=by
    rw [hRf]
    apply hem.lt_iff_lt.mp
    rw [e.apply_symm_apply,hea]
    exact Q.start_lt_finish
  have hleft:R.curve=ᶠ[𝓝 R.start] P.curve:=by
    rw [hRc]
    exact zz6 P.finish P.curve (Q.curve ∘ e) (hRs ▸ P.start_lt_finish)
  have hright:R.curve=ᶠ[𝓝 R.finish] Q.curve ∘ e:=by
    rw [hRc]
    exact zwP P.finish P.curve (Q.curve ∘ e) hcut
  refine ⟨R,e,hes,hei,hem,hRs,hRf,hRi,?_,?_,hleft,hright⟩
  · exact hleft.eq_of_nhds.trans (congrArg P.curve hRs)
  · have heR:e R.finish=Q.finish:=by rw [hRf,e.apply_symm_apply]
    exact hright.eq_of_nhds.trans (congrArg Q.curve heR)
end FS
end SR
end
section
open Set Filter Topology
namespace SR
namespace FS
variable {X Y A:Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y]
lemma Zhm {f:X→ Y} (hf:Continuous f) {x:X}
    (hfiber: ∀ z,f z=f x→ z=x) {l:Filter A} {g:A→ X}
    (h:Tendsto (f ∘ g) l (𝓝 (f x))):Tendsto g l (𝓝 x):=by
  apply tendsto_nhds.mpr
  intro U hU hxU
  have hclosed:IsClosed (f '' Uᶜ):=(hU.isClosed_compl.isCompact.image hf).isClosed
  have hx:f x∈ (f '' Uᶜ)ᶜ:=by
    rintro ⟨z,hz,he⟩
    exact hz ((hfiber z he) ▸ hxU)
  have hevent:=h (hclosed.isOpen_compl.mem_nhds hx)
  filter_upwards [hevent] with a ha
  by_contra hn
  exact ha ⟨g a,hn,rfl⟩
end FS
end SR
end
section
open Set Topology unitInterval
open scoped Classical
namespace SR
namespace FS
variable {X:Type*}
public def zLK (t:I) (h0:t≠ 0) (h1:t≠ 1):Ioo (0:ℝ) 1:=
  ⟨t.val,by
    constructor
    · apply lt_of_le_of_ne t.property.1
      intro h
      exact h0 (Subtype.ext h.symm)
    · apply lt_of_le_of_ne t.property.2
      intro h
      exact h1 (Subtype.ext h)⟩
public def zqu (F:Ioo (0:ℝ) 1→ X) (x y:X) (t:I):X:=
  if h0:t=0 then x else if h1:t=1 then y else F (zLK t h0 h1)
@[simp] lemma ZG1 (F:Ioo (0:ℝ) 1→ X) (x y:X):
    zqu F x y 0=x:=by simp [zqu]
@[simp] lemma ZG0 (F:Ioo (0:ℝ) 1→ X) (x y:X):
    zqu F x y 1=y:=by simp [zqu]
lemma Zbg (F:Ioo (0:ℝ) 1→ X) (x y:X)
    (t:I) (ht:0 < (t:ℝ)∧(t:ℝ) < 1):
    zqu F x y t=F ⟨t.val,ht⟩:=by
  have h0:t≠ 0:=by intro h; subst t; norm_num at ht
  have h1:t≠ 1:=by intro h; subst t; norm_num at ht
  simp only [zqu,h0,h1,↓reduceDIte]
  rfl
variable [TopologicalSpace X]
lemma ZGZ (F:Ioo (0:ℝ) 1→ X) (hF:Continuous F)
    (x y:X):ContinuousOn (zqu F x y) {t:I | 0 < (t:ℝ)∧(t:ℝ) < 1}:=by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let k:{t:I | 0 < (t:ℝ)∧(t:ℝ) < 1}→ Ioo (0:ℝ) 1:=
    fun t=>⟨t.val.val,t.property⟩
  have hk:Continuous k:=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have he:{t:I | 0 < (t:ℝ)∧(t:ℝ) < 1}.domRestrict (zqu F x y)=F ∘ k:=by
    funext t
    exact Zbg F x y t.val t.property
  rw [he]
  exact hF.comp hk
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
public def zPk (M:Type*):Setoid (M × M) where
  r x y:=x=y ∨ x=y.swap
  iseqv:={
    refl:=fun _=>Or.inl rfl
    symm:=by
      intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h,Prod.swap_swap])
    trans:=by
      intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hxy.trans hyz)
      · exact Or.inr (hxy.trans (congrArg Prod.swap hyz))
      · exact Or.inl (by rw [hxy,hyz,Prod.swap_swap]) }
public abbrev zhF (M:Type*):=Quotient (zPk M)
public def zb9 {M:Type*} (z:M × M):zhF M:=@Quotient.mk' (M × M) (zPk M) z
lemma zq9 {M:Type*} {x y:M × M}:
    zb9 x=zb9 y↔x=y ∨ x=y.swap:=@Quotient.eq'' (M × M) (zPk M) x y
lemma ZWL {M:Type*} (x:M × M):zb9 x.swap=zb9 x:=
  zq9.mpr (Or.inr rfl)
lemma Ziv {M:Type*} (U:Set (M × M)):
    zb9 ⁻¹' (zb9 '' U)=U ∪ Prod.swap ⁻¹' U:=by
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    rcases zq9.mp hxy with h | h
    · exact Or.inl (h ▸ hy)
    · apply Or.inr
      change x.swap∈ U
      rwa [h] at hy
  · rintro (hx | hx)
    · exact ⟨x,hx,rfl⟩
    · exact ⟨x.swap,hx,ZWL x⟩
lemma zta {M:Type*} [TopologicalSpace M]:
    Continuous (zb9:M × M→ zhF M):=continuous_quotient_mk'
lemma zQk {M:Type*} [TopologicalSpace M]:
    IsOpenMap (zb9:M × M→ zhF M):=by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (zb9 ⁻¹' (zb9 '' U))
  rw [Ziv]
  exact hU.union (hU.preimage continuous_swap)
lemma ZWJ {M:Type*} [TopologicalSpace M]:
    IsOpenQuotientMap (zb9:M × M→ zhF M):=
  .of_isOpenMap_isQuotientMap zQk isQuotientMap_quotient_mk'
public instance XIt {M:Type*} [TopologicalSpace M] [T2Space M]:
    T2Space (zhF M):=by
  apply (t2Space_iff_of_isOpenQuotientMap ZWJ).mpr
  have he:{z:(M × M) × (M × M) | zb9 z.1=zb9 z.2}=
      {z | z.1=z.2} ∪ {z | z.1=z.2.swap}:=by
    ext z
    exact zq9
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (continuous_swap.comp continuous_snd))
lemma ZWI {M:Type*} {U V:Set M} (hd:Disjoint U V):
    (U ×ˢ V).InjOn (zb9:M × M→ zhF M):=by
  intro x hx y hy he
  rcases zq9.mp he with he | he
  · exact he
  · exfalso
    have hfst:x.1=y.2:=congrArg Prod.fst he
    exact Set.disjoint_left.mp hd hx.1 (hfst ▸ hy.2)
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
lemma Ziw {M:Type*} [TopologicalSpace M] [T2Space M]
    (p q:M) (hpq:p≠ q):
    ∃ e:OpenPartialHomeomorph (M × M) (zhF M),
      (p,q)∈ e.source∧(∀ z,e z=zb9 z)∧
      ∀ z∈ e.source,z.1≠ z.2:=by
  have:Nonempty (M × M):=⟨(p,q)⟩
  obtain ⟨U,V,hU,hV,hp,hq,hd⟩:=t2_separation hpq
  let E:=(ZWI hd).toPartialEquiv zb9 (U ×ˢ V)
  let e:=OpenPartialHomeomorph.ofContinuousOpen E zta.continuousOn
    zQk (hU.prod hV)
  refine ⟨e,⟨hp,hq⟩,(fun _=>rfl),?_⟩
  intro z hz heq
  exact Set.disjoint_left.mp hd hz.1 (heq ▸ hz.2)
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {M:Type*}
public def zyb (M:Type*):Set (zhF M):=
  {z | ¬ ∃ p:M,zb9 (p,p)=z}
lemma zQj (z:M × M) (p:M):
    zb9 z=zb9 (p,p)↔z=(p,p):=by
  rw [zq9]
  simp only [Prod.swap_prod_mk,or_self]
lemma Ziu (z:M × M):
    zb9 z∈ zyb M↔z.1≠ z.2:=by
  constructor
  · intro hz he
    exact hz ⟨z.1,by rw [show (z.1,z.1)=z from Prod.ext rfl he]⟩
  · intro hz ⟨p,hp⟩
    have he:=(zQj z p).mp hp.symm
    exact hz (by rw [he])
variable [TopologicalSpace M] [T2Space M] [CompactSpace M]
lemma ZWH:
    IsCoveringMapOn (zb9:M × M→ zhF M) (zyb M):=by
  apply IsCoveringMapOn.of_isLocalHomeomorphOn zta
  intro z hz
  have hne:z.1≠ z.2:=(Ziu z).mp hz
  obtain ⟨e,he,heq,_⟩:=Ziw z.1 z.2 hne
  exact ⟨e,he,funext fun z=>(heq z).symm⟩
end FS
end SR
end
section
open Set Topology unitInterval
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
lemma ZG2 (γ:C(I,zhF M))
    (hγ: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ γ t∈ zyb M):
    ∃ F:C(Ioo (0:ℝ) 1,M × M),∀ t,
      zb9 (F t)=γ ⟨t.val,t.property.1.le,t.property.2.le⟩:=by
  let A:=Ioo (0:ℝ) 1
  let a:A:=⟨1/2,by constructor <;> norm_num⟩
  let:ContractibleSpace A:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨a.val,a.property⟩
  let:LocallyPathConnectedSpace A:=isOpen_Ioo.locallyPathConnectedSpace
  let f:C(A,zhF M):=⟨fun t=>γ ⟨t.val,t.property.1.le,t.property.2.le⟩,
    γ.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  obtain ⟨e,he⟩:=Quotient.exists_rep (f a)
  have he':zb9 e=f a:=he
  obtain ⟨F,⟨_,hF⟩,_⟩:=ZWH.existsUnique_continuousMap_lifts f he'
    (fun t=>hγ _ t.property.1 t.property.2)
  exact ⟨F,fun t=>congrFun hF t⟩
end FS
end SR
end
section
open Set Filter Topology unitInterval
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
lemma ZnP (p q:M)
    (γ:Path (zb9 (p,p)) (zb9 (q,q)))
    (hγ: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ γ t∈ zyb M):
    ∃ Γ:Path (p,p) (q,q),∀ t,zb9 (Γ t)=γ t:=by
  obtain ⟨F,hF⟩:=ZG2 γ.toContinuousMap hγ
  let G:=zqu F (p,p) (q,q)
  have hG0:G 0=(p,p):=ZG1 F _ _
  have hG1:G 1=(q,q):=ZG0 F _ _
  have hG: ∀ t,zb9 (G t)=γ t:=by
    intro t
    by_cases h0:t=0
    · subst t
      rw [hG0,γ.source]
    by_cases h1:t=1
    · subst t
      rw [hG1,γ.target]
    have ht:=(zLK t h0 h1).property
    rw [show G t=F ⟨t.val,ht⟩ from Zbg F _ _ t ht]
    exact hF ⟨t.val,ht⟩
  have hbase:Continuous (zb9 ∘ G):=by
    have he:zb9 ∘ G=γ:=funext hG
    rw [he]
    exact γ.continuous
  have hcont:Continuous G:=by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases h0:t=0
    · subst t
      change Tendsto G (𝓝 0) (𝓝 (G 0))
      rw [hG0]
      apply Zhm zta
        (fun z hz=>(zQj z p).mp hz)
      have hc:Tendsto (zb9 ∘ G) (𝓝 (0:I)) (𝓝 (zb9 (G 0))):=hbase.continuousAt
      simpa only [hG0] using hc
    by_cases h1:t=1
    · subst t
      change Tendsto G (𝓝 1) (𝓝 (G 1))
      rw [hG1]
      apply Zhm zta
        (fun z hz=>(zQj z q).mp hz)
      have hc:Tendsto (zb9 ∘ G) (𝓝 (1:I)) (𝓝 (zb9 (G 1))):=hbase.continuousAt
      simpa only [hG1] using hc
    · have ht:=(zLK t h0 h1).property
      have hU:IsOpen {t:I | 0 < (t:ℝ)∧(t:ℝ) < 1}:=
        isOpen_Ioo.preimage continuous_subtype_val
      exact (ZGZ F F.continuous _ _).continuousAt (hU.mem_nhds ht)
  exact ⟨⟨⟨G,hcont⟩,hG0,hG1⟩,hG⟩
lemma ZuT (p q:M)
    (γ:Path (zb9 (p,p)) (zb9 (q,q))) (hinj:Function.Injective γ)
    (hγ: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ γ t∈ zyb M):
    ∃ Γ:Path (p,p) (q,q),IsClosedEmbedding Γ∧ ∀ t,zb9 (Γ t)=γ t:=by
  obtain ⟨Γ,hΓ⟩:=ZnP p q γ hγ
  have hΓinj:Function.Injective Γ:=by
    intro s t h
    apply hinj
    rw [← hΓ s,← hΓ t,h]
  exact ⟨Γ,Γ.continuous.isClosedEmbedding hΓinj,hΓ⟩
end FS
end SR
end
section
open Set Filter Metric Topology
namespace SR
namespace FS
variable (X:Type*) [TopologicalSpace X]
variable {X} [T2Space X]
lemma zZx (c:OpenPartialHomeomorph X ℝ) {p:X}
    (hp:p∈ c.source):
    ∃ (A:zft X) (V:Set X),IsOpen V∧p∈ V∧V ⊆ range A.map∧
      ∃ t:Icc A.left A.right,A.left < (t:ℝ)∧(t:ℝ) < A.right∧A.map t=p∧
        V=A.map '' {u | A.left < (u:ℝ)∧(u:ℝ) < A.right}∧V ⊆ c.source:=by
  obtain ⟨r,hr,hrt⟩:=nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds (c.map_source hp))
  let a:=c p-r
  let b:=c p+r
  have hab:a < b:=by dsimp [a,b]; linarith
  have hinterval:Icc a b ⊆ c.target:=by
    intro t ht
    apply hrt
    rw [mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> dsimp [a,b] at ht <;> linarith [ht.1,ht.2]
  let γ:Icc a b→ X:=fun t=>c.symm t
  have hγcont:Continuous γ:=by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (c.symm.continuousAt (hinterval t.property)).comp continuous_subtype_val.continuousAt
  have hγinj:Function.Injective γ:=by
    intro s t hst
    exact Subtype.ext (c.symm.injOn (hinterval s.property) (hinterval t.property) hst)
  have heq:γ '' {t | a < (t:ℝ)∧(t:ℝ) < b}=c.symm '' Ioo a b:=by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht.1.le,ht.2.le⟩,ht,rfl⟩
  have hV:IsOpen (c.symm '' Ioo a b):=
    c.isOpen_image_symm_of_subset_target isOpen_Ioo (fun _ ht=>hinterval ⟨ht.1.le,ht.2.le⟩)
  let A:zft X:=⟨a,b,hab,γ,hγcont.isClosedEmbedding hγinj,by rw [heq]; exact hV⟩
  refine ⟨A,c.symm '' Ioo a b,hV,?_,?_,?_⟩
  · refine ⟨c p,?_,c.left_inv hp⟩
    constructor <;> dsimp [a,b] <;> linarith
  · rintro z ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,rfl⟩
  · have ht:a < c p∧c p < b:=by constructor <;> dsimp [a,b] <;> linarith
    refine ⟨⟨c p,ht.1.le,ht.2.le⟩,ht.1,ht.2,c.left_inv hp,heq.symm,?_⟩
    rintro z ⟨u,hu,rfl⟩
    exact c.map_target (hinterval ⟨hu.1.le,hu.2.le⟩)
lemma ZC8 (c:OpenPartialHomeomorph X ℝ) {p:X}
    (hp:p∈ c.source):
    ∃ (A:zft X) (V:Set X),IsOpen V∧p∈ V∧V ⊆ range A.map:=by
  obtain ⟨A,V,hV,hpV,hAV,_⟩:=zZx c hp
  exact ⟨A,V,hV,hpV,hAV⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
lemma ZuU {f:X→ Y} (hf:IsEmbedding f)
    {U S:Set X} (hU:IsOpen (f '' U)) (hS:IsOpen S) (hSU:S ⊆ U):
    IsOpen (f '' S):=by
  obtain ⟨V,hV,hVS⟩:=hf.isInducing.isOpen_iff.mp hS
  have heq:f '' S=(f '' U) ∩ V:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hSU hx,rfl⟩,by rw [← hVS] at hx; exact hx⟩
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,by rw [← hVS]; exact hy,rfl⟩
  rw [heq]
  exact hU.inter hV
variable {Z:Type*} [TopologicalSpace Z]
public def zft.zIV (A:zft Z) (u v:ℝ):Set Z:=
  A.map '' {t | u≤ (t:ℝ)∧(t:ℝ)≤ v}
lemma zft.Zbh (A:zft Z) {u v:ℝ}
    (hu:A.left≤ u) (hv:v≤ A.right):IsOpen (A.zgr u v):=by
  apply ZuU A.embedding.isEmbedding A.interior_open
  · exact isOpen_Ioo.preimage continuous_subtype_val
  · intro t ht
    exact ⟨hu.trans_lt ht.1,ht.2.trans_le hv⟩
lemma zft.ZnN (A:zft Z) (u v:ℝ):
    IsCompact (A.zIV u v):=by
  exact (IsClosed.isCompact (isClosed_Icc.preimage continuous_subtype_val)).image A.embedding.continuous
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma zft.zPb (A:zft X) {u v:ℝ}
    (hu:A.left≤ u) (hv:v≤ A.right) (huv:u < v)
    {x:X} (hx:x∈ closure (A.zgr u v)) (hnot:x ∉ A.zgr u v):
    x=A.map ⟨u,hu,huv.le.trans hv⟩ ∨ x=A.map ⟨v,hu.trans huv.le,hv⟩:=by
  have hsub:A.zgr u v ⊆ A.zIV u v:=by
    rintro z ⟨t,ht,rfl⟩
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  have hc:=closure_minimal hsub (A.ZnN u v).isClosed
  obtain ⟨t,ht,rfl⟩:=hc hx
  have hnt: ¬ (u < (t:ℝ)∧(t:ℝ) < v):=fun h=>hnot ⟨t,h,rfl⟩
  rcases eq_or_lt_of_le ht.1 with he | he
  · left
    congr 1
    exact Subtype.ext he.symm
  · right
    have heq:(t:ℝ)=v:=le_antisymm ht.2 (le_of_not_gt fun h=>hnt ⟨he,h⟩)
    congr 1
    exact Subtype.ext heq
omit [T2Space X] in
lemma zft.zGR (A:zft X) {u v:ℝ}
    (hu:A.left≤ u) (hv:v≤ A.right) (huv:u < v):
    IsConnected (A.zgr u v):=by
  let j:Ioo u v→ Icc A.left A.right:=fun t=>
    ⟨t.val,hu.trans t.property.1.le,t.property.2.le.trans hv⟩
  have hj:Continuous j:=continuous_subtype_val.subtype_mk _
  let:ConnectedSpace (Ioo u v):=isConnected_iff_connectedSpace.mp (isConnected_Ioo huv)
  have hconn:IsConnected (range (A.map ∘ j)):=isConnected_range (A.embedding.continuous.comp hj)
  have heq:range (A.map ∘ j)=A.zgr u v:=by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨j t,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t.val,ht⟩,rfl⟩
  rwa [heq] at hconn
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
omit [T2Space X] in
lemma zft.zBI (A:zft X) {u v:ℝ}
    (hu:A.left≤ u) (hv:v≤ A.right) (huv:u < v):
    closure (A.zgr u v)=A.zIV u v:=by
  let S:Set (Icc A.left A.right):={t | u < (t:ℝ)∧(t:ℝ) < v}
  have himage:(Subtype.val '' S:Set ℝ)=Ioo u v:=by
    ext r
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hr
      exact ⟨⟨r,hu.trans hr.1.le,hr.2.le.trans hv⟩,hr,rfl⟩
  have hclosure:closure S={t:Icc A.left A.right | u≤ (t:ℝ)∧(t:ℝ)≤ v}:=by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,himage,closure_Ioo huv.ne]
    rfl
  change closure (A.map '' S)=_
  rw [A.embedding.closure_image_eq,hclosure]
  rfl
lemma zft.ZSP (A:zft X) {u v:ℝ}
    (hu:A.left≤ u) (hv:v≤ A.right) (huv:u < v):
    closure (A.zgr u v) \ A.zgr u v=
      {A.map ⟨u,hu,huv.le.trans hv⟩,A.map ⟨v,hu.trans huv.le,hv⟩}:=by
  apply Subset.antisymm
  · intro x hx
    rcases A.zPb hu hv huv hx.1 hx.2 with h | h
    · exact Or.inl h
    · exact Or.inr (mem_singleton_iff.mpr h)
  · intro x hx
    rw [A.zBI hu hv huv]
    rcases hx with h | h
    · rw [h]
      refine ⟨⟨⟨u,hu,huv.le.trans hv⟩,⟨le_rfl,huv.le⟩,rfl⟩,?_⟩
      rintro ⟨t,ht,he⟩
      have heq:=congrArg Subtype.val (A.embedding.injective he)
      exact (ne_of_gt ht.1) heq
    · have h:=mem_singleton_iff.mp h
      rw [h]
      refine ⟨⟨⟨v,hu.trans huv.le,hv⟩,⟨huv.le,le_rfl⟩,rfl⟩,?_⟩
      rintro ⟨t,ht,he⟩
      have heq:=congrArg Subtype.val (A.embedding.injective he)
      exact (ne_of_lt ht.2) heq
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X]
public def zdz.zhM {V E:Set X} (w:zdz V E):X:=
  w.arc.map ⟨w.lo,w.lower,w.ordered.le.trans w.upper⟩
public def zdz.zhV {V E:Set X} (w:zdz V E):X:=
  w.arc.map ⟨w.hi,w.lower.trans w.ordered.le,w.upper⟩
lemma zdz.Zu2 {V E:Set X} (w:zdz V E):
    w.zhM≠ w.zhV:=by
  intro he
  have ht:=w.arc.embedding.injective he
  exact w.ordered.ne (congrArg Subtype.val ht)
variable [T2Space X]
lemma zdz.frontier_eq {V E:Set X} (w:zdz V E):
    closure E \ E={w.zhM,w.zhV}:=by
  conv_lhs=>rw [w.piece_eq]
  exact w.arc.ZSP w.lower w.upper w.ordered
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X]
lemma Zqy
    {S T V:Set X} (hSo:IsOpen S) (hTo:IsOpen T)
    (hSc:IsPreconnected S) (hTc:IsPreconnected T)
    (hSb:closure S \ S ⊆ V) (hTb:closure T \ T ⊆ V)
    (hSV:Disjoint S V) (hTV:Disjoint T V):S=T ∨ Disjoint S T:=by
  by_cases hd:Disjoint S T
  · exact Or.inr hd
  left
  have hi:(S ∩ T).Nonempty:=not_disjoint_iff_nonempty_inter.mp hd
  have hTS:T ⊆ S:=hTc.subset_of_closure_inter_subset hSo (by simpa only [inter_comm] using hi)
    (by
      intro x hx
      by_contra hn
      exact disjoint_left.mp hTV hx.2 (hSb ⟨hx.1,hn⟩))
  have hST:S ⊆ T:=hSc.subset_of_closure_inter_subset hTo hi
    (by
      intro x hx
      by_contra hn
      exact disjoint_left.mp hSV hx.2 (hTb ⟨hx.1,hn⟩))
  exact Subset.antisymm hST hTS
end FS
end SR
end
section
open Set
namespace SR
namespace FS
public def ztm (S:Finset ℝ) (a b:ℝ):Prop:=
  a∈ S∧b∈ S∧a < b∧ ∀ t∈ S,¬ (a < t∧t < b)
lemma Zv8 (S:Finset ℝ) {x:ℝ} (hx:x ∉ S)
    (hleft: ∃ a∈ S,a < x) (hright: ∃ b∈ S,x < b):
    ∃ a b,ztm S a b∧a < x∧x < b:=by
  classical
  let L:=S.filter (fun a=>a < x)
  let R:=S.filter (fun b=>x < b)
  have hL:L.Nonempty:=by
    obtain ⟨a,ha,hax⟩:=hleft
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hax⟩⟩
  have hR:R.Nonempty:=by
    obtain ⟨b,hb,hxb⟩:=hright
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,hxb⟩⟩
  let a:=L.max' hL
  let b:=R.min' hR
  have ha:a∈ S∧a < x:=Finset.mem_filter.mp (L.max'_mem hL)
  have hb:b∈ S∧x < b:=Finset.mem_filter.mp (R.min'_mem hR)
  refine ⟨a,b,⟨ha.1,hb.1,ha.2.trans hb.2,?_⟩,ha.2,hb.2⟩
  intro t ht hab
  rcases lt_trichotomy t x with htx | rfl | hxt
  · have hta:t≤ a:=L.le_max' t (Finset.mem_filter.mpr ⟨ht,htx⟩)
    linarith [hab.1]
  · exact hx ht
  · have hbt:b≤ t:=R.min'_le t (Finset.mem_filter.mpr ⟨ht,hxt⟩)
    linarith [hab.2]
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X]
lemma ZkH (A:zft X) (V:Set X) (hV:V.Finite):
    ∃ S:Finset ℝ,
      (∀ t:Icc A.left A.right,(t:ℝ)∈ S↔A.map t∈ V)∧
      ∀ r∈ S,A.left≤ r∧r≤ A.right:=by
  classical
  have hpre:(A.map ⁻¹' V).Finite:=hV.preimage A.embedding.injective.injOn
  let R:Set ℝ:=Subtype.val '' (A.map ⁻¹' V)
  have hR:R.Finite:=hpre.image Subtype.val
  refine ⟨hR.toFinset,?_,?_⟩
  · intro t
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨u,hu,he⟩
      change A.map u∈ V at hu
      have hut:u=t:=Subtype.ext he
      simpa only [hut] using hu
    · intro ht
      exact ⟨t,ht,rfl⟩
  · intro r hr
    rw [Set.Finite.mem_toFinset] at hr
    obtain ⟨t,_,rfl⟩:=hr
    exact t.property
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma ZSQ (A:zft X) (V:Set X) (hV:V.Finite)
    (hleft:A.map ⟨A.left,le_rfl,A.ordered.le⟩∈ V)
    (hright:A.map ⟨A.right,A.ordered.le,le_rfl⟩∈ V):
    ∃ S:Finset ℝ,
      (∀ t:Icc A.left A.right,(t:ℝ)∈ S↔A.map t∈ V)∧
      (∀ r∈ S,A.left≤ r∧r≤ A.right)∧
      (∀ x∈ range A.map,x ∉ V→ ∃ u v,
        ztm S u v∧x∈ A.zgr u v)∧
      ∀ u v,ztm S u v→
        IsOpen (A.zgr u v)∧IsConnected (A.zgr u v)∧
        Disjoint (A.zgr u v) V∧closure (A.zgr u v) \ A.zgr u v ⊆ V:=by
  classical
  obtain ⟨S,hS,hbound⟩:=ZkH A V hV
  have hlS:A.left∈ S:=(hS ⟨A.left,le_rfl,A.ordered.le⟩).mpr hleft
  have hrS:A.right∈ S:=(hS ⟨A.right,A.ordered.le,le_rfl⟩).mpr hright
  refine ⟨S,hS,hbound,?_,?_⟩
  · rintro x ⟨t,rfl⟩ hx
    have htS:(t:ℝ) ∉ S:=fun ht=>hx ((hS t).mp ht)
    have hlt:A.left < (t:ℝ):=lt_of_le_of_ne t.property.1 (fun h=>htS (h ▸ hlS))
    have htr:(t:ℝ) < A.right:=lt_of_le_of_ne t.property.2 (fun h=>htS (h.symm ▸ hrS))
    obtain ⟨u,v,huv,hu,hv⟩:=Zv8 S htS ⟨A.left,hlS,hlt⟩ ⟨A.right,hrS,htr⟩
    exact ⟨u,v,huv,t,⟨hu,hv⟩,rfl⟩
  · intro u v huv
    have hu:=hbound u huv.1
    have hv:=hbound v huv.2.1
    have hne:=huv.2.2.1
    have huV:A.map ⟨u,hu⟩∈ V:=(hS ⟨u,hu⟩).mp huv.1
    have hvV:A.map ⟨v,hv⟩∈ V:=(hS ⟨v,hv⟩).mp huv.2.1
    refine ⟨A.Zbh hu.1 hv.2,A.zGR hu.1 hv.2 hne,?_,?_⟩
    · apply disjoint_left.mpr
      rintro x ⟨t,ht,rfl⟩ hxV
      exact huv.2.2.2 t ((hS t).mpr hxV) ht
    · intro x hx
      rcases A.zPb hu.1 hv.2 hne hx.1 hx.2 with he | he
      · exact he ▸ huV
      · exact he ▸ hvV
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X ι:Type*} [TopologicalSpace X] [T2Space X] [Fintype ι]
lemma ZxU (A:ι→ zft X) (V:Set X) (hV:V.Finite)
    (hleft: ∀ i,(A i).map ⟨(A i).left,le_rfl,(A i).ordered.le⟩∈ V)
    (hright: ∀ i,(A i).map ⟨(A i).right,(A i).ordered.le,le_rfl⟩∈ V)
    (hcover:(univ:Set X) ⊆ ⋃ i,range (A i).map):
    ∃ P:Finset (Set X),
      (∀ E∈ P,IsOpen E∧IsConnected E∧Disjoint E V∧closure E \ E ⊆ V)∧
      (∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)∧
      Vᶜ= ⋃ E∈ P,E∧(∀ E∈ P,Nonempty (zdz V E)):=by
  classical
  choose S hS hbound hlocal hp using fun i=>ZSQ (A i) V hV (hleft i) (hright i)
  let L (i:ι):=((S i) ×ˢ (S i)).filter (fun uv=>ztm (S i) uv.1 uv.2)
  let P:=Finset.univ.biUnion fun i=>(L i).image (fun uv=>(A i).zgr uv.1 uv.2)
  have hmem (E:Set X):E∈ P↔ ∃ i u v,
      ztm (S i) u v∧E=(A i).zgr u v:=by
    constructor
    · intro he
      obtain ⟨i,_,hei⟩:=Finset.mem_biUnion.mp he
      obtain ⟨uv,huv,heq⟩:=Finset.mem_image.mp hei
      exact ⟨i,uv.1,uv.2,(Finset.mem_filter.mp huv).2,heq.symm⟩
    · rintro ⟨i,u,v,huv,rfl⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨(u,v),?_,rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huv.1,huv.2.1⟩,huv⟩
  have hprop: ∀ E∈ P,IsOpen E∧IsConnected E∧Disjoint E V∧closure E \ E ⊆ V:=by
    intro E he
    obtain ⟨i,u,v,huv,rfl⟩:=(hmem E).mp he
    exact hp i u v huv
  refine ⟨P,hprop,?_,?_,?_⟩
  · intro E he F hf hne
    have eprop:=hprop E he
    have fprop:=hprop F hf
    exact (Zqy eprop.1 fprop.1
      eprop.2.1.isPreconnected fprop.2.1.isPreconnected eprop.2.2.2 fprop.2.2.2
      eprop.2.2.1 fprop.2.2.1).resolve_left hne
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover (mem_univ x))
      obtain ⟨u,v,huv,hxuv⟩:=hlocal i x hi hx
      exact mem_iUnion₂.mpr ⟨(A i).zgr u v,(hmem _).mpr ⟨i,u,v,huv,rfl⟩,hxuv⟩
    · intro x hx
      obtain ⟨E,hE,hxE⟩:=mem_iUnion₂.mp hx
      exact fun hxV=>disjoint_left.mp (hprop E hE).2.2.1 hxE hxV
  · intro E he
    obtain ⟨i,u,v,huv,rfl⟩:=(hmem E).mp he
    have hu:=hbound i u huv.1
    have hv:=hbound i v huv.2.1
    exact ⟨⟨A i,u,v,hu.1,hv.2,huv.2.2.1,rfl,
      (hS i _).mp huv.1,(hS i _).mp huv.2.1⟩⟩
end FS
end SR
end
section
open Set Filter Metric Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma zYj (c:OpenPartialHomeomorph X (Ici (0:ℝ))) {p:X}
    (hp:p∈ c.source) (hzero:c p=⟨0,by simp⟩):
    ∃ (A:zft X) (V:Set X),IsOpen V∧p∈ V∧V ⊆ range A.map∧
      A.map ⟨A.left,le_rfl,A.ordered.le⟩=p∧
      V \ {p}=A.zgr A.left A.right∧V ⊆ c.source:=by
  let z:Ici (0:ℝ):=⟨0,by simp⟩
  have hcz:c p=z:=hzero
  have hz:z∈ c.target:=by rw [← hcz]; exact c.map_source hp
  obtain ⟨r,hr,hrt⟩:=nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds hz)
  have hT (t:Ici (0:ℝ)) (ht:(t:ℝ)≤ r):t∈ c.target:=by
    apply hrt
    change dist (t:ℝ) (0:ℝ)≤ r
    have ht0:0≤ (t:ℝ):=t.property
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg ht0] using ht
  let j:Icc (0:ℝ) r→ Ici (0:ℝ):=fun t=>⟨t.val,t.property.1⟩
  have hj:Continuous j:=continuous_subtype_val.subtype_mk _
  let γ:Icc (0:ℝ) r→ X:=fun t=>c.symm (j t)
  have hγcont:Continuous γ:=by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (c.symm.continuousAt (hT (j t) t.property.2)).comp hj.continuousAt
  have hγinj:Function.Injective γ:=by
    intro s t hst
    have he:=c.symm.injOn (hT (j s) s.property.2) (hT (j t) t.property.2) hst
    exact Subtype.ext (congrArg (fun u:Ici (0:ℝ)=>(u:ℝ)) he)
  let O:Set (Ici (0:ℝ)):={t | 0 < (t:ℝ)∧(t:ℝ) < r}
  have hO:IsOpen O:=isOpen_Ioo.preimage continuous_subtype_val
  have hOT:O ⊆ c.target:=fun t ht=>hT t ht.2.le
  have heq:γ '' {t | 0 < (t:ℝ)∧(t:ℝ) < r}=c.symm '' O:=by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨j t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t.val,ht.1.le,ht.2.le⟩,ht,rfl⟩
  let A:zft X:=⟨0,r,hr,γ,hγcont.isClosedEmbedding hγinj,
    by rw [heq]; exact c.isOpen_image_symm_of_subset_target hO hOT⟩
  let W:Set (Ici (0:ℝ)):={t | (t:ℝ) < r}
  have hW:IsOpen W:=isOpen_Iio.preimage continuous_subtype_val
  have hWT:W ⊆ c.target:=fun t ht=>hT t ht.le
  refine ⟨A,c.symm '' W,c.isOpen_image_symm_of_subset_target hW hWT,?_,?_,?_,?_,?_⟩
  · refine ⟨z,hr,?_⟩
    rw [← hcz,c.left_inv hp]
  · rintro x ⟨t,ht,rfl⟩
    exact ⟨⟨t.val,t.property,ht.le⟩,rfl⟩
  · change c.symm (j ⟨0,le_rfl,hr.le⟩)=p
    change c.symm z=p
    rw [← hcz,c.left_inv hp]
  · apply Subset.antisymm
    · rintro x ⟨⟨t,ht,rfl⟩,hne⟩
      have htpos:0 < (t:ℝ):=by
        have ht0:0≤ (t:ℝ):=t.property
        apply lt_of_le_of_ne ht0
        intro he
        have htz:t=z:=Subtype.ext he.symm
        apply hne
        change c.symm t=p
        rw [htz,← hcz,c.left_inv hp]
      exact ⟨⟨t.val,t.property,ht.le⟩,⟨htpos,ht⟩,rfl⟩
    · rintro x ⟨t,ht,rfl⟩
      refine ⟨⟨j t,ht.2,rfl⟩,?_⟩
      intro he
      change c.symm (j t)=p at he
      have heq:j t=z:=c.symm.injOn (hT (j t) t.property.2) hz (by
        rw [he,← hcz,c.left_inv hp])
      have hv:=congrArg (fun s:Ici (0:ℝ)=>(s:ℝ)) heq
      have ht0:(t:ℝ)=0:=hv
      exact (ne_of_gt ht.1) ht0
  · rintro x ⟨t,ht,rfl⟩
    exact c.map_target (hWT ht)
lemma ZAG (c:OpenPartialHomeomorph X (Ici (0:ℝ))) {p:X}
    (hp:p∈ c.source) (hzero:c p=⟨0,by simp⟩):
    ∃ (A:zft X) (V:Set X),IsOpen V∧p∈ V∧V ⊆ range A.map:=by
  obtain ⟨A,V,hV,hpV,hAV,_,_,_⟩:=zYj c hp hzero
  exact ⟨A,V,hV,hpV,hAV⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
lemma Zyc
    (hchart: ∀ x:X,
      (∃ c:OpenPartialHomeomorph X ℝ,x∈ c.source) ∨
      (∃ c:OpenPartialHomeomorph X (Ici (0:ℝ)),x∈ c.source∧c x=⟨0,by simp⟩)):
    ∃ (A:X→ zft X) (V:X→ Set X) (s:Finset X),
      (∀ x,IsOpen (V x)∧x∈ V x∧V x ⊆ range (A x).map)∧
      (univ:Set X) ⊆ ⋃ x∈ s,V x:=by
  classical
  have hex (x:X): ∃ (A:zft X) (V:Set X),
      IsOpen V∧x∈ V∧V ⊆ range A.map:=by
    rcases hchart x with ⟨c,hc⟩ | ⟨c,hc,hc0⟩
    · exact ZC8 c hc
    · exact ZAG c hc hc0
  choose A V hV hxV hsub using hex
  obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover V hV
    (fun x _=>mem_iUnion.mpr ⟨x,hxV x⟩)
  exact ⟨A,V,s,fun x=>⟨hV x,hxV x,hsub x⟩,hs⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
lemma zSM (D:Set X) (hD:D.Finite)
    (hchart: ∀ x:X,
      (∃ c:OpenPartialHomeomorph X ℝ,x∈ c.source) ∨
      (∃ c:OpenPartialHomeomorph X (Ici (0:ℝ)),x∈ c.source∧c x=⟨0,by simp⟩)):
    ∃ (V:Set X) (P:Finset (Set X)),V.Finite∧D ⊆ V∧
      (∀ E∈ P,IsOpen E∧IsConnected E∧Disjoint E V∧closure E \ E ⊆ V)∧
      (∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)∧Vᶜ= ⋃ E∈ P,E∧(∀ E∈ P,Nonempty (zdz V E)):=by
  classical
  obtain ⟨A,W,s,hW,hs⟩:=Zyc hchart
  let A':s→ zft X:=fun i=>A i.val
  let l:s→ X:=fun i=>(A' i).map ⟨(A' i).left,le_rfl,(A' i).ordered.le⟩
  let r:s→ X:=fun i=>(A' i).map ⟨(A' i).right,(A' i).ordered.le,le_rfl⟩
  let V:=D ∪ (range l ∪ range r)
  have hV:V.Finite:=hD.union ((finite_range l).union (finite_range r))
  have hcover:(univ:Set X) ⊆ ⋃ i:s,range (A' i).map:=by
    intro x hx
    obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,(hW i).2.2 hxi⟩
  obtain ⟨P,hP,hd,hc,hE⟩:=ZxU A' V hV
    (fun i=>Or.inr (Or.inl (mem_range_self i)))
    (fun i=>Or.inr (Or.inr (mem_range_self i))) hcover
  exact ⟨V,P,hV,subset_union_left,hP,hd,hc,hE⟩
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X]
lemma ZWq (V:Set X) (P:Finset (Set X))
    (hP: ∀ E∈ P,IsOpen E∧Disjoint E V∧closure E \ E ⊆ V)
    (hdis: ∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)
    (hcover:Vᶜ= ⋃ E∈ P,E) {p:X} (hp:p∈ V)
    {W:Set X} (hW:IsOpen W) (hpW:p∈ W)
    (hS:IsConnected (W \ {p})) (hSV:W \ {p} ⊆ Vᶜ)
    (hpS:p∈ closure (W \ {p})):
    ∃ E∈ P,p∈ closure E∧ ∀ F∈ P,p∈ closure F→ F=E:=by
  classical
  obtain ⟨x,hx⟩:=hS.nonempty
  have hxV:=hSV hx
  rw [hcover] at hxV
  obtain ⟨E,hE,hxE⟩:=mem_iUnion₂.mp hxV
  have hSE:W \ {p} ⊆ E:=
    hS.isPreconnected.subset_of_closure_inter_subset (hP E hE).1 ⟨x,hx,hxE⟩ (by
      intro y hy
      by_contra hn
      exact hSV hy.2 ((hP E hE).2.2 ⟨hy.1,hn⟩))
  refine ⟨E,hE,(closure_mono hSE) hpS,?_⟩
  intro F hF hpF
  obtain ⟨y,hyW,hyF⟩:=(mem_closure_iff.mp hpF) W hW hpW
  have hne:y≠ p:=by
    intro he
    exact disjoint_left.mp (hP F hF).2.1 hyF (he ▸ hp)
  have hyE:=hSE ⟨hyW,by simpa only [mem_singleton_iff] using hne⟩
  by_contra hFE
  exact disjoint_left.mp (hdis F hF E hE hFE) hyF hyE
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma ZAH
    (c:OpenPartialHomeomorph X (Ici (0:ℝ))) {p:X}
    (hp:p∈ c.source) (hzero:c p=⟨0,by simp⟩)
    (V:Set X) (hV:V.Finite):
    ∃ W:Set X,IsOpen W∧p∈ W∧IsConnected (W \ {p})∧
      W \ {p} ⊆ Vᶜ∧p∈ closure (W \ {p}):=by
  have hD:IsClosed (V \ {p}):=(hV.subset sdiff_subset).isClosed
  let U:Set X:=(V \ {p})ᶜ
  have hU:IsOpen U:=hD.isOpen_compl
  have hpU:p∈ U:=by
    rintro ⟨_,hn⟩
    exact hn rfl
  let e:=c.restrOpen U hU
  have hpe:p∈ e.source:=⟨hp,hpU⟩
  have he0:e p=⟨0,by simp⟩:=hzero
  obtain ⟨A,W,hW,hpW,_,hleft,hWS,hWe⟩:=zYj e hpe he0
  refine ⟨W,hW,hpW,?_,?_,?_⟩
  · rw [hWS]
    exact A.zGR le_rfl le_rfl A.ordered
  · rintro x ⟨hxW,hxp⟩ hxV
    exact (hWe hxW).2 ⟨hxV,hxp⟩
  · rw [hWS,A.zBI le_rfl le_rfl A.ordered]
    exact ⟨⟨A.left,le_rfl,A.ordered.le⟩,⟨le_rfl,A.ordered.le⟩,hleft⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma ZlO (V:Set X) (hV:V.Finite) (P:Finset (Set X))
    (hP: ∀ E∈ P,IsOpen E∧Disjoint E V∧closure E \ E ⊆ V)
    (hdis: ∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)
    (hcover:Vᶜ= ⋃ E∈ P,E) {p:X} (hp:p∈ V)
    (c:OpenPartialHomeomorph X (Ici (0:ℝ))) (hc:p∈ c.source)
    (hc0:c p=⟨0,by simp⟩):
    ∃ E∈ P,p∈ closure E∧ ∀ F∈ P,p∈ closure F→ F=E:=by
  obtain ⟨W,hW,hpW,hS,hSV,hpS⟩:=ZAH c hc hc0 V hV
  exact ZWq V P hP hdis hcover hp hW hpW hS hSV hpS
end FS
end SR
end
section
open Set
open scoped Classical
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X]
public def zi3 (V:Set X) (P:Finset (Set X)):SimpleGraph (V ⊕ P) where
  Adj a b:=match a,b with
    | Sum.inl v,Sum.inr E=>v.val∈ closure E.val
    | Sum.inr E,Sum.inl v=>v.val∈ closure E.val
    | _,_=>False
  symm:=⟨by rintro (v|E) (w|F) h <;> exact h⟩
  loopless:=⟨by rintro (v|E) h <;> exact h⟩
@[simp] lemma XgI (V:Set X) (P:Finset (Set X)) (v:V) (E:P):
    (zi3 V P).Adj (Sum.inl v) (Sum.inr E)↔v.val∈ closure E.val:=Iff.rfl
lemma zX9 {A:Type*} (G:SimpleGraph A) [Fintype A]
    (p a b:A) (hne:a≠ b) (ha:G.Adj p a) (hb:G.Adj p b)
    (hall: ∀ z,G.Adj p z→ z=a ∨ z=b):G.degree p=2:=by
  classical
  have hs:G.neighborSet p={a,b}:=by
    ext z
    constructor
    · exact hall z
    · rintro (rfl | hz)
      · exact ha
      · exact (mem_singleton_iff.mp hz) ▸ hb
  have hfn:G.neighborFinset p={a,b}:=by
    ext z
    simp only [SimpleGraph.mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
    have hz:z∈ G.neighborSet p↔z∈ ({a,b}:Set A):=by rw [hs]
    simpa only [SimpleGraph.mem_neighborSet,Set.mem_insert_iff,Set.mem_singleton_iff] using hz
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hfn,Finset.card_pair hne]
lemma Ztu (V:Set X) (P:Finset (Set X)) [Fintype V]
    (v:V) (h: ∃ E∈ P,v.val∈ closure E∧
      ∀ F∈ P,v.val∈ closure F→ F=E):
    (zi3 V P).degree (Sum.inl v)=1:=by
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  obtain ⟨E,hE,hv,huniq⟩:=h
  refine ⟨Sum.inr ⟨E,hE⟩,hv,?_⟩
  rintro (w|F) hw
  · exact False.elim hw
  · exact congrArg Sum.inr (Subtype.ext (huniq F.val F.property hw))
lemma Ztv (V:Set X) (P:Finset (Set X)) [Fintype V]
    (v:V) (h: ∃ E∈ P,∃ F∈ P,E≠ F∧v.val∈ closure E∧v.val∈ closure F∧
      ∀ G∈ P,v.val∈ closure G→ G=E ∨ G=F):
    (zi3 V P).degree (Sum.inl v)=2:=by
  obtain ⟨E,hE,F,hF,hne,hvE,hvF,hall⟩:=h
  apply zX9 (zi3 V P) (Sum.inl v)
    (Sum.inr ⟨E,hE⟩) (Sum.inr ⟨F,hF⟩)
  · intro he
    exact hne (congrArg (fun z:P=>z.val) (Sum.inr.inj he))
  · exact hvE
  · exact hvF
  · rintro (w|G) hg
    · exact False.elim hg
    · rcases hall G.val G.property hg with he | he
      · exact Or.inl (congrArg Sum.inr (Subtype.ext he))
      · exact Or.inr (congrArg Sum.inr (Subtype.ext he))
variable [T2Space X]
lemma Ztw (V:Set X) (P:Finset (Set X)) [Fintype V]
    (E:P) (hdis:Disjoint E.val V) (w:zdz V E.val):
    (zi3 V P).degree (Sum.inr E)=2:=by
  let l:V:=⟨w.zhM,w.left_mem⟩
  let r:V:=⟨w.zhV,w.right_mem⟩
  have hboundary: ∀ x∈ V,x∈ closure E.val↔x=w.zhM ∨ x=w.zhV:=by
    intro x hxV
    have hn:x ∉ E.val:=fun h=>disjoint_left.mp hdis h hxV
    have h:=w.frontier_eq
    constructor
    · intro hx
      have hb:x∈ closure E.val \ E.val:=⟨hx,hn⟩
      rw [h] at hb
      simpa only [mem_insert_iff,mem_singleton_iff] using hb
    · intro hx
      have hb:x∈ closure E.val \ E.val:=by
        rw [h]
        simpa only [mem_insert_iff,mem_singleton_iff] using hx
      exact hb.1
  apply zX9 (zi3 V P) (Sum.inr E) (Sum.inl l) (Sum.inl r)
  · intro he
    exact w.Zu2 (congrArg (fun z:V=>z.val) (Sum.inl.inj he))
  · exact (hboundary _ w.left_mem).mpr (Or.inl rfl)
  · exact (hboundary _ w.right_mem).mpr (Or.inr rfl)
  · rintro (v|F) hv
    · rcases (hboundary _ v.property).mp hv with he | he
      · exact Or.inl (congrArg Sum.inl (Subtype.ext he))
      · exact Or.inr (congrArg Sum.inl (Subtype.ext he))
    · exact False.elim hv
end FS
end SR
end
section
open Set
open scoped Classical
namespace SR
namespace FS
lemma Zue {A:Type*} [Fintype A]
    (G:SimpleGraph A) (hdegrees: ∀ x,G.degree x=1 ∨ G.degree x=2)
    (p:A) (hp:G.degree p=1):
    ∃ q:A,q≠ p∧G.degree q=1∧Nonempty (G.Path p q):=by
  classical
  let C:Set A:={x | G.Reachable p x}
  let H:=G.induce C
  let p':C:=⟨p,SimpleGraph.Reachable.rfl⟩
  have hdegree (x:C):H.degree x=G.degree x.val:=
    G.degree_induce_of_neighborSet_subset (fun _ hy=>x.property.trans hy.reachable)
  have hodd:Odd (H.degree p'):=by rw [hdegree,hp]; decide
  obtain ⟨q,hne,hq⟩:=H.exists_ne_odd_degree_of_exists_odd_degree p' hodd
  have hqp:q.val≠ p:=by
    intro he
    exact hne (Subtype.ext he)
  have hq1:G.degree q.val=1:=by
    rw [hdegree] at hq
    rcases hdegrees q.val with h | h
    · exact h
    · rw [h] at hq
      norm_num at hq
  obtain ⟨w,hw⟩:=q.property.exists_isPath
  exact ⟨q.val,hqp,hq1,⟨⟨w,hw⟩⟩⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
lemma zKD (f:X→ Y) (hf:IsEmbedding f) (p:X)
    {V:Set Y} (hV:IsOpen V) (hpV:f p∈ V) (hsub:V ⊆ range f):
    ∃ c:OpenPartialHomeomorph Y X,f p∈ c.source∧c (f p)=p:=by
  let:Nonempty X:=⟨p⟩
  let a:=hf.toPartialHomeomorph f
  have hback (y:Y) (hy:y∈ V):f (a.symm y)=y:=
    hf.toPartialHomeomorph_right_inv f (hsub hy)
  let e:OpenPartialHomeomorph X Y:={
    toFun:=f
    invFun:=a.symm
    source:=f ⁻¹' V
    target:=V
    map_source':=fun _ hx=>hx
    map_target':=by
      intro y hy
      change f (a.symm y)∈ V
      rwa [hback y hy]
    left_inv':=fun x _=>hf.toPartialHomeomorph_left_inv f
    right_inv':=hback
    continuousOn_toFun:=hf.continuous.continuousOn
    continuousOn_invFun:=by
      apply a.continuousOn_symm.mono
      intro y hy
      change y∈ f '' univ
      simpa only [image_univ] using hsub hy
    open_source:=hV.preimage hf.continuous
    open_target:=hV }
  exact ⟨e.symm,hpV,hf.toPartialHomeomorph_left_inv f⟩
end FS
end SR
end
section
open Set
namespace SR
namespace FS
lemma zYR {f:ℝ→ ℝ} {a b x:ℝ}
    (hx:x∈ Ioo a b) (hf:ContinuousOn f (Ioo a b)) (hi:InjOn f (Ioo a b))
    (hm: ∀ y∈ Ioo a b,f x≤ f y):False:=by
  rcases hf.strictMonoOn_of_injOn_Ioo (hx.1.trans hx.2) hi with hmono | hanti
  · let y:=(a+x)/2
    have hy:y∈ Ioo a b:=by constructor <;> dsimp [y] <;> linarith [hx.1,hx.2]
    have hyx:y < x:=by dsimp [y]; linarith [hx.1]
    exact (not_lt_of_ge (hm y hy)) (hmono hy hx hyx)
  · let y:=(x+b)/2
    have hy:y∈ Ioo a b:=by constructor <;> dsimp [y] <;> linarith [hx.1,hx.2]
    have hxy:x < y:=by dsimp [y]; linarith [hx.2]
    exact (not_lt_of_ge (hm y hy)) (hanti hx hy hxy)
lemma ZBy {f:ℝ→ ℝ} {a b x:ℝ}
    (hx:x∈ Ioo a b) (hf:ContinuousOn f (Ioo a b)) (hi:InjOn f (Ioo a b))
    (hm: ∀ y∈ Ioo a b,f y≤ f x):False:=by
  apply zYR (f:= -f) hx hf.neg
  · intro y hy z hz he
    exact hi hy hz (neg_injective he)
  · intro y hy
    exact neg_le_neg (hm y hy)
end FS
end SR
end
section
open Set Filter Metric Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X]
lemma zZy
    (d:OpenPartialHomeomorph X ℝ) {a b:ℝ}
    (c:OpenPartialHomeomorph X (Icc a b)) {p:X}
    (hd:p∈ d.source) (hc:p∈ c.source)
    (hend:(c p:ℝ)=a ∨ (c p:ℝ)=b):False:=by
  let t₀:=d p
  let U:=d.target ∩ d.symm ⁻¹' c.source
  have hU:IsOpen U:=d.isOpen_inter_preimage_symm c.open_source
  have hpU:t₀∈ U:=by
    exact ⟨d.map_source hd,by change d.symm (d p)∈ c.source; rwa [d.left_inv hd]⟩
  obtain ⟨r,hr,hsub⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  let J:=Ioo (t₀-r) (t₀+r)
  have hJU:J ⊆ U:=by
    intro t ht
    apply hsub
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> dsimp [J] at ht <;> linarith [ht.1,ht.2]
  let f:ℝ→ ℝ:=fun t=>(c (d.symm t):ℝ)
  have hf:ContinuousOn f J:=
    continuous_subtype_val.continuousOn.comp
      (c.continuousOn.comp (d.continuousOn_symm.mono (fun t ht=>(hJU ht).1))
        (fun t ht=>(hJU ht).2)) (fun _ _=>mem_univ _)
  have hi:InjOn f J:=by
    intro t ht u hu he
    apply d.symm.injOn (hJU ht).1 (hJU hu).1
    apply c.injOn (hJU ht).2 (hJU hu).2
    exact Subtype.ext he
  have ht₀:t₀∈ J:=by
    change t₀-r < t₀∧t₀ < t₀+r
    constructor <;> linarith
  have hfp:f t₀=(c p:ℝ):=by dsimp [f,t₀]; rw [d.left_inv hd]
  rcases hend with hend | hend
  · apply zYR ht₀ hf hi
    intro t _
    rw [hfp,hend]
    exact (c (d.symm t)).property.1
  · apply ZBy ht₀ hf hi
    intro t _
    rw [hfp,hend]
    exact (c (d.symm t)).property.2
lemma Zol
    (d:OpenPartialHomeomorph X ℝ) {a b:ℝ} (hab:a≤ b)
    (γ:Icc a b→ X) (hγ:IsEmbedding γ) {p:X} (hp:p∈ d.source)
    (hend:p=γ ⟨a,le_rfl,hab⟩ ∨ p=γ ⟨b,hab,le_rfl⟩):
    p ∉ interior (range γ):=by
  intro hpin
  rcases hend with hend | hend
  · obtain ⟨c,hc,hcp⟩:=zKD γ hγ ⟨a,le_rfl,hab⟩
      isOpen_interior (hend ▸ hpin) interior_subset
    apply zZy d c hp (hend.symm ▸ hc)
    left
    rw [hend,hcp]
  · obtain ⟨c,hc,hcp⟩:=zKD γ hγ ⟨b,hab,le_rfl⟩
      isOpen_interior (hend ▸ hpin) interior_subset
    apply zZy d c hp (hend.symm ▸ hc)
    right
    rw [hend,hcp]
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma zdz.zFn {V E:Set X} (w:zdz V E):
    IsClosedEmbedding w.param:=by
  let j:Icc w.lo w.hi→ Icc w.arc.left w.arc.right:=fun t=>
    ⟨t.val,w.lower.trans t.property.1,t.property.2.trans w.upper⟩
  have hj:Continuous j:=continuous_subtype_val.subtype_mk _
  have hc:Continuous w.param:=w.arc.embedding.continuous.comp hj
  apply hc.isClosedEmbedding
  intro s t hst
  have he:=w.arc.embedding.injective hst
  exact Subtype.ext (congrArg (fun u:Icc w.arc.left w.arc.right=>(u:ℝ)) he)
omit [T2Space X] in
lemma zdz.zMZ {V E:Set X} (w:zdz V E):
    range w.param=closure E:=by
  conv_rhs=>rw [w.piece_eq,w.arc.zBI w.lower w.upper w.ordered]
  apply Subset.antisymm
  · rintro x ⟨t,rfl⟩
    exact ⟨⟨t.val,w.lower.trans t.property.1,t.property.2.trans w.upper⟩,t.property,rfl⟩
  · rintro x ⟨t,ht,rfl⟩
    exact ⟨⟨t.val,ht⟩,rfl⟩
lemma zdz.ZzB {V E:Set X} (w:zdz V E)
    (d:OpenPartialHomeomorph X ℝ) {p:X} (hp:p∈ d.source)
    (hb:p∈ closure E \ E):p ∉ interior (closure E):=by
  have hend:p=w.param ⟨w.lo,le_rfl,w.ordered.le⟩ ∨
      p=w.param ⟨w.hi,w.ordered.le,le_rfl⟩:=by
    rw [w.frontier_eq] at hb
    rcases hb with h | h
    · exact Or.inl h
    · exact Or.inr (mem_singleton_iff.mp h)
  rw [← w.zMZ]
  exact Zol d w.ordered.le w.param w.zFn.isEmbedding hp hend
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma ZC9
    (c:OpenPartialHomeomorph X ℝ) {p:X} (hp:p∈ c.source)
    (V:Set X) (hV:V.Finite):
    ∃ W S T:Set X,IsOpen W∧p∈ W∧IsConnected S∧IsConnected T∧
      Disjoint S T∧W \ {p}=S ∪ T∧S ∪ T ⊆ Vᶜ∧
      p∈ closure S∧p∈ closure T:=by
  have hD:IsClosed (V \ {p}):=(hV.subset sdiff_subset).isClosed
  let U:Set X:=(V \ {p})ᶜ
  have hU:IsOpen U:=hD.isOpen_compl
  have hpU:p∈ U:=by rintro ⟨_,hn⟩; exact hn rfl
  let e:=c.restrOpen U hU
  obtain ⟨A,W,hW,hpW,_,t,hlt,htr,htp,heq,hWe⟩:=zZx e ⟨hp,hpU⟩
  let S:=A.zgr A.left t.val
  let T:=A.zgr t.val A.right
  have hsplit:W \ {p}=S ∪ T:=by
    rw [heq]
    apply Subset.antisymm
    · rintro x ⟨⟨u,hu,rfl⟩,hne⟩
      have hut:u≠ t:=by intro h; apply hne; rw [h,htp]; rfl
      have hval:(u:ℝ)≠ (t:ℝ):=fun h=>hut (Subtype.ext h)
      rcases lt_or_gt_of_ne hval with h | h
      · exact Or.inl ⟨u,⟨hu.1,h⟩,rfl⟩
      · exact Or.inr ⟨u,⟨h,hu.2⟩,rfl⟩
    · intro x hx
      rcases hx with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
      · refine ⟨⟨u,⟨hu.1,hu.2.trans htr⟩,rfl⟩,?_⟩
        intro he
        have he':A.map u=A.map t:=by simpa only [mem_singleton_iff,htp] using he
        have hu':=congrArg Subtype.val (A.embedding.injective he')
        exact (ne_of_lt hu.2) hu'
      · refine ⟨⟨u,⟨hlt.trans hu.1,hu.2⟩,rfl⟩,?_⟩
        intro he
        have he':A.map u=A.map t:=by simpa only [mem_singleton_iff,htp] using he
        have hu':=congrArg Subtype.val (A.embedding.injective he')
        exact (ne_of_gt hu.1) hu'
  have hdis:Disjoint S T:=by
    apply disjoint_left.mpr
    rintro x ⟨s,hs,rfl⟩ ⟨u,hu,he⟩
    have heq:=congrArg Subtype.val (A.embedding.injective he)
    linarith [hs.2,hu.1]
  refine ⟨W,S,T,hW,hpW,A.zGR le_rfl htr.le hlt,
    A.zGR hlt.le le_rfl htr,hdis,hsplit,?_,?_,?_⟩
  · intro x hx hxV
    have hxW:=hsplit.symm ▸ hx
    exact (hWe hxW.1).2 ⟨hxV,hxW.2⟩
  · rw [show S=A.zgr A.left t.val from rfl,A.zBI le_rfl htr.le hlt]
    exact ⟨t,⟨t.property.1,le_rfl⟩,htp⟩
  · rw [show T=A.zgr t.val A.right from rfl,A.zBI hlt.le le_rfl htr]
    exact ⟨t,⟨le_rfl,t.property.2⟩,htp⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
omit [T2Space X] in
private theorem zTC (V:Set X) (P:Finset (Set X))
    (hP: ∀ E∈ P,IsOpen E∧Disjoint E V∧closure E \ E ⊆ V)
    (hcover:Vᶜ= ⋃ E∈ P,E) {S:Set X} (hS:IsConnected S)
    (hSV:S ⊆ Vᶜ): ∃ E∈ P,S ⊆ E:=by
  obtain ⟨x,hx⟩:=hS.nonempty
  have hxV:=hSV hx
  rw [hcover] at hxV
  obtain ⟨E,hE,hxE⟩:=mem_iUnion₂.mp hxV
  refine ⟨E,hE,hS.isPreconnected.subset_of_closure_inter_subset (hP E hE).1
    ⟨x,hx,hxE⟩ ?_⟩
  intro y hy
  by_contra hn
  exact hSV hy.2 ((hP E hE).2.2 ⟨hy.1,hn⟩)
lemma ZHt (V:Set X) (hV:V.Finite) (P:Finset (Set X))
    (hP: ∀ E∈ P,IsOpen E∧Disjoint E V∧closure E \ E ⊆ V)
    (hdis: ∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)
    (hcover:Vᶜ= ⋃ E∈ P,E)
    (hwitness: ∀ E∈ P,Nonempty (zdz V E))
    {p:X} (hp:p∈ V) (c:OpenPartialHomeomorph X ℝ) (hc:p∈ c.source):
    ∃ E∈ P,∃ F∈ P,E≠ F∧p∈ closure E∧p∈ closure F∧
      ∀ G∈ P,p∈ closure G→ G=E ∨ G=F:=by
  classical
  obtain ⟨W,S,T,hW,hpW,hS,hT,_,hsplit,hSV,hpS,hpT⟩:=
    ZC9 c hc V hV
  obtain ⟨E,hE,hSE⟩:=zTC V P hP hcover hS
    (fun _ hx=>hSV (Or.inl hx))
  obtain ⟨F,hF,hTF⟩:=zTC V P hP hcover hT
    (fun _ hx=>hSV (Or.inr hx))
  have hpE:p∈ closure E:=closure_mono hSE hpS
  have hpF:p∈ closure F:=closure_mono hTF hpT
  have hEF:E≠ F:=by
    intro heq
    have hWE:W ⊆ closure E:=by
      intro x hx
      by_cases hxp:x=p
      · simpa only [hxp] using hpE
      · have hxs:x∈ W \ {p}:=⟨hx,by simpa only [mem_singleton_iff] using hxp⟩
        rw [hsplit] at hxs
        rcases hxs with hs | ht
        · exact subset_closure (hSE hs)
        · exact subset_closure (heq.symm ▸ hTF ht)
    have hpInt:p∈ interior (closure E):=interior_maximal hWE hW hpW
    have hpnot:p ∉ E:=fun h=>disjoint_left.mp (hP E hE).2.1 h hp
    exact (Classical.choice (hwitness E hE)).ZzB c hc
      ⟨hpE,hpnot⟩ hpInt
  refine ⟨E,hE,F,hF,hEF,hpE,hpF,?_⟩
  intro G hG hpG
  obtain ⟨x,hxW,hxG⟩:=(mem_closure_iff.mp hpG) W hW hpW
  have hxp:x≠ p:=by
    intro heq
    exact disjoint_left.mp (hP G hG).2.1 hxG (heq ▸ hp)
  have hxST:x∈ S ∪ T:=hsplit ▸ ⟨hxW,by simpa only [mem_singleton_iff] using hxp⟩
  rcases hxST with hxS | hxT
  · left
    by_contra hGE
    exact disjoint_left.mp (hdis G hG E hE hGE) hxG (hSE hxS)
  · right
    by_contra hGF
    exact disjoint_left.mp (hdis G hG F hF hGF) hxG (hTF hxT)
end FS
end SR
end
section
open Set Topology
open scoped Classical
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma zVi (D V:Set X) (hV:V.Finite) (P:Finset (Set X))
    (hP: ∀ E∈ P,IsOpen E∧Disjoint E V∧closure E \ E ⊆ V)
    (hdis: ∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)
    (hcover:Vᶜ= ⋃ E∈ P,E) (hwitness: ∀ E∈ P,Nonempty (zdz V E))
    (hline: ∀ p ∉ D,∃ c:OpenPartialHomeomorph X ℝ,p∈ c.source)
    (hhalf: ∀ p∈ D,∃ c:OpenPartialHomeomorph X (Ici (0:ℝ)),
      p∈ c.source∧c p=⟨0,by simp⟩) [Fintype V]:
    (∀ p:V,(zi3 V P).degree (Sum.inl p)=if p.val∈ D then 1 else 2)∧
    (∀ E:P,(zi3 V P).degree (Sum.inr E)=2):=by
  constructor
  · intro p
    by_cases hp:p.val∈ D
    · simp only [hp,↓reduceIte]
      obtain ⟨c,hc,hc0⟩:=hhalf p.val hp
      exact Ztu V P p
        (ZlO V hV P hP hdis hcover p.property c hc hc0)
    · simp only [hp,↓reduceIte]
      obtain ⟨c,hc⟩:=hline p.val hp
      exact Ztv V P p
        (ZHt V hV P hP hdis hcover hwitness p.property c hc)
  · intro E
    exact Ztw V P E (hP E.val E.property).2.1
      (Classical.choice (hwitness E.val E.property))
lemma zVg (D V:Set X) (hDV:D ⊆ V) (hV:V.Finite)
    (P:Finset (Set X))
    (hP: ∀ E∈ P,IsOpen E∧Disjoint E V∧closure E \ E ⊆ V)
    (hdis: ∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)
    (hcover:Vᶜ= ⋃ E∈ P,E) (hwitness: ∀ E∈ P,Nonempty (zdz V E))
    (hline: ∀ p ∉ D,∃ c:OpenPartialHomeomorph X ℝ,p∈ c.source)
    (hhalf: ∀ p∈ D,∃ c:OpenPartialHomeomorph X (Ici (0:ℝ)),
      p∈ c.source∧c p=⟨0,by simp⟩)
    (p:D): ∃ (q:D),q≠ p∧Nonempty
      ((zi3 V P).Path (Sum.inl ⟨p.val,hDV p.property⟩)
        (Sum.inl ⟨q.val,hDV q.property⟩)):=by
  let:Fintype V:=hV.fintype
  let G:=zi3 V P
  obtain ⟨hl,hr⟩:=zVi D V hV P hP hdis hcover hwitness hline hhalf
  have hdegrees: ∀ x,G.degree x=1 ∨ G.degree x=2:=by
    rintro (v|E)
    · rw [hl]
      split_ifs <;> simp
    · exact Or.inr (hr E)
  have hp:G.degree (Sum.inl ⟨p.val,hDV p.property⟩)=1:=by
    rw [hl]
    simp only [p.property,↓reduceIte]
  obtain ⟨q,hqp,hq,hpath⟩:=Zue G hdegrees
    (Sum.inl ⟨p.val,hDV p.property⟩) hp
  cases q with
  | inr E=>rw [hr] at hq; norm_num at hq
  | inl v=>
    have hvD:v.val∈ D:=by
      rw [hl] at hq
      by_contra hn
      simp only [hn,↓reduceIte] at hq
      norm_num at hq
    refine ⟨⟨v.val,hvD⟩,?_,hpath⟩
    intro he
    exact hqp (congrArg Sum.inl (Subtype.ext (congrArg (fun z:D=>z.val) he)))
end FS
end SR
end
section
open Set Topology unitInterval
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
public def zdz.path {V E:Set X} (w:zdz V E):
    Path w.zhM w.zhV where
  toFun t:=w.param ((iccHomeoI w.lo w.hi w.ordered).symm t)
  continuous_toFun:=w.zFn.continuous.comp (iccHomeoI w.lo w.hi w.ordered).symm.continuous
  source':=by
    change w.param _=w.param ⟨w.lo,le_rfl,w.ordered.le⟩
    congr 1
    apply Subtype.ext
    simp
  target':=by
    change w.param _=w.param ⟨w.hi,w.ordered.le,le_rfl⟩
    congr 1
    apply Subtype.ext
    simp
lemma zdz.zuE {V E:Set X} (w:zdz V E):
    Function.Injective w.path:=
  w.zFn.injective.comp (iccHomeoI w.lo w.hi w.ordered).symm.injective
lemma zdz.zqz {V E:Set X} (w:zdz V E):
    range w.path=closure E:=by
  change range (w.param ∘ (iccHomeoI w.lo w.hi w.ordered).symm)=_
  rw [range_comp,(iccHomeoI w.lo w.hi w.ordered).symm.surjective.range_eq,image_univ,w.zMZ]
lemma zdz.zDZ {V E:Set X} (w:zdz V E)
    (hdis:Disjoint E V) {p:X} (hp:p∈ V):
    p∈ closure E↔p=w.zhM ∨ p=w.zhV:=by
  have hnot:p ∉ E:=fun h=>disjoint_left.mp hdis h hp
  have he:p∈ closure E↔p∈ closure E \ E:=by simp only [mem_sdiff,hnot,not_false_eq_true,and_true]
  rw [he,w.frontier_eq]
  simp only [mem_insert_iff,mem_singleton_iff]
lemma zdz.ZHv {V E:Set X} (w:zdz V E)
    (hdis:Disjoint E V) {p q:X} (hp:p∈ V) (hq:q∈ V) (hne:p≠ q)
    (hpE:p∈ closure E) (hqE:q∈ closure E):
    ∃ γ:Path p q,Function.Injective γ∧range γ=closure E:=by
  rcases (w.zDZ hdis hp).mp hpE with hpl | hpr <;>
    rcases (w.zDZ hdis hq).mp hqE with hql | hqr
  · exact False.elim (hne (hpl.trans hql.symm))
  · exact ⟨w.path.cast hpl hqr,w.zuE,w.zqz⟩
  · refine ⟨w.path.symm.cast hpr hql,?_,?_⟩
    · exact w.zuE.comp unitInterval.symm_bijective.injective
    · simpa only [Path.cast_coe,Path.symm_range] using w.zqz
  · exact False.elim (hne (hpr.trans hqr.symm))
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma zVh {V:Set X} {E:Set X}
    (w:zdz V E) (hdis:Disjoint E V) (a b:V) (hne:a≠ b)
    (ha:a.val∈ closure E) (hb:b.val∈ closure E):
    closure E \ E={a.val,b.val}:=by
  have hne':a.val≠ b.val:=fun h=>hne (Subtype.ext h)
  rcases (w.zDZ hdis a.property).mp ha with hal | har <;>
    rcases (w.zDZ hdis b.property).mp hb with hbl | hbr
  · exact False.elim (hne' (hal.trans hbl.symm))
  · rw [w.frontier_eq,hal,hbr]
  · rw [w.frontier_eq,har,hbl,pair_comm]
  · exact False.elim (hne' (har.trans hbr.symm))
lemma ZtH {V:Set X} {P:Finset (Set X)}
    (hP: ∀ E∈ P,Disjoint E V)
    (hdis: ∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)
    (E:P) (w:zdz V E.val) (a b:V) (hne:a≠ b)
    (ha:a.val∈ closure E.val) (hb:b.val∈ closure E.val)
    (γ:Path a.val b.val) (hrange:range γ=closure E.val):
    (∀ v:V,v.val∈ range γ→ v=a ∨ v=b)∧
    (∀ F:P,(range γ ∩ F.val).Nonempty→ F=E):=by
  have hfront:=zVh w (hP E.val E.property) a b hne ha hb
  constructor
  · intro v hv
    have hn:v.val ∉ E.val:=fun h=>disjoint_left.mp (hP E.val E.property) h v.property
    have hv':v.val∈ closure E.val \ E.val:=⟨hrange ▸ hv,hn⟩
    rw [hfront] at hv'
    rcases hv' with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr (Subtype.ext (mem_singleton_iff.mp he))
  · rintro F ⟨x,hxγ,hxF⟩
    by_contra hFE
    have hxcl:x∈ closure E.val:=hrange ▸ hxγ
    by_cases hxE:x∈ E.val
    · exact disjoint_left.mp (hdis F.val F.property E.val E.property
        (fun h=>hFE (Subtype.ext h))) hxF hxE
    · have hxV:x∈ V:=by
        have hx:x∈ closure E.val \ E.val:=⟨hxcl,hxE⟩
        rw [w.frontier_eq] at hx
        rcases hx with he | he
        · exact he ▸ w.left_mem
        · exact (mem_singleton_iff.mp he) ▸ w.right_mem
      exact disjoint_left.mp (hP F.val F.property) hxF hxV
end FS
end SR
end
section
open Set unitInterval
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] {x y z:X}
lemma ZbG (γ:Path x y) (δ:Path y z)
    (hγ:Function.Injective γ) (hδ:Function.Injective δ)
    (hsep: ∀ s t,γ s=δ t→ s=1∧t=0):Function.Injective (γ.trans δ):=by
  intro s t h
  apply Subtype.ext
  rw [Path.trans_apply,Path.trans_apply] at h
  split_ifs at h with hs ht ht
  · have hv:=congrArg (fun u:I=>(u:ℝ)) (hγ h)
    dsimp only at hv
    linarith
  · obtain ⟨ha,hb⟩:=hsep _ _ h
    have ha':=congrArg (fun u:I=>(u:ℝ)) ha
    have hb':=congrArg (fun u:I=>(u:ℝ)) hb
    dsimp only at ha' hb'
    norm_num at ha' hb'
    linarith
  · obtain ⟨ha,hb⟩:=hsep _ _ h.symm
    have ha':=congrArg (fun u:I=>(u:ℝ)) ha
    have hb':=congrArg (fun u:I=>(u:ℝ)) hb
    dsimp only at ha' hb'
    norm_num at ha' hb'
    linarith
  · have hv:=congrArg (fun u:I=>(u:ℝ)) (hδ h)
    dsimp only at hv
    linarith
lemma zM2 (γ:Path x y) (δ:Path y z)
    (hγ:Function.Injective γ) (hδ:Function.Injective δ)
    (hmeet:range γ ∩ range δ ⊆ {y}):Function.Injective (γ.trans δ):=by
  apply ZbG γ δ hγ hδ
  intro s t h
  have hy:γ s=y:=mem_singleton_iff.mp (hmeet ⟨mem_range_self s,⟨t,h.symm⟩⟩)
  constructor
  · apply hγ
    simpa only [Path.target] using hy
  · apply hδ
    simpa only [Path.source] using h.symm.trans hy
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
public structure zQR {V:Set X} {P:Finset (Set X)} {a b:V}
    (p:(zi3 V P).Walk (Sum.inl a) (Sum.inl b)) where
  path:Path a.val b.val
  injective:a≠ b→ Function.Injective path
  vertex: ∀ v:V,v.val∈ range path→ Sum.inl v∈ p.support
  edge: ∀ E:P,(range path ∩ E.val).Nonempty→ Sum.inr E∈ p.support
lemma ZNY {V:Set X} {P:Finset (Set X)}
    (hP: ∀ E∈ P,Disjoint E V)
    (hdis: ∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)
    (w: ∀ E:P,zdz V E.val)
    {a b:V} (p:(zi3 V P).Walk (Sum.inl a) (Sum.inl b))
    (hp:p.IsPath):Nonempty (zQR p):=by
  classical
  suffices ∀ n (a b:V) (p:(zi3 V P).Walk (Sum.inl a) (Sum.inl b)),
      p.length=n→ p.IsPath→ Nonempty (zQR p) by
    exact this p.length a b p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro a b p hn hp
    cases p with
    | nil=>
      refine ⟨⟨Path.refl a.val,?_,?_,?_⟩⟩
      · intro h
        exact False.elim (h rfl)
      · rintro v ⟨t,ht⟩
        have hv:v=a:=Subtype.ext ht.symm
        simp [hv]
      · rintro E ⟨x,⟨t,ht⟩,hxE⟩
        have hx:x=a.val:=ht.symm
        exact False.elim (disjoint_left.mp (hP E.val E.property) hxE (hx ▸ a.property))
    | cons h p=>
      rename_i c
      cases c with
      | inl c=>exact False.elim h
      | inr E=>
        cases p with
        | cons h' q=>
          rename_i c
          cases c with
          | inr F=>exact False.elim h'
          | inl c=>
            obtain ⟨hp',haNot⟩:=(SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
            obtain ⟨hq,hENot⟩:=(SimpleGraph.Walk.cons_isPath_iff _ _).mp hp'
            have hac:a≠ c:=by
              intro he
              apply haNot
              simp [he]
            obtain ⟨σ,hσ,hσrange⟩:=(w E).ZHv (hP E.val E.property)
              a.property c.property (fun he=>hac (Subtype.ext he)) h h'
            obtain ⟨hσV,hσE⟩:=ZtH hP hdis E (w E) a c hac h h' σ hσrange
            by_cases hcb:c=b
            · subst b
              refine ⟨⟨σ,fun _=>hσ,?_,?_⟩⟩
              · intro v hv
                rcases hσV v hv with he | he <;> simp [he]
              · intro F hF
                have he:=hσE F hF
                simp [he]
            · have hqn:q.length < n:=by
                simp only [SimpleGraph.Walk.length_cons] at hn
                omega
              obtain ⟨r⟩:=ih q.length hqn c b q rfl hq
              have hmeet:range σ ∩ range r.path ⊆ {c.val}:=by
                rintro x ⟨hxσ,hxr⟩
                by_cases hxE:x∈ E.val
                · exact False.elim (hENot (r.edge E ⟨x,hxr,hxE⟩))
                · have hfront:x∈ closure E.val \ E.val:=⟨hσrange ▸ hxσ,hxE⟩
                  rw [zVh (w E) (hP E.val E.property) a c hac h h'] at hfront
                  rcases hfront with he | he
                  · have ha:a.val∈ range r.path:=he ▸ hxr
                    exact False.elim (haNot (by simp [r.vertex a ha]))
                  · exact he
              refine ⟨⟨σ.trans r.path,fun _=>zM2 σ r.path hσ
                (r.injective hcb) hmeet,?_,?_⟩⟩
              · intro v hv
                rw [Path.trans_range] at hv
                rcases hv with hv | hv
                · rcases hσV v hv with he | he <;> simp [he]
                · simp [r.vertex v hv]
              · intro F hF
                obtain ⟨x,hx,hxF⟩:=hF
                rw [Path.trans_range] at hx
                rcases hx with hx | hx
                · have he:=hσE F ⟨x,hx,hxF⟩
                  simp [he]
                · simp [r.edge F ⟨x,hx,hxF⟩]
end FS
end SR
end
section
open Set Topology unitInterval
open scoped Classical
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
lemma ZtD (D V:Set X) (hDV:D ⊆ V) (hV:V.Finite)
    (P:Finset (Set X))
    (hP: ∀ E∈ P,IsOpen E∧Disjoint E V∧closure E \ E ⊆ V)
    (hdis: ∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)
    (hcover:Vᶜ= ⋃ E∈ P,E) (hwitness: ∀ E∈ P,Nonempty (zdz V E))
    (hline: ∀ p ∉ D,∃ c:OpenPartialHomeomorph X ℝ,p∈ c.source)
    (hhalf: ∀ p∈ D,∃ c:OpenPartialHomeomorph X (Ici (0:ℝ)),
      p∈ c.source∧c p=⟨0,by simp⟩)
    (p:D): ∃ q:D,q≠ p∧ ∃ γ:Path p.val q.val,IsClosedEmbedding γ∧
      ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ γ t ∉ D:=by
  classical
  let:Fintype V:=hV.fintype
  let G:=zi3 V P
  let a:V:=⟨p.val,hDV p.property⟩
  obtain ⟨q,hqp,⟨r⟩⟩:=zVg D V hDV hV P hP hdis hcover hwitness hline hhalf p
  let b:V:=⟨q.val,hDV q.property⟩
  let w (E:P):=Classical.choice (hwitness E.val E.property)
  obtain ⟨ρ⟩:=ZNY (fun E hE=>(hP E hE).2.1) hdis w r.val r.property
  have hab:a≠ b:=by
    intro he
    exact hqp (Subtype.ext (congrArg (fun v:V=>v.val) he).symm)
  have hρ:=ρ.injective hab
  obtain ⟨hl,_⟩:=zVi D V hV P hP hdis hcover hwitness hline hhalf
  refine ⟨q,hqp,ρ.path,ρ.path.continuous.isClosedEmbedding hρ,?_⟩
  intro t ht0 ht1 htD
  let v:V:=⟨ρ.path t,hDV htD⟩
  have hva:v≠ a:=by
    intro he
    have hx:ρ.path t=ρ.path 0:=by simpa using congrArg (fun v:V=>v.val) he
    have ht:(t:ℝ)=0:=congrArg (fun t:I=>(t:ℝ)) (hρ hx)
    linarith
  have hvb:v≠ b:=by
    intro he
    have hx:ρ.path t=ρ.path 1:=by simpa using congrArg (fun v:V=>v.val) he
    have ht:(t:ℝ)=1:=congrArg (fun t:I=>(t:ℝ)) (hρ hx)
    linarith
  have hdeg:G.degree (Sum.inl v)=1:=by
    rw [hl]
    change (if ρ.path t∈ D then 1 else 2)=1
    simp only [htD,↓reduceIte]
  obtain ⟨z,hz,hunique⟩:=SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hsub:(G.neighborSet (Sum.inl v)).Subsingleton:=by
    intro x hx y hy
    exact (hunique x hx).trans (hunique y hy).symm
  have hnot:=r.property.isTrail.not_mem_support_of_subsingleton_neighborSet
    (fun he=>hva (Sum.inl.inj he)) (fun he=>hvb (Sum.inl.inj he)) hsub
  exact hnot (ρ.vertex v (mem_range_self t))
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
lemma ZAF {δ:ℝ} (hδ:0 < δ):
    ∃ c:OpenPartialHomeomorph (Icc (0:ℝ) δ) (Ici (0:ℝ)),
      (⟨0,le_rfl,hδ.le⟩:Icc (0:ℝ) δ)∈ c.source∧
      c ⟨0,le_rfl,hδ.le⟩=⟨0,by simp⟩:=by
  let e:=(OpenPartialHomeomorph.refl ℝ).restrOpen (Iio δ) isOpen_Iio
  have hsource:(0:ℝ)∈ e.source:=⟨mem_univ _,hδ⟩
  obtain ⟨c,hc,_,_,hf,_⟩:=zEX e (Icc (0:ℝ) δ) (Ici (0:ℝ)) 0 hsource
    ⟨le_rfl,hδ.le⟩ (by
      intro x hx
      change (0≤ x∧x≤ δ)↔0≤ x
      exact ⟨And.left,fun h=>⟨h,hx.2.le⟩⟩)
  refine ⟨c,hc,?_⟩
  apply Subtype.ext
  exact hf _ hc
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X]
lemma ZnO {K:Set X} {δ:ℝ} (hδ:0 < δ)
    (γ:Icc (0:ℝ) δ→ X) (hγ:IsEmbedding γ)
    (hmem: ∀ t,γ t∈ K) {V:Set X} (hV:IsOpen V)
    (hpV:γ ⟨0,le_rfl,hδ.le⟩∈ V) (hsub:K ∩ V ⊆ range γ):
    ∃ c:OpenPartialHomeomorph K (Ici (0:ℝ)),
      (⟨γ ⟨0,le_rfl,hδ.le⟩,hmem _⟩:K)∈ c.source∧
      c ⟨γ ⟨0,le_rfl,hδ.le⟩,hmem _⟩=⟨0,by simp⟩:=by
  let g:Icc (0:ℝ) δ→ K:=K.codRestrict γ hmem
  have hg:IsEmbedding g:=hγ.codRestrict K hmem
  let W:Set K:=(↑) ⁻¹' V
  have hW:IsOpen W:=hV.preimage continuous_subtype_val
  have hWsub:W ⊆ range g:=by
    intro z hz
    obtain ⟨t,ht⟩:=hsub ⟨z.property,hz⟩
    exact ⟨t,Subtype.ext ht⟩
  obtain ⟨a,ha,ha0⟩:=zKD g hg ⟨0,le_rfl,hδ.le⟩ hW hpV hWsub
  obtain ⟨b,hb,hb0⟩:=ZAF hδ
  refine ⟨a.trans b,?_,?_⟩
  · change g ⟨0,le_rfl,hδ.le⟩∈ a.source∧a (g ⟨0,le_rfl,hδ.le⟩)∈ b.source
    exact ⟨ha,by rw [ha0]; exact hb⟩
  · change b (a (g ⟨0,le_rfl,hδ.le⟩))=_
    rw [ha0,hb0]
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
open JP (Base)
public def zs9 (a w:Base) (t:ℝ):zhF Base:=
  zb9 (a+t • w,a-t • w)
lemma Zis (a w:Base) (hw:w≠ 0) (s t:ℝ):
    zs9 a w s=zs9 a w t↔s=t ∨ s= -t:=by
  constructor
  · intro h
    rcases zq9.mp h with h | h
    · apply Or.inl
      have he:=congrArg Prod.fst h
      have hs:(s-t) • w=0:=by
        rw [sub_smul,sub_eq_zero]
        exact add_left_cancel he
      exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hw)
    · apply Or.inr
      have he:=congrArg Prod.fst h
      have hs:(s+t) • w=0:=by
        calc
          _=(a+s • w)-(a-t • w):=by module
          _=0:=sub_eq_zero.mpr he
      exact eq_neg_iff_add_eq_zero.mpr ((smul_eq_zero.mp hs).resolve_right hw)
  · rintro (rfl | rfl)
    · rfl
    · apply zq9.mpr
      right
      apply Prod.ext <;> simp only [Prod.swap_prod_mk,neg_smul,sub_eq_add_neg,neg_neg]
lemma Zit (a w:Base) (hw:w≠ 0):
    (Ici (0:ℝ)).InjOn (zs9 a w):=by
  intro s hs t ht he
  rcases (Zis a w hw s t).mp he with h | h
  · exact h
  · change 0≤ s at hs
    change 0≤ t at ht
    have:s=0∧t=0:=by constructor <;> linarith
    exact this.1.trans this.2.symm
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
open JP (Base)
public def zyc {M N:Type*} (f:M→ N):zhF M→ zhF N:=
  Quotient.map (Prod.map f f) (by
    intro x y h
    rcases h with h | h
    · exact Or.inl (congrArg (Prod.map f f) h)
    · right
      rw [h]
      rfl)
end FS
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zKb (F:M→ PT 3) (p q:M)
    (hp:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    (p,p)∈ closure (zcC F):=by
  obtain ⟨r,hr,hball,hformula,_hsing,_hdouble⟩:=
    zG5 F p q hp hφ he b t hz hreg
  let a:=chart q p
  let w:=zbb b t
  have haT:a∈ (chart q).target:=(chart q).map_source hp
  have hs:=(chart q).symm.continuousAt haT
  have hplus:Tendsto (fun s:ℝ=>a+s • w) (𝓝 0) (𝓝 a):=by
    have hc:ContinuousAt (fun s:ℝ=>a+s • w) 0:=by fun_prop
    simpa only [zero_smul,add_zero] using hc.tendsto
  have hminus:Tendsto (fun s:ℝ=>a-s • w) (𝓝 0) (𝓝 a):=by
    have hc:ContinuousAt (fun s:ℝ=>a-s • w) 0:=by fun_prop
    simpa only [zero_smul,sub_zero] using hc.tendsto
  have hnear: ∀ᶠ s in 𝓝 (0:ℝ),a+s • w∈ ball a r∧a-s • w∈ ball a r:=
    (hplus.eventually (ball_mem_nhds a hr)).and (hminus.eventually (ball_mem_nhds a hr))
  obtain ⟨δ,hδ,hδnear⟩:=Metric.eventually_nhds_iff.mp hnear
  let σ:ℝ→ M × M:=fun s=>((chart q).symm (a+s • w),(chart q).symm (a-s • w))
  have hlim:Tendsto σ (𝓝 0) (𝓝 (p,p)):=by
    have h1:=hs.tendsto.comp hplus
    have h2:=hs.tendsto.comp hminus
    have h1':Tendsto (fun s:ℝ=>(chart q).symm (a+s • w)) (𝓝 0) (𝓝 p):=by
      simpa only [Function.comp_def,a,(chart q).left_inv hp] using h1
    have h2':Tendsto (fun s:ℝ=>(chart q).symm (a-s • w)) (𝓝 0) (𝓝 p):=by
      simpa only [Function.comp_def,a,(chart q).left_inv hp] using h2
    exact h1'.prodMk_nhds h2'
  have hσ0:σ 0=(p,p):=by simp [σ,a,(chart q).left_inv hp]
  have hσ:ContinuousAt σ 0:=by rw [ContinuousAt,hσ0]; exact hlim
  have h0:(0:ℝ)∈ closure (Ioo 0 δ):=by
    rw [closure_Ioo hδ.ne]
    exact ⟨le_rfl,hδ.le⟩
  have himage:σ '' Ioo 0 δ ⊆ zcC F:=by
    rintro z ⟨s,hsδ,rfl⟩
    have hsabs:dist s 0 < δ:=by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hsδ.1]; exact hsδ.2
    obtain ⟨hsp,hsm⟩:=hδnear hsabs
    have hpT:=hball (ball_subset_closedBall hsp)
    have hmT:=hball (ball_subset_closedBall hsm)
    refine ⟨?_,?_⟩
    · intro hsame
      have hcoord:a+s • w=a-s • w:=(chart q).symm.injOn hpT hmT hsame
      have htwo:(2:ℝ) • (s • w)=0:=by
        calc
          _=(a+s • w)-(a-s • w):=by module
          _=0:=sub_eq_zero.mpr hcoord
      have hsw:s • w=0:=(smul_eq_zero.mp htwo).resolve_left (by norm_num)
      have hs0:s=0:=(smul_eq_zero.mp hsw).resolve_right (zq2 b t)
      exact hsδ.1.ne' hs0
    · change F ((chart q).symm (a+s • w))=F ((chart q).symm (a-s • w))
      rw [hformula _ hsp,hformula _ hsm]
      apply (zCQ hφ a (s • w)).mpr
      rw [map_smul]
      change s • zbn φ b (a,t)=0
      rw [hz,smul_zero]
  have hcl:=closure_mono himage (mem_closure_image hσ h0)
  rwa [hσ0] at hcl
end FS
end SR
end
section
open Set Topology Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M]
public def zeb (f:M→ PT 3):Set (zhF M):=
  zb9 '' closure (zcC f)
lemma zvZ (f:M→ PT 3) (p:M):
    zb9 (p,p)∈ zeb f↔(p,p)∈ closure (zcC f):=by
  constructor
  · rintro ⟨z,hz,he⟩
    have hzp:z=(p,p):=by
      rcases zq9.mp he with he | he
      · exact he
      · simpa only [Prod.swap_prod_mk] using he
    rwa [← hzp]
  · intro hp
    exact ⟨(p,p),hp,rfl⟩
lemma zC4 [CompactSpace M] (f:M→ PT 3):
    IsCompact (zeb f):=
  isClosed_closure.isCompact.image zta
variable [ChartedSpace Plane M] [IsManifold pM ∞ M]
lemma Zp6 {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfinite:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite):
    (zeb f ∩ Set.range (fun p:M=>zb9 (p,p))).Finite:=by
  apply (hfinite.image (fun p:M=>zb9 (p,p))).subset
  rintro z ⟨hz,⟨p,rfl⟩⟩
  exact ⟨p,zwq hf p ((zvZ f p).mp hz),rfl⟩
end FS
end SR
end
section
open Set Filter Metric Manifold Topology
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma Zs9 (F:M→ PT 3) (p q:M)
    (hp:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∃ δ:ℝ,∃ hδ:0 < δ,∃ γ:Icc (0:ℝ) δ→ zhF M,
      IsClosedEmbedding γ∧
      (∀ s,γ s=zb9
        ((chart q).symm (chart q p+(s:ℝ) • zbb b t),
          (chart q).symm (chart q p-(s:ℝ) • zbb b t)))∧
      γ ⟨0,le_rfl,hδ.le⟩=zb9 (p,p)∧
      ∀ s,γ s∈ zeb F:=by
  obtain ⟨r,hr,hball,hformula,_hsing,_hdouble⟩:=
    zG5 F p q hp hφ he b t hz hreg
  let a:=chart q p
  let w:=zbb b t
  let δ:=r/(2*(‖w‖+1))
  have hden:0 < 2*(‖w‖+1):=by positivity
  have hδ:0 < δ:=div_pos hr hden
  have hδr:δ*‖w‖ < r:=by
    have heq:δ*(2*(‖w‖+1))=r:=div_mul_cancel₀ r hden.ne'
    have hlt:‖w‖ < 2*(‖w‖+1):=by linarith [norm_nonneg w]
    exact (mul_lt_mul_of_pos_left hlt hδ).trans_eq heq
  have hcoords (s:Icc (0:ℝ) δ):a+(s:ℝ) • w∈ ball a r∧a-(s:ℝ) • w∈ ball a r:=by
    have hn:‖(s:ℝ) • w‖ < r:=by
      rw [norm_smul,Real.norm_of_nonneg s.property.1]
      exact (mul_le_mul_of_nonneg_right s.property.2 (norm_nonneg w)).trans_lt hδr
    constructor
    · simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left] using hn
    · simpa only [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg] using hn
  let γ:Icc (0:ℝ) δ→ zhF M:=fun s=>
    zb9 ((chart q).symm (a+(s:ℝ) • w),(chart q).symm (a-(s:ℝ) • w))
  have hγcont:Continuous γ:=by
    apply zta.comp
    apply Continuous.prodMk
    · apply continuous_iff_continuousAt.mpr
      intro s
      have hc:ContinuousAt (fun u:Icc (0:ℝ) δ=>a+(u:ℝ) • w) s:=by fun_prop
      exact ContinuousAt.comp (f:=fun u:Icc (0:ℝ) δ=>a+(u:ℝ) • w)
        ((chart q).symm.continuousAt (hball (ball_subset_closedBall (hcoords s).1))) hc
    · apply continuous_iff_continuousAt.mpr
      intro s
      have hc:ContinuousAt (fun u:Icc (0:ℝ) δ=>a-(u:ℝ) • w) s:=by fun_prop
      exact ContinuousAt.comp (f:=fun u:Icc (0:ℝ) δ=>a-(u:ℝ) • w)
        ((chart q).symm.continuousAt (hball (ball_subset_closedBall (hcoords s).2))) hc
  have hchart (s:Icc (0:ℝ) δ):
      zyc (chart q) (γ s)=zs9 a w s:=by
    change zb9 (chart q ((chart q).symm (a+(s:ℝ) • w)),
      chart q ((chart q).symm (a-(s:ℝ) • w)))=_
    rw [(chart q).right_inv (hball (ball_subset_closedBall (hcoords s).1)),
      (chart q).right_inv (hball (ball_subset_closedBall (hcoords s).2))]
    rfl
  have hγinj:Function.Injective γ:=by
    intro s u hsu
    apply Subtype.ext
    apply Zit a w (zq2 b t) s.property.1 u.property.1
    rw [← hchart s,← hchart u,hsu]
  refine ⟨δ,hδ,γ,hγcont.isClosedEmbedding hγinj,(fun _=>rfl),?_,?_⟩
  · simp [γ,a,(chart q).left_inv hp]
  · intro s
    by_cases hs:(s:ℝ)=0
    · have hγs:γ s=zb9 (p,p):=by simp [γ,hs,a,(chart q).left_inv hp]
      rw [hγs,zvZ]
      exact zKb F p q hp hφ he b t hz hreg
    · have hsp:=(hcoords s).1
      have hsm:=(hcoords s).2
      have hneq:(chart q).symm (a+(s:ℝ) • w)≠ (chart q).symm (a-(s:ℝ) • w):=by
        intro hsame
        have hcoord:=(chart q).symm.injOn (hball (ball_subset_closedBall hsp))
          (hball (ball_subset_closedBall hsm)) hsame
        have htwo:(2:ℝ) • ((s:ℝ) • w)=0:=by
          calc
            _=(a+(s:ℝ) • w)-(a-(s:ℝ) • w):=by module
            _=0:=sub_eq_zero.mpr hcoord
        have hsw:(s:ℝ) • w=0:=(smul_eq_zero.mp htwo).resolve_left (by norm_num)
        exact hs ((smul_eq_zero.mp hsw).resolve_right (zq2 b t))
      have hEq:F ((chart q).symm (a+(s:ℝ) • w))=F ((chart q).symm (a-(s:ℝ) • w)):=by
        rw [hformula _ hsp,hformula _ hsm]
        apply (zCQ hφ a _).mpr
        rw [map_smul]
        change (s:ℝ) • zbn φ b (a,t)=0
        rw [hz,smul_zero]
      exact ⟨_,subset_closure ⟨hneq,hEq⟩,rfl⟩
end FS
end SR
end
section
open Set Filter Metric Manifold Topology
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] in
lemma ZWK {U:Set M} {z:M × M}:
    zb9 z∈ zb9 '' (U ×ˢ U)↔z∈ U ×ˢ U:=by
  change z∈ zb9 ⁻¹' (zb9 '' (U ×ˢ U))↔_
  rw [Ziv]
  simp only [mem_union,mem_prod,mem_preimage,Prod.fst_swap,Prod.snd_swap]
  tauto
lemma Zs5 {F:M→ PT 3}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3) ∞ F) (p q:M)
    (hp:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)))
    {δ:ℝ} (hδ:0 < δ) (γ:Icc (0:ℝ) δ→ zhF M)
    (hγ: ∀ s,γ s=zb9
      ((chart q).symm (chart q p+(s:ℝ) • zbb b t),
        (chart q).symm (chart q p-(s:ℝ) • zbb b t))):
    ∃ V:Set (zhF M),IsOpen V∧zb9 (p,p)∈ V∧
      zeb F ∩ V ⊆ Set.range γ:=by
  obtain ⟨r,hr,_hball,_hformula,hiso,hdouble⟩:=
    zG5 F p q hp hφ he b t hz hreg
  let a:=chart q p
  let w:=zbb b t
  have hw:w≠ 0:=zq2 b t
  have hwn:0 < ‖w‖ :=norm_pos_iff.mpr hw
  let ρ:=min r (δ*‖w‖)
  have hρ:0 < ρ:=lt_min hr (mul_pos hδ hwn)
  let U:=(chart q).source ∩ (chart q) ⁻¹' ball a ρ
  have hU:IsOpen U:=(chart q).isOpen_inter_preimage isOpen_ball
  have hpU:p∈ U:=⟨hp,mem_ball_self hρ⟩
  let V:=zb9 '' (U ×ˢ U)
  refine ⟨V,zQk _ (hU.prod hU),⟨(p,p),⟨hpU,hpU⟩,rfl⟩,?_⟩
  rintro z ⟨⟨⟨u,v⟩,hcl,hzq⟩,hzV⟩
  rw [← hzq] at hzV ⊢
  have hUV:(u,v)∈ U ×ˢ U:=ZWK.mp hzV
  have huS:u∈ (chart q).source:=hUV.1.1
  have hvS:v∈ (chart q).source:=hUV.2.1
  let x:=chart q u
  let y:=chart q v
  have hxρ:x∈ ball a ρ:=hUV.1.2
  have hyρ:y∈ ball a ρ:=hUV.2.2
  have hxr:x∈ ball a r:=ball_subset_ball (min_le_left _ _) hxρ
  have hyr:y∈ ball a r:=ball_subset_ball (min_le_left _ _) hyρ
  by_cases huv:u=v
  · have hdiag:(u,u)∈ closure (zcC F):=by simpa only [huv] using hcl
    have hbad:=zwq hF u hdiag
    have hxsing: ¬ Function.Injective
        (mfderiv pM 𝓘(ℝ,PT 3) F ((chart q).symm x)):=by
      rw [show (chart q).symm x=u from (chart q).left_inv huS]
      exact hbad
    have hxa:x=a:=(hiso x hxr).mp hxsing
    have hup:u=p:=(chart q).injOn huS hp hxa
    refine ⟨⟨0,le_rfl,hδ.le⟩,?_⟩
    rw [hγ]
    simp [hup,← huv,(chart q).left_inv hp]
  · have hxy:x≠ y:=fun h=>huv ((chart q).injOn huS hvS h)
    have heqF:F u=F v:=zDW hF.continuous hcl
    have hfxy:F ((chart q).symm x)=F ((chart q).symm y):=by
      rw [show (chart q).symm x=u from (chart q).left_inv huS,
        show (chart q).symm y=v from (chart q).left_inv hvS]
      exact heqF
    obtain ⟨s,_hs,hxs,hys⟩:=(hdouble x hxr y hyr hxy).mp hfxy
    have hnorm: |s| * ‖w‖ < ρ:=by
      have h:=mem_ball.mp hxρ
      change ‖x-a‖ < ρ at h
      rw [hxs,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
      exact h
    have hsδ: |s| < δ:=by
      exact (mul_lt_mul_iff_left₀ hwn).mp (hnorm.trans_le (min_le_right _ _))
    let s':Icc (0:ℝ) δ:=⟨|s|,abs_nonneg s,hsδ.le⟩
    refine ⟨s',?_⟩
    have hu:u=(chart q).symm (a+s • w):=by rw [← hxs]; exact ((chart q).left_inv huS).symm
    have hv:v=(chart q).symm (a-s • w):=by rw [← hys]; exact ((chart q).left_inv hvS).symm
    have habs:zs9 a w s=zs9 a w |s| :=by
      apply (Zis a w hw s |s|).mpr
      rcases le_total 0 s with hs | hs
      · exact Or.inl (abs_of_nonneg hs).symm
      · exact Or.inr (by rw [abs_of_nonpos hs,neg_neg])
    have hmap:=congrArg (zyc (chart q).symm) habs
    rw [hγ,hu,hv]
    exact hmap.symm
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma Ztc {F:M→ PT 3}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3) ∞ F) (p q:M)
    (hp:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∃ δ:ℝ,∃ hδ:0 < δ,∃ γ:Icc (0:ℝ) δ→ zhF M,
      IsClosedEmbedding γ∧γ ⟨0,le_rfl,hδ.le⟩=zb9 (p,p)∧
      (∀ s,γ s∈ zeb F)∧
      ∃ V:Set (zhF M),IsOpen V∧zb9 (p,p)∈ V∧
        zeb F ∩ V ⊆ Set.range γ:=by
  obtain ⟨δ,hδ,γ,hγ,hformula,hzero,hmem⟩:=
    Zs9 F p q hp hφ he b t hz hreg
  obtain ⟨V,hV,hpV,hsub⟩:=
    Zs5 hF p q hp hφ he b t hz hreg hδ γ hformula
  exact ⟨δ,hδ,γ,hγ,hzero,hmem,V,hV,hpV,hsub⟩
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma Ztd {F:M→ PT 3}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3) ∞ F) (p q:M)
    (hp:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∃ c:OpenPartialHomeomorph (zeb F) (Ici (0:ℝ)),
      ∃ hpK:zb9 (p,p)∈ zeb F,
        (⟨zb9 (p,p),hpK⟩:zeb F)∈ c.source∧
        c ⟨zb9 (p,p),hpK⟩=⟨0,by simp⟩:=by
  obtain ⟨δ,hδ,γ,hγ,hγ0,hmem,V,hV,hpV,hsub⟩:=
    Ztc hF p q hp hφ he b t hz hreg
  have hpγ:γ ⟨0,le_rfl,hδ.le⟩∈ V:=by rwa [hγ0]
  obtain ⟨c,hc,hc0⟩:=ZnO hδ γ hγ.isEmbedding hmem hV hpγ hsub
  have hpK:zb9 (p,p)∈ zeb F:=by
    rw [← hγ0]
    exact hmem _
  refine ⟨c,hpK,?_,?_⟩
  · simpa only [hγ0] using hc
  · simpa only [hγ0] using hc0
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zTo {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) {z:M × M}
    (hz:zb9 z∈ zeb f):f z.1=f z.2:=by
  obtain ⟨w,hw,he⟩:=hz
  have hwf:=zDW hf.continuous hw
  change f w.1=f w.2 at hwf
  rcases zq9.mp he with he | he
  · simpa only [he] using hwf
  · rw [he] at hwf
    exact hwf.symm
lemma Zp7 {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) {z:M × M}
    (hne:z.1≠ z.2):
    zb9 z∈ zeb f↔z∈ zcC f:=by
  constructor
  · intro hz
    exact ⟨hne,zTo hf hz⟩
  · intro hz
    exact ⟨z,subset_closure hz,rfl⟩
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma ZTH {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (x y:M) (hxy:x≠ y) (heq:f x=f y)
    (hreg:Function.Surjective (zcX f x y)):
    ∃ c:OpenPartialHomeomorph (zcC f) ℝ,
      (⟨(x,y),hxy,heq⟩:zcC f)∈ c.source:=by
  obtain ⟨U,F,hU,hxU,hUs,hF,heF⟩:=zmk hf x
  obtain ⟨V,G,hV,hyV,hVs,hG,heG⟩:=zmk hf y
  let H:Base × Base→ PT 3:=fun z=>F z.1-G z.2
  have hH:ContDiff ℝ ∞ H:=(hF.comp contDiff_fst).sub (hG.comp contDiff_snd)
  have hD:Function.Surjective (fderiv ℝ H (chart x x,chart y y)):=
    (zq1 x y (hUs hxU) (hVs hyV) hF hG
      (heF.eventuallyEq_of_mem (hU.mem_nhds hxU))
      (heG.eventuallyEq_of_mem (hV.mem_nhds hyV))).mp hreg
  obtain ⟨b,hb,hbf,_,_⟩:=zKC hH (chart x x,chart y y) hD
  let R:Set (M × M):=(U ×ˢ V) ∩ {z | z.1≠ z.2}
  have hR:IsOpen R:=(hU.prod hV).inter isClosed_diagonal.isOpen_compl
  let a:=((chart x).prod (chart y)).restrOpen R hR
  let e:=a.trans b
  have hp:(x,y)∈ e.source:=by
    exact ⟨⟨⟨hUs hxU,hVs hyV⟩,⟨⟨hxU,hyV⟩,hxy⟩⟩,hb⟩
  apply ZEu e (zcC f) (x,y) hp ⟨hxy,heq⟩
  intro z hz
  have hsrc:z∈ (U ×ˢ V) ∩ {z | z.1≠ z.2}:=hz.1.2
  have hfirst:(e z).1=f z.1-f z.2:=by
    change (b (chart x z.1,chart y z.2)).1=_
    rw [hbf]
    change F (chart x z.1)-G (chart y z.2)=_
    change (F ∘ chart x) z.1-(G ∘ chart y) z.2=_
    rw [← heF hsrc.1.1,← heG hsrc.1.2]
  rw [hfirst,sub_eq_zero]
  exact and_iff_right hsrc.2
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma ZWM {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (x y:M) (hxy:x≠ y) (heq:f x=f y)
    (hreg:Function.Surjective (zcX f x y)):
    ∃ c:OpenPartialHomeomorph (zeb f) ℝ,
      (⟨zb9 (x,y),⟨(x,y),subset_closure ⟨hxy,heq⟩,rfl⟩⟩:zeb f)∈ c.source:=by
  obtain ⟨e,hpe,he,hne⟩:=Ziw x y hxy
  obtain ⟨a,hpa,_,_,haf,_⟩:=zEX e
    (zcC f) (zeb f) (x,y) hpe ⟨hxy,heq⟩
    (fun z hz=>by rw [he z]; exact (Zp7 hf (hne z hz)).symm)
  obtain ⟨b,hpb⟩:=ZTH hf x y hxy heq hreg
  let p:zcC f:=⟨(x,y),hxy,heq⟩
  let q:zeb f:=⟨zb9 (x,y),⟨(x,y),subset_closure ⟨hxy,heq⟩,rfl⟩⟩
  have haq:a p=q:=by
    apply Subtype.ext
    exact (haf p hpa).trans (he (x,y))
  refine ⟨a.symm.trans b,?_⟩
  change q∈ a.target∧a.symm q∈ b.source
  refine ⟨?_,?_⟩
  · rw [← haq]
    exact a.map_source hpa
  · rw [← haq,a.left_inv hpa]
    exact hpb
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
public def zik (f:M→ PT 3):Set (zeb f):=
  {z | ∃ p,zb9 (p,p)=z.val}
omit [T2Space M] in
lemma zV0 {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite):
    (zik f).Finite:=by
  have hD:=Zp6 hf hfin
  apply Set.Finite.of_finite_image (f:=fun z:zeb f=>z.val)
  · apply hD.subset
    rintro z ⟨w,hw,rfl⟩
    exact ⟨w.property,hw⟩
  · exact Subtype.val_injective.injOn
lemma zP2 {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (z:zeb f) (hz:z ∉ zik f):
    ∃ c:OpenPartialHomeomorph (zeb f) ℝ,z∈ c.source:=by
  obtain ⟨w,hw,hew⟩:=z.property
  have hne:w.1≠ w.2:=by
    intro he
    apply hz
    refine ⟨w.1,?_⟩
    have hw':(w.1,w.1)=w:=Prod.ext rfl he
    rw [hw',hew]
  have heq:=zDW hf.continuous hw
  obtain ⟨c,hc⟩:=ZWM hf w.1 w.2 hne heq (hreg _ _ hne heq)
  refine ⟨c,?_⟩
  have hz':(⟨zb9 (w.1,w.2),⟨(w.1,w.2),subset_closure ⟨hne,heq⟩,rfl⟩⟩:zeb f)=z:=
    Subtype.ext hew
  rwa [hz'] at hc
lemma zP1 {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)))
    (z:zeb f) (hz:z∈ zik f):
    ∃ c:OpenPartialHomeomorph (zeb f) (Ici (0:ℝ)),
      z∈ c.source∧c z=⟨0,by simp⟩:=by
  obtain ⟨p,hp⟩:=hz
  have hpK:zb9 (p,p)∈ zeb f:=hp.symm ▸ z.property
  have hs: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p):=
    zwq hf p ((zvZ f p).mp hpK)
  obtain ⟨q,φ,b,t,hpq,hφ,he,hzero,hR⟩:=hrep p hs
  obtain ⟨c,hmem,hc,hc0⟩:=Ztd hf p q hpq hφ he b t hzero hR
  have hez:(⟨zb9 (p,p),hmem⟩:zeb f)=z:=Subtype.ext hp
  exact ⟨c,hez ▸ hc,hez ▸ hc0⟩
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma ZLh {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∃ (V:Set (zeb f)) (P:Finset (Set (zeb f))),
      V.Finite∧zik f ⊆ V∧
      (∀ E∈ P,IsOpen E∧IsConnected E∧Disjoint E V∧closure E \ E ⊆ V)∧
      (∀ E∈ P,∀ F∈ P,E≠ F→ Disjoint E F)∧Vᶜ= ⋃ E∈ P,E∧
      (∀ E∈ P,Nonempty (zdz V E))∧
      ∀ p:zik f,∃ q:zik f,q≠ p∧
        ∃ (hp:p.val∈ V) (hq:q.val∈ V),Nonempty
          ((zi3 V P).Path (Sum.inl ⟨p.val,hp⟩) (Sum.inl ⟨q.val,hq⟩)):=by
  let:CompactSpace (zeb f):=
    isCompact_iff_compactSpace.mp (zC4 f)
  have hline:=zP2 hf hreg
  have hhalf:=zP1 hf hrep
  obtain ⟨V,P,hV,hDV,hP,hdis,hcover,hw⟩:=zSM (zik f)
    (zV0 hf hfin) (fun p=>by
      by_cases hp:p∈ zik f
      · exact Or.inr (hhalf p hp)
      · exact Or.inl (hline p hp))
  refine ⟨V,P,hV,hDV,hP,hdis,hcover,hw,?_⟩
  intro p
  obtain ⟨q,hqp,hpath⟩:=zVg (zik f) V hDV hV P
    (fun E hE=>⟨(hP E hE).1,(hP E hE).2.2⟩) hdis hcover hw hline hhalf p
  exact ⟨q,hqp,hDV p.property,hDV q.property,hpath⟩
end FS
end SR
end
section
open Set Filter Manifold Topology unitInterval
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma ZLg {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∀ p:zik f,∃ q:zik f,q≠ p∧
      ∃ γ:Path p.val q.val,IsClosedEmbedding γ∧
        ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ γ t ∉ zik f:=by
  obtain ⟨V,P,hV,hDV,hP,hdis,hcover,hw,_⟩:=ZLh hf hfin hreg hrep
  exact ZtD (zik f) V hDV hV P
    (fun E hE=>⟨(hP E hE).1,(hP E hE).2.2⟩) hdis hcover hw
    (zP2 hf hreg)
    (zP1 hf hrep)
end FS
end SR
end
section
open Set Filter Manifold Topology unitInterval
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma ZLf {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)))
    (p:M) (hp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)):
    ∃ q:M,q≠ p∧ ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f q)∧
      ∃ Γ:Path (p,p) (q,q),IsClosedEmbedding Γ∧
        (∀ t,f (Γ t).1=f (Γ t).2)∧
        (∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ (Γ t).1≠ (Γ t).2):=by
  obtain ⟨c,φ,b,s,hpc,hφ,he,hz,hR⟩:=hrep p hp
  have hpK:zb9 (p,p)∈ zeb f:=
    (zvZ f p).mpr (zKb f p c hpc hφ he b s hz hR)
  let P:zik f:=⟨⟨zb9 (p,p),hpK⟩,p,rfl⟩
  obtain ⟨Q,hQP,γ,hγ,hinter⟩:=ZLg hf hfin hreg hrep P
  obtain ⟨q,hqeq⟩:=Q.property
  have hqp:q≠ p:=by
    intro h
    apply hQP
    apply Subtype.ext
    apply Subtype.ext
    exact hqeq.symm.trans (congrArg (fun x=>zb9 (x,x)) h)
  have hqK:zb9 (q,q)∈ zeb f:=hqeq.symm ▸ Q.val.property
  have hq: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f q):=
    zwq hf q ((zvZ f q).mp hqK)
  let γU:Path (zb9 (p,p)) (zb9 (q,q)):=
    (γ.map continuous_subtype_val).cast rfl hqeq
  have hγU:Function.Injective γU:=Subtype.val_injective.comp hγ.injective
  have hgood: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ γU t∈ zyb M:=by
    intro t ht0 ht1 hbad
    exact hinter t ht0 ht1 hbad
  obtain ⟨Γ,hΓ,hΓeq⟩:=ZuT p q γU hγU hgood
  refine ⟨q,hqp,hq,Γ,hΓ,?_,?_⟩
  · intro t
    apply zTo hf
    rw [hΓeq]
    exact (γ t).property
  · intro t ht0 ht1
    apply (Ziu (Γ t)).mp
    rw [hΓeq]
    exact hgood t ht0 ht1
end FS
end SR
end
section
open Set Filter Manifold Topology unitInterval
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma ZQ8 {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (hsimple: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∀ q,f q=f p→ q=p)
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)))
    (p:M) (hp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)):
    ∃ q:M,q≠ p∧ ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f q)∧
      ∃ Γ:Path (p,p) (q,q),IsClosedEmbedding Γ∧
        (∀ t,f (Γ t).1=f (Γ t).2)∧
        (∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ (Γ t).1≠ (Γ t).2∧
          Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ t).1)∧
          Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ t).2)):=by
  classical
  obtain ⟨q,hqp,hq,Γ,hΓ,heq,hne⟩:=ZLf hf hfin hreg hrep p hp
  refine ⟨q,hqp,hq,Γ,hΓ,heq,?_⟩
  intro t ht0 ht1
  have htne:=hne t ht0 ht1
  refine ⟨htne,?_,?_⟩
  · by_contra hbad
    exact htne (hsimple (Γ t).1 hbad (Γ t).2 (heq t).symm).symm
  · by_contra hbad
    exact htne (hsimple (Γ t).2 hbad (Γ t).1 (heq t))
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3}
public def zs6
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (p:zcC f):zey f:=
  (zKY hf p (hreg _ _ p.property.1 p.property.2)).choose
lemma ZhV
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (p:zcC f):p∈ (zs6 hf hreg p).coord.source:=
  (zKY hf p (hreg _ _ p.property.1 p.property.2)).choose_spec
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3}
lemma zV2
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    {γ:ℝ→ zcC f} {a b:ℝ} (hab:a≤ b)
    (hγ:ContinuousOn γ (Icc a b)):
    ∃ (τ:ℕ→ ℝ) (N:ℕ),τ 0=a∧Monotone τ∧
      (∀ n,a≤ τ n∧τ n≤ b)∧(∀ n≥ N,τ n=b)∧
      ∀ n,∃ c:zey f,
        MapsTo γ (Icc (τ n) (τ (n+1))) c.coord.source:=by
  let C:zcC f→ Set (Icc a b):=fun p=>
    (fun t:Icc a b=>γ t) ⁻¹' (zs6 hf hreg p).coord.source
  have hC: ∀ p,IsOpen (C p):=fun p=>
    (zs6 hf hreg p).coord.open_source.preimage hγ.domRestrict
  have hcover:univ ⊆ ⋃ p,C p:=by
    intro t _
    refine mem_iUnion.mpr ⟨γ t,?_⟩
    exact ZhV hf hreg (γ t)
  obtain ⟨τ,hzero,hmono,⟨N,hend⟩,hsub⟩:=
    exists_monotone_Icc_subset_open_cover_Icc hab hC hcover
  refine ⟨fun n=>(τ n).val,N,hzero,fun _ _ h=>hmono h,
    fun n=>(τ n).property,hend,?_⟩
  intro n
  obtain ⟨p,hp⟩:=hsub n
  refine ⟨zs6 hf hreg p,?_⟩
  intro r hr
  have hrab:r∈ Icc a b:=⟨(τ n).property.1.trans hr.1,hr.2.trans (τ (n+1)).property.2⟩
  exact hp (show (⟨r,hrab⟩:Icc a b)∈ Icc (τ n) (τ (n+1)) from hr)
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {N:Type*} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N]
lemma zMW {γ:ℝ→ N} {a b c:ℝ}
    (hab:a≤ b) (hbc:b≤ c) (hi:InjOn γ (Icc a c))
    (P Q:zbF I N)
    (hP:P.curve '' Icc P.start P.finish=γ '' Icc a b)
    (hQ:Q.curve '' Icc Q.start Q.finish=γ '' Icc b c)
    (hstart:Q.curve Q.start=γ b):
    ∀ u∈ Icc P.start P.finish,∀ v∈ Ioc Q.start Q.finish,
      P.curve u≠ Q.curve v:=by
  intro u hu v hv he
  obtain ⟨s,hs,hes⟩:=hP.subset ⟨u,hu,rfl⟩
  obtain ⟨t,ht,het⟩:=hQ.subset ⟨v,⟨hv.1.le,hv.2⟩,rfl⟩
  have hst:s=t:=hi ⟨hs.1,hs.2.trans hbc⟩ ⟨hab.trans ht.1,ht.2⟩
    (hes.trans (he.trans het.symm))
  have htb:t=b:=le_antisymm (hst ▸ hs.2) ht.1
  have hev:Q.curve v=Q.curve Q.start:=het.symm.trans ((congrArg γ htb).trans hstart.symm)
  have hv0:=Q.injective ⟨hv.1.le,hv.2⟩
    (left_mem_Icc.mpr Q.start_lt_finish.le) hev
  exact (ne_of_gt hv.1) hv0
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public structure zmv (f:M→ PT 3) where
  arc:zbF (pM.prod pM) (M × M)
  lift:ℝ→ zcC f
  curve_eq: ∀ t,arc.curve t=(lift t).val
  tail:zey f
  sign:ℝ
  sign_eq:sign=1 ∨ sign= -1
  parameter:ℝ ≃ₜ ℝ
  zkN:ContDiff ℝ ∞ parameter
  inverse_smooth:ContDiff ℝ ∞ parameter.symm
  parameter_mono:StrictMono parameter
  tail_germ:lift=ᶠ[𝓝 arc.finish] (fun t=>tail.coord.symm (sign*parameter t))
  tail_target:sign*parameter arc.finish∈ tail.coord.target
namespace zey
variable {f:M→ PT 3}
lemma ZRM (c:zey f) {γ:ℝ→ zcC f}
    {a b:ℝ} (hab:a < b) (hγ:ContinuousOn γ (Icc a b))
    (hinj:InjOn γ (Icc a b)) (hsource:MapsTo γ (Icc a b) c.coord.source):
    ∃ P:zmv f,
      P.arc.curve '' Icc P.arc.start P.arc.finish=(fun t=>(γ t).val) '' Icc a b∧
      P.lift P.arc.start=γ a∧P.lift P.arc.finish=γ b:=by
  obtain ⟨A,s,hs,hcurve,hstart,hfinish,himage,hleft,hright⟩:=
    c.zMX hab hγ hinj hsource
  have hss:s*s=1:=by rcases hs with rfl | rfl <;> norm_num
  have htarget:s*A.finish∈ c.coord.target:=by
    rw [hfinish,← mul_assoc,hss,one_mul]
    exact c.coord.map_source (hsource (right_mem_Icc.mpr hab.le))
  let P:zmv f:=⟨A,(fun t=>c.coord.symm (s*t)),
    (fun t=>congrFun hcurve t),c,s,hs,Homeomorph.refl ℝ,
    contDiff_id,contDiff_id,strictMono_id,Filter.Eventually.of_forall (fun _=>rfl),htarget⟩
  refine ⟨P,himage,?_,?_⟩
  · apply Subtype.val_injective
    exact (P.curve_eq P.arc.start).symm.trans hleft
  · apply Subtype.val_injective
    exact (P.curve_eq P.arc.finish).symm.trans hright
end zey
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
variable {f:M→ PT 3}
namespace zmv
lemma Zkx (P:zmv f)
    (Q:zbF (pM.prod pM) (M × M))
    (c:zey f) {s:ℝ} (hs:s=1 ∨ s= -1)
    (hQ: ∀ t,Q.curve t=(c.coord.symm (s*t)).val)
    (hsource:P.lift P.arc.finish∈ c.coord.source)
    (hstart:Q.start=s*c.coord (P.lift P.arc.finish))
    (hfinish:s*Q.finish∈ c.coord.target)
    (hcross: ∀ u∈ Icc P.arc.start P.arc.finish,∀ v∈ Ioc Q.start Q.finish,
      P.arc.curve u≠ Q.curve v):
    ∃ R:zmv f,
      R.arc.curve '' Icc R.arc.start R.arc.finish=
        P.arc.curve '' Icc P.arc.start P.arc.finish ∪ Q.curve '' Icc Q.start Q.finish∧
      R.lift R.arc.start=P.lift P.arc.start∧
      R.lift R.arc.finish=c.coord.symm (s*Q.finish):=by
  have hx:P.sign*P.parameter P.arc.finish∈ c.overlap P.tail:=by
    refine ⟨P.tail_target,?_⟩
    change P.tail.coord.symm (P.sign*P.parameter P.arc.finish)∈ c.coord.source
    rw [← P.tail_germ.eq_of_nhds]
    exact hsource
  obtain ⟨U,h,hU,hxU,hhs,hhn,hval,heq⟩:=
    P.tail.ZOJ c P.sign_eq hs P.parameter
      P.zkN P.inverse_smooth hx
  have ha:h P.arc.finish=Q.start:=by
    rw [hval,← P.tail_germ.eq_of_nhds,← hstart]
  have hmatch:P.arc.curve=ᶠ[𝓝 P.arc.finish] Q.curve ∘ h:=by
    filter_upwards [P.tail_germ,heq] with t ht ht'
    change P.arc.curve t=Q.curve (h t)
    rw [P.curve_eq,hQ,ht,ht']
  have hpos:0 < deriv h P.arc.finish:=
    zRj P.arc.start_lt_finish Q.start_lt_finish
      ((hhs.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) hhn ha hmatch hcross
  obtain ⟨A,e,hes,hei,hem,hea,hAstart,hAfinish,hAcurve,hAimage⟩:=
    P.arc.join Q hU hhs hxU hpos ha hmatch hcross
  have hcut:P.arc.finish < A.finish:=by
    rw [hAfinish]
    apply hem.lt_iff_lt.mp
    rw [e.apply_symm_apply,hea]
    exact Q.start_lt_finish
  let L:ℝ→ zcC f:=ze6 P.arc.finish P.lift
    (fun t=>c.coord.symm (s*e t))
  have hcurve: ∀ t,A.curve t=(L t).val:=by
    intro t
    rw [hAcurve]
    dsimp only [L,ze6,Function.comp_apply]
    split_ifs with ht
    · exact P.curve_eq t
    · exact hQ (e t)
  have htail:L=ᶠ[𝓝 A.finish] (fun t=>c.coord.symm (s*e t)):=
    zwP P.arc.finish P.lift (fun t=>c.coord.symm (s*e t)) hcut
  have htarget:s*e A.finish∈ c.coord.target:=by
    rw [hAfinish,e.apply_symm_apply]
    exact hfinish
  let R:zmv f:=⟨A,L,hcurve,c,s,hs,e,hes,hei,hem,htail,htarget⟩
  refine ⟨R,hAimage,?_,?_⟩
  · change L A.start=P.lift P.arc.start
    rw [hAstart]
    dsimp only [L,ze6]
    rw [if_pos P.arc.start_lt_finish.le]
  · change L A.finish=c.coord.symm (s*Q.finish)
    dsimp only [L,ze6]
    rw [if_neg (not_le.mpr hcut),hAfinish,e.apply_symm_apply]
end zmv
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
variable {f:M→ PT 3}
lemma Zxj {γ:ℝ→ zcC f} {a b c:ℝ}
    (hab:a < b) (hbc:b < c) (hγ:ContinuousOn γ (Icc a c))
    (hi:InjOn γ (Icc a c)) (P:zmv f)
    (hP:P.arc.curve '' Icc P.arc.start P.arc.finish=(fun t=>(γ t).val) '' Icc a b)
    (hleft:P.lift P.arc.start=γ a) (hright:P.lift P.arc.finish=γ b)
    (d:zey f) (hd:MapsTo γ (Icc b c) d.coord.source):
    ∃ R:zmv f,
      R.arc.curve '' Icc R.arc.start R.arc.finish=(fun t=>(γ t).val) '' Icc a c∧
      R.lift R.arc.start=γ a∧R.lift R.arc.finish=γ c:=by
  have hsub:Icc b c ⊆ Icc a c:=Icc_subset_Icc hab.le le_rfl
  obtain ⟨Q,s,hs,hQ,hQs,hQf,hQi,hQl,hQr⟩:=
    d.zMX hbc (hγ.mono hsub) (hi.mono hsub) hd
  have hcross:=zMW hab.le hbc.le
    (Subtype.val_injective.comp_injOn hi) P.arc Q hP hQi hQl
  have hss:s*s=1:=by rcases hs with rfl | rfl <;> norm_num
  have hsource:P.lift P.arc.finish∈ d.coord.source:=by
    rw [hright]
    exact hd (left_mem_Icc.mpr hbc.le)
  have hstart:Q.start=s*d.coord (P.lift P.arc.finish):=by rw [hright]; exact hQs
  have hfinish:s*Q.finish∈ d.coord.target:=by
    rw [hQf,← mul_assoc,hss,one_mul]
    exact d.coord.map_source (hd (right_mem_Icc.mpr hbc.le))
  obtain ⟨R,hRi,hRl,hRr⟩:=P.Zkx Q d hs (fun t=>congrFun hQ t)
    hsource hstart hfinish hcross
  refine ⟨R,?_,hRl.trans hleft,?_⟩
  · rw [hRi,hP,hQi,← Set.image_union,Icc_union_Icc_eq_Icc hab.le hbc.le]
  · apply Subtype.val_injective
    rw [hRr]
    exact (congrFun hQ Q.finish).symm.trans hQr
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3}
lemma ZRN
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    {γ:ℝ→ zcC f} {a b:ℝ} (hab:a < b)
    (hγ:ContinuousOn γ (Icc a b)) (hi:InjOn γ (Icc a b)):
    ∃ P:zmv f,
      P.arc.curve '' Icc P.arc.start P.arc.finish=(fun t=>(γ t).val) '' Icc a b∧
      P.lift P.arc.start=γ a∧P.lift P.arc.finish=γ b:=by
  obtain ⟨τ,N,hzero,hmono,hbounds,hend,hcharts⟩:=
    zV2 hf hreg hab.le hγ
  have hstep: ∀ n,τ n=a ∨ (a < τ n∧ ∃ P:zmv f,
      P.arc.curve '' Icc P.arc.start P.arc.finish=(fun t=>(γ t).val) '' Icc a (τ n)∧
      P.lift P.arc.start=γ a∧P.lift P.arc.finish=γ (τ n)):=by
    intro n
    induction n with
    | zero=>exact Or.inl hzero
    | succ n ih=>
      have hle:τ n≤ τ (n+1):=hmono (Nat.le_succ n)
      by_cases heq:τ n=τ (n+1)
      · simpa only [Nat.succ_eq_add_one,← heq] using ih
      have hlt:τ n < τ (n+1):=lt_of_le_of_ne hle heq
      obtain ⟨c,hc⟩:=hcharts n
      have hsub:Icc (τ n) (τ (n+1)) ⊆ Icc a b:=
        Icc_subset_Icc (hbounds n).1 (hbounds (n+1)).2
      rcases ih with hna | ⟨han,P,hPi,hPl,hPr⟩
      · obtain ⟨P,hPi,hPl,hPr⟩:=c.ZRM hlt (hγ.mono hsub) (hi.mono hsub) hc
        refine Or.inr ⟨hna ▸ hlt,P,?_,?_,hPr⟩
        · simpa only [hna] using hPi
        · simpa only [hna] using hPl
      · have hsub':Icc a (τ (n+1)) ⊆ Icc a b:=Icc_subset_Icc le_rfl (hbounds (n+1)).2
        obtain ⟨R,hRi,hRl,hRr⟩:=Zxj han hlt
          (hγ.mono hsub') (hi.mono hsub') P hPi hPl hPr c hc
        exact Or.inr ⟨han.trans hlt,R,hRi,hRl,hRr⟩
  have hN:τ N=b:=hend N le_rfl
  rcases hstep N with he | ⟨_,P,hPi,hPl,hPr⟩
  · exact False.elim (hab.ne (he.symm.trans hN))
  · exact ⟨P,by simpa only [hN] using hPi,hPl,by simpa only [hN] using hPr⟩
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3}
lemma ZRS
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hinj:Function.Injective Γ)
    (heq: ∀ t,f (Γ t).1=f (Γ t).2)
    (hne: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ (Γ t).1≠ (Γ t).2)
    {a b:ℝ} (ha:0 < a) (hab:a < b) (hb:b < 1):
    ∃ P:zmv f,
      P.arc.curve '' Icc P.arc.start P.arc.finish=
        Γ '' {t:I | a≤ (t:ℝ)∧(t:ℝ)≤ b}∧
      P.arc.curve P.arc.start=Γ ⟨a,⟨ha.le,(hab.trans hb).le⟩⟩∧
      P.arc.curve P.arc.finish=Γ ⟨b,⟨(ha.trans hab).le,hb.le⟩⟩:=by
  let κ:=projIcc a b hab.le
  let θ:ℝ→ I:=fun t=>⟨(κ t).val,⟨ha.le.trans (κ t).property.1,(κ t).property.2.trans hb.le⟩⟩
  have hκc:Continuous κ:=continuous_projIcc
  have hθ:Continuous θ:=(continuous_subtype_val.comp hκc).subtype_mk _
  let γ:ℝ→ zcC f:=fun t=>
    ⟨Γ (θ t),hne (θ t) (ha.trans_le (κ t).property.1) ((κ t).property.2.trans_lt hb),heq (θ t)⟩
  have hγ:Continuous γ:=(hΓ.comp hθ).subtype_mk _
  have hκ: ∀ t∈ Icc a b,(κ t).val=t:=by
    intro t ht
    exact congrArg Subtype.val (projIcc_of_mem hab.le ht)
  have hγinj:InjOn γ (Icc a b):=by
    intro t ht u hu he
    have hθeq:θ t=θ u:=hinj (congrArg Subtype.val he)
    have hval:=congrArg Subtype.val hθeq
    change (κ t).val=(κ u).val at hval
    rwa [hκ t ht,hκ u hu] at hval
  obtain ⟨P,hPi,hPl,hPr⟩:=ZRN hf hreg hab hγ.continuousOn hγinj
  have hi:(fun t=>(γ t).val) '' Icc a b=Γ '' {t:I | a≤ (t:ℝ)∧(t:ℝ)≤ b}:=by
    apply Set.Subset.antisymm
    · rintro y ⟨t,ht,rfl⟩
      exact ⟨θ t,⟨(κ t).property.1,(κ t).property.2⟩,rfl⟩
    · rintro y ⟨t,ht,rfl⟩
      refine ⟨(t:ℝ),ht,?_⟩
      change Γ (θ (t:ℝ))=Γ t
      apply congrArg Γ
      apply Subtype.ext
      exact hκ t ht
  refine ⟨P,hPi.trans hi,?_,?_⟩
  · rw [P.curve_eq,hPl]
    change Γ (θ a)=_
    apply congrArg Γ
    apply Subtype.ext
    exact hκ a (left_mem_Icc.mpr hab.le)
  · rw [P.curve_eq,hPr]
    change Γ (θ b)=_
    apply congrArg Γ
    apply Subtype.ext
    exact hκ b (right_mem_Icc.mpr hab.le)
end FS
end SR
end
section
open Set unitInterval
namespace SR
namespace FS
variable {N:Type*} {Γ:I→ N}
lemma ZWu (hΓ:Function.Injective Γ):
    (Icc (0:ℝ) 1).InjOn (Γ ∘ projIcc 0 1 zero_le_one):=by
  intro s hs t ht he
  have hh:=congrArg Subtype.val (hΓ he)
  simpa only [projIcc_of_mem zero_le_one hs,projIcc_of_mem zero_le_one ht] using hh
lemma zHA {a b:ℝ} (ha:0≤ a) (hb:b≤ 1):
    (Γ ∘ projIcc 0 1 zero_le_one) '' Icc a b=
      Γ '' {t:I | a≤ (t:ℝ)∧(t:ℝ)≤ b}:=by
  apply Set.Subset.antisymm
  · rintro y ⟨t,ht,rfl⟩
    have ht01:t∈ Icc (0:ℝ) 1:=⟨ha.trans ht.1,ht.2.trans hb⟩
    refine ⟨projIcc 0 1 zero_le_one t,?_,rfl⟩
    simpa only [mem_ofPred_eq,mem_Icc,projIcc_of_mem zero_le_one ht01] using ht
  · rintro y ⟨t,ht,rfl⟩
    refine ⟨(t:ℝ),ht,?_⟩
    change Γ (projIcc 0 1 zero_le_one t)=Γ t
    rw [projIcc_val]
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3} {p q:M}
lemma Zga
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (cp:zc2 f p) (cq:zc2 f q)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hinj:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ t,f (Γ t).1=f (Γ t).2)
    (hne: ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→ (Γ t).1≠ (Γ t).2):
    ∃ S:zbF (pM.prod pM) (M × M),
      S.curve '' Icc S.start S.finish=range Γ∧
      S.curve S.start=(p,p)∧S.curve S.finish=(q,q)∧
      Function.Injective (mfderiv 𝓘(ℝ) pM (fun t=>(S.curve t).1) S.start)∧
      Function.Injective (mfderiv 𝓘(ℝ) pM (fun t=>(S.curve t).1) S.finish):=by
  obtain ⟨a,b,P,Q,ha,hab,hb,hPi,hQi,hP0,hQ1,hPa,hQb,hPg,hQg,hPreg,hQreg⟩:=
    zU4 cp cq hΓ hinj hzero hone heq hne
  let ua:I:=⟨a,⟨ha.le,(hab.trans hb).le⟩⟩
  let ub:I:=⟨b,⟨(ha.trans hab).le,hb.le⟩⟩
  obtain ⟨T,hTi,hTa,hTb⟩:=ZRS hf hreg hΓ hinj heq hne ha hab hb
  let C:ℝ→ M × M:=Γ ∘ projIcc 0 1 zero_le_one
  have hCv (u:I):C (u:ℝ)=Γ u:=by
    change Γ (projIcc 0 1 zero_le_one u)=Γ u
    rw [projIcc_val]
  have hCi:(Icc (0:ℝ) 1).InjOn C:=ZWu hinj
  have hPiC:P.curve '' Icc P.start P.finish=C '' Icc 0 a:=by
    rw [hPi,zHA (Γ:=Γ) (a:=0) (b:=a) le_rfl (hab.trans hb).le]
    congr 1
    ext u
    simp only [mem_ofPred_eq]
    exact ⟨fun h=>⟨u.property.1,h⟩,fun h=>h.2⟩
  have hQiC:Q.curve '' Icc Q.start Q.finish=C '' Icc b 1:=by
    rw [hQi,zHA (Γ:=Γ) (a:=b) (b:=1) (ha.trans hab).le le_rfl]
    congr 1
    ext u
    simp only [mem_ofPred_eq]
    exact ⟨fun h=>⟨h,u.property.2⟩,fun h=>h.1⟩
  have hTiC:T.arc.curve '' Icc T.arc.start T.arc.finish=C '' Icc a b:=by
    rw [zHA (Γ:=Γ) ha.le hb.le]
    exact hTi
  have hTstart:T.arc.curve T.arc.start=C a:=hTa.trans (hCv ua).symm
  have hTfinish:T.arc.curve T.arc.finish=C b:=hTb.trans (hCv ub).symm
  have hTgood (t:ℝ):T.arc.curve t∈ zcC f:=by
    rw [T.curve_eq]
    exact (T.lift t).property
  let pa:zcC f:=⟨Γ ua,hne ua ha (hab.trans hb),heq ua⟩
  have hpaP:pa.val=P.curve P.finish:=(hPa ua rfl).symm
  have hpaT:pa.val=T.arc.curve T.arc.start:=hTa.symm
  have hcrossPT:=zMW ha.le hab.le
    (hCi.mono (Icc_subset_Icc le_rfl hb.le)) P T.arc hPiC hTiC hTstart
  obtain ⟨J,e,_,_,_,hJs,_,hJi,hJ0,hJ1,hJleft,hJgerm⟩:=zZj hf hreg P T.arc pa hpaP hpaT hPg
    (Filter.Eventually.of_forall hTgood) hcrossPT
  have hJiC:J.curve '' Icc J.start J.finish=C '' Icc 0 b:=by
    rw [hJi,hPiC,hTiC,← Set.image_union,Icc_union_Icc_eq_Icc ha.le hab.le]
  have hJgood: ∀ᶠ t in 𝓝 J.finish,J.curve t∈ zcC f:=by
    filter_upwards [hJgerm] with t ht
    rw [ht]
    exact hTgood (e t)
  have hQstart:Q.curve Q.start=C b:=(hQb ub rfl).trans (hCv ub).symm
  let pb:zcC f:=⟨Γ ub,hne ub (ha.trans hab) hb,heq ub⟩
  have hpbJ:pb.val=J.curve J.finish:=by
    exact (hJ1.trans hTb).symm
  have hpbQ:pb.val=Q.curve Q.start:=(hQb ub rfl).symm
  have hcrossJQ:=zMW (ha.trans hab).le hb.le hCi J Q hJiC hQiC hQstart
  obtain ⟨S,eS,heSs,heSi,_,hSs,hSf,hSi,hS0,hS1,hSleft,hSright⟩:=zZj hf hreg J Q pb hpbJ hpbQ hJgood hQg hcrossJQ
  refine ⟨S,?_,hS0.trans (hJ0.trans hP0),hS1.trans hQ1,?_,?_⟩
  · rw [hSi,hJiC,hQiC,← Set.image_union,Icc_union_Icc_eq_Icc (ha.trans hab).le hb.le,
      zHA (Γ:=Γ) (a:=0) (b:=1) le_rfl le_rfl]
    have hset:{t:I | (0:ℝ)≤ t∧(t:ℝ)≤ 1}=univ:=by
      ext t
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      exact t.property
    rw [hset,image_univ]
  · have hstart:S.start=P.start:=hSs.trans hJs
    have hg:S.curve=ᶠ[𝓝 P.start] P.curve:=by
      rw [hstart] at hSleft
      rw [hJs] at hJleft
      exact hSleft.trans hJleft
    rw [hstart]
    have hPs:=P.smooth.contMDiffAt (P.domain_open.mem_nhds
      (P.interval_subset (left_mem_Icc.mpr P.start_lt_finish.le)))
    exact zOg (contMDiffAt_fst.comp _ hPs) (hg.fun_comp Prod.fst) hPreg
  · have heEnd:eS S.finish=Q.finish:=by rw [hSf,eS.apply_symm_apply]
    have hQs:=contMDiffAt_fst.comp Q.finish (Q.smooth.contMDiffAt (Q.domain_open.mem_nhds
      (Q.interval_subset (right_mem_Icc.mpr Q.start_lt_finish.le))))
    have hQr:=zOh eS heSs heSi
      (by rw [heEnd]; exact hQs) (by rw [heEnd]; exact hQreg)
    have hQat:ContMDiffAt 𝓘(ℝ) pM ∞ (fun t=>(Q.curve t).1) (eS S.finish):=by
      rw [heEnd]
      exact hQs
    exact zOg (hQat.comp S.finish (heSs.contMDiff.contMDiffAt))
      (hSright.fun_comp Prod.fst) hQr
end FS
end SR
end
section
open Set unitInterval
namespace SR
namespace FS
variable {M:Type*} {Y:Type*} {f:M→ Y} {p q:M} {Γ:I→ M × M}
lemma ZHr (hi:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q)):p≠ q:=by
  intro hpq
  have hpair:Γ 0=Γ 1:=by rw [hzero,hone,hpq]
  have h:=congrArg (fun t:I=>(t:ℝ)) (hi hpair)
  norm_num at h
lemma Zbo (hi:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ u,f (Γ u).1=f (Γ u).2)
    (hne: ∀ u:I,0 < (u:ℝ)→ (u:ℝ) < 1→ (Γ u).1≠ (Γ u).2)
    (hsing: ∀ x,f x=f p→ x=p):
    ∀ u:I,(Γ u).1=p→ u=0:=by
  intro u hu
  by_contra hu0
  have hu1:u≠ 1:=by
    intro he
    rw [he,hone] at hu
    exact ZHr hi hzero hone hu.symm
  have h0:0 < (u:ℝ):=lt_of_le_of_ne u.property.1 (by
    intro he
    exact hu0 (Subtype.ext he.symm))
  have h1:(u:ℝ) < 1:=lt_of_le_of_ne u.property.2 (by
    intro he
    exact hu1 (Subtype.ext he))
  have hsecond:(Γ u).2=p:=hsing _ ((heq u).symm.trans (congrArg f hu))
  exact hne u h0 h1 (hu.trans hsecond.symm)
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]
variable {f:M→ PT 3} {p q:M}
lemma zU6 (c:zc2 f p)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hi:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ u,f (Γ u).1=f (Γ u).2)
    (hne: ∀ u:I,0 < (u:ℝ)→ (u:ℝ) < 1→ (Γ u).1≠ (Γ u).2)
    (hsing: ∀ x,f x=f p→ x=p)
    {K:Set M} (hK:IsCompact K) (hpK:p ∉ K):
    ∃ V:Set M,IsOpen V∧p∈ V∧
      ∀ x∈ V,x∈ Prod.fst '' range Γ ∪ K→
        x∈ c.source.source∧c.source x 0=0:=by
  obtain ⟨ε,hε,_,hcoords⟩:=crosscap_arc_endpoint c hΓ hzero heq hne
  obtain ⟨V,hV,hpV,hsmall⟩:=ZoG hΓ.fst
    (Zbo hi hzero hone heq hne hsing) hK hpK hε
  refine ⟨V,hV,hpV,?_⟩
  intro x hx hxi
  have hxrange:x∈ range (fun t=>(Γ t).1) ∪ K:=by
    rcases hxi with ⟨z,⟨u,hu⟩,hz⟩ | hk
    · exact Or.inl ⟨u,(congrArg Prod.fst hu).trans hz⟩
    · exact Or.inr hk
  obtain ⟨u,hu,rfl⟩:=hsmall x hx hxrange
  exact ⟨(hcoords u hu.le).1,(hcoords u hu.le).2.2.1⟩
end FS
end SR
end
section
open Set unitInterval
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X] {x y z:X}
omit [T2Space X] in
lemma zwK (γ:Path x y) (hi:Function.Injective γ)
    {s t:I} (hst:s≠ t):Function.Injective (γ.subpath s t):=by
  intro u v huv
  have h:=congrArg (fun w:I=>(w:ℝ)) (hi huv)
  change (1-(u:ℝ))*(s:ℝ)+(u:ℝ)*(t:ℝ)=
    (1-(v:ℝ))*(s:ℝ)+(v:ℝ)*(t:ℝ) at h
  have hst':(s:ℝ)≠ (t:ℝ):=fun he=>hst (Subtype.ext he)
  apply Subtype.ext
  have hz:((u:ℝ)-(v:ℝ))*((t:ℝ)-(s:ℝ))=0:=by nlinarith [h]
  rcases mul_eq_zero.mp hz with huv0 | hts0
  · exact sub_eq_zero.mp huv0
  · exact False.elim (hst' (sub_eq_zero.mp hts0).symm)
lemma ZHV (γ:Path x y) (δ:Path y z)
    (hend:z ∉ range γ) (hstart:x ∉ range δ):
    ∃ s m:I,0 < s∧m < 1∧γ s=δ m∧
      ∀ u v:I,u≤ s→ m < v→ γ u≠ δ v:=by
  let K:=δ ⁻¹' range γ
  have hK:IsCompact K:=
    ((isCompact_range γ.continuous).isClosed.preimage δ.continuous).isCompact
  have hne:K.Nonempty:=⟨0,by
    change δ 0∈ range γ
    exact ⟨1,by simp⟩⟩
  obtain ⟨m,hm,hmax⟩:=hK.exists_isGreatest hne
  obtain ⟨s,hsm⟩:=hm
  have hs:0 < s:=by
    refine lt_of_le_of_ne (unitInterval.nonneg s) ?_
    intro he
    apply hstart
    refine ⟨m,?_⟩
    simpa only [← he,Path.source] using hsm.symm
  have hm1:m < 1:=by
    refine lt_of_le_of_ne (unitInterval.le_one m) ?_
    intro he
    apply hend
    exact ⟨s,by simpa only [he,Path.target] using hsm⟩
  refine ⟨s,m,hs,hm1,hsm,?_⟩
  intro u v _ hmv huv
  have hv:v∈ K:=⟨u,huv⟩
  exact (not_le_of_gt hmv) (hmax hv)
lemma ZuV (γ:Path x y) (δ:Path y z)
    (hγ:Function.Injective γ) (hδ:Function.Injective δ)
    (hend:z ∉ range γ) (hstart:x ∉ range δ):
    ∃ s m:I,0 < s∧m < 1∧ ∃ hsm:γ s=δ m,
      let P:=((γ.subpath 0 s).cast (show x=γ 0 from γ.source.symm) hsm.symm).trans
        ((δ.subpath m 1).cast rfl (show z=δ 1 from δ.target.symm))
      Function.Injective P∧range P ⊆ range γ ∪ range δ:=by
  obtain ⟨s,m,hs,hm,hsm,hsep⟩:=ZHV γ δ hend hstart
  refine ⟨s,m,hs,hm,hsm,?_,?_⟩
  · apply ZbG
    · exact zwK γ hγ (ne_of_lt hs)
    · exact zwK δ hδ (ne_of_lt hm)
    · intro u v huv
      have hu:Icc.convexComb 0 s u≤ s:=by
        change (1-(u:ℝ)) * 0 + (u:ℝ)*(s:ℝ)≤ (s:ℝ)
        nlinarith [unitInterval.le_one u,unitInterval.nonneg s]
      have hv:m≤ Icc.convexComb m 1 v:=by
        change (m:ℝ)≤ (1-(v:ℝ))*(m:ℝ)+(v:ℝ)*1
        nlinarith [unitInterval.nonneg v,unitInterval.le_one m]
      have hev:Icc.convexComb m 1 v=m:=by
        by_contra hn
        exact hsep _ _ hu (lt_of_le_of_ne hv (Ne.symm hn)) huv
      have he0:v=0:=by
        have he:=congrArg (fun w:I=>(w:ℝ)) hev
        change (1-(v:ℝ))*(m:ℝ)+(v:ℝ)*1=(m:ℝ) at he
        apply Subtype.ext
        change (v:ℝ)=0
        have hm':(m:ℝ) < 1:=hm
        nlinarith
      have he1:u=1:=by
        have heγ:(γ.subpath 0 s) u=(γ.subpath 0 s) 1:=by
          have huv':γ (Icc.convexComb 0 s u)=δ (Icc.convexComb m 1 v):=huv
          rw [he0,Icc.convexComb_zero] at huv'
          change γ (Icc.convexComb 0 s u)=γ (Icc.convexComb 0 s 1)
          rw [Icc.convexComb_one]
          exact huv'.trans hsm.symm
        exact zwK γ hγ (ne_of_lt hs) heγ
      exact ⟨he1,he0⟩
  · rw [Path.trans_range]
    apply union_subset
    · intro w hw
      change w∈ range (γ.subpath 0 s) at hw
      rw [Path.range_subpath] at hw
      exact Or.inl (image_subset_range _ _ hw)
    · intro w hw
      change w∈ range (δ.subpath m 1) at hw
      rw [Path.range_subpath] at hw
      exact Or.inr (image_subset_range _ _ hw)
end FS
end SR
end
section
open Set Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {J:ModelWithCorners ℝ E H}
  {N:Type*} [TopologicalSpace N] [ChartedSpace H N]
namespace zbF
public def path (P:zbF J N):Path (P.curve P.start) (P.curve P.finish) where
  toFun t:=P.curve ((iccHomeoI P.start P.finish P.start_lt_finish).symm t)
  continuous_toFun:=(P.smooth.continuousOn.mono P.interval_subset).domRestrict.comp
    (iccHomeoI P.start P.finish P.start_lt_finish).symm.continuous
  source':=by
    congr 1
    simp
  target':=by
    congr 1
    simp
lemma zuE (P:zbF J N):Function.Injective P.path:=by
  intro s t he
  apply (iccHomeoI P.start P.finish P.start_lt_finish).symm.injective
  apply Subtype.ext
  exact P.injective ((iccHomeoI P.start P.finish P.start_lt_finish).symm s).property
    ((iccHomeoI P.start P.finish P.start_lt_finish).symm t).property he
lemma zqz (P:zbF J N):
    range P.path=P.curve '' Icc P.start P.finish:=by
  change range ((fun t:Icc P.start P.finish=>P.curve t) ∘
    (iccHomeoI P.start P.finish P.start_lt_finish).symm)=_
  rw [range_comp,(iccHomeoI P.start P.finish P.start_lt_finish).symm.surjective.range_eq,
    image_univ]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩
end zbF
public inductive zd7 (J:ModelWithCorners ℝ E H):{x y:N}→ Path x y→ Prop
  | arc (P:zbF J N):zd7 J P.path
  | subpath {x y:N} {γ:Path x y} (hγ:zd7 J γ) (s t:I):
      zd7 J (γ.subpath s t)
  | trans {x y z:N} {γ:Path x y} {δ:Path y z}
      (hγ:zd7 J γ) (hδ:zd7 J δ):
      zd7 J (γ.trans δ)
  | cast {x y x' y':N} {γ:Path x y} (hγ:zd7 J γ)
      (hx:x'=x) (hy:y'=y):zd7 J (γ.cast hx hy)
variable [T2Space N] {x y z:N}
lemma Zyx {γ:Path x y} {δ:Path y z}
    (hγp:zd7 J γ) (hδp:zd7 J δ)
    (hγ:Function.Injective γ) (hδ:Function.Injective δ)
    (hend:z ∉ range γ) (hstart:x ∉ range δ):
    ∃ P:Path x z,zd7 J P∧Function.Injective P∧
      range P ⊆ range γ ∪ range δ:=by
  obtain ⟨s,m,_,_,hsm,hi,hr⟩:=ZuV γ δ hγ hδ hend hstart
  refine ⟨_,?_,hi,hr⟩
  exact ((hγp.subpath 0 s).cast γ.source.symm hsm.symm).trans
    ((hδp.subpath m 1).cast rfl δ.target.symm)
lemma Zyw {γ:Path x y} {δ:Path y z}
    (hγp:zd7 J γ) (hδp:zd7 J δ)
    (hγ:Function.Injective γ) (hδ:Function.Injective δ)
    (hxz:x≠ z) (hstart:x ∉ range δ):
    ∃ P:Path x z,zd7 J P∧Function.Injective P∧
      range P ⊆ range γ ∪ range δ:=by
  by_cases hz:z∈ range γ
  · obtain ⟨s,hs⟩:=hz
    have hs0:(0:I)≠ s:=by
      intro he
      apply hxz
      simpa only [← he,Path.source] using hs
    let P:Path x z:=(γ.subpath 0 s).cast γ.source.symm hs.symm
    refine ⟨P,(hγp.subpath 0 s).cast _ _,zwK γ hγ hs0,?_⟩
    intro w hw
    change w∈ range (γ.subpath 0 s) at hw
    rw [Path.range_subpath] at hw
    exact Or.inl (image_subset_range _ _ hw)
  · exact Zyx hγp hδp hγ hδ hz hstart
end FS
end SR
end
section
open Set Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {J:ModelWithCorners ℝ E H}
  {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
public structure zfR {x y:M} (γ:Path x y) where
  Index:Type
  finite:Fintype Index
  region:Index→ Set ℝ
  closed: ∀ i,IsClosed (region i)
  convex: ∀ i,Convex ℝ (region i)
  subset: ∀ i,region i ⊆ Icc 0 1
  arc:Index→ zbF J M
  slope:Index→ ℝ
  offset:Index→ ℝ
  cover: ∀ t:I,∃ i,(t:ℝ)∈ region i
  parameter: ∀ i t,t∈ region i→ slope i*t+offset i∈ Icc (arc i).start (arc i).finish
  agree: ∀ i (t:I),(t:ℝ)∈ region i→ γ t=(arc i).curve (slope i*t+offset i)
namespace zfR
lemma zHZ {S:Set ℝ} (hS:Convex ℝ S) (a b:ℝ):
    Convex ℝ ((fun x=>a*x+b) ⁻¹' S):=by
  intro x hx y hy u v hu hv huv
  have h:=hS hx hy hu hv huv
  change a*(u*x+v*y)+b∈ S
  have he:a*(u*x+v*y)+b=u*(a*x+b)+v*(a*y+b):=by
    calc
      a*(u*x+v*y)+b=a*(u*x+v*y)+(u+v)*b:=by rw [huv,one_mul]
      _=u*(a*x+b)+v*(a*y+b):=by ring
  rw [he]
  exact h
public noncomputable def ofArc (P:zbF J M):zfR (J:=J) P.path where
  Index:=Unit
  finite:=inferInstance
  region:=fun _=>Icc 0 1
  closed:=fun _=>isClosed_Icc
  convex:=fun _=>convex_Icc 0 1
  subset:=fun _=>Subset.rfl
  arc:=fun _=>P
  slope:=fun _=>P.finish-P.start
  offset:=fun _=>P.start
  cover:=fun t=>⟨(),t.property⟩
  parameter:=by
    intro _ t ht
    have h:=((iccHomeoI P.start P.finish P.start_lt_finish).symm ⟨t,ht⟩).property
    simpa only [iccHomeoI_symm_apply_coe] using h
  agree:=by
    intro _ t _
    change P.curve (((iccHomeoI P.start P.finish P.start_lt_finish).symm t):ℝ)=_
    rw [iccHomeoI_symm_apply_coe]
variable {x y:M} {γ:Path x y}
public noncomputable def cast (P:zfR (J:=J) γ) {x' y':M}
    (hx:x'=x) (hy:y'=y):zfR (J:=J) (γ.cast hx hy) where
  Index:=P.Index
  finite:=P.finite
  region:=P.region
  closed:=P.closed
  convex:=P.convex
  subset:=P.subset
  arc:=P.arc
  slope:=P.slope
  offset:=P.offset
  cover:=P.cover
  parameter:=P.parameter
  agree:=P.agree
public noncomputable def subpath (P:zfR (J:=J) γ) (s t:I):
    zfR (J:=J) (γ.subpath s t):=by
  let a:ℝ:=(t:ℝ)-(s:ℝ)
  let b:ℝ:=s
  have haff (u:I):a*(u:ℝ)+b=(Icc.convexComb s t u:ℝ):=by
    rw [Icc.coe_convexComb]
    dsimp [a,b]
    ring
  refine {
    Index:=P.Index
    finite:=P.finite
    region:=fun i=>Icc 0 1 ∩ (fun u=>a*u+b) ⁻¹' P.region i
    closed:=fun i=>isClosed_Icc.inter ((P.closed i).preimage (by fun_prop))
    convex:=fun i=>(convex_Icc 0 1).inter (zHZ (P.convex i) a b)
    subset:=fun _=>inter_subset_left
    arc:=P.arc
    slope:=fun i=>P.slope i*a
    offset:=fun i=>P.slope i*b+P.offset i
    cover:= ?_
    parameter:= ?_
    agree:= ?_ }
  · intro u
    obtain ⟨i,hi⟩:=P.cover (Icc.convexComb s t u)
    refine ⟨i,u.property,?_⟩
    change a*(u:ℝ)+b∈ P.region i
    rw [haff u]
    exact hi
  · intro i u hu
    have h:=P.parameter i (a*u+b) hu.2
    convert h using 1; ring
  · intro i u hu
    have hmem:(Icc.convexComb s t u:ℝ)∈ P.region i:=by
      rw [← haff u]
      exact hu.2
    have h:=P.agree i (Icc.convexComb s t u) hmem
    change γ (Icc.convexComb s t u)=_
    rw [h,← haff u]
    congr 1
    ring
end zfR
end FS
end SR
end
section
open Set Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {J:ModelWithCorners ℝ E H}
  {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {x y z:M} {γ:Path x y} {δ:Path y z}
namespace zfR
public noncomputable def trans (P:zfR (J:=J) γ) (Q:zfR (J:=J) δ):
    zfR (J:=J) (γ.trans δ):=by
  haveI:=P.finite
  haveI:=Q.finite
  let L:P.Index→ Set ℝ:=fun i=>Icc 0 (1/2) ∩ (fun t=>2*t) ⁻¹' P.region i
  let R:Q.Index→ Set ℝ:=fun i=>Icc (1/2) 1 ∩ (fun t=>2*t-1) ⁻¹' Q.region i
  refine {
    Index:=P.Index ⊕ Q.Index
    finite:=inferInstance
    region:=Sum.elim L R
    closed:= ?_
    convex:= ?_
    subset:= ?_
    arc:=Sum.elim P.arc Q.arc
    slope:=Sum.elim (fun i=>2*P.slope i) (fun i=>2*Q.slope i)
    offset:=Sum.elim P.offset (fun i=>Q.offset i-Q.slope i)
    cover:= ?_
    parameter:= ?_
    agree:= ?_ }
  · intro i
    cases i with
    | inl i=>exact isClosed_Icc.inter ((P.closed i).preimage (by fun_prop))
    | inr i=>exact isClosed_Icc.inter ((Q.closed i).preimage (by fun_prop))
  · intro i
    cases i with
    | inl i=>
      exact (convex_Icc 0 (1/2)).inter (by
        simpa only [add_zero] using zHZ (P.convex i) 2 0)
    | inr i=>
      exact (convex_Icc (1/2) 1).inter (by
        simpa only [sub_eq_add_neg] using zHZ (Q.convex i) 2 (-1))
  · intro i t ht
    cases i with
    | inl i=>exact ⟨ht.1.1,ht.1.2.trans (by norm_num)⟩
    | inr i=>exact ⟨(by norm_num:(0:ℝ)≤ 1/2).trans ht.1.1,ht.1.2⟩
  · intro t
    by_cases ht:(t:ℝ)≤ 1/2
    · let u:I:=⟨2*t,by constructor <;> linarith [t.property.1]⟩
      obtain ⟨i,hi⟩:=P.cover u
      exact ⟨Sum.inl i,⟨t.property.1,ht⟩,hi⟩
    · let u:I:=⟨2*t-1,by constructor <;> linarith [t.property.2]⟩
      obtain ⟨i,hi⟩:=Q.cover u
      exact ⟨Sum.inr i,⟨(not_le.mp ht).le,t.property.2⟩,hi⟩
  · intro i t ht
    cases i with
    | inl i=>
      have h:=P.parameter i (2*t) ht.2
      change 2*P.slope i*t+P.offset i∈ Icc (P.arc i).start (P.arc i).finish
      convert h using 1; ring
    | inr i=>
      have h:=Q.parameter i (2*t-1) ht.2
      change 2*Q.slope i*t+(Q.offset i-Q.slope i)∈ Icc (Q.arc i).start (Q.arc i).finish
      convert h using 1; ring
  · intro i t ht
    cases i with
    | inl i=>
      let u:I:=⟨2*t,P.subset i ht.2⟩
      have hp:(γ.trans δ) t=γ u:=by
        calc
          (γ.trans δ) t=(γ.trans δ).extend (t:ℝ):=((γ.trans δ).extend_extends' t).symm
          _=γ.extend (2*t):=Path.extend_trans_of_le_half γ δ ht.1.2
          _=γ u:=γ.extend_apply u.property
      rw [hp,P.agree i u ht.2]
      congr 1
      dsimp [u]
      ring
    | inr i=>
      let u:I:=⟨2*t-1,Q.subset i ht.2⟩
      have hp:(γ.trans δ) t=δ u:=by
        calc
          (γ.trans δ) t=(γ.trans δ).extend (t:ℝ):=((γ.trans δ).extend_extends' t).symm
          _=δ.extend (2*t-1):=Path.extend_trans_of_half_le γ δ ht.1.1
          _=δ u:=δ.extend_apply u.property
      rw [hp,Q.agree i u ht.2]
      congr 1
      dsimp [u]
      ring
end zfR
end FS
end SR
end
section
open Set Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {J:ModelWithCorners ℝ E H}
  {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {x y:M} {γ:Path x y}
lemma zd7.cover (hγ:zd7 J γ):
    Nonempty (zfR (J:=J) γ):=by
  induction hγ with
  | arc P=>exact ⟨zfR.ofArc P⟩
  | subpath hγ s t ih=>exact ⟨ih.some.subpath s t⟩
  | trans hγ hδ ihγ ihδ=>exact ⟨ihγ.some.trans ihδ.some⟩
  | cast hγ hx hy ih=>exact ⟨ih.some.cast hx hy⟩
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {J:ModelWithCorners ℝ E H}
  {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {x y:M} {γ:Path x y}
namespace zfR
lemma ZOg (P:zfR (J:=J) γ) (i:P.Index)
    (hne:(P.region i).Nonempty):
    P.region i=Icc (sInf (P.region i)) (sSup (P.region i)):=by
  apply eq_Icc_of_connected_compact
  · exact ⟨hne,(P.convex i).isPreconnected⟩
  · exact isCompact_Icc.of_isClosed_subset (P.closed i) (P.subset i)
lemma ZOp (P:zfR (J:=J) γ)
    (hγ:Function.Injective γ):
    ∃ S:Set ℝ,S.Finite∧ ∀ t∈ Ioo (0:ℝ) 1,t ∉ S→
      ∃ (A:zbF J M) (a b:ℝ),a≠ 0∧
        a*t+b∈ A.domain∧γ.extend=ᶠ[𝓝 t] (fun u=>A.curve (a*u+b)):=by
  let _:=P.finite
  let S:=range (fun i=>sInf (P.region i)) ∪ range (fun i=>sSup (P.region i))
  refine ⟨S,(finite_range _).union (finite_range _),?_⟩
  intro t ht htS
  let tI:I:=⟨t,⟨ht.1.le,ht.2.le⟩⟩
  obtain ⟨i,hi⟩:=P.cover tI
  have heq:=P.ZOg i ⟨t,hi⟩
  have hti:t∈ Ioo (sInf (P.region i)) (sSup (P.region i)):=by
    have htcc:t∈ Icc (sInf (P.region i)) (sSup (P.region i)):=heq ▸ hi
    refine ⟨lt_of_le_of_ne htcc.1 ?_,lt_of_le_of_ne htcc.2 ?_⟩
    · intro he
      exact htS (Or.inl ⟨i,he⟩)
    · intro he
      exact htS (Or.inr ⟨i,he.symm⟩)
  have hlr:sInf (P.region i) < sSup (P.region i):=hti.1.trans hti.2
  have hlmem:sInf (P.region i)∈ P.region i:=heq.symm.subset (left_mem_Icc.mpr hlr.le)
  have hrmem:sSup (P.region i)∈ P.region i:=heq.symm.subset (right_mem_Icc.mpr hlr.le)
  let l:I:=⟨sInf (P.region i),P.subset i hlmem⟩
  let r:I:=⟨sSup (P.region i),P.subset i hrmem⟩
  have ha:P.slope i≠ 0:=by
    intro hz
    have hsame:γ l=γ r:=by rw [P.agree i l hlmem,P.agree i r hrmem,hz]; simp
    have hval:=congrArg (fun u:I=>(u:ℝ)) (hγ hsame)
    exact hlr.ne hval
  refine ⟨P.arc i,P.slope i,P.offset i,ha,(P.arc i).interval_subset (P.parameter i t hi),?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hti,isOpen_Ioo.mem_nhds ht] with u hu hu01
  have humem:u∈ P.region i:=by rw [heq]; exact ⟨hu.1.le,hu.2.le⟩
  rw [Path.extend_apply γ ⟨hu01.1.le,hu01.2.le⟩]
  exact P.agree i ⟨u,⟨hu01.1.le,hu01.2.le⟩⟩ humem
end zfR
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {J:ModelWithCorners ℝ E H}
  {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {x y:M} {γ:Path x y}
lemma zCq {a b:ℝ} (ha:a≠ 0) (t:ℝ):
    Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun u:ℝ=>a*u+b) t):=by
  have hA:HasDerivAt (fun u:ℝ=>a*u+b) a t:=by simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul a).add_const b
  have hD:=hA.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [hD]
  intro u v huv
  change ℝ at u v
  change u*a=v*a at huv
  exact (mul_right_cancel₀ ha huv:(u:ℝ)=(v:ℝ))
lemma zd7.ZRX (hP:zd7 J γ)
    (hi:Function.Injective γ):
    ∃ S:Set ℝ,S.Finite∧ ∀ t∈ Ioo (0:ℝ) 1,t ∉ S→
      ContMDiffAt 𝓘(ℝ) J ∞ γ.extend t∧
      Function.Injective (mfderiv 𝓘(ℝ) J γ.extend t):=by
  obtain ⟨S,hS,hgerms⟩:=hP.cover.some.ZOp hi
  refine ⟨S,hS,?_⟩
  intro t ht htS
  obtain ⟨A,a,b,ha,hab,he⟩:=hgerms t ht htS
  have hA:=A.smooth.contMDiffAt (A.domain_open.mem_nhds hab)
  have hparam:ContDiff ℝ ∞ (fun u:ℝ=>a*u+b):=by fun_prop
  have hC:ContMDiffAt 𝓘(ℝ) J ∞ (fun u:ℝ=>A.curve (a*u+b)) t:=
    hA.comp t hparam.contMDiff.contMDiffAt
  refine ⟨hC.congr_of_eventuallyEq he,?_⟩
  have hreg:Function.Injective (mfderiv 𝓘(ℝ) J (fun u:ℝ=>A.curve (a*u+b)) t):=by
    change Function.Injective (mfderiv 𝓘(ℝ) J (A.curve ∘ fun u:ℝ=>a*u+b) t)
    rw [mfderiv_comp t (hA.mdifferentiableAt (by simp)) (hparam.contMDiff.mdifferentiable (by simp) t)]
    exact (A.regular _ hab).comp (zCq ha t)
  have hD:mfderiv 𝓘(ℝ) J γ.extend t=mfderiv 𝓘(ℝ) J (fun u=>A.curve (a * u + b)) t:=he.mfderiv_eq
  exact hD.symm ▸ hreg
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZcG {γ:ℝ→ Base} (hγ:ContDiff ℝ ∞ γ) (t:ℝ)
    (h0:deriv (fun u=>γ u 0) t≠ 0):
    ∃ (g:ℝ→ ℝ) (U:Set ℝ),ContDiff ℝ ∞ g∧IsOpen U∧t∈ U∧
      ∀ u∈ U,γ u= ![γ u 0,g (γ u 0)]:=by
  let d:=deriv (fun u=>γ u 0) t
  let s:ℝ:=if 0 < d then 1 else -1
  have hd:0 < s*d:=by
    dsimp only [s]
    split_ifs with hp
    · simpa using hp
    · have hn:d < 0:=lt_of_le_of_ne (not_lt.mp hp) h0
      simpa using hn
  let h:ℝ→ ℝ:=fun u=>s*γ u 0
  have hγ0:ContDiff ℝ ∞ (fun u=>γ u 0):=(contDiff_apply ℝ ℝ 0).comp hγ
  have hh:ContDiff ℝ ∞ h:=contDiff_const.mul hγ0
  have hdt:deriv h t=s*d:=(hγ0.differentiable (by simp) t |>.hasDerivAt.const_mul s).deriv
  obtain ⟨e,_,hei,_,he⟩:=zzS hh t (hdt ▸ hd)
  let g:ℝ→ ℝ:=fun x=>γ (e.symm (s*x)) 1
  have hg:ContDiff ℝ ∞ g:=(contDiff_apply ℝ ℝ 1).comp
    (hγ.comp (hei.comp (contDiff_const.mul contDiff_id)))
  obtain ⟨U,hU,htU,hsub⟩:=mem_nhds_iff.mp he
  refine ⟨g,U,hg,htU,hsub,?_⟩
  intro u hu
  have heu:e u=s*γ u 0:=hU hu
  have hu':e.symm (s*γ u 0)=u:=by rw [← heu,e.symm_apply_apply]
  ext i
  fin_cases i
  · rfl
  · change γ u 1=γ (e.symm (s*γ u 0)) 1
    rw [hu']
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
lemma zNv {v:Base} (hv:v≠ 0) (hv0:v 0=0):v 1≠ 0:=by
  intro hv1
  apply hv
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
lemma Zv5 {v w:Base} (hv:v≠ 0) (hw:w≠ 0):
    ∃ a:ℝ,v 0+a*v 1≠ 0∧w 0+a*w 1≠ 0:=by
  by_cases hv0:v 0=0
  · have hv1:=zNv hv hv0
    by_cases hw0:w 0=0
    · have hw1:=zNv hw hw0
      exact ⟨1,by simpa only [hv0,zero_add,one_mul] using hv1,
        by simpa only [hw0,zero_add,one_mul] using hw1⟩
    · by_cases hw1:w 0+w 1=0
      · refine ⟨2,?_,?_⟩
        · simpa only [hv0,zero_add] using mul_ne_zero (by norm_num:(2:ℝ)≠ 0) hv1
        · intro h; apply hw0; linarith
      · exact ⟨1,by simpa only [hv0,zero_add,one_mul] using hv1,by simpa only [one_mul] using hw1⟩
  · by_cases hw0:w 0=0
    · have hw1:=zNv hw hw0
      by_cases hv1:v 0+v 1=0
      · refine ⟨2,?_,?_⟩
        · intro h; apply hv0; linarith
        · simpa only [hw0,zero_add] using mul_ne_zero (by norm_num:(2:ℝ)≠ 0) hw1
      · exact ⟨1,by simpa only [one_mul] using hv1,by simpa only [hw0,zero_add,one_mul] using hw1⟩
    · exact ⟨0,by simpa using hv0,by simpa using hw0⟩
lemma Zv4 {v w:Base} (hv:v≠ 0) (hw:w≠ 0):
    ∃ e:Base ≃L[ℝ] Base,(e v) 0≠ 0∧(e w) 0≠ 0:=by
  obtain ⟨a,hv',hw'⟩:=Zv5 hv hw
  exact ⟨ZJE a,hv',hw'⟩
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zn9 {γ δ:ℝ→ Base} (hγ:ContDiff ℝ ∞ γ)
    (hδ:ContDiff ℝ ∞ δ) {s t:ℝ} (hs:deriv γ s≠ 0) (ht:deriv δ t≠ 0):
    ∃ (e:Base ≃L[ℝ] Base) (g h:ℝ→ ℝ) (U V:Set ℝ),
      ContDiff ℝ ∞ g∧ContDiff ℝ ∞ h∧IsOpen U∧IsOpen V∧s∈ U∧t∈ V∧
      (∀ u∈ U,e (γ u)= ![(e (γ u)) 0,g ((e (γ u)) 0)])∧
      (∀ v∈ V,e (δ v)= ![(e (δ v)) 0,h ((e (δ v)) 0)])∧
      deriv (fun u=>(e (γ u)) 0) s≠ 0∧deriv (fun v=>(e (δ v)) 0) t≠ 0:=by
  obtain ⟨e,hes,het⟩:=Zv4 hs ht
  have hγe:HasDerivAt (e ∘ γ) (e (deriv γ s)) s:=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hγ.differentiable (by simp) s).hasDerivAt
  have hδe:HasDerivAt (e ∘ δ) (e (deriv δ t)) t:=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hδ.differentiable (by simp) t).hasDerivAt
  have hs0:deriv (fun u=>(e (γ u)) 0) s≠ 0:=by
    have h:=(hasDerivAt_pi.mp hγe 0).deriv
    dsimp only [Function.comp_apply] at h
    rw [h]
    exact hes
  have ht0:deriv (fun v=>(e (δ v)) 0) t≠ 0:=by
    have h:=(hasDerivAt_pi.mp hδe 0).deriv
    dsimp only [Function.comp_apply] at h
    rw [h]
    exact het
  obtain ⟨g,U,hg,hU,hsU,hγgraph⟩:=ZcG (e.contDiff.comp hγ) s hs0
  obtain ⟨h,V,hh,hV,htV,hδgraph⟩:=ZcG (e.contDiff.comp hδ) t ht0
  exact ⟨e,g,h,U,V,hg,hh,hU,hV,hsU,htV,hγgraph,hδgraph,hs0,ht0⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zhe {γ:ℝ→ M} {U:Set ℝ}
    (hU:IsOpen U) (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ U)
    {t:ℝ} (ht:t∈ U) (p:M) (hp:γ t∈ (chart p).source)
    (hr:Function.Injective (mfderiv 𝓘(ℝ) pM γ t)):
    ∃ (F:ℝ→ Base) (V:Set ℝ),ContDiff ℝ ∞ F∧IsOpen V∧t∈ V∧V ⊆ U∧
      (∀ u∈ V,γ u∈ (chart p).source∧F u=chart p (γ u))∧deriv F t≠ 0:=by
  let W:=U ∩ γ ⁻¹' (chart p).source
  have hW:IsOpen W:=hγ.continuousOn.isOpen_inter_preimage hU (chart p).open_source
  have htW:t∈ W:=⟨ht,hp⟩
  let φ:ℝ→ Base:=chart p ∘ γ
  have hφ:ContDiffOn ℝ ∞ φ W:=
    ((chart_smooth p).comp (hγ.mono inter_subset_left) (fun _ hu=>hu.2)).contDiffOn
  obtain ⟨V,hV,htV,hVW,F,hF,hFφ⟩:=zax.zfT
    (isCompact_singleton (x:=t)) hW (singleton_subset_iff.mpr htW) hφ
  have he:F=ᶠ[𝓝 t] φ:=hFφ.eventuallyEq_of_mem (hV.mem_nhds (htV (by simp)))
  have hφi:Function.Injective (fderiv ℝ φ t):=by
    rw [← mfderiv_eq_fderiv,mfderiv_comp t
      (((chart_smooth p).contMDiffAt ((chart p).open_source.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hγ.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp))]
    exact ((zjK p).mfderiv_injective hp).comp hr
  have hFi:Function.Injective (fderiv ℝ F t):=by rw [he.fderiv_eq]; exact hφi
  have hFn:deriv F t≠ 0:=by
    intro hz
    have h01:fderiv ℝ F t 1=fderiv ℝ F t 0:=by
      rw [fderiv_apply_one_eq_deriv,hz,map_zero]
    have hn:=hFi h01
    norm_num at hn
  refine ⟨F,V,hF,hV,htV (by simp),hVW.trans inter_subset_left,?_,hFn⟩
  intro u hu
  exact ⟨(hVW hu).2,hFφ hu⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zoa {γ δ:ℝ→ M} {A B:Set ℝ}
    (hA:IsOpen A) (hB:IsOpen B)
    (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ A) (hδ:ContMDiffOn 𝓘(ℝ) pM ∞ δ B)
    {s t:ℝ} (hs:s∈ A) (ht:t∈ B) (hpoint:γ s=δ t)
    (hγr:Function.Injective (mfderiv 𝓘(ℝ) pM γ s))
    (hδr:Function.Injective (mfderiv 𝓘(ℝ) pM δ t)):
    ∃ (c:OpenPartialHomeomorph M Base) (g h:ℝ→ ℝ) (U V:Set ℝ),
      ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source∧
      ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target∧
      ContDiff ℝ ∞ g∧ContDiff ℝ ∞ h∧IsOpen U∧IsOpen V∧
      s∈ U∧t∈ V∧U ⊆ A∧V ⊆ B∧
      (∀ u∈ U,γ u∈ c.source∧c (γ u)= ![c (γ u) 0,g (c (γ u) 0)])∧
      (∀ v∈ V,δ v∈ c.source∧c (δ v)= ![c (δ v) 0,h (c (δ v) 0)])∧
      deriv (fun u=>c (γ u) 0) s≠ 0∧deriv (fun v=>c (δ v) 0) t≠ 0:=by
  let p:=γ s
  have hp:γ s∈ (chart p).source:=by
    simpa only [p,chart_source] using mem_chart_source Plane (γ s)
  have hp':δ t∈ (chart p).source:=hpoint ▸ hp
  obtain ⟨F,I,hF,hI,hsI,hIA,hFI,hFr⟩:=Zhe hA hγ hs p hp hγr
  obtain ⟨G,J,hG,hJ,htJ,hJB,hGJ,hGr⟩:=Zhe hB hδ ht p hp' hδr
  obtain ⟨e,g,h,U,V,hg,hh,hU,hV,hsU,htV,hFg,hGh,hFd,hGd⟩:=Zn9 hF hG hFr hGr
  let c:=(chart p).trans e.toHomeomorph.toOpenPartialHomeomorph
  have hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source:=
    e.contDiff.contMDiff.comp_contMDiffOn ((chart_smooth p).mono inter_subset_left)
  have hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target:=
    (zd1 p).comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hx=>hx.2)
  refine ⟨c,g,h,I ∩ U,J ∩ V,hcs,hci,hg,hh,hI.inter hU,hJ.inter hV,
    ⟨hsI,hsU⟩,⟨htJ,htV⟩,inter_subset_left.trans hIA,inter_subset_left.trans hJB,?_,?_,?_,?_⟩
  · intro u hu
    refine ⟨⟨(hFI u hu.1).1,mem_univ _⟩,?_⟩
    have he:=hFg u hu.2
    rw [(hFI u hu.1).2] at he
    exact he
  · intro v hv
    refine ⟨⟨(hGJ v hv.1).1,mem_univ _⟩,?_⟩
    have he:=hGh v hv.2
    rw [(hGJ v hv.1).2] at he
    exact he
  · have he:(fun u=>c (γ u) 0)=ᶠ[𝓝 s] (fun u=>e (F u) 0):=by
      filter_upwards [hI.mem_nhds hsI] with u hu
      change e (chart p (γ u)) 0=e (F u) 0
      rw [(hFI u hu).2]
    rw [he.deriv_eq]
    exact hFd
  · have he:(fun v=>c (δ v) 0)=ᶠ[𝓝 t] (fun v=>e (G v) 0):=by
      filter_upwards [hJ.mem_nhds htJ] with v hv
      change e (chart p (δ v)) 0=e (G v) 0
      rw [(hGJ v hv).2]
    rw [he.deriv_eq]
    exact hGd
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Zhf {γ:ℝ→ M} {U:Set ℝ}
    (hU:IsOpen U) (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ U)
    (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (g:ℝ→ ℝ) (hgraph: ∀ u∈ U,γ u∈ c.source∧
      c (γ u)= ![c (γ u) 0,g (c (γ u) 0)])
    {s:ℝ} (hs:s∈ U) (hd:deriv (fun u=>c (γ u) 0) s≠ 0):
    ∃ (e:ℝ ≃ₜ ℝ) (W:Set ℝ),
      ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
      (StrictMono e ∨ StrictAnti e)∧IsOpen W∧s∈ W∧W ⊆ U∧
      (∀ u∈ W,e u=c (γ u) 0)∧
      IsOpen (e '' W)∧e s∈ e '' W∧
      (∀ x∈ e '' W,![x,g x]∈ c.target∧
        c.symm ![x,g x]=γ (e.symm x)):=by
  have hcoord:ContDiffOn ℝ ∞ (fun u=>c (γ u) 0) U:=
    (contDiff_apply ℝ ℝ 0).comp_contDiffOn
      (hcs.comp hγ (fun u hu=>(hgraph u hu).1)).contDiffOn
  obtain ⟨e,he,hei,hem,hee⟩:=ZaH hU hcoord hs hd
  obtain ⟨V,hV,hsV,hVe⟩:=mem_nhds_iff.mp hee
  let W:=U ∩ V
  have hW:IsOpen W:=hU.inter hsV
  have hsW:s∈ W:=⟨hs,hVe⟩
  refine ⟨e,W,he,hei,hem,hW,hsW,inter_subset_left,?_,e.isOpenMap _ hW,
    mem_image_of_mem e hsW,?_⟩
  · intro u hu
    exact hV hu.2
  · rintro x ⟨u,hu,rfl⟩
    have heq:c (γ u)= ![e u,g (e u)]:=by
      rw [hV hu.2]
      exact (hgraph u hu.1).2
    refine ⟨heq ▸ c.map_source (hgraph u hu.1).1,?_⟩
    rw [e.symm_apply_apply,← heq,c.left_inv (hgraph u hu.1).1]
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {J:ModelWithCorners ℝ E H}
  {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {x y:M} {γ:Path x y}
namespace zfR
lemma ZGX (P:zfR (J:=J) γ) {t:ℝ}
    (ht:t∈ Ioo (0:ℝ) 1):
    ∃ (i j:P.Index) (l r:ℝ),l < t∧t < r∧
      Icc l t ⊆ P.region i∧Icc t r ⊆ P.region j:=by
  let _:=P.finite
  have hL: ∀ᶠ u in 𝓝[<] t,∃ i,u∈ P.region i:=by
    filter_upwards [(eventually_gt_nhds ht.1).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hut
    exact P.cover ⟨u,⟨hu.le,hut.le.trans ht.2.le⟩⟩
  have hR: ∀ᶠ u in 𝓝[>] t,∃ i,u∈ P.region i:=by
    filter_upwards [(eventually_lt_nhds ht.2).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hut
    exact P.cover ⟨u,⟨ht.1.le.trans hut.le,hu.le⟩⟩
  obtain ⟨i,hi⟩:=frequently_exists.mp hL.frequently
  obtain ⟨j,hj⟩:=frequently_exists.mp hR.frequently
  have hti:t∈ P.region i:=(P.closed i).mem_of_frequently_of_tendsto hi
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  have htj:t∈ P.region j:=(P.closed j).mem_of_frequently_of_tendsto hj
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨l,hli,hlt⟩:=(hi.and_eventually self_mem_nhdsWithin).exists
  obtain ⟨r,hrj,htr⟩:=(hj.and_eventually self_mem_nhdsWithin).exists
  exact ⟨i,j,l,r,hlt,htr,(P.convex i).ordConnected.out hli hti,
    (P.convex j).ordConnected.out htj hrj⟩
lemma zE4 (P:zfR (J:=J) γ)
    (hγ:Function.Injective γ) (i:P.Index) {l r:ℝ}
    (hlr:l < r) (hsub:Icc l r ⊆ P.region i):P.slope i≠ 0:=by
  intro hz
  have hl:=hsub (left_mem_Icc.mpr hlr.le)
  have hr:=hsub (right_mem_Icc.mpr hlr.le)
  let lI:I:=⟨l,P.subset i hl⟩
  let rI:I:=⟨r,P.subset i hr⟩
  have he:γ lI=γ rI:=by rw [P.agree i lI hl,P.agree i rI hr,hz]; simp
  have hh:=congrArg (fun t:I=>(t:ℝ)) (hγ he)
  exact hlr.ne hh
lemma ZGY (P:zfR (J:=J) γ)
    (hγ:Function.Injective γ) {t:ℝ} (ht:t∈ Ioo (0:ℝ) 1):
    ∃ (A B:zbF J M) (a b c d l r:ℝ),
      l < t∧t < r∧a≠ 0∧c≠ 0∧
      (∀ u∈ Icc l t,a*u+b∈ A.domain∧γ.extend u=A.curve (a*u+b))∧
      (∀ u∈ Icc t r,c*u+d∈ B.domain∧γ.extend u=B.curve (c*u+d)):=by
  obtain ⟨i,j,l,r,hlt,htr,hL,hR⟩:=P.ZGX ht
  refine ⟨P.arc i,P.arc j,P.slope i,P.offset i,P.slope j,P.offset j,l,r,
    hlt,htr,P.zE4 hγ i hlt hL,P.zE4 hγ j htr hR,?_,?_⟩
  · intro u hu
    have humem:=hL hu
    have hu01:=P.subset i humem
    refine ⟨(P.arc i).interval_subset (P.parameter i u humem),?_⟩
    rw [Path.extend_apply γ hu01]
    exact P.agree i ⟨u,hu01⟩ humem
  · intro u hu
    have humem:=hR hu
    have hu01:=P.subset j humem
    refine ⟨(P.arc j).interval_subset (P.parameter j u humem),?_⟩
    rw [Path.extend_apply γ hu01]
    exact P.agree j ⟨u,hu01⟩ humem
end zfR
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public structure zdw {x y:M} (γ:Path x y) (t:ℝ) where
  chart:OpenPartialHomeomorph M Base
  chart_smooth:ContMDiffOn pM 𝓘(ℝ,Base) ∞ chart chart.source
  inverse_smooth:ContMDiffOn 𝓘(ℝ,Base) pM ∞ chart.symm chart.target
  leftGraph:ℝ→ ℝ
  rightGraph:ℝ→ ℝ
  left_smooth:ContDiff ℝ ∞ leftGraph
  right_smooth:ContDiff ℝ ∞ rightGraph
  leftParameter:ℝ ≃ₜ ℝ
  rightParameter:ℝ ≃ₜ ℝ
  left_parameter_smooth:ContDiff ℝ ∞ leftParameter
  right_parameter_smooth:ContDiff ℝ ∞ rightParameter
  left_inverse_smooth:ContDiff ℝ ∞ leftParameter.symm
  right_inverse_smooth:ContDiff ℝ ∞ rightParameter.symm
  left_monotone:StrictMono leftParameter ∨ StrictAnti leftParameter
  right_monotone:StrictMono rightParameter ∨ StrictAnti rightParameter
  lower:ℝ
  upper:ℝ
  lower_pos:0 < lower
  lower_lt:lower < t
  lt_upper:t < upper
  upper_lt_one:upper < 1
  left_chart: ∀ u∈ Icc lower t,γ.extend u∈ chart.source∧
    chart (γ.extend u)= ![leftParameter u,leftGraph (leftParameter u)]
  right_chart: ∀ u∈ Icc t upper,γ.extend u∈ chart.source∧
    chart (γ.extend u)= ![rightParameter u,rightGraph (rightParameter u)]
  parameter_match:leftParameter t=rightParameter t
lemma Zet {x y:M} {γ:Path x y}
    (hγ:zd7 pM γ) (hi:Function.Injective γ)
    {t:ℝ} (ht:t∈ Ioo (0:ℝ) 1):Nonempty (zdw γ t):=by
  obtain ⟨A,B,a,b,c,d,l,r,hlt,htr,ha,hc,hL,hR⟩:=
    hγ.cover.some.ZGY hi ht
  let F:ℝ→ M:=fun u=>A.curve (a*u+b)
  let G:ℝ→ M:=fun u=>B.curve (c*u+d)
  let U:Set ℝ:=(fun u:ℝ=>a*u+b) ⁻¹' A.domain
  let V:Set ℝ:=(fun u:ℝ=>c*u+d) ⁻¹' B.domain
  have hsF:ContDiff ℝ ∞ (fun u:ℝ=>a*u+b):=by fun_prop
  have hsG:ContDiff ℝ ∞ (fun u:ℝ=>c*u+d):=by fun_prop
  have hU:IsOpen U:=A.domain_open.preimage hsF.continuous
  have hV:IsOpen V:=B.domain_open.preimage hsG.continuous
  have htU:t∈ U:=(hL t ⟨hlt.le,le_rfl⟩).1
  have htV:t∈ V:=(hR t ⟨le_rfl,htr.le⟩).1
  have hF:ContMDiffOn 𝓘(ℝ) pM ∞ F U:=
    A.smooth.comp hsF.contMDiff.contMDiffOn (fun _ hu=>hu)
  have hG:ContMDiffOn 𝓘(ℝ) pM ∞ G V:=
    B.smooth.comp hsG.contMDiff.contMDiffOn (fun _ hu=>hu)
  have hFi:Function.Injective (mfderiv 𝓘(ℝ) pM F t):=by
    change Function.Injective (mfderiv 𝓘(ℝ) pM (A.curve ∘ fun u:ℝ=>a*u+b) t)
    rw [mfderiv_comp t ((A.smooth.contMDiffAt (A.domain_open.mem_nhds htU)).mdifferentiableAt (by simp))
      (hsF.contMDiff.mdifferentiable (by simp) t)]
    exact (A.regular _ htU).comp (zCq ha t)
  have hGi:Function.Injective (mfderiv 𝓘(ℝ) pM G t):=by
    change Function.Injective (mfderiv 𝓘(ℝ) pM (B.curve ∘ fun u:ℝ=>c*u+d) t)
    rw [mfderiv_comp t ((B.smooth.contMDiffAt (B.domain_open.mem_nhds htV)).mdifferentiableAt (by simp))
      (hsG.contMDiff.mdifferentiable (by simp) t)]
    exact (B.regular _ htV).comp (zCq hc t)
  have hmeet:F t=G t:=(hL t ⟨hlt.le,le_rfl⟩).2.symm.trans (hR t ⟨le_rfl,htr.le⟩).2
  obtain ⟨q,f,g,U1,V1,hqs,hqi,hf,hg,hI,hJ,htI,htJ,hIU,hJV,hIF,hJG,hdF,hdG⟩:=
    Zoa hU hV hF hG htU htV hmeet hFi hGi
  obtain ⟨e,W,he,hei,hem,hW,htW,hWI,heW,_⟩:=
    Zhf hI (hF.mono hIU) q hqs f hIF htI hdF
  obtain ⟨e',W',he',hei',hem',hW',htW',hWJ,heW',_⟩:=
    Zhf hJ (hG.mono hJV) q hqs g hJG htJ hdG
  have hn:W ∩ W' ∩ Ioo l r ∩ Ioo (0:ℝ) 1∈ 𝓝 t:=
    by
      filter_upwards [hW.mem_nhds htW,hW'.mem_nhds htW',
        isOpen_Ioo.mem_nhds ⟨hlt,htr⟩,isOpen_Ioo.mem_nhds ht] with u hu hv hlr h01
      exact ⟨⟨⟨hu,hv⟩,hlr⟩,h01⟩
  obtain ⟨l₀,r₀,⟨hl₀,hr₀⟩,hsub₀⟩:=mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨l',hll₀,hlt'⟩:=exists_between hl₀
  obtain ⟨r',htr',hrr₀⟩:=exists_between hr₀
  have hsub:Icc l' r' ⊆ W ∩ W' ∩ Ioo l r ∩ Ioo (0:ℝ) 1:=
    fun _ hu=>hsub₀ ⟨hll₀.trans_le hu.1,hu.2.trans_lt hrr₀⟩
  have hll:=hsub (left_mem_Icc.mpr (hlt'.trans htr').le)
  have hrr:=hsub (right_mem_Icc.mpr (hlt'.trans htr').le)
  have hleft: ∀ u∈ Icc l' t,γ.extend u∈ q.source∧
      q (γ.extend u)= ![e u,f (e u)]:=by
    intro u hu
    have hum:=hsub ⟨hu.1,hu.2.trans htr'.le⟩
    have hp:=hL u ⟨hll.1.2.1.le.trans hu.1,hu.2⟩
    rw [hp.2]
    exact ⟨(hIF u (hWI hum.1.1.1)).1,by
      rw [heW u hum.1.1.1]
      exact (hIF u (hWI hum.1.1.1)).2⟩
  have hright: ∀ u∈ Icc t r',γ.extend u∈ q.source∧
      q (γ.extend u)= ![e' u,g (e' u)]:=by
    intro u hu
    have hum:=hsub ⟨hlt'.le.trans hu.1,hu.2⟩
    have hp:=hR u ⟨hu.1,hu.2.trans hrr.1.2.2.le⟩
    rw [hp.2]
    exact ⟨(hJG u (hWJ hum.1.1.2)).1,by
      rw [heW' u hum.1.1.2]
      exact (hJG u (hWJ hum.1.1.2)).2⟩
  refine ⟨⟨q,hqs,hqi,f,g,hf,hg,e,e',he,he',hei,hei',hem,hem',l',r',hll.2.1,
    hlt',htr',hrr.2.2,hleft,hright,?_⟩⟩
  have H:=(hleft t ⟨hlt'.le,le_rfl⟩).2.symm.trans (hright t ⟨le_rfl,htr'.le⟩).2
  exact congrFun H 0
end FS
end SR
end
section
open Set Filter unitInterval
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] {p q:M}
lemma zrV (γ:Path p q) (hi:Function.Injective γ):
    InjOn γ.extend (Icc (0:ℝ) 1):=by
  intro u hu v hv he
  rw [Path.extend_apply γ hu,Path.extend_apply γ hv] at he
  exact congrArg (fun z:I=>(z:ℝ)) (hi he)
variable [T2Space M]
lemma zV4 (γ:Path p q) (hi:Function.Injective γ)
    {a t b:ℝ} (ha:0≤ a) (hat:a < t) (htb:t < b) (hb:b≤ 1)
    {O:Set M} (hO:IsOpen O) (htO:γ.extend t∈ O):
    ∃ V:Set M,IsOpen V∧γ.extend t∈ V∧V ⊆ O∧
      ∀ u∈ Icc (0:ℝ) a ∪ Icc b 1,γ.extend u ∉ V:=by
  let K:=γ.extend '' (Icc (0:ℝ) a ∪ Icc b 1)
  have hK:IsCompact K:=(isCompact_Icc.union isCompact_Icc).image γ.continuous_extend
  have htK:γ.extend t ∉ K:=by
    rintro ⟨u,hu,he⟩
    have ht01:t∈ Icc (0:ℝ) 1:=⟨ha.trans hat.le,htb.le.trans hb⟩
    have hu01:u∈ Icc (0:ℝ) 1:=by
      rcases hu with hu | hu
      · exact ⟨hu.1,hu.2.trans (hat.le.trans ht01.2)⟩
      · exact ⟨(ht01.1.trans htb.le).trans hu.1,hu.2⟩
    have heu:=zrV γ hi hu01 ht01 he
    subst u
    rcases hu with hu | hu
    · exact (not_le_of_gt hat) hu.2
    · exact (not_le_of_gt htb) hu.1
  refine ⟨O \ K,hO.sdiff hK.isClosed,⟨htO,htK⟩,sdiff_subset,?_⟩
  intro u hu hv
  exact hv.2 ⟨u,hu,rfl⟩
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q}
lemma zFk (hi:Function.Injective γ)
    {U:Set ℝ} (hU:IsOpen U) (hU01:U ⊆ Ioo (0:ℝ) 1)
    (hreg: ∀ t∈ U,ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
      Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t))
    {a b:ℝ} (hab:a < b) (hsub:Icc a b ⊆ U):
    ∃ P:zbF pM M,
      P.start=a∧P.finish=b∧P.curve=γ.extend:=by
  have hs:ContMDiffOn 𝓘(ℝ) pM ∞ γ.extend U:=
    fun t ht=>(hreg t ht).1.contMDiffWithinAt
  have hsub01:Icc a b ⊆ Icc (0:ℝ) 1:=
    fun t ht=>⟨(hU01 (hsub ht)).1.le,(hU01 (hsub ht)).2.le⟩
  have hinj:InjOn γ.extend (Icc a b):=(zrV γ hi).mono hsub01
  exact ⟨⟨γ.extend,a,b,hab,U,hU,hsub,hs,fun t ht=>(hreg t ht).2,hinj⟩,rfl,rfl,rfl⟩
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
public def zeW (t:ℝ):ℝ:=Real.smoothTransition ((t+1)/2)
lemma zvN:ContDiff ℝ ∞ zeW:=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
lemma zIB {t:ℝ} (ht:t≤ -1):zeW t=0:=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma zIA {t:ℝ} (ht:1≤ t):zeW t=1:=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma zCP (t:ℝ):zeW t∈ Icc (0:ℝ) 1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma Zxg {x y:ℝ} (hx:0 < x) (hxy:x < y):
    expNegInvGlue x < expNegInvGlue y:=by
  simp only [expNegInvGlue,not_le.mpr hx,not_le.mpr (hx.trans hxy),ite_false]
  apply Real.exp_lt_exp.mpr
  exact neg_lt_neg (inv_strictAnti₀ hx hxy)
lemma zRO {t:ℝ} (ht:0 < t):
    zeW (-t) < zeW t:=by
  let u:=(t+1)/2
  let v:=(-t+1)/2
  have hu:0 < u:=by dsimp [u]; linarith
  have hvu:v < u:=by dsimp [u,v]; linarith
  have hev:expNegInvGlue v < expNegInvGlue u:=by
    by_cases hv:0 < v
    · exact Zxg hv hvu
    · rw [expNegInvGlue.zero_of_nonpos (not_lt.mp hv)]
      exact expNegInvGlue.pos_of_pos hu
  have huv:1-u=v:=by dsimp [u,v]; ring
  have hvu':1-v=u:=by dsimp [u,v]; ring
  change Real.smoothTransition v < Real.smoothTransition u
  rw [Real.smoothTransition,Real.smoothTransition,huv,hvu',add_comm (expNegInvGlue v)]
  exact div_lt_div_of_pos_right hev (Real.smoothTransition.pos_denom u |>.trans_eq (by rw [huv]))
lemma Zxf (x:ℝ):
    HasDerivAt expNegInvGlue ((x⁻¹)^2 * expNegInvGlue x) x:=by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1:Polynomial ℝ) x
lemma zRN:HasDerivAt zeW 1 0:=by
  let e:=expNegInvGlue (1/2)
  have he:0 < e:=expNegInvGlue.pos_of_pos (by norm_num)
  have hE:HasDerivAt expNegInvGlue (4*e) (1/2):=by
    convert Zxf (1/2) using 1
    norm_num [e]
  have hL:HasDerivAt (fun t:ℝ=>(t+1)/2) (1/2) 0:=
    (((hasDerivAt_id (0:ℝ)).add_const 1).div_const 2).congr_deriv (by norm_num)
  have hR:HasDerivAt (fun t:ℝ=>1-(t+1)/2) (-1/2) 0:=
    (hL.const_sub 1).congr_deriv (by norm_num)
  have hA:HasDerivAt (fun t:ℝ=>expNegInvGlue ((t+1)/2)) (2*e) 0:=by
    have hE':HasDerivAt expNegInvGlue (4*e) ((0+1)/2):=by
      convert hE using 1
      norm_num
    convert hE'.comp 0 hL using 1 <;> first | rfl | ring
  have hB:HasDerivAt (fun t:ℝ=>expNegInvGlue (1-(t+1)/2)) (-2*e) 0:=by
    have hE':HasDerivAt expNegInvGlue (4*e) (1-(0+1)/2):=by
      convert hE using 1
      norm_num
    convert hE'.comp 0 hR using 1 <;> first | rfl | ring
  have hD:=hA.div (hA.add hB) (by
    norm_num only [Pi.add_apply,zero_add]
    change e+e≠ 0
    positivity)
  refine hD.congr_deriv ?_
  norm_num only [Pi.add_apply,zero_add]
  change ((2*e)*(e+e)-e*(2*e+ -2*e))/(e+e)^2=1
  field_simp [ne_of_gt he]
  ring
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zgS (f g:ℝ→ ℝ) (a b t:ℝ):Base:=
  ![a+b*t^2,(1-zeW t)*f (a+b*t^2)+zeW t*g (a+b*t^2)]
lemma zGv {f g:ℝ→ ℝ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (a b:ℝ):ContDiff ℝ ∞ (zgS f g a b):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun t:ℝ=>a+b*t^2)
    fun_prop
  · change ContDiff ℝ ∞ (fun t:ℝ=>
      (1-zeW t)*f (a+b*t^2)+zeW t*g (a+b*t^2))
    exact ((contDiff_const.sub zvN).mul (hf.comp (by fun_prop))).add
      (zvN.mul (hg.comp (by fun_prop)))
lemma zOE {f g:ℝ→ ℝ} {a b t:ℝ} (ht:t≤ -1):
    zgS f g a b t= ![a+b*t^2,f (a+b*t^2)]:=by
  simp [zgS,zIB ht]
lemma zOF {f g:ℝ→ ℝ} {a b t:ℝ} (ht:1≤ t):
    zgS f g a b t= ![a+b*t^2,g (a+b*t^2)]:=by
  simp [zgS,zIA ht]
lemma zOD {f g:ℝ→ ℝ} {a b T t:ℝ}
    (hb:0≤ b) (ht:t∈ Icc (-T) T):
    (zgS f g a b t) 0∈ Icc a (a+b*T^2):=by
  change a+b*t^2∈ Icc a (a+b*T^2)
  have hsq:t^2≤ T^2:=by
    have hprod:=mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤ T+t by linarith [ht.1])
    nlinarith
  constructor
  · nlinarith [mul_nonneg hb (sq_nonneg t)]
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hb)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zxm {C:ℝ→ Base} {v:Base} {t:ℝ}
    (hC:HasDerivAt C v t) {i:Fin 2} (hi:v i≠ 0):
    Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) C t):=by
  have hD:=hC.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [hD]
  intro x y hxy
  change ℝ at x y
  have h:=congrFun hxy i
  change x*v i=y*v i at h
  exact (mul_right_cancel₀ hi h:(x:ℝ)=(y:ℝ))
lemma Ze1 {f g:ℝ→ ℝ} {a b:ℝ}
    (hf:DifferentiableAt ℝ f a) (hg:DifferentiableAt ℝ g a):
    HasDerivAt (zgS f g a b) (![0,g a-f a]:Base) 0:=by
  have hx:HasDerivAt (fun t:ℝ=>a+b*t^2) 0 0:=
    ((((hasDerivAt_id (0:ℝ)).pow 2).const_mul b).const_add a).congr_deriv (by norm_num)
  have hF:HasDerivAt (fun t:ℝ=>f (a+b*t^2)) 0 0:=by
    have hf':HasDerivAt f (deriv f a) (a+b*(0:ℝ)^2):=by simpa using hf.hasDerivAt
    simpa only [mul_zero,Function.comp_def] using hf'.comp 0 hx
  have hG:HasDerivAt (fun t:ℝ=>g (a+b*t^2)) 0 0:=by
    have hg':HasDerivAt g (deriv g a) (a+b*(0:ℝ)^2):=by simpa using hg.hasDerivAt
    simpa only [mul_zero,Function.comp_def] using hg'.comp 0 hx
  have hy:HasDerivAt (fun t:ℝ=>
      (1-zeW t)*f (a+b*t^2)+zeW t*g (a+b*t^2)) (g a-f a) 0:=by
    convert ((zRN.const_sub 1).mul hF).add
      (zRN.mul hG) using 1
    all_goals first | rfl | (norm_num; ring)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zhi (f:ℝ→ ℝ) (x:ℝ):Base:= ![x,f x]
lemma zX8 {f:ℝ→ ℝ} (hf:Continuous f):Continuous (zhi f):=by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact hf
lemma ZPF (f g:ℝ→ ℝ) (a b t:ℝ):
    zgS f g a b t=
      (1-zeW t) • zhi f (a+b*t^2) +
        zeW t • zhi g (a+b*t^2):=by
  ext i
  fin_cases i
  · change a+b*t^2=(1-zeW t)*(a+b*t^2)+zeW t*(a+b*t^2)
    ring
  · rfl
lemma ZfY {f g:ℝ→ ℝ} (hf:Continuous f) (hg:Continuous g)
    (x:ℝ) (he:f x=g x) {V:Set Base} (hV:IsOpen V)
    (hx:zhi f x∈ V):
    ∃ δ > 0,∀ y∈ Ioo (x-δ) (x+δ),∀ s∈ Icc (0:ℝ) 1,
      (1-s) • zhi f y + s • zhi g y∈ V:=by
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hV _ hx
  have hcenter:zhi f x=zhi g x:=by simp [zhi,he]
  have hF: ∀ᶠ y in 𝓝 x,zhi f y∈ Metric.ball (zhi f x) ε:=
    (zX8 hf).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  have hG: ∀ᶠ y in 𝓝 x,zhi g y∈ Metric.ball (zhi f x) ε:=by
    rw [hcenter]
    exact (zX8 hg).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ,hδ,hsmall⟩:=Metric.eventually_nhds_iff.mp (hF.and hG)
  refine ⟨δ,hδ,?_⟩
  intro y hy s hs
  have hyd:dist y x < δ:=by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨hfy,hgy⟩:=hsmall hyd
  apply hball
  exact (convex_ball (zhi f x) ε) hfy hgy (sub_nonneg.mpr hs.2) hs.1 (by ring)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zqR (f g:ℝ→ ℝ) (a b t:ℝ):Base:=
  ![a+b*t,(1-zeW t)*f (a+b*t)+zeW t*g (a+b*t)]
lemma Zfi {f g:ℝ→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) (a b:ℝ):ContDiff ℝ ∞ (zqR f g a b):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun t=>a+b*t)
    fun_prop
  · change ContDiff ℝ ∞ (fun t=>(1-zeW t)*f (a+b*t)+zeW t*g (a+b*t))
    exact ((contDiff_const.sub zvN).mul (hf.comp (by fun_prop))).add
      (zvN.mul (hg.comp (by fun_prop)))
lemma ZQb (f g:ℝ→ ℝ) (a:ℝ) {b:ℝ} (hb:b≠ 0):
    Function.Injective (zqR f g a b):=by
  intro t u he
  have hx:=congrFun he 0
  change a+b*t=a+b*u at hx
  exact mul_left_cancel₀ hb (add_left_cancel hx)
lemma ZQc {f g:ℝ→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) (a:ℝ) {b:ℝ} (hb:b≠ 0) (t:ℝ):
    Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) (zqR f g a b) t):=by
  have hC:=(Zfi hf hg a b).differentiable (by simp) t
  have hc0:=hasDerivAt_pi.mp hC.hasDerivAt 0
  have hx:HasDerivAt (fun u:ℝ=>a+b*u) b t:=by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  apply zxm hC.hasDerivAt (i:=0)
  rw [hc0.unique hx]
  exact hb
lemma ZQa (f g:ℝ→ ℝ) (a b t:ℝ):
    zqR f g a b t=(1-zeW t) • zhi f (a+b*t) +
      zeW t • zhi g (a+b*t):=by
  ext i
  fin_cases i
  · change a+b*t=(1-zeW t)*(a+b*t)+zeW t*(a+b*t)
    ring
  · rfl
lemma ZQg {f g:ℝ→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) (a:ℝ) {b:ℝ} (hb:b≠ 0):
    ∃ P:zbF 𝓘(ℝ,Base) Base,
      P.start= -2∧P.finish=2∧P.curve=zqR f g a b∧
      P.curve=ᶠ[𝓝 P.start] (fun t=> ![a+b*t,f (a+b*t)])∧
      P.curve=ᶠ[𝓝 P.finish] (fun t=> ![a+b*t,g (a+b*t)]):=by
  let P:zbF 𝓘(ℝ,Base) Base:=
    ⟨zqR f g a b,-2,2,by norm_num,univ,isOpen_univ,subset_univ _,
      (Zfi hf hg a b).contMDiff.contMDiffOn,
      fun t _=>ZQc hf hg a hb t,
      (ZQb f g a hb).injOn⟩
  refine ⟨P,rfl,rfl,rfl,?_,?_⟩
  · filter_upwards [eventually_lt_nhds (show (-2:ℝ) < -1 by norm_num)] with t ht
    simp [P,zqR,zIB ht.le]
  · filter_upwards [eventually_gt_nhds (show (1:ℝ) < 2 by norm_num)] with t ht
    simp [P,zqR,zIA ht.le]
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ}
namespace zdw
lemma zZs (C:zdw γ t) {x:ℝ}
    (hx:x∈ C.leftParameter '' Icc C.lower t):
    ![x,C.leftGraph x]∈ C.chart.target∧
      C.chart.symm ![x,C.leftGraph x]=γ.extend (C.leftParameter.symm x):=by
  obtain ⟨u,hu,rfl⟩:=hx
  have h:=C.left_chart u hu
  refine ⟨h.2 ▸ C.chart.map_source h.1,?_⟩
  rw [C.leftParameter.symm_apply_apply,← h.2,C.chart.left_inv h.1]
lemma ZeY (C:zdw γ t) {x:ℝ}
    (hx:x∈ C.rightParameter '' Icc t C.upper):
    ![x,C.rightGraph x]∈ C.chart.target∧
      C.chart.symm ![x,C.rightGraph x]=γ.extend (C.rightParameter.symm x):=by
  obtain ⟨u,hu,rfl⟩:=hx
  have h:=C.right_chart u hu
  refine ⟨h.2 ▸ C.chart.map_source h.1,?_⟩
  rw [C.rightParameter.symm_apply_apply,← h.2,C.chart.left_inv h.1]
lemma ZlY (C:zdw γ t) (hi:Function.Injective γ)
    {u v:ℝ} (hu:u∈ Ico C.lower t) (hv:v∈ Ioc t C.upper):
    ![C.leftParameter u,C.leftGraph (C.leftParameter u)]≠
      ![C.rightParameter v,C.rightGraph (C.rightParameter v)]:=by
  intro he
  have hl:=C.left_chart u ⟨hu.1,hu.2.le⟩
  have hr:=C.right_chart v ⟨hv.1.le,hv.2⟩
  have hp:γ.extend u=γ.extend v:=C.chart.injOn hl.1 hr.1 (hl.2.trans (he.trans hr.2.symm))
  have hu01:u∈ Icc (0:ℝ) 1:=
    ⟨C.lower_pos.le.trans hu.1,hu.2.le.trans (C.lt_upper.trans C.upper_lt_one).le⟩
  have hv01:v∈ Icc (0:ℝ) 1:=
    ⟨(C.lower_pos.trans C.lower_lt).le.trans hv.1.le,hv.2.trans C.upper_lt_one.le⟩
  rw [Path.extend_apply γ hu01,Path.extend_apply γ hv01] at hp
  have huv:=congrArg (fun z:I=>(z:ℝ)) (hi hp)
  exact (hu.2.trans hv.1).ne huv
lemma zYb (C:zdw γ t) (hi:Function.Injective γ)
    {x:ℝ} (hx:x∈ C.leftParameter '' Ico C.lower t)
    (hx':x∈ C.rightParameter '' Ioc t C.upper):C.leftGraph x≠ C.rightGraph x:=by
  obtain ⟨u,hu,he⟩:=hx
  obtain ⟨v,hv,he'⟩:=hx'
  intro hg
  apply C.ZlY hi hu hv
  rw [he,he',hg]
end zdw
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ}
namespace zdw
lemma zYa (C:zdw γ t):
    C.leftGraph (C.leftParameter t)=C.rightGraph (C.leftParameter t):=by
  have hl:=(C.left_chart t ⟨C.lower_lt.le,le_rfl⟩).2
  have hr:=(C.right_chart t ⟨le_rfl,C.lt_upper.le⟩).2
  rw [← C.parameter_match] at hr
  exact congrFun (hl.symm.trans hr) 1
lemma ZPy (C:zdw γ t)
    (hl:StrictAnti C.leftParameter) (hr:StrictMono C.rightParameter):
    ∃ R > C.leftParameter t,∀ x∈ Ioo (C.leftParameter t) R,
      x∈ C.leftParameter '' Ioo C.lower t∧
      x∈ C.rightParameter '' Ioo t C.upper:=by
  let R:=min (C.leftParameter C.lower) (C.rightParameter C.upper)
  have hR:C.leftParameter t < R:=by
    apply lt_min
    · exact hl C.lower_lt
    · rw [C.parameter_match]
      exact hr C.lt_upper
  refine ⟨R,hR,?_⟩
  intro x hx
  constructor
  · rw [C.leftParameter.continuous.continuousOn.image_Ioo_of_strictAntiOn
      C.lower_lt.le (hl.strictAntiOn _)]
    exact ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  · rw [C.rightParameter.continuous.continuousOn.image_Ioo_of_strictMonoOn
      C.lt_upper.le (hr.strictMonoOn _),← C.parameter_match]
    exact ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
lemma ZPx (C:zdw γ t)
    (hl:StrictAnti C.leftParameter) (hr:StrictMono C.rightParameter)
    {V:Set Base} (hV:IsOpen V) (htV:C.chart (γ.extend t)∈ V):
    ∃ a b:ℝ,0 < b∧C.leftParameter t < a∧
      (∀ x∈ Icc a (a+4*b),x∈ C.leftParameter '' Ioo C.lower t∧
        x∈ C.rightParameter '' Ioo t C.upper)∧
      (∀ x∈ Icc a (a+4*b),∀ s∈ Icc (0:ℝ) 1,
        (1-s) • zhi C.leftGraph x + s • zhi C.rightGraph x∈ V):=by
  have hp:zhi C.leftGraph (C.leftParameter t)∈ V:=by
    rw [zhi,← (C.left_chart t ⟨C.lower_lt.le,le_rfl⟩).2]
    exact htV
  obtain ⟨δ,hδ,hblend⟩:=ZfY C.left_smooth.continuous C.right_smooth.continuous
    (C.leftParameter t) C.zYa hV hp
  obtain ⟨R,hR,hoverlap⟩:=C.ZPy hl hr
  let w:=min δ (R-C.leftParameter t)
  have hw:0 < w:=lt_min hδ (sub_pos.mpr hR)
  have hwδ:w≤ δ:=min_le_left _ _
  have hwR:w≤ R-C.leftParameter t:=min_le_right _ _
  let a:=C.leftParameter t+w/4
  let b:=w/16
  have hb:0 < b:=div_pos hw (by norm_num)
  have hx: ∀ x∈ Icc a (a+4*b),x∈ Ioo (C.leftParameter t) R∧
      x∈ Ioo (C.leftParameter t-δ) (C.leftParameter t+δ):=by
    intro x hx
    dsimp only [a,b] at hx
    constructor
    · constructor <;> linarith [hx.1,hx.2]
    · constructor <;> linarith [hx.1,hx.2]
  refine ⟨a,b,hb,by dsimp [a]; linarith,?_,?_⟩
  · intro x hxx
    exact hoverlap x (hx x hxx).1
  · intro x hxx s hs
    exact hblend x (hx x hxx).2 s hs
end zdw
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ}
namespace zdw
lemma Zj3 (C:zdw γ t)
    (hl:StrictMono C.leftParameter) (hr:StrictMono C.rightParameter)
    {V:Set Base} (hV:IsOpen V) (htV:C.chart (γ.extend t)∈ V):
    ∃ b > 0,
      C.leftParameter t-2*b∈ C.leftParameter '' Ioo C.lower t∧
      C.leftParameter t+2*b∈ C.rightParameter '' Ioo t C.upper∧
      ∀ s∈ Icc (-2:ℝ) 2,∀ θ∈ Icc (0:ℝ) 1,
        (1-θ) • zhi C.leftGraph (C.leftParameter t+b*s) +
          θ • zhi C.rightGraph (C.leftParameter t+b*s)∈ V:=by
  have hp:zhi C.leftGraph (C.leftParameter t)∈ V:=by
    rw [zhi,← (C.left_chart t ⟨C.lower_lt.le,le_rfl⟩).2]
    exact htV
  obtain ⟨δ,hδ,hblend⟩:=ZfY C.left_smooth.continuous C.right_smooth.continuous
    (C.leftParameter t) C.zYa hV hp
  let w:=min δ (min (C.leftParameter t-C.leftParameter C.lower)
    (C.rightParameter C.upper-C.leftParameter t))
  have hL:0 < C.leftParameter t-C.leftParameter C.lower:=sub_pos.mpr (hl C.lower_lt)
  have hR:0 < C.rightParameter C.upper-C.leftParameter t:=by
    rw [C.parameter_match]
    exact sub_pos.mpr (hr C.lt_upper)
  have hw:0 < w:=lt_min hδ (lt_min hL hR)
  have hwδ:w≤ δ:=min_le_left _ _
  have hwL:w≤ C.leftParameter t-C.leftParameter C.lower:=
    (min_le_right _ _).trans (min_le_left _ _)
  have hwR:w≤ C.rightParameter C.upper-C.leftParameter t:=
    (min_le_right _ _).trans (min_le_right _ _)
  let b:=w/4
  have hb:0 < b:=div_pos hw (by norm_num)
  refine ⟨b,hb,?_,?_,?_⟩
  · rw [C.leftParameter.continuous.continuousOn.image_Ioo_of_strictMonoOn
      C.lower_lt.le (hl.strictMonoOn _)]
    dsimp only [b]
    constructor <;> linarith
  · rw [C.rightParameter.continuous.continuousOn.image_Ioo_of_strictMonoOn
      C.lt_upper.le (hr.strictMonoOn _),← C.parameter_match]
    dsimp only [b]
    constructor <;> linarith
  · intro s hs θ hθ
    apply hblend _ _ θ hθ
    dsimp only [b]
    have h1:=mul_le_mul_of_nonneg_left hs.1 hw.le
    have h2:=mul_le_mul_of_nonneg_left hs.2 hw.le
    constructor <;> linarith
end zdw
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Zf8 (P:zbF 𝓘(ℝ,Base) Base)
    (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target)
    (htarget:MapsTo P.curve (Icc P.start P.finish) c.target):
    ∃ Q:zbF pM M,
      Q.start=P.start∧Q.finish=P.finish∧Q.curve=c.symm ∘ P.curve∧
      ∀ t∈ Q.domain,Q.curve t∈ c.source∧c (Q.curve t)=P.curve t:=by
  let U:=P.domain ∩ P.curve ⁻¹' c.target
  have hU:IsOpen U:=P.smooth.continuousOn.isOpen_inter_preimage P.domain_open c.open_target
  have hsub:Icc P.start P.finish ⊆ U:=fun t ht=>⟨P.interval_subset ht,htarget ht⟩
  have hs:ContMDiffOn 𝓘(ℝ) pM ∞ (c.symm ∘ P.curve) U:=
    hci.comp (P.smooth.mono inter_subset_left) (fun _ ht=>ht.2)
  have hdif:c.symm.MDifferentiable 𝓘(ℝ,Base) pM:=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  have hr: ∀ t∈ U,Function.Injective (mfderiv 𝓘(ℝ) pM (c.symm ∘ P.curve) t):=by
    intro t ht
    rw [mfderiv_comp t ((hci.contMDiffAt (c.open_target.mem_nhds ht.2)).mdifferentiableAt (by simp))
      ((P.smooth.contMDiffAt (P.domain_open.mem_nhds ht.1)).mdifferentiableAt (by simp))]
    exact (hdif.mfderiv_injective ht.2).comp (P.regular t ht.1)
  have hi:(Icc P.start P.finish).InjOn (c.symm ∘ P.curve):=by
    intro t ht u hu he
    exact P.injective ht hu (c.symm.injOn (htarget ht) (htarget hu) he)
  let Q:zbF pM M:=
    ⟨c.symm ∘ P.curve,P.start,P.finish,P.start_lt_finish,U,hU,hsub,hs,hr,hi⟩
  refine ⟨Q,rfl,rfl,rfl,?_⟩
  intro t ht
  exact ⟨c.map_target ht.2,c.right_inv ht.2⟩
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ}
namespace zdw
lemma zQ7 (C:zdw γ t)
    (hl:StrictMono C.leftParameter) (hr:StrictMono C.rightParameter)
    {O:Set M} (hO:IsOpen O) (htO:γ.extend t∈ O):
    ∃ (P:zbF pM M) (a b l r:ℝ),
      P.start= -2∧P.finish=2∧0 < b∧
      C.lower < l∧l < t∧t < r∧r < C.upper∧
      P.curve P.start=γ.extend l∧P.curve P.finish=γ.extend r∧
      MapsTo P.curve (Icc P.start P.finish) O∧
      (∀ s∈ Icc P.start P.finish,
        P.curve s∈ C.chart.source∧C.chart (P.curve s)=
          zqR C.leftGraph C.rightGraph a b s)∧
      P.curve=ᶠ[𝓝 P.start]
        (fun s=>γ.extend (C.leftParameter.symm (a+b*s)))∧
      P.curve=ᶠ[𝓝 P.finish]
        (fun s=>γ.extend (C.rightParameter.symm (a+b*s))):=by
  let V:=C.chart.target ∩ C.chart.symm ⁻¹' O
  have hV:IsOpen V:=C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hO
  have htS:=(C.left_chart t ⟨C.lower_lt.le,le_rfl⟩).1
  have htV:C.chart (γ.extend t)∈ V:=
    ⟨C.chart.map_source htS,by simpa only [mem_preimage,C.chart.left_inv htS] using htO⟩
  let a:=C.leftParameter t
  obtain ⟨b,hb,htraceL,htraceR,hblend⟩:=C.Zj3 hl hr hV htV
  obtain ⟨Q,hQs,hQf,hQc,hQL,hQR⟩:=ZQg C.left_smooth C.right_smooth a hb.ne'
  have hQV:MapsTo Q.curve (Icc Q.start Q.finish) V:=by
    intro s hs
    rw [hQc,ZQa]
    apply hblend s (by simpa only [hQs,hQf] using hs)
    exact zCP s
  obtain ⟨P,hPs,hPf,hPc,hcoord⟩:=Zf8 Q C.chart
    C.chart_smooth C.inverse_smooth (fun s hs=>(hQV hs).1)
  have hPs':P.start= -2:=hPs.trans hQs
  have hPf':P.finish=2:=hPf.trans hQf
  obtain ⟨l,hlt,hel⟩:=htraceL
  obtain ⟨r,hrt,her⟩:=htraceR
  have hLn: ∀ᶠ s in 𝓝 P.start,
      a+b*s∈ C.leftParameter '' Ioo C.lower t:=by
    have he:a+b*P.start=a-2*b:=by rw [hPs']; ring
    apply (show Continuous (fun s:ℝ=>a+b*s) by fun_prop).continuousAt.preimage_mem_nhds
    rw [he]
    exact (C.leftParameter.isOpenMap _ isOpen_Ioo).mem_nhds ⟨l,hlt,hel⟩
  have hRn: ∀ᶠ s in 𝓝 P.finish,
      a+b*s∈ C.rightParameter '' Ioo t C.upper:=by
    have he:a+b*P.finish=a+2*b:=by rw [hPf']; ring
    apply (show Continuous (fun s:ℝ=>a+b*s) by fun_prop).continuousAt.preimage_mem_nhds
    rw [he]
    exact (C.rightParameter.isOpenMap _ isOpen_Ioo).mem_nhds ⟨r,hrt,her⟩
  have hPL:P.curve=ᶠ[𝓝 P.start]
      (fun s=>γ.extend (C.leftParameter.symm (a+b*s))):=by
    have hQL':Q.curve=ᶠ[𝓝 P.start] (fun s=> ![a+b*s,C.leftGraph (a+b*s)]):=by
      simpa only [hPs] using hQL
    filter_upwards [hQL',hLn] with s hs hxs
    rw [hPc]
    change C.chart.symm (Q.curve s)=_
    rw [hs]
    exact (C.zZs (image_mono Ioo_subset_Icc_self hxs)).2
  have hPR:P.curve=ᶠ[𝓝 P.finish]
      (fun s=>γ.extend (C.rightParameter.symm (a+b*s))):=by
    have hQR':Q.curve=ᶠ[𝓝 P.finish] (fun s=> ![a+b*s,C.rightGraph (a+b*s)]):=by
      simpa only [hPf] using hQR
    filter_upwards [hQR',hRn] with s hs hxs
    rw [hPc]
    change C.chart.symm (Q.curve s)=_
    rw [hs]
    exact (C.ZeY (image_mono Ioo_subset_Icc_self hxs)).2
  refine ⟨P,a,b,l,r,hPs',hPf',hb,hlt.1,hlt.2,hrt.1,hrt.2,?_,?_,?_,?_,hPL,hPR⟩
  · have he:a+b*P.start=a-2*b:=by rw [hPs']; ring
    rw [hPL.eq_of_nhds,he,← hel,C.leftParameter.symm_apply_apply]
  · have he:a+b*P.finish=a+2*b:=by rw [hPf']; ring
    rw [hPR.eq_of_nhds,he,← her,C.rightParameter.symm_apply_apply]
  · intro s hs
    have hsQ:s∈ Icc Q.start Q.finish:=by simpa only [hPs,hPf] using hs
    rw [hPc]
    exact (hQV hsQ).2
  · intro s hs
    have hc:=hcoord s (P.interval_subset hs)
    rw [hQc] at hc
    exact hc
end zdw
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Ze3 {f g:ℝ→ ℝ} {a b t:ℝ}
    (ht:0 < t) (hgap:f (a+b*t^2)≠ g (a+b*t^2)):
    zgS f g a b (-t)≠ zgS f g a b t:=by
  intro he
  have hy:=congrFun he 1
  change (1-zeW (-t))*f (a+b*(-t)^2)+zeW (-t)*g (a+b*(-t)^2)=
    (1-zeW t)*f (a+b*t^2)+zeW t*g (a+b*t^2) at hy
  rw [neg_sq] at hy
  have hn:=mul_ne_zero
    (sub_ne_zero.mpr (ne_of_gt (zRO ht)))
    (sub_ne_zero.mpr hgap.symm)
  apply hn
  nlinarith [hy]
lemma ZPJ {f g:ℝ→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) {a b:ℝ} (hb:b≠ 0) (hgap:f a≠ g a) (t:ℝ):
    Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) (zgS f g a b) t):=by
  by_cases ht:t=0
  · subst t
    apply zxm
      (Ze1 (hf.differentiable (by simp) a) (hg.differentiable (by simp) a))
      (i:=1)
    exact sub_ne_zero.mpr hgap.symm
  · have hx:HasDerivAt (fun u:ℝ=>a+b*u^2) (2*b*t) t:=
      ((((hasDerivAt_id t).pow 2).const_mul b).const_add a).congr_deriv (by dsimp only [id_eq]; ring)
    have hC:=(zGv hf hg a b).differentiable (by simp) t
    have hc0:=hasDerivAt_pi.mp hC.hasDerivAt 0
    have hcoord:deriv (zgS f g a b) t 0=2*b*t:=hc0.unique hx
    apply zxm hC.hasDerivAt (i:=0)
    rw [hcoord]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hb) ht
lemma ZPH {f g:ℝ→ ℝ} {a b T:ℝ}
    (hb:b≠ 0) (hgap: ∀ t∈ Icc (-T) T,f (a+b*t^2)≠ g (a+b*t^2)):
    (Icc (-T) T).InjOn (zgS f g a b):=by
  intro s hs t ht he
  have hx:=congrFun he 0
  change a+b*s^2=a+b*t^2 at hx
  have hsq:s^2=t^2:=by
    apply mul_left_cancel₀ hb
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
  · exact heq
  rcases lt_trichotomy 0 t with hp | hz | hn
  · exact False.elim (Ze3 hp (hgap _ ht) (heq ▸ he))
  · simpa only [← hz,neg_zero] using heq
  · have hps:0 < s:=by linarith
    apply False.elim
    apply Ze3 hps (hgap _ hs)
    have hts:t= -s:=by linarith
    simpa only [hts] using he.symm
lemma ZPK {f g:ℝ→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) {a b:ℝ} (hb:b≠ 0)
    (hgap: ∀ t∈ Icc (-2:ℝ) 2,f (a+b*t^2)≠ g (a+b*t^2)):
    ∃ P:zbF 𝓘(ℝ,Base) Base,
      P.start= -2∧P.finish=2∧P.curve=zgS f g a b∧
      P.curve=ᶠ[𝓝 P.start] (fun t=> ![a+b*t^2,f (a+b*t^2)])∧
      P.curve=ᶠ[𝓝 P.finish] (fun t=> ![a+b*t^2,g (a+b*t^2)]):=by
  have hgap0:f a≠ g a:=by simpa using hgap 0 (by norm_num)
  let P:zbF 𝓘(ℝ,Base) Base:=
    ⟨zgS f g a b,-2,2,by norm_num,univ,isOpen_univ,subset_univ _,
      (zGv hf hg a b).contMDiff.contMDiffOn,
      fun t _=>ZPJ hf hg hb hgap0 t,
      ZPH hb hgap⟩
  refine ⟨P,rfl,rfl,rfl,?_,?_⟩
  · filter_upwards [eventually_lt_nhds (show (-2:ℝ) < -1 by norm_num)] with t ht
    exact zOE ht.le
  · filter_upwards [eventually_gt_nhds (show (1:ℝ) < 2 by norm_num)] with t ht
    exact zOF ht.le
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ}
namespace zdw
lemma ZeV (C:zdw γ t)
    (hi:Function.Injective γ)
    (hl:StrictAnti C.leftParameter) (hr:StrictMono C.rightParameter)
    {O:Set M} (hO:IsOpen O) (htO:γ.extend t∈ O):
    ∃ (P:zbF pM M) (a b l r:ℝ),
      P.start= -2∧P.finish=2∧0 < b∧
      C.lower < l∧l < t∧t < r∧r < C.upper∧
      P.curve P.start=γ.extend l∧P.curve P.finish=γ.extend r∧
      MapsTo P.curve (Icc P.start P.finish) O∧
      (∀ s∈ Icc P.start P.finish,
        P.curve s∈ C.chart.source∧C.chart (P.curve s)=
          zgS C.leftGraph C.rightGraph a b s)∧
      P.curve=ᶠ[𝓝 P.start]
        (fun s=>γ.extend (C.leftParameter.symm (a+b*s^2)))∧
      P.curve=ᶠ[𝓝 P.finish]
        (fun s=>γ.extend (C.rightParameter.symm (a+b*s^2))):=by
  let V:=C.chart.target ∩ C.chart.symm ⁻¹' O
  have hV:IsOpen V:=C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hO
  have htS:=(C.left_chart t ⟨C.lower_lt.le,le_rfl⟩).1
  have htV:C.chart (γ.extend t)∈ V:=
    ⟨C.chart.map_source htS,by simpa only [mem_preimage,C.chart.left_inv htS] using htO⟩
  obtain ⟨a,b,hb,ha,htraces,hblend⟩:=C.ZPx hl hr hV htV
  have hx: ∀ s∈ Icc (-2:ℝ) 2,a+b*s^2∈ Icc a (a+4*b):=by
    intro s hs
    have h:=zOD (f:=C.leftGraph) (g:=C.rightGraph) (a:=a) hb.le hs
    change a≤ a+b*s^2∧a+b*s^2≤ a+b*(2:ℝ)^2 at h
    exact ⟨h.1,by nlinarith [h.2]⟩
  have hgap: ∀ s∈ Icc (-2:ℝ) 2,
      C.leftGraph (a+b*s^2)≠ C.rightGraph (a+b*s^2):=by
    intro s hs
    obtain ⟨hL,hR⟩:=htraces _ (hx s hs)
    exact C.zYb hi
      (image_mono Ioo_subset_Ico_self hL) (image_mono Ioo_subset_Ioc_self hR)
  obtain ⟨Q,hQs,hQf,hQc,hQL,hQR⟩:=ZPK C.left_smooth C.right_smooth hb.ne' hgap
  have hQV:MapsTo Q.curve (Icc Q.start Q.finish) V:=by
    intro s hs
    rw [hQc,ZPF]
    apply hblend _ (hx s (by simpa only [hQs,hQf] using hs))
    exact zCP s
  obtain ⟨P,hPs,hPf,hPc,hcoord⟩:=Zf8 Q C.chart
    C.chart_smooth C.inverse_smooth (fun s hs=>(hQV hs).1)
  have hPs':P.start= -2:=hPs.trans hQs
  have hPf':P.finish=2:=hPf.trans hQf
  obtain ⟨l,hlt,hel⟩:=(htraces (a+4*b) (right_mem_Icc.mpr (by linarith))).1
  obtain ⟨r,hrt,her⟩:=(htraces (a+4*b) (right_mem_Icc.mpr (by linarith))).2
  have hLn: ∀ᶠ s in 𝓝 P.start,
      a+b*s^2∈ C.leftParameter '' Ioo C.lower t:=by
    have he:a+b*P.start^2=a+4*b:=by rw [hPs']; ring
    apply (show Continuous (fun s:ℝ=>a+b*s^2) by fun_prop).continuousAt.preimage_mem_nhds
    rw [he]
    exact (C.leftParameter.isOpenMap _ isOpen_Ioo).mem_nhds ⟨l,hlt,hel⟩
  have hRn: ∀ᶠ s in 𝓝 P.finish,
      a+b*s^2∈ C.rightParameter '' Ioo t C.upper:=by
    have he:a+b*P.finish^2=a+4*b:=by rw [hPf']; ring
    apply (show Continuous (fun s:ℝ=>a+b*s^2) by fun_prop).continuousAt.preimage_mem_nhds
    rw [he]
    exact (C.rightParameter.isOpenMap _ isOpen_Ioo).mem_nhds ⟨r,hrt,her⟩
  have hPL:P.curve=ᶠ[𝓝 P.start]
      (fun s=>γ.extend (C.leftParameter.symm (a+b*s^2))):=by
    have hQL':Q.curve=ᶠ[𝓝 P.start] (fun s=> ![a+b*s^2,C.leftGraph (a+b*s^2)]):=by
      simpa only [hPs] using hQL
    filter_upwards [hQL',hLn] with s hs hxs
    rw [hPc]
    change C.chart.symm (Q.curve s)=_
    rw [hs]
    exact (C.zZs (image_mono Ioo_subset_Icc_self hxs)).2
  have hPR:P.curve=ᶠ[𝓝 P.finish]
      (fun s=>γ.extend (C.rightParameter.symm (a+b*s^2))):=by
    have hQR':Q.curve=ᶠ[𝓝 P.finish] (fun s=> ![a+b*s^2,C.rightGraph (a+b*s^2)]):=by
      simpa only [hPf] using hQR
    filter_upwards [hQR',hRn] with s hs hxs
    rw [hPc]
    change C.chart.symm (Q.curve s)=_
    rw [hs]
    exact (C.ZeY (image_mono Ioo_subset_Icc_self hxs)).2
  refine ⟨P,a,b,l,r,hPs',hPf',hb,hlt.1,hlt.2,hrt.1,hrt.2,?_,?_,?_,?_,hPL,hPR⟩
  · have he:a+b*P.start^2=a+4*b:=by rw [hPs']; ring
    rw [hPL.eq_of_nhds,he,← hel,C.leftParameter.symm_apply_apply]
  · have he:a+b*P.finish^2=a+4*b:=by rw [hPf']; ring
    rw [hPR.eq_of_nhds,he,← her,C.rightParameter.symm_apply_apply]
  · intro s hs
    have hsQ:s∈ Icc Q.start Q.finish:=by simpa only [hPs,hPf] using hs
    rw [hPc]
    exact (hQV hsQ).2
  · intro s hs
    have hc:=hcoord s (P.interval_subset hs)
    rw [hQc] at hc
    exact hc
end zdw
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ}
namespace zdw
lemma ZPw (C:zdw γ t)
    (P:zbF pM M)
    (hl:StrictAnti C.leftParameter) (hr:StrictMono C.rightParameter)
    {a b l r:ℝ} (hb:0 < b) (hlt:l < t) (htr:t < r)
    (hPs:P.start= -2) (hPf:P.finish=2)
    (hleft:C.leftParameter l=a+4*b) (hright:C.rightParameter r=a+4*b)
    (hcoord: ∀ s∈ Icc P.start P.finish,
      C.chart (P.curve s) 0=a+b*s^2):
    ∀ s∈ Icc P.start P.finish,∀ u∈ Ico C.lower l ∪ Ioc r C.upper,
      P.curve s≠ γ.extend u:=by
  intro s hs u hu he
  have hxy:C.chart (γ.extend u) 0=a+b*s^2:=by rw [← he]; exact hcoord s hs
  have hs':s∈ Icc (-2:ℝ) 2:=by simpa only [hPs,hPf] using hs
  have hsq:s^2≤ 4:=by nlinarith [sq_nonneg (s+2),sq_nonneg (s-2),mul_nonneg (by linarith [hs'.1]:0≤ s+2) (by linarith [hs'.2]:0≤ 2-s)]
  have hxbound:a+b*s^2≤ a+4*b:=by nlinarith
  rcases hu with hu | hu
  · have hC:=congrFun (C.left_chart u ⟨hu.1,hu.2.le.trans hlt.le⟩).2 0
    change C.chart (γ.extend u) 0=C.leftParameter u at hC
    have hm:=hl hu.2
    rw [hleft,← hC,hxy] at hm
    exact (not_lt_of_ge hxbound) hm
  · have hC:=congrFun (C.right_chart u ⟨htr.le.trans hu.1.le,hu.2⟩).2 0
    change C.chart (γ.extend u) 0=C.rightParameter u at hC
    have hm:=hr hu.1
    rw [hright,← hC,hxy] at hm
    exact (not_lt_of_ge hxbound) hm
lemma Zj2 (C:zdw γ t)
    (P:zbF pM M)
    (hl:StrictMono C.leftParameter) (hr:StrictMono C.rightParameter)
    {a b l r:ℝ} (hb:0 < b) (hlt:l < t) (htr:t < r)
    (hPs:P.start= -2) (hPf:P.finish=2)
    (hleft:C.leftParameter l=a-2*b) (hright:C.rightParameter r=a+2*b)
    (hcoord: ∀ s∈ Icc P.start P.finish,
      C.chart (P.curve s) 0=a+b*s):
    ∀ s∈ Icc P.start P.finish,∀ u∈ Ico C.lower l ∪ Ioc r C.upper,
      P.curve s≠ γ.extend u:=by
  intro s hs u hu he
  have hxy:C.chart (γ.extend u) 0=a+b*s:=by rw [← he]; exact hcoord s hs
  have hs':s∈ Icc (-2:ℝ) 2:=by simpa only [hPs,hPf] using hs
  have hxlo:a-2*b≤ a+b*s:=by nlinarith [hs'.1]
  have hxhi:a+b*s≤ a+2*b:=by nlinarith [hs'.2]
  rcases hu with hu | hu
  · have hC:=congrFun (C.left_chart u ⟨hu.1,hu.2.le.trans hlt.le⟩).2 0
    change C.chart (γ.extend u) 0=C.leftParameter u at hC
    have hm:=hl hu.2
    rw [hleft,← hC,hxy] at hm
    exact (not_lt_of_ge hxlo) hm
  · have hC:=congrFun (C.right_chart u ⟨htr.le.trans hu.1.le,hu.2⟩).2 0
    change C.chart (γ.extend u) 0=C.rightParameter u at hC
    have hm:=hr hu.1
    rw [hright,← hC,hxy] at hm
    exact (not_lt_of_ge hxhi) hm
end zdw
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ}
namespace zdw
public def reflect (C:zdw γ t):zdw γ t:=by
  let e:Base ≃L[ℝ] Base:=ContinuousLinearEquiv.neg ℝ
  let q:=C.chart.trans e.toHomeomorph.toOpenPartialHomeomorph
  let l:=C.leftParameter.trans (Homeomorph.neg ℝ)
  let r:=C.rightParameter.trans (Homeomorph.neg ℝ)
  have hql:ContMDiffOn pM 𝓘(ℝ,Base) ∞ q q.source:=
    e.contDiff.contMDiff.comp_contMDiffOn (C.chart_smooth.mono inter_subset_left)
  have hqr:ContMDiffOn 𝓘(ℝ,Base) pM ∞ q.symm q.target:=
    C.inverse_smooth.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hx=>hx.2)
  have hlf:ContDiff ℝ ∞ l:=contDiff_neg.comp C.left_parameter_smooth
  have hrf:ContDiff ℝ ∞ r:=contDiff_neg.comp C.right_parameter_smooth
  have hli:ContDiff ℝ ∞ l.symm:=C.left_inverse_smooth.comp contDiff_neg
  have hri:ContDiff ℝ ∞ r.symm:=C.right_inverse_smooth.comp contDiff_neg
  have hlm:StrictMono l ∨ StrictAnti l:=by
    rcases C.left_monotone with h | h
    · exact Or.inr (fun _ _ hxy=>neg_lt_neg (h hxy))
    · exact Or.inl (fun _ _ hxy=>neg_lt_neg (h hxy))
  have hrm:StrictMono r ∨ StrictAnti r:=by
    rcases C.right_monotone with h | h
    · exact Or.inr (fun _ _ hxy=>neg_lt_neg (h hxy))
    · exact Or.inl (fun _ _ hxy=>neg_lt_neg (h hxy))
  refine ⟨q,hql,hqr,(fun x=> -C.leftGraph (-x)),(fun x=> -C.rightGraph (-x)),
    (C.left_smooth.comp contDiff_neg).neg,(C.right_smooth.comp contDiff_neg).neg,
    l,r,hlf,hrf,hli,hri,hlm,hrm,C.lower,C.upper,C.lower_pos,C.lower_lt,C.lt_upper,C.upper_lt_one,
    ?_,?_,?_⟩
  · intro u hu
    have h:=C.left_chart u hu
    refine ⟨⟨h.1,mem_univ _⟩,?_⟩
    change -C.chart (γ.extend u)= ![-C.leftParameter u,-C.leftGraph (- -C.leftParameter u)]
    rw [h.2]
    ext i
    fin_cases i <;> simp
  · intro u hu
    have h:=C.right_chart u hu
    refine ⟨⟨h.1,mem_univ _⟩,?_⟩
    change -C.chart (γ.extend u)= ![-C.rightParameter u,-C.rightGraph (- -C.rightParameter u)]
    rw [h.2]
    ext i
    fin_cases i <;> simp
  · change -C.leftParameter t= -C.rightParameter t
    rw [C.parameter_match]
lemma Zeq (C:zdw γ t) (h:StrictAnti C.leftParameter):
    StrictMono C.reflect.leftParameter:=fun _ _ hxy=>neg_lt_neg (h hxy)
lemma Zep (C:zdw γ t) (h:StrictMono C.leftParameter):
    StrictAnti C.reflect.leftParameter:=fun _ _ hxy=>neg_lt_neg (h hxy)
lemma zGo (C:zdw γ t) (h:StrictAnti C.rightParameter):
    StrictMono C.reflect.rightParameter:=fun _ _ hxy=>neg_lt_neg (h hxy)
end zdw
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
lemma Zgb (e:ℝ ≃ₜ ℝ)
    (he:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm) (x:ℝ):
    deriv e.symm x≠ 0:=by
  have hd:=((he.differentiable (by simp) (e.symm x)).hasDerivAt).comp x
    ((hei.differentiable (by simp) x).hasDerivAt)
  have hd':HasDerivAt (fun x:ℝ=>x)
      (deriv e (e.symm x)*deriv e.symm x) x:=by simpa only [Function.comp_def,e.apply_symm_apply] using hd
  have hh:=hd'.unique (hasDerivAt_id x)
  intro hz
  rw [hz,mul_zero] at hh
  norm_num at hh
lemma zGM (e:ℝ ≃ₜ ℝ)
    (he:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm)
    (hm:StrictMono e) (x:ℝ):0 < deriv e.symm x:=by
  have hmi:StrictMono e.symm:=by
    intro x y hxy
    apply hm.lt_iff_lt.mp
    simpa only [e.apply_symm_apply] using hxy
  exact lt_of_le_of_ne hmi.monotone.deriv_nonneg
    (Zgb e he hei x).symm
lemma ZRP (e:ℝ ≃ₜ ℝ)
    (he:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm)
    (hm:StrictAnti e) (x:ℝ):deriv e.symm x < 0:=by
  have hmi:StrictAnti e.symm:=by
    intro x y hxy
    apply lt_of_not_ge
    intro hyx
    have h:=hm.antitone hyx
    simp only [e.apply_symm_apply] at h
    exact (not_le_of_gt hxy) h
  exact lt_of_le_of_ne hmi.antitone.deriv_nonpos
    (Zgb e he hei x)
lemma ZeW (e:ℝ ≃ₜ ℝ)
    (he:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm) (hm:StrictAnti e)
    (a:ℝ) {b:ℝ} (hb:0 < b):
    0 < deriv (fun s:ℝ=>e.symm (a+b*s^2)) (-2):=by
  have hx:HasDerivAt (fun s:ℝ=>a+b*s^2) (2*b*(-2)) (-2):=
    ((((hasDerivAt_id (-2:ℝ)).pow 2).const_mul b).const_add a).congr_deriv (by dsimp only [id_eq]; ring)
  have hd:=((hei.differentiable (by simp) (a+b*(-2:ℝ)^2)).hasDerivAt).comp (-2) hx
  have hdv:=hd.deriv
  dsimp only [Function.comp_def] at hdv
  rw [hdv]
  exact mul_pos_of_neg_of_neg (ZRP e he hei hm _) (by linarith)
lemma ZeX (e:ℝ ≃ₜ ℝ)
    (he:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm) (hm:StrictMono e)
    (a:ℝ) {b:ℝ} (hb:0 < b):
    0 < deriv (fun s:ℝ=>e.symm (a+b*s^2)) 2:=by
  have hx:HasDerivAt (fun s:ℝ=>a+b*s^2) (2*b*2) 2:=
    ((((hasDerivAt_id (2:ℝ)).pow 2).const_mul b).const_add a).congr_deriv (by dsimp only [id_eq]; ring)
  have hd:=((hei.differentiable (by simp) (a+b*(2:ℝ)^2)).hasDerivAt).comp 2 hx
  have hdv:=hd.deriv
  dsimp only [Function.comp_def] at hdv
  rw [hdv]
  exact mul_pos (zGM e he hei hm _) (by linarith)
lemma zCp (e:ℝ ≃ₜ ℝ)
    (he:ContDiff ℝ ∞ e) (hei:ContDiff ℝ ∞ e.symm) (hm:StrictMono e)
    (a:ℝ) {b:ℝ} (hb:0 < b) (t:ℝ):
    0 < deriv (fun s:ℝ=>e.symm (a+b*s)) t:=by
  have hx:HasDerivAt (fun s:ℝ=>a+b*s) b t:=by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  have hd:=((hei.differentiable (by simp) (a+b*t)).hasDerivAt).comp t hx
  have hdv:=hd.deriv
  dsimp only [Function.comp_def] at hdv
  rw [hdv]
  exact mul_pos (zGM e he hei hm _) hb
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} (γ:Path p q) (t:ℝ) (O:Set M)
public structure zdU where
  arc:zbF pM M
  left:ℝ
  right:ℝ
  left_pos:0 < left
  left_lt:left < t
  lt_right:t < right
  right_lt_one:right < 1
  leftParameter:ℝ→ ℝ
  rightParameter:ℝ→ ℝ
  left_smooth:ContDiff ℝ ∞ leftParameter
  right_smooth:ContDiff ℝ ∞ rightParameter
  left_value:leftParameter arc.start=left
  right_value:rightParameter arc.finish=right
  left_forward:0 < deriv leftParameter arc.start
  right_forward:0 < deriv rightParameter arc.finish
  left_germ:arc.curve=ᶠ[𝓝 arc.start] γ.extend ∘ leftParameter
  right_germ:arc.curve=ᶠ[𝓝 arc.finish] γ.extend ∘ rightParameter
  image_subset:MapsTo arc.curve (Icc arc.start arc.finish) O
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ} {O:Set M}
namespace zdw
lemma ZeU (C:zdw γ t) (hi:Function.Injective γ)
    (hl:StrictAnti C.leftParameter) (hr:StrictMono C.rightParameter)
    (hO:IsOpen O) (htO:γ.extend t∈ O):
    ∃ B:zdU γ t O,C.lower < B.left∧B.right < C.upper∧
      ∀ s∈ Icc B.arc.start B.arc.finish,∀ u∈ Ico C.lower B.left ∪ Ioc B.right C.upper,
        B.arc.curve s≠ γ.extend u:=by
  obtain ⟨P,a,b,l,r,hPs,hPf,hb,hLl,hlt,htr,hrU,hPleft,hPright,hPO,hPc,hPL,hPR⟩:=
    C.ZeV hi hl hr hO htO
  have hlx:C.leftParameter l=a+b*P.start^2:=by
    have H:=(hPc P.start (left_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPleft,(C.left_chart l ⟨hLl.le,hlt.le⟩).2] at H
    exact congrFun H 0
  have hrx:C.rightParameter r=a+b*P.finish^2:=by
    have H:=(hPc P.finish (right_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPright,(C.right_chart r ⟨htr.le,hrU.le⟩).2] at H
    exact congrFun H 0
  let L:ℝ→ ℝ:=fun s=>C.leftParameter.symm (a+b*s^2)
  let R:ℝ→ ℝ:=fun s=>C.rightParameter.symm (a+b*s^2)
  have hLs:ContDiff ℝ ∞ L:=C.left_inverse_smooth.comp (by fun_prop)
  have hRs:ContDiff ℝ ∞ R:=C.right_inverse_smooth.comp (by fun_prop)
  refine ⟨⟨P,l,r,C.lower_pos.trans hLl,hlt,htr,hrU.trans C.upper_lt_one,
    L,R,hLs,hRs,?_,?_,?_,?_,hPL,hPR,hPO⟩,hLl,hrU,?_⟩
  · change C.leftParameter.symm (a+b*P.start^2)=l
    rw [← hlx,C.leftParameter.symm_apply_apply]
  · change C.rightParameter.symm (a+b*P.finish^2)=r
    rw [← hrx,C.rightParameter.symm_apply_apply]
  · rw [hPs]
    exact ZeW C.leftParameter C.left_parameter_smooth
      C.left_inverse_smooth hl a hb
  · rw [hPf]
    exact ZeX C.rightParameter C.right_parameter_smooth
      C.right_inverse_smooth hr a hb
  · apply C.ZPw P hl hr hb hlt htr hPs hPf
    · rw [hlx,hPs]
      ring
    · rw [hrx,hPf]
      ring
    · intro s hs
      exact congrFun (hPc s hs).2 0
lemma zQ6 (C:zdw γ t)
    (hl:StrictMono C.leftParameter) (hr:StrictMono C.rightParameter)
    (hO:IsOpen O) (htO:γ.extend t∈ O):
    ∃ B:zdU γ t O,C.lower < B.left∧B.right < C.upper∧
      ∀ s∈ Icc B.arc.start B.arc.finish,∀ u∈ Ico C.lower B.left ∪ Ioc B.right C.upper,
        B.arc.curve s≠ γ.extend u:=by
  obtain ⟨P,a,b,l,r,hPs,hPf,hb,hLl,hlt,htr,hrU,hPleft,hPright,hPO,hPc,hPL,hPR⟩:=
    C.zQ7 hl hr hO htO
  have hlx:C.leftParameter l=a+b*P.start:=by
    have H:=(hPc P.start (left_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPleft,(C.left_chart l ⟨hLl.le,hlt.le⟩).2] at H
    exact congrFun H 0
  have hrx:C.rightParameter r=a+b*P.finish:=by
    have H:=(hPc P.finish (right_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPright,(C.right_chart r ⟨htr.le,hrU.le⟩).2] at H
    exact congrFun H 0
  let L:ℝ→ ℝ:=fun s=>C.leftParameter.symm (a+b*s)
  let R:ℝ→ ℝ:=fun s=>C.rightParameter.symm (a+b*s)
  have hLs:ContDiff ℝ ∞ L:=C.left_inverse_smooth.comp (by fun_prop)
  have hRs:ContDiff ℝ ∞ R:=C.right_inverse_smooth.comp (by fun_prop)
  refine ⟨⟨P,l,r,C.lower_pos.trans hLl,hlt,htr,hrU.trans C.upper_lt_one,
    L,R,hLs,hRs,?_,?_,?_,?_,hPL,hPR,hPO⟩,hLl,hrU,?_⟩
  · change C.leftParameter.symm (a+b*P.start)=l
    rw [← hlx,C.leftParameter.symm_apply_apply]
  · change C.rightParameter.symm (a+b*P.finish)=r
    rw [← hrx,C.rightParameter.symm_apply_apply]
  · exact zCp C.leftParameter C.left_parameter_smooth
      C.left_inverse_smooth hl a hb P.start
  · exact zCp C.rightParameter C.right_parameter_smooth
      C.right_inverse_smooth hr a hb P.finish
  · apply C.Zj2 P hl hr hb hlt htr hPs hPf
    · rw [hlx,hPs]
      ring
    · rw [hrx,hPf]
      ring
    · intro s hs
      exact congrFun (hPc s hs).2 0
end zdw
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ} {U O:Set M}
namespace zdU
public def mono (B:zdU γ t U) (hUO:U ⊆ O):zdU γ t O where
  arc:=B.arc
  left:=B.left
  right:=B.right
  left_pos:=B.left_pos
  left_lt:=B.left_lt
  lt_right:=B.lt_right
  right_lt_one:=B.right_lt_one
  leftParameter:=B.leftParameter
  rightParameter:=B.rightParameter
  left_smooth:=B.left_smooth
  right_smooth:=B.right_smooth
  left_value:=B.left_value
  right_value:=B.right_value
  left_forward:=B.left_forward
  right_forward:=B.right_forward
  left_germ:=B.left_germ
  right_germ:=B.right_germ
  image_subset:=fun _ hs=>hUO (B.image_subset hs)
end zdU
namespace zdw
lemma ZlZ (C:zdw γ t) (hi:Function.Injective γ)
    (hO:IsOpen O) (htO:γ.extend t∈ O):
    ∃ B:zdU γ t O,C.lower < B.left∧B.right < C.upper∧
      ∀ s∈ Icc B.arc.start B.arc.finish,∀ u∈ Ico C.lower B.left ∪ Ioc B.right C.upper,
        B.arc.curve s≠ γ.extend u:=by
  rcases C.left_monotone with hl | hl <;> rcases C.right_monotone with hr | hr
  · exact C.zQ6 hl hr hO htO
  · exact C.reflect.ZeU hi (C.Zep hl)
      (C.zGo hr) hO htO
  · exact C.ZeU hi hl hr hO htO
  · exact C.reflect.zQ6 (C.Zeq hl)
      (C.zGo hr) hO htO
end zdw
variable [IsManifold pM ∞ M] [T2Space M]
lemma ZQH (hγ:zd7 pM γ)
    (hi:Function.Injective γ) (ht:t∈ Ioo (0:ℝ) 1)
    (hO:IsOpen O) (htO:γ.extend t∈ O):
    ∃ B:zdU γ t O,
      ∀ s∈ Icc B.arc.start B.arc.finish,∀ u∈ Ico (0:ℝ) B.left ∪ Ioc B.right 1,
        B.arc.curve s≠ γ.extend u:=by
  obtain ⟨C⟩:=Zet hγ hi ht
  obtain ⟨V,hV,htV,hVO,hfar⟩:=zV4 γ hi C.lower_pos.le
    C.lower_lt C.lt_upper C.upper_lt_one.le hO htO
  obtain ⟨B,hleft,hright,hlocal⟩:=C.ZlZ hi hV htV
  refine ⟨B.mono hVO,?_⟩
  intro s hs u hu he
  rcases hu with hu | hu
  · by_cases hl:C.lower≤ u
    · exact hlocal s hs u (Or.inl ⟨hl,hu.2⟩) he
    · exact hfar u (Or.inl ⟨hu.1,(lt_of_not_ge hl).le⟩) (he ▸ B.image_subset hs)
  · by_cases hr:u≤ C.upper
    · exact hlocal s hs u (Or.inr ⟨hu.1,hr⟩) he
    · exact hfar u (Or.inr ⟨(lt_of_not_ge hr).le,hu.2⟩) (he ▸ B.image_subset hs)
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {t:ℝ} {O:Set M}
namespace zdU
public def zhM (B:zdU γ t O):I:=
  ⟨B.left,B.left_pos.le,(B.left_lt.trans B.lt_right |>.trans B.right_lt_one).le⟩
public def zhV (B:zdU γ t O):I:=
  ⟨B.right,(B.left_pos.trans B.left_lt |>.trans B.lt_right).le,B.right_lt_one.le⟩
lemma source_eq (B:zdU γ t O):B.arc.curve B.arc.start=γ B.zhM:=by
  have he:=B.left_germ.eq_of_nhds
  dsimp only [Function.comp_apply] at he
  rw [B.left_value] at he
  exact he.trans (Path.extend_extends' γ B.zhM)
lemma target_eq (B:zdU γ t O):B.arc.curve B.arc.finish=γ B.zhV:=by
  have he:=B.right_germ.eq_of_nhds
  dsimp only [Function.comp_apply] at he
  rw [B.right_value] at he
  exact he.trans (Path.extend_extends' γ B.zhV)
end zdU
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} (γ:Path p q) {T:ι→ ℝ} {O:Set M}
public def zmi (B: ∀ i,zdU γ (T i) O) (J:Set ι) (a:ℝ):Set M:=
  γ.extend '' Icc 0 a ∪ ⋃ i∈ J,(B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish
variable {γ}
lemma zOv (B: ∀ i,zdU γ (T i) O)
    {J K:Set ι} (hJK:J ⊆ K) {a b:ℝ} (hab:a≤ b):
    zmi γ B J a ⊆ zmi γ B K b:=by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl (image_mono (Icc_subset_Icc_right hab) hx)
  · obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hJK hi,hx⟩)
lemma ZeI (B: ∀ i,zdU γ (T i) O)
    (hi:Function.Injective γ) {J:Set ι} {a:ℝ} (ha:a≤ 1)
    (hJ: ∀ i∈ J,(B i).right≤ a)
    (hsep: ∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s≠ γ.extend u):
    ∀ x∈ zmi γ B J a,∀ u∈ Ioc a 1,x≠ γ.extend u:=by
  intro x hx u hu he
  rcases hx with hx | hx
  · obtain ⟨v,hv,hvx⟩:=hx
    have h:=zrV γ hi ⟨hv.1,hv.2.trans ha⟩
      ⟨hv.1.trans (hv.2.trans hu.1.le),hu.2⟩ (hvx.trans he)
    exact (not_le_of_gt hu.1) (h ▸ hv.2)
  · obtain ⟨i,hiJ,s,hs,hsx⟩:=mem_iUnion₂.mp hx
    exact hsep i s hs u (Or.inr ⟨(hJ i hiJ).trans_lt hu.1,hu.2⟩) (hsx.trans he)
lemma ZPd (B: ∀ i,zdU γ (T i) O)
    {J:Set ι} {k:ι} (hk:k ∉ J)
    (hsep: ∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s≠ γ.extend u)
    (hdis:Pairwise (fun i j=>Disjoint
      ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
      ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish))):
    ∀ x∈ zmi γ B J (B k).left,
      ∀ t∈ Ioc (B k).arc.start (B k).arc.finish,x≠ (B k).arc.curve t:=by
  intro x hx t ht he
  rcases hx with hx | hx
  · obtain ⟨u,hu,hux⟩:=hx
    by_cases hul:u < (B k).left
    · exact hsep k t ⟨ht.1.le,ht.2⟩ u (Or.inl ⟨hu.1,hul⟩) (hux.trans he).symm
    · have hul':u=(B k).left:=le_antisymm hu.2 (le_of_not_gt hul)
      subst u
      have hstart:(B k).arc.curve (B k).arc.start=γ.extend (B k).left:=
        (B k).left_germ.eq_of_nhds.trans (by rw [Function.comp_apply,(B k).left_value])
      have het:(B k).arc.start=t:=(B k).arc.injective
        (left_mem_Icc.mpr (B k).arc.start_lt_finish.le) ⟨ht.1.le,ht.2⟩
        (hstart.trans (hux.trans he))
      exact ht.1.ne het
  · obtain ⟨i,hiJ,s,hs,hsx⟩:=mem_iUnion₂.mp hx
    have hik:i≠ k:=fun he=>hk (he ▸ hiJ)
    have hxI:x∈ (B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish:=⟨s,hs,hsx⟩
    have hxK:x∈ (B k).arc.curve '' Icc (B k).arc.start (B k).arc.finish:=
      ⟨t,⟨ht.1.le,ht.2⟩,he.symm⟩
    exact disjoint_left.mp (hdis hik) hxI hxK
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
 theorem join_shared_parameter_arcs (f:ℝ→ M) (P Q:zbF pM M)
    (p q:ℝ→ ℝ) (hp:ContDiff ℝ ∞ p) (hq:ContDiff ℝ ∞ q)
    (hdp:0 < deriv p P.finish) (hdq:0 < deriv q Q.start)
    (hpq:p P.finish=q Q.start)
    (hP:P.curve=ᶠ[𝓝 P.finish] f ∘ p)
    (hQ:Q.curve=ᶠ[𝓝 Q.start] f ∘ q)
    (hcross: ∀ s∈ Icc P.start P.finish,∀ t∈ Ioc Q.start Q.finish,
      P.curve s≠ Q.curve t):
    ∃ (R:zbF pM M) (e:ℝ ≃ₜ ℝ),
      ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧StrictMono e∧
      R.start=P.start∧R.finish=e.symm Q.finish∧
      R.curve '' Icc R.start R.finish=P.curve '' Icc P.start P.finish ∪ Q.curve '' Icc Q.start Q.finish∧
      R.curve R.start=P.curve P.start∧R.curve R.finish=Q.curve Q.finish∧
      R.curve=ᶠ[𝓝 R.start] P.curve∧R.curve=ᶠ[𝓝 R.finish] Q.curve ∘ e:=by
  obtain ⟨E,hEs,hEi,hEm,hEq⟩:=zzS hq Q.start hdq
  let k:ℝ→ ℝ:=E.symm ∘ p
  have hks:ContDiff ℝ ∞ k:=hEi.comp hp
  have hkvalue:k P.finish=Q.start:=by
    change E.symm (p P.finish)=Q.start
    rw [hpq,← hEq.eq_of_nhds,E.symm_apply_apply]
  have hkpos:0 < deriv k P.finish:=by
    have hd:=((hEi.differentiable (by simp) (p P.finish)).hasDerivAt).comp P.finish
      ((hp.differentiable (by simp) P.finish).hasDerivAt)
    rw [hd.deriv]
    exact mul_pos (zGM E hEs hEi hEm _) hdp
  have hkt:Tendsto k (𝓝 P.finish) (𝓝 Q.start):=by
    rw [← hkvalue]
    exact hks.continuous.continuousAt
  have hmatch:P.curve=ᶠ[𝓝 P.finish] Q.curve ∘ k:=by
    filter_upwards [hP,hQ.comp_tendsto hkt,hEq.comp_tendsto hkt] with x hx hqx heqx
    dsimp only [Function.comp_apply] at heqx
    have heqp:q (k x)=p x:=by
      rw [← heqx]
      exact E.apply_symm_apply (p x)
    change P.curve x=Q.curve (k x)
    dsimp only [Function.comp_apply] at hx hqx
    rw [hx,hqx,heqp]
  obtain ⟨R,e,hes,hei,hem,hea,hRs,hRf,hRc,hRi⟩:=
    P.join Q isOpen_univ hks.contDiffOn (mem_univ _) hkpos hkvalue hmatch hcross
  have hcut:P.finish < R.finish:=by
    rw [hRf]
    apply hem.lt_iff_lt.mp
    rw [e.apply_symm_apply,hea]
    exact Q.start_lt_finish
  have hleft:R.curve=ᶠ[𝓝 R.start] P.curve:=by
    rw [hRc]
    exact zz6 P.finish P.curve (Q.curve ∘ e) (hRs ▸ P.start_lt_finish)
  have hright:R.curve=ᶠ[𝓝 R.finish] Q.curve ∘ e:=by
    rw [hRc]
    exact zwP P.finish P.curve (Q.curve ∘ e) hcut
  refine ⟨R,e,hes,hei,hem,hRs,hRf,hRi,?_,?_,hleft,hright⟩
  · exact hleft.eq_of_nhds.trans (congrArg P.curve hRs)
  · have heR:e R.finish=Q.finish:=by rw [hRf,e.apply_symm_apply]
    exact hright.eq_of_nhds.trans (congrArg Q.curve heR)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public structure zk7 (f:ℝ→ M) (a:ℝ) where
  arc:zbF pM M
  parameter:ℝ→ ℝ
  smooth:ContDiff ℝ ∞ parameter
  forward:0 < deriv parameter arc.finish
  value:parameter arc.finish=a
  germ:arc.curve=ᶠ[𝓝 arc.finish] f ∘ parameter
namespace zk7
variable {f:ℝ→ M} {a b:ℝ}
lemma append (P:zk7 f a) (Q:zbF pM M)
    (l r:ℝ→ ℝ) (hl:ContDiff ℝ ∞ l) (hr:ContDiff ℝ ∞ r)
    (hld:0 < deriv l Q.start) (hrd:0 < deriv r Q.finish)
    (hlv:l Q.start=a) (hrv:r Q.finish=b)
    (hlg:Q.curve=ᶠ[𝓝 Q.start] f ∘ l)
    (hrg:Q.curve=ᶠ[𝓝 Q.finish] f ∘ r)
    (hcross: ∀ s∈ Icc P.arc.start P.arc.finish,∀ t∈ Ioc Q.start Q.finish,
      P.arc.curve s≠ Q.curve t):
    ∃ R:zk7 f b,
      R.arc.curve '' Icc R.arc.start R.arc.finish=
        P.arc.curve '' Icc P.arc.start P.arc.finish ∪ Q.curve '' Icc Q.start Q.finish∧
      R.arc.curve R.arc.start=P.arc.curve P.arc.start∧
      R.arc.curve=ᶠ[𝓝 R.arc.start] P.arc.curve:=by
  obtain ⟨A,e,hes,hei,hem,hAs,hAf,hAi,hAleft,hAright,hAL,hAR⟩:=
    join_shared_parameter_arcs f P.arc Q P.parameter l P.smooth hl P.forward hld
      (P.value.trans hlv.symm) P.germ hlg hcross
  have hev:e A.finish=Q.finish:=by rw [hAf,e.apply_symm_apply]
  have het:Tendsto e (𝓝 A.finish) (𝓝 Q.finish):=by
    rw [← hev]
    exact e.continuous.continuousAt
  have hrval:(r ∘ e) A.finish=b:=by
    dsimp only [Function.comp_apply]
    rw [hev,hrv]
  have hrgerm:A.curve=ᶠ[𝓝 A.finish] f ∘ (r ∘ e):=
    hAR.trans (hrg.comp_tendsto het)
  have hre:0 < deriv (r ∘ e) A.finish:=by
    have hd:=((hr.differentiable (by simp) (e A.finish)).hasDerivAt).comp A.finish
      ((hes.differentiable (by simp) A.finish).hasDerivAt)
    rw [hd.deriv,hev]
    apply mul_pos hrd
    exact zGM e.symm hei hes
      (by intro x y hxy; apply hem.lt_iff_lt.mp; simpa only [e.apply_symm_apply] using hxy) _
  let R:zk7 f b:=⟨A,r ∘ e,hr.comp hes,hre,hrval,hrgerm⟩
  exact ⟨R,hAi,hAleft,hAL⟩
end zk7
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {T:ι→ ℝ} {O:Set M}
 theorem append_resolved_bridge (B: ∀ i,zdU γ (T i) O)
    {J:Set ι} {k:ι} (hk:k ∉ J)
    (hsep: ∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s≠ γ.extend u)
    (hdis:Pairwise (fun i j=>Disjoint
      ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
      ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)))
    (P:zk7 γ.extend (B k).left)
    (hP:P.arc.curve '' Icc P.arc.start P.arc.finish ⊆ zmi γ B J (B k).left):
    ∃ R:zk7 γ.extend (B k).right,
      R.arc.curve '' Icc R.arc.start R.arc.finish ⊆ zmi γ B (insert k J) (B k).right∧
      R.arc.curve R.arc.start=P.arc.curve P.arc.start:=by
  have hcross: ∀ s∈ Icc P.arc.start P.arc.finish,
      ∀ t∈ Ioc (B k).arc.start (B k).arc.finish,P.arc.curve s≠ (B k).arc.curve t:=by
    intro s hs t ht
    exact ZPd B hk hsep hdis _
      (hP (mem_image_of_mem P.arc.curve hs)) t ht
  obtain ⟨R,hRi,hRs,_⟩:=P.append (B k).arc (B k).leftParameter (B k).rightParameter
    (B k).left_smooth (B k).right_smooth (B k).left_forward (B k).right_forward
    (B k).left_value (B k).right_value (B k).left_germ (B k).right_germ hcross
  refine ⟨R,?_,hRs⟩
  rw [hRi]
  apply union_subset
  · exact hP.trans (zOv B (subset_insert k J) ((B k).left_lt.trans (B k).lt_right).le)
  · intro x hx
    exact Or.inr (mem_iUnion₂.mpr ⟨k,mem_insert k J,hx⟩)
lemma zRh (B: ∀ i,zdU γ (T i) O)
    (hi:Function.Injective γ) {J:Set ι} {a b:ℝ} (ha:0≤ a) (hab:a < b) (hb:b≤ 1)
    (hJ: ∀ i∈ J,(B i).right≤ a)
    (hsep: ∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s≠ γ.extend u)
    (P:zk7 γ.extend a)
    (hP:P.arc.curve '' Icc P.arc.start P.arc.finish ⊆ zmi γ B J a)
    (Q:zbF pM M) (hQs:Q.start=a) (hQf:Q.finish=b)
    (hQc:Q.curve=γ.extend):
    ∃ R:zk7 γ.extend b,
      R.arc.curve '' Icc R.arc.start R.arc.finish ⊆ zmi γ B J b∧
      R.arc.curve R.arc.start=P.arc.curve P.arc.start:=by
  have hcross: ∀ s∈ Icc P.arc.start P.arc.finish,∀ t∈ Ioc Q.start Q.finish,
      P.arc.curve s≠ Q.curve t:=by
    intro s hs t ht
    rw [hQs,hQf] at ht
    rw [hQc]
    exact ZeI B hi (hab.le.trans hb) hJ hsep _
      (hP (mem_image_of_mem P.arc.curve hs)) t ⟨ht.1,ht.2.trans hb⟩
  have hgL:Q.curve=ᶠ[𝓝 Q.start] γ.extend ∘ id:=by rw [hQc]; rfl
  have hgR:Q.curve=ᶠ[𝓝 Q.finish] γ.extend ∘ id:=by rw [hQc]; rfl
  obtain ⟨R,hRi,hRs,_⟩:=P.append Q id id contDiff_id contDiff_id
    (by simp) (by simp) hQs hQf hgL hgR hcross
  refine ⟨R,?_,hRs⟩
  rw [hRi]
  apply union_subset
  · exact hP.trans (zOv B (Subset.refl _) hab.le)
  · intro x hx
    rw [hQc,hQs,hQf] at hx
    exact Or.inl (image_mono (Icc_subset_Icc ha le_rfl) hx)
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {J:ModelWithCorners ℝ E H}
  {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {x y:M} {γ:Path x y}
namespace zfR
lemma ZyT (P:zfR (J:=J) γ):
    ∃ (i:P.Index) (r:ℝ),0 < r∧Icc 0 r ⊆ P.region i:=by
  let _:=P.finite
  have hR: ∀ᶠ u in 𝓝[>] (0:ℝ),∃ i,u∈ P.region i:=by
    filter_upwards [(eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hut
    exact P.cover ⟨u,⟨hut.le,hu.le⟩⟩
  obtain ⟨i,hi⟩:=frequently_exists.mp hR.frequently
  have h0i:(0:ℝ)∈ P.region i:=(P.closed i).mem_of_frequently_of_tendsto hi
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨r,hri,hr⟩:=(hi.and_eventually self_mem_nhdsWithin).exists
  exact ⟨i,r,hr,(P.convex i).ordConnected.out h0i hri⟩
lemma ZCR (P:zfR (J:=J) γ):
    ∃ (i:P.Index) (l:ℝ),l < 1∧Icc l 1 ⊆ P.region i:=by
  let _:=P.finite
  have hL: ∀ᶠ u in 𝓝[<] (1:ℝ),∃ i,u∈ P.region i:=by
    filter_upwards [(eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hut
    exact P.cover ⟨u,⟨hu.le,hut.le⟩⟩
  obtain ⟨i,hi⟩:=frequently_exists.mp hL.frequently
  have h1i:(1:ℝ)∈ P.region i:=(P.closed i).mem_of_frequently_of_tendsto hi
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨l,hli,hl⟩:=(hi.and_eventually self_mem_nhdsWithin).exists
  exact ⟨i,l,hl,(P.convex i).ordConnected.out hli h1i⟩
lemma ZyW (P:zfR (J:=J) γ)
    (hi:Function.Injective γ):
    ∃ (A:zbF J M) (a b r:ℝ),0 < r∧a≠ 0∧
      ∀ u∈ Icc 0 r,a*u+b∈ A.domain∧γ.extend u=A.curve (a*u+b):=by
  obtain ⟨i,r,hr,hsub⟩:=P.ZyT
  refine ⟨P.arc i,P.slope i,P.offset i,r,hr,P.zE4 hi i hr hsub,?_⟩
  intro u hu
  have humem:=hsub hu
  have hu01:=P.subset i humem
  refine ⟨(P.arc i).interval_subset (P.parameter i u humem),?_⟩
  rw [Path.extend_apply γ hu01]
  exact P.agree i ⟨u,hu01⟩ humem
lemma ZCT (P:zfR (J:=J) γ)
    (hi:Function.Injective γ):
    ∃ (A:zbF J M) (a b l:ℝ),l < 1∧a≠ 0∧
      ∀ u∈ Icc l 1,a*u+b∈ A.domain∧γ.extend u=A.curve (a*u+b):=by
  obtain ⟨i,l,hl,hsub⟩:=P.ZCR
  refine ⟨P.arc i,P.slope i,P.offset i,l,hl,P.zE4 hi i hl hsub,?_⟩
  intro u hu
  have humem:=hsub hu
  have hu01:=P.subset i humem
  refine ⟨(P.arc i).interval_subset (P.parameter i u humem),?_⟩
  rw [Path.extend_apply γ hu01]
  exact P.agree i ⟨u,hu01⟩ humem
end zfR
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q}
lemma zRb (A:zbF pM M) {a b:ℝ} (ha:a≠ 0):
    ContMDiffOn 𝓘(ℝ) pM ∞ (fun u:ℝ=>A.curve (a*u+b))
      ((fun u:ℝ=>a*u+b) ⁻¹' A.domain)∧
      ∀ u,a*u+b∈ A.domain→ Function.Injective
        (mfderiv 𝓘(ℝ) pM (fun v:ℝ=>A.curve (a*v+b)) u):=by
  have hparam:ContDiff ℝ ∞ (fun u:ℝ=>a*u+b):=by fun_prop
  refine ⟨A.smooth.comp hparam.contMDiff.contMDiffOn (fun _ hu=>hu),?_⟩
  intro u hu
  change Function.Injective (mfderiv 𝓘(ℝ) pM (A.curve ∘ fun v:ℝ=>a*v+b) u)
  rw [mfderiv_comp u ((A.smooth.contMDiffAt (A.domain_open.mem_nhds hu)).mdifferentiableAt (by simp))
    (hparam.contMDiff.mdifferentiable (by simp) u)]
  exact (A.regular _ hu).comp (zCq ha u)
lemma ZyV (hγ:zd7 pM γ) (hi:Function.Injective γ)
    {η:ℝ} (hη:0 < η) (hη1:η≤ 1):
    ∃ (P:zbF pM M) (r:ℝ),
      0 < r∧r < η∧P.start=0∧P.finish=r∧
      (∀ u∈ Icc 0 r,P.curve u=γ.extend u)∧P.curve P.start=p∧
      P.curve=ᶠ[𝓝 P.finish] γ.extend:=by
  obtain ⟨A,a,b,r₀,hr₀,ha,hpiece⟩:=hγ.cover.some.ZyW hi
  let r:=min (r₀/2) (η/2)
  have hr:0 < r:=lt_min (half_pos hr₀) (half_pos hη)
  have hrr₀:r < r₀:=(min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hrη:r < η:=(min_le_right _ _).trans_lt (half_lt_self hη)
  let U:=(fun u:ℝ=>a*u+b) ⁻¹' A.domain
  have hU:IsOpen U:=A.domain_open.preimage (by fun_prop)
  have hmatch: ∀ u∈ Icc 0 r,A.curve (a*u+b)=γ.extend u:=
    fun u hu=>(hpiece u ⟨hu.1,hu.2.trans hrr₀.le⟩).2.symm
  have hsub:Icc 0 r ⊆ U:=fun u hu=>(hpiece u ⟨hu.1,hu.2.trans hrr₀.le⟩).1
  have hd:=zRb A (b:=b) ha
  have hinj:InjOn (fun u:ℝ=>A.curve (a*u+b)) (Icc 0 r):=by
    intro u hu v hv he
    apply zrV γ hi ⟨hu.1,hu.2.trans (hrη.le.trans hη1)⟩
      ⟨hv.1,hv.2.trans (hrη.le.trans hη1)⟩
    rwa [← hmatch u hu,← hmatch v hv]
  let P:zbF pM M:=
    ⟨fun u=>A.curve (a*u+b),0,r,hr,U,hU,hsub,hd.1,fun u hu=>hd.2 u hu,hinj⟩
  refine ⟨P,r,hr,hrη,rfl,rfl,hmatch,?_,?_⟩
  · change A.curve (a*0+b)=p
    rw [hmatch 0 ⟨le_rfl,hr.le⟩]
    exact γ.extend_zero
  · filter_upwards [Ioo_mem_nhds hr hrr₀] with u hu
    exact (hpiece u ⟨hu.1.le,hu.2.le⟩).2.symm
lemma ZCS (hγ:zd7 pM γ) (hi:Function.Injective γ)
    {η:ℝ} (hη:0 < η) (hη1:η≤ 1):
    ∃ (P:zbF pM M) (l:ℝ),
      1-η < l∧l < 1∧P.start=l∧P.finish=1∧
      (∀ u∈ Icc l 1,P.curve u=γ.extend u)∧P.curve P.finish=q∧
      P.curve=ᶠ[𝓝 P.start] γ.extend:=by
  obtain ⟨A,a,b,l₀,hl₀,ha,hpiece⟩:=hγ.cover.some.ZCT hi
  let d:=min ((1-l₀)/2) (η/2)
  let l:=1-d
  have hdpos:0 < d:=lt_min (half_pos (sub_pos.mpr hl₀)) (half_pos hη)
  have hdl:d < 1-l₀:=(min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hl₀))
  have hdη:d < η:=(min_le_right _ _).trans_lt (half_lt_self hη)
  have hll₀:l₀ < l:=by dsimp only [l]; linarith
  have hl1:l < 1:=by dsimp only [l]; linarith
  have hηl:1-η < l:=by dsimp only [l]; linarith
  have hl0:0 < l:=lt_of_le_of_lt (sub_nonneg.mpr hη1) hηl
  let U:=(fun u:ℝ=>a*u+b) ⁻¹' A.domain
  have hU:IsOpen U:=A.domain_open.preimage (by fun_prop)
  have hmatch: ∀ u∈ Icc l 1,A.curve (a*u+b)=γ.extend u:=
    fun u hu=>(hpiece u ⟨hll₀.le.trans hu.1,hu.2⟩).2.symm
  have hsub:Icc l 1 ⊆ U:=fun u hu=>(hpiece u ⟨hll₀.le.trans hu.1,hu.2⟩).1
  have hdata:=zRb A (b:=b) ha
  have hinj:InjOn (fun u:ℝ=>A.curve (a*u+b)) (Icc l 1):=by
    intro u hu v hv he
    apply zrV γ hi ⟨hl0.le.trans hu.1,hu.2⟩ ⟨hl0.le.trans hv.1,hv.2⟩
    rwa [← hmatch u hu,← hmatch v hv]
  let P:zbF pM M:=
    ⟨fun u=>A.curve (a*u+b),l,1,hl1,U,hU,hsub,hdata.1,fun u hu=>hdata.2 u hu,hinj⟩
  refine ⟨P,l,hηl,hl1,rfl,rfl,hmatch,?_,?_⟩
  · change A.curve (a*1+b)=q
    rw [hmatch 1 ⟨hl1.le,le_rfl⟩]
    exact γ.extend_one
  · filter_upwards [Ioo_mem_nhds hll₀ hl1] with u hu
    exact (hpiece u ⟨hu.1.le,hu.2.le⟩).2.symm
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {T:ι→ ℝ} {O:Set M}
lemma zWN (hγ:zd7 pM γ) (hi:Function.Injective γ)
    (B: ∀ i,zdU γ (T i) O) {J:Set ι} {a A:ℝ}
    (ha:0 < a) (ha1:a < 1) (hAa:A < a) (hA:0≤ A)
    (hJ: ∀ i∈ J,(B i).right≤ a)
    (hsep: ∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s≠ γ.extend u)
    (hreg: ∀ t∈ Ioo A 1,ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
      Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t))
    (P:zk7 γ.extend a)
    (hPi:P.arc.curve '' Icc P.arc.start P.arc.finish ⊆ zmi γ B J a):
    ∃ R:zbF pM M,
      R.curve R.start=P.arc.curve P.arc.start∧R.curve R.finish=q∧
      R.curve '' Icc R.start R.finish ⊆ zmi γ B J 1:=by
  obtain ⟨Q,l,hal,hl1,hQs,hQf,hQmatch,hQend,hQgerm⟩:=
    ZCS hγ hi (sub_pos.mpr ha1) (by linarith)
  have hal':a < l:=by linarith
  obtain ⟨S,hSs,hSf,hSc⟩:=zFk hi isOpen_Ioo
    (fun _ ht=>⟨hA.trans_lt ht.1,ht.2⟩) hreg hal'
    (fun u hu=>⟨hAa.trans_le hu.1,hu.2.trans_lt hl1⟩)
  obtain ⟨P',hP'i,hP's⟩:=zRh B hi ha.le hal' hl1.le hJ hsep P hPi S hSs hSf hSc
  have hJ': ∀ i∈ J,(B i).right≤ l:=fun i hiJ=>(hJ i hiJ).trans hal'.le
  have hcross: ∀ s∈ Icc P'.arc.start P'.arc.finish,∀ t∈ Ioc Q.start Q.finish,
      P'.arc.curve s≠ Q.curve t:=by
    intro s hs t ht
    have ht':t∈ Ioc l 1:=by simpa only [hQs,hQf] using ht
    rw [hQmatch t ⟨ht'.1.le,ht'.2⟩]
    exact ZeI B hi hl1.le hJ' hsep _
      (hP'i (mem_image_of_mem P'.arc.curve hs)) t ht'
  have hidg:Q.curve=ᶠ[𝓝 Q.start] γ.extend ∘ id:=hQgerm
  obtain ⟨R,e,hes,hei,hem,hRs,hRf,hRi,hRstart,hRend,_,_⟩:=
    join_shared_parameter_arcs γ.extend P'.arc Q P'.parameter id P'.smooth contDiff_id
      P'.forward (by simp) (P'.value.trans hQs.symm) P'.germ hidg hcross
  refine ⟨R,hRstart.trans hP's,hRend.trans hQend,?_⟩
  rw [hRi]
  apply union_subset
  · exact hP'i.trans (zOv B (Subset.refl _) hl1.le)
  · intro x hx
    obtain ⟨u,hu,rfl⟩:=hx
    have hu':u∈ Icc l 1:=by simpa only [hQs,hQf] using hu
    rw [hQmatch u hu']
    exact Or.inl ⟨u,⟨ha.le.trans (hal'.le.trans hu'.1),hu'.2⟩,rfl⟩
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q}
lemma ZBv (hγ:zd7 pM γ) (hi:Function.Injective γ)
    {η:ℝ} (hη:0 < η) (hη1:η≤ 1):
    ∃ (r:ℝ) (P:zk7 γ.extend r),0 < r∧r < η∧
      P.arc.curve P.arc.start=p∧
      P.arc.curve '' Icc P.arc.start P.arc.finish=γ.extend '' Icc 0 r:=by
  obtain ⟨A,r,hr,hrη,hAs,hAf,hmatch,hsource,hgerm⟩:=ZyV hγ hi hη hη1
  have hf:0 < deriv (id:ℝ→ ℝ) A.finish:=by simp
  let P:zk7 γ.extend r:=⟨A,id,contDiff_id,hf,hAf,hgerm⟩
  refine ⟨r,P,hr,hrη,hsource,?_⟩
  change A.curve '' Icc A.start A.finish=_
  rw [hAs,hAf]
  exact Set.EqOn.image_eq (fun u hu=>hmatch u hu)
lemma zYO (hγ:zd7 pM γ)
    (hi:Function.Injective γ) {d D:ℝ} (hd:0 < d) (hdD:d < D) (hD:D≤ 1)
    (hreg: ∀ t∈ Ioo (0:ℝ) D,ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
      Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t)):
    ∃ P:zk7 γ.extend d,P.arc.curve P.arc.start=p∧
      P.arc.curve '' Icc P.arc.start P.arc.finish=γ.extend '' Icc 0 d:=by
  obtain ⟨r,P,hr,hrd,hPsource,hPimage⟩:=ZBv hγ hi hd (hdD.le.trans hD)
  obtain ⟨Q,hQs,hQf,hQc⟩:=zFk hi isOpen_Ioo
    (fun _ ht=>⟨ht.1,ht.2.trans_le hD⟩) hreg hrd
    (fun u hu=>⟨hr.trans_le hu.1,hu.2.trans_lt hdD⟩)
  have hcross: ∀ s∈ Icc P.arc.start P.arc.finish,∀ t∈ Ioc Q.start Q.finish,
      P.arc.curve s≠ Q.curve t:=by
    intro s hs t ht he
    obtain ⟨u,hu,huP⟩:=hPimage.subset (mem_image_of_mem P.arc.curve hs)
    rw [hQs,hQf] at ht
    rw [hQc] at he
    have hue:u=t:=zrV γ hi
      ⟨hu.1,hu.2.trans (hrd.le.trans (hdD.le.trans hD))⟩
      ⟨hr.le.trans ht.1.le,ht.2.trans (hdD.le.trans hD)⟩ (huP.trans he)
    exact (not_le_of_gt ht.1) (hue ▸ hu.2)
  have hleft:Q.curve=ᶠ[𝓝 Q.start] γ.extend ∘ id:=by rw [hQc]; rfl
  have hright:Q.curve=ᶠ[𝓝 Q.finish] γ.extend ∘ id:=by rw [hQc]; rfl
  obtain ⟨R,hRimage,hRsource,_⟩:=P.append Q id id contDiff_id contDiff_id
    (by simp) (by simp) hQs hQf hleft hright hcross
  refine ⟨R,hRsource.trans hPsource,?_⟩
  rw [hRimage,hPimage,hQc,hQs,hQf,← image_union,Icc_union_Icc_eq_Icc hr.le hrd.le]
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X ι:Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
lemma zXa (p:ι→ X) (hi:Function.Injective p)
    (O:ι→ Set X) (hO: ∀ i,IsOpen (O i)) (hpO: ∀ i,p i∈ O i):
    ∃ U:ι→ Set X,(∀ i,IsOpen (U i)∧p i∈ U i∧U i ⊆ O i)∧
      Pairwise (fun i j=>Disjoint (U i) (U j)):=by
  classical
  have hpair: ∀ i j:ι,∃ U V:Set X,
      IsOpen U∧IsOpen V∧p i∈ U∧p j∈ V∧(i≠ j→ Disjoint U V):=by
    intro i j
    by_cases hij:i=j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,fun h=>False.elim (h hij)⟩
    · obtain ⟨U,V,hU,hV,hpU,hpV,hUV⟩:=t2_separation (fun he=>hij (hi he))
      exact ⟨U,V,hU,hV,hpU,hpV,fun _=>hUV⟩
  choose U V hU hV hpU hpV hUV using hpair
  let W:ι→ Set X:=fun i=>O i ∩ (⋂ j,U i j) ∩ (⋂ j,V j i)
  have hW: ∀ i,IsOpen (W i)∧p i∈ W i∧W i ⊆ O i:=by
    intro i
    refine ⟨((hO i).inter (isOpen_iInter_of_finite (hU i))).inter
      (isOpen_iInter_of_finite (fun j=>hV j i)),?_,?_⟩
    · exact ⟨⟨hpO i,mem_iInter.mpr (hpU i)⟩,mem_iInter.mpr (fun j=>hpV j i)⟩
    · exact fun _ hx=>hx.1.1
  refine ⟨W,hW,?_⟩
  intro i j hij
  apply (hUV i j hij).mono
  · intro x hx
    exact mem_iInter.mp hx.1.2 j
  · intro x hx
    exact mem_iInter.mp hx.2 i
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [Finite ι]
variable {p q:M} {γ:Path p q}
lemma Zx7 (hγ:zd7 pM γ)
    (hi:Function.Injective γ) (T:ι→ ℝ) (hT:Function.Injective T)
    (a b:ι→ ℝ) (ha: ∀ i,0≤ a i) (haT: ∀ i,a i < T i)
    (hTb: ∀ i,T i < b i) (hb: ∀ i,b i≤ 1)
    {O:Set M} (hO:IsOpen O) (hTO: ∀ i,γ.extend (T i)∈ O):
    ∃ B: ∀ i,zdU γ (T i) O,
      (∀ i,a i < (B i).left∧(B i).right < b i)∧
      (∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
        ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
          (B i).arc.curve s≠ γ.extend u)∧
      Pairwise (fun i j=>Disjoint
        ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
        ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)):=by
  classical
  have hTi: ∀ i,T i∈ Ioo (0:ℝ) 1:=fun i=>
    ⟨lt_of_le_of_lt (ha i) (haT i),lt_of_lt_of_le (hTb i) (hb i)⟩
  choose U hU hTU hUO hUavoid using fun i=>
    zV4 γ hi (ha i) (haT i) (hTb i) (hb i) hO (hTO i)
  have hp:Function.Injective (fun i=>γ.extend (T i)):=by
    intro i j hij
    exact hT (zrV γ hi ⟨(hTi i).1.le,(hTi i).2.le⟩
      ⟨(hTi j).1.le,(hTi j).2.le⟩ hij)
  obtain ⟨V,hV,hVdis⟩:=zXa (fun i=>γ.extend (T i)) hp U hU hTU
  choose B hBsep using fun i=>ZQH hγ hi (hTi i) (hV i).1 (hV i).2.1
  let B': ∀ i,zdU γ (T i) O:=fun i=>(B i).mono ((hV i).2.2.trans (hUO i))
  have hbounds: ∀ i,a i < (B i).left∧(B i).right < b i:=by
    intro i
    constructor
    · apply lt_of_not_ge
      intro hle
      apply hUavoid i (B i).left (Or.inl ⟨(B i).left_pos.le,hle⟩)
      have hm:=(hV i).2.2 ((B i).image_subset
        (left_mem_Icc.mpr (B i).arc.start_lt_finish.le))
      have he:=(B i).source_eq
      rw [he] at hm
      have he':γ.extend (B i).left=γ (B i).zhM:=Path.extend_extends' γ (B i).zhM
      rwa [he']
    · apply lt_of_not_ge
      intro hle
      apply hUavoid i (B i).right (Or.inr ⟨hle,(B i).right_lt_one.le⟩)
      have hm:=(hV i).2.2 ((B i).image_subset
        (right_mem_Icc.mpr (B i).arc.start_lt_finish.le))
      have he:=(B i).target_eq
      rw [he] at hm
      have he':γ.extend (B i).right=γ (B i).zhV:=Path.extend_extends' γ (B i).zhV
      rwa [he']
  refine ⟨B',hbounds,hBsep,?_⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro x ⟨s,hs,hxs⟩ ⟨u,hu,hxu⟩
  have hxVi:x∈ V i:=by
    rw [← hxs]
    exact (B i).image_subset hs
  have hxVj:x∈ V j:=by
    rw [← hxu]
    exact (B j).image_subset hu
  exact disjoint_left.mp (hVdis hij) hxVi hxVj
end FS
end SR
end
section
open Set Filter
namespace SR
namespace FS
variable {ι:Type*} [Finite ι]
lemma Zx8 (T:ι→ ℝ) (hi:Function.Injective T)
    (hT: ∀ i,T i∈ Ioo (0:ℝ) 1):
    ∃ a b:ι→ ℝ,(∀ i,0 < a i∧a i < T i∧T i < b i∧b i < 1)∧
      Pairwise (fun i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))∧
      ∀ i j,T i < T j→ b i < a j:=by
  obtain ⟨U,hU,hdis⟩:=zXa T hi
    (fun _=>Ioo (0:ℝ) 1) (fun _=>isOpen_Ioo) hT
  have hchoice: ∀ i,∃ a b:ℝ,0 < a∧a < T i∧T i < b∧b < 1∧Icc a b ⊆ U i:=by
    intro i
    obtain ⟨l,r,⟨hlt,htr⟩,hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp ((hU i).1.mem_nhds (hU i).2.1)
    obtain ⟨a,hla,hat⟩:=exists_between hlt
    obtain ⟨b,htb,hbr⟩:=exists_between htr
    have hs:Icc a b ⊆ U i:=fun _ hx=>hsub ⟨hla.trans_le hx.1,hx.2.trans_lt hbr⟩
    have hab:a≤ b:=(hat.trans htb).le
    exact ⟨a,b,((hU i).2.2 (hs (left_mem_Icc.mpr hab))).1,hat,htb,
      ((hU i).2.2 (hs (right_mem_Icc.mpr hab))).2,hs⟩
  choose a b ha haT hTb hb hsub using hchoice
  have hd:Pairwise (fun i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))):=
    fun i j hij=>(hdis hij).mono (hsub i) (hsub j)
  refine ⟨a,b,fun i=>⟨ha i,haT i,hTb i,hb i⟩,hd,?_⟩
  intro i j hij
  have hne:i≠ j:=fun he=>(ne_of_lt hij) (congrArg T he)
  by_contra hn
  have hji:a j≤ b i:=le_of_not_gt hn
  by_cases haij:a i≤ a j
  · exact disjoint_left.mp (hd hne) ⟨haij,hji⟩ ⟨le_rfl,(haT j).le.trans (hTb j).le⟩
  · have haj:a j≤ a i:=(lt_of_not_ge haij).le
    have hai:a i≤ b i:=(haT i).le.trans (hTb i).le
    have hbaj:a i≤ b j:=((haT i).trans hij |>.trans (hTb j)).le
    exact disjoint_left.mp (hd hne) ⟨le_rfl,hai⟩ ⟨haj,hbaj⟩
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {p q:M} {γ:Path p q}
lemma Zbp (hγ:zd7 pM γ)
    (hi:Function.Injective γ) {O:Set M} (hO:IsOpen O)
    (hγO: ∀ t∈ Ioo (0:ℝ) 1,γ.extend t∈ O):
    ∃ (n:ℕ) (T:Fin n→ ℝ),StrictMono T∧
      (∀ i,T i∈ Ioo (0:ℝ) 1)∧
      ∃ B: ∀ i,zdU γ (T i) O,
        (∀ i j,i < j→ (B i).right < (B j).left)∧
        (∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
          ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
            (B i).arc.curve s≠ γ.extend u)∧
        Pairwise (fun i j=>Disjoint
          ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
          ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish))∧
        ∀ t∈ Ioo (0:ℝ) 1,t ∉ range T→
          ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
          Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t):=by
  classical
  obtain ⟨S,hS,hregular⟩:=hγ.ZRX hi
  let F:Finset ℝ:=hS.toFinset.filter (fun t=>t∈ Ioo (0:ℝ) 1)
  let T:Fin F.card→ ℝ:=F.orderEmbOfFin rfl
  have hTm:StrictMono T:=(F.orderEmbOfFin rfl).strictMono
  have hTi: ∀ i,T i∈ Ioo (0:ℝ) 1:=by
    intro i
    exact (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl i)).2
  obtain ⟨a,b,hab,_,horder⟩:=Zx8 T hTm.injective hTi
  have hTO: ∀ i,γ.extend (T i)∈ O:=fun i=>hγO _ (hTi i)
  obtain ⟨B,hB,hsep,hdis⟩:=Zx7 hγ hi T hTm.injective a b
    (fun i=>(hab i).1.le) (fun i=>(hab i).2.1) (fun i=>(hab i).2.2.1)
    (fun i=>(hab i).2.2.2.le) hO hTO
  refine ⟨F.card,T,hTm,hTi,B,?_,hsep,hdis,?_⟩
  · intro i j hij
    exact (hB i).2.trans ((horder i j (hTm hij)).trans (hB j).1)
  · intro t ht hn
    apply hregular t ht
    intro hts
    have htF:t∈ F:=Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hts,ht⟩
    apply hn
    have hr:range T=(F:Set ℝ):=F.range_orderEmbOfFin rfl
    rw [hr]
    exact htF
end FS
end SR
end
section
open Set
namespace SR
namespace FS
lemma ZGR {n:ℕ} (T:Fin (n+1)→ ℝ) (hT:StrictMono T)
    {t:ℝ} (ht:t < T 0):t ∉ range T:=by
  rintro ⟨k,rfl⟩
  exact (not_lt_of_ge (hT.monotone (show (0:Fin (n+1))≤ k from bot_le))) ht
lemma ZGS {n:ℕ} (T:Fin n→ ℝ) (hT:StrictMono T)
    {i j:Fin n} (hij:j.val=i.val+1) {t:ℝ} (hi:T i < t) (hj:t < T j):
    t ∉ range T:=by
  rintro ⟨k,rfl⟩
  have hik:=hT.lt_iff_lt.mp hi
  have hkj:=hT.lt_iff_lt.mp hj
  change i.val < k.val at hik
  change k.val < j.val at hkj
  omega
lemma ZGQ {n:ℕ} (T:Fin (n+1)→ ℝ) (hT:StrictMono T)
    {t:ℝ} (ht:T (Fin.last n) < t):t ∉ range T:=by
  rintro ⟨k,rfl⟩
  have hk:k≤ Fin.last n:=k.le_last
  exact (not_lt_of_ge (hT.monotone hk)) ht
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {n:ℕ} {O:Set M}
lemma ZRW (hγ:zd7 pM γ)
    (hi:Function.Injective γ) (T:Fin (n+1)→ ℝ) (hT:StrictMono T)
    (hTi: ∀ i,T i∈ Ioo (0:ℝ) 1)
    (B: ∀ i,zdU γ (T i) O)
    (horder: ∀ i j,i < j→ (B i).right < (B j).left)
    (hsep: ∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s≠ γ.extend u)
    (hdis:Pairwise (fun i j=>Disjoint
      ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
      ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)))
    (hreg: ∀ t∈ Ioo (0:ℝ) 1,t ∉ range T→
      ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
      Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t)):
    ∀ j:Fin (n+1),∃ P:zk7 γ.extend (B j).right,
      P.arc.curve P.arc.start=p∧
      P.arc.curve '' Icc P.arc.start P.arc.finish ⊆
        zmi γ B {i | i≤ j} (B j).right:=by
  intro j
  induction j using Fin.induction with
  | zero=>
    have hpre: ∀ t∈ Ioo (0:ℝ) (T 0),
        ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
        Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t):=by
      intro t ht
      exact hreg t ⟨ht.1,ht.2.trans (hTi 0).2⟩ (ZGR T hT ht.2)
    obtain ⟨P,hPs,hPi⟩:=zYO hγ hi (B 0).left_pos (B 0).left_lt (hTi 0).2.le hpre
    have hp:P.arc.curve '' Icc P.arc.start P.arc.finish ⊆
        zmi γ B ∅ (B 0).left:=by
      intro x hx
      exact Or.inl (hPi ▸ hx)
    obtain ⟨R,hRi,hRs⟩:=append_resolved_bridge B (notMem_empty 0) hsep hdis P hp
    have hJ:insert (0:Fin (n+1)) (∅ :Set (Fin (n+1)))={i | i≤ 0}:=by
      ext i
      simp
    refine ⟨R,hRs.trans hPs,?_⟩
    simpa only [hJ] using hRi
  | succ i ih=>
    obtain ⟨P,hPs,hPi⟩:=ih
    have hik:i.castSucc < i.succ:=Fin.castSucc_lt_succ
    have hgap:=horder i.castSucc i.succ hik
    have hbetween: ∀ t∈ Ioo (T i.castSucc) (T i.succ),
        ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
        Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t):=by
      intro t ht
      exact hreg t ⟨(hTi i.castSucc).1.trans ht.1,ht.2.trans (hTi i.succ).2⟩
        (ZGS T hT (by rfl) ht.1 ht.2)
    obtain ⟨Q,hQs,hQf,hQc⟩:=zFk hi isOpen_Ioo
      (fun _ ht=>⟨(hTi i.castSucc).1.trans ht.1,ht.2.trans (hTi i.succ).2⟩)
      hbetween hgap (fun u hu=>
        ⟨(B i.castSucc).lt_right.trans_le hu.1,hu.2.trans_lt (B i.succ).left_lt⟩)
    have hJ: ∀ k∈ {k:Fin (n+1) | k≤ i.castSucc},(B k).right≤ (B i.castSucc).right:=by
      intro k hk
      change k≤ i.castSucc at hk
      rcases lt_or_eq_of_le hk with hk | rfl
      · exact (horder k i.castSucc hk).le.trans ((B i.castSucc).left_lt.trans (B i.castSucc).lt_right).le
      · exact le_rfl
    obtain ⟨P',hP'i,hP's⟩:=zRh B hi (B i.castSucc).zhV.property.1
      hgap (B i.succ).zhM.property.2 hJ hsep P hPi Q hQs hQf hQc
    have hk:i.succ ∉ {k:Fin (n+1) | k≤ i.castSucc}:=by
      change ¬ i.succ≤ i.castSucc
      exact not_le_of_gt Fin.castSucc_lt_succ
    obtain ⟨R,hRi,hRs⟩:=append_resolved_bridge B hk hsep hdis P' hP'i
    have hJ':insert i.succ {k:Fin (n+1) | k≤ i.castSucc}={k | k≤ i.succ}:=by
      ext k
      simp only [mem_insert_iff,mem_ofPred_eq,Fin.le_castSucc_iff]
      exact le_iff_eq_or_lt.symm
    refine ⟨R,hRs.trans (hP's.trans hPs),?_⟩
    simpa only [hJ'] using hRi
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q} {n:ℕ} {O:Set M}
lemma ZRV (hγ:zd7 pM γ)
    (hi:Function.Injective γ) (T:Fin (n+1)→ ℝ) (hT:StrictMono T)
    (hTi: ∀ i,T i∈ Ioo (0:ℝ) 1)
    (B: ∀ i,zdU γ (T i) O)
    (horder: ∀ i j,i < j→ (B i).right < (B j).left)
    (hsep: ∀ i,∀ s∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s≠ γ.extend u)
    (hdis:Pairwise (fun i j=>Disjoint
      ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
      ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)))
    (hreg: ∀ t∈ Ioo (0:ℝ) 1,t ∉ range T→
      ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
      Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t)):
    ∃ R:zbF pM M,
      R.curve R.start=p∧R.curve R.finish=q∧
      R.curve '' Icc R.start R.finish ⊆ range γ ∪
        ⋃ i,(B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish:=by
  obtain ⟨P,hPs,hPi⟩:=ZRW hγ hi T hT hTi B horder hsep hdis hreg (Fin.last n)
  have hJ: ∀ i∈ {i:Fin (n+1) | i≤ Fin.last n},
      (B i).right≤ (B (Fin.last n)).right:=by
    intro i hiJ
    change i≤ Fin.last n at hiJ
    rcases lt_or_eq_of_le hiJ with hiJ | rfl
    · exact (horder i (Fin.last n) hiJ).le.trans
        ((B (Fin.last n)).left_lt.trans (B (Fin.last n)).lt_right).le
    · exact le_rfl
  have hafter: ∀ t∈ Ioo (T (Fin.last n)) 1,
      ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
      Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t):=by
    intro t ht
    exact hreg t ⟨(hTi (Fin.last n)).1.trans ht.1,ht.2⟩
      (ZGQ T hT ht.1)
  obtain ⟨R,hRs,hRf,hRi⟩:=zWN hγ hi B
    ((B (Fin.last n)).left_pos.trans (B (Fin.last n)).left_lt |>.trans (B (Fin.last n)).lt_right)
    (B (Fin.last n)).right_lt_one (B (Fin.last n)).lt_right (hTi (Fin.last n)).1.le
    hJ hsep hafter P hPi
  refine ⟨R,hRs.trans hPs,hRf,?_⟩
  intro x hx
  rcases hRi hx with hx | hx
  · obtain ⟨u,hu,rfl⟩:=hx
    exact Or.inl ⟨⟨u,hu⟩,(Path.extend_apply γ hu).symm⟩
  · obtain ⟨i,_,hx⟩:=mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨i,hx⟩)
lemma ZRY (hγ:zd7 pM γ) (hi:Function.Injective γ)
    (hreg: ∀ t∈ Ioo (0:ℝ) 1,
      ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
      Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t)):
    ∃ R:zbF pM M,
      R.curve R.start=p∧R.curve R.finish=q∧R.curve '' Icc R.start R.finish ⊆ range γ:=by
  let T:Fin 0→ ℝ:=Fin.elim0
  let B: ∀ i:Fin 0,zdU γ (T i) (univ:Set M):=fun i=>Fin.elim0 i
  obtain ⟨P,hPs,hPi⟩:=zYO hγ hi (d:=1/2) (D:=3/4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht=>hreg t ⟨ht.1,by linarith [ht.2]⟩)
  have hPimage:P.arc.curve '' Icc P.arc.start P.arc.finish ⊆ zmi γ B ∅ (1/2):=by
    intro x hx
    exact Or.inl (hPi ▸ hx)
  obtain ⟨R,hRs,hRf,hRi⟩:=zWN hγ hi B (a:=1/2) (A:=0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) hreg P hPimage
  refine ⟨R,hRs.trans hPs,hRf,?_⟩
  intro x hx
  rcases hRi hx with hx | hx
  · obtain ⟨u,hu,rfl⟩:=hx
    exact ⟨⟨u,hu⟩,(Path.extend_apply γ hu).symm⟩
  · obtain ⟨i,_,_⟩:=mem_iUnion₂.mp hx
    exact Fin.elim0 i
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {p q:M} {γ:Path p q}
lemma ZRO (hγ:zd7 pM γ)
    (hi:Function.Injective γ) {O:Set M} (hO:IsOpen O)
    (hγO: ∀ t∈ Ioo (0:ℝ) 1,γ.extend t∈ O):
    ∃ (P:zbF pM M) (K:Set M),
      IsCompact K∧K ⊆ O∧P.curve P.start=p∧P.curve P.finish=q∧
      P.curve '' Icc P.start P.finish ⊆ range γ ∪ K:=by
  obtain ⟨n,T,hT,hTi,B,horder,hsep,hdis,hreg⟩:=Zbp hγ hi hO hγO
  cases n with
  | zero=>
    have hreg': ∀ t∈ Ioo (0:ℝ) 1,
        ContMDiffAt 𝓘(ℝ) pM ∞ γ.extend t∧
        Function.Injective (mfderiv 𝓘(ℝ) pM γ.extend t):=by
      intro t ht
      apply hreg t ht
      rintro ⟨i,_⟩
      exact Fin.elim0 i
    obtain ⟨P,hPs,hPf,hPi⟩:=ZRY hγ hi hreg'
    exact ⟨P,∅,isCompact_empty,empty_subset _,hPs,hPf,fun x hx=>Or.inl (hPi hx)⟩
  | succ n=>
    obtain ⟨P,hPs,hPf,hPi⟩:=ZRV hγ hi T hT hTi B horder hsep hdis hreg
    let K:= ⋃ i,(B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish
    have hK:IsCompact K:=isCompact_iUnion (fun i=>
      isCompact_Icc.image_of_continuousOn ((B i).arc.smooth.continuousOn.mono (B i).arc.interval_subset))
    have hKO:K ⊆ O:=by
      intro x hx
      obtain ⟨i,s,hs,rfl⟩:=mem_iUnion.mp hx
      exact (B i).image_subset hs
    exact ⟨P,K,hK,hKO,hPs,hPf,hPi⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q:M} {γ:Path p q}
lemma ZR7 {O:Set M}
    (hγO: ∀ t:unitInterval,0 < (t:ℝ)→ (t:ℝ) < 1→ γ t∈ O)
    (P:zbF pM M) {K:Set M} (hKO:K ⊆ O)
    (hPs:P.curve P.start=p) (hPf:P.curve P.finish=q)
    (hPi:P.curve '' Icc P.start P.finish ⊆ range γ ∪ K):
    ∀ t∈ Ioo P.start P.finish,P.curve t∈ O:=by
  intro t ht
  rcases hPi ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩ with h | h
  · obtain ⟨u,hu⟩:=h
    have hu0:u≠ 0:=by
      intro he
      have heq:P.curve t=P.curve P.start:=by rw [← hu,he,Path.source,hPs]
      exact (ne_of_gt ht.1) (P.injective ⟨ht.1.le,ht.2.le⟩
        (left_mem_Icc.mpr P.start_lt_finish.le) heq)
    have hu1:u≠ 1:=by
      intro he
      have heq:P.curve t=P.curve P.finish:=by rw [← hu,he,Path.target,hPf]
      exact (ne_of_lt ht.2) (P.injective ⟨ht.1.le,ht.2.le⟩
        (right_mem_Icc.mpr P.start_lt_finish.le) heq)
    rw [← hu]
    exact hγO u (lt_of_le_of_ne u.property.1 (fun he=>hu0 (Subtype.ext he.symm)))
      (lt_of_le_of_ne u.property.2 (fun he=>hu1 (Subtype.ext he)))
  · exact hKO h
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZOl {γ:ℝ→ M} {U:Set ℝ}
    (hU:IsOpen U) (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ U)
    {t:ℝ} (ht:t∈ U)
    (hreg:Function.Injective (mfderiv 𝓘(ℝ) pM γ t)):
    ∃ V:Set ℝ,IsOpen V∧t∈ V∧V ⊆ U∧V.InjOn γ:=by
  obtain ⟨c,V,hV,htV,hVU,_,_,hcoord⟩:=zG4 hU hγ ht hreg
  refine ⟨V,hV,htV,hVU,?_⟩
  intro x hx y hy he
  have hc:(![0,x]:Base)= ![0,y]:=
    (hcoord x hx).2.symm.trans ((congrArg c he).trans (hcoord y hy).2)
  have h1:=congrFun hc 1
  simpa only [Matrix.cons_val_one,Matrix.cons_val_zero] using h1
lemma ZOk {γ:ℝ→ M} {U:Set ℝ} {a b:ℝ}
    (hU:IsOpen U) (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ U)
    (hreg: ∀ t∈ U,Function.Injective (mfderiv 𝓘(ℝ) pM γ t))
    (hab:a≤ b) (hsub:Icc a b ⊆ U):
    ∃ (τ:ℕ→ ℝ) (N:ℕ),τ 0=a∧Monotone τ∧
      (∀ n,a≤ τ n∧τ n≤ b)∧(∀ n≥ N,τ n=b)∧
      ∀ n,τ n < τ (n+1)→ ∃ P:zbF pM M,
        P.curve=γ∧P.start=τ n∧P.finish=τ (n+1):=by
  have hl (t:Icc a b):=ZOl hU hγ
    (hsub t.property) (hreg t (hsub t.property))
  choose V hV htV hVU hVi using hl
  let C:Icc a b→ Set (Icc a b):=fun t=>Subtype.val ⁻¹' V t
  have hC: ∀ t,IsOpen (C t):=fun t=>(hV t).preimage continuous_subtype_val
  have hcover:univ ⊆ ⋃ t,C t:=by
    intro t _
    exact mem_iUnion.mpr ⟨t,htV t⟩
  obtain ⟨τ,hzero,hmono,⟨N,hend⟩,hpieces⟩:=
    exists_monotone_Icc_subset_open_cover_Icc hab hC hcover
  refine ⟨fun n=>(τ n).val,N,hzero,fun _ _ h=>hmono h,
    fun n=>(τ n).property,hend,?_⟩
  intro n hn
  obtain ⟨t,ht⟩:=hpieces n
  have hinterval:Icc (τ n).val (τ (n+1)).val ⊆ V t:=by
    intro s hs
    have hsab:s∈ Icc a b:=
      ⟨(τ n).property.1.trans hs.1,hs.2.trans (τ (n+1)).property.2⟩
    exact ht (show (⟨s,hsab⟩:Icc a b)∈ Icc (τ n) (τ (n+1)) from hs)
  let P:zbF pM M:=
    ⟨γ,τ n,τ (n+1),hn,V t,hV t,hinterval,hγ.mono (hVU t),
      fun s hs=>hreg s (hVU t hs),(hVi t).mono hinterval⟩
  exact ⟨P,rfl,rfl,rfl⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma ZOm {γ:ℝ→ M} {U:Set ℝ} {a b:ℝ}
    (hU:IsOpen U) (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ U)
    (hreg: ∀ t∈ U,Function.Injective (mfderiv 𝓘(ℝ) pM γ t))
    (hab:a < b) (hsub:Icc a b ⊆ U)
    (hstart: ∀ t∈ Ioc a b,γ t≠ γ a):
    ∃ P:Path (γ a) (γ b),zd7 pM P∧
      Function.Injective P∧range P ⊆ γ '' Icc a b:=by
  obtain ⟨τ,N,hzero,hmono,hbounds,hend,hpieces⟩:=
    ZOk hU hγ hreg hab.le hsub
  have hstep (n:ℕ):τ n=a ∨
      ∃ P:Path (γ a) (γ (τ n)),zd7 pM P∧
        Function.Injective P∧range P ⊆ γ '' Icc a (τ n):=by
    induction n with
    | zero=>exact Or.inl hzero
    | succ n ih=>
      by_cases heq:τ (n+1)=a
      · exact Or.inl heq
      right
      by_cases hn:τ n=τ (n+1)
      · rcases ih with ha | ⟨P,hPp,hPi,hPr⟩
        · exact False.elim (heq (hn.symm.trans ha))
        · let Q:Path (γ a) (γ (τ (n+1))):=P.cast rfl (congrArg γ hn.symm)
          refine ⟨Q,hPp.cast _ _,hPi,?_⟩
          change range P ⊆ _
          rw [← hn]
          exact hPr
      have hlt:τ n < τ (n+1):=lt_of_le_of_ne (hmono (Nat.le_succ n)) hn
      obtain ⟨R,hRc,hRs,hRf⟩:=hpieces n hlt
      have hleft:γ (τ n)=R.curve R.start:=by rw [hRc,hRs]
      have hright:γ (τ (n+1))=R.curve R.finish:=by rw [hRc,hRf]
      let δ:Path (γ (τ n)) (γ (τ (n+1))):=R.path.cast hleft hright
      have hδp:zd7 pM δ:=(zd7.arc R).cast hleft hright
      have hδi:Function.Injective δ:=R.zuE
      have hδr:range δ=γ '' Icc (τ n) (τ (n+1)):=by
        change range R.path=_
        rw [R.zqz,hRc,hRs,hRf]
      by_cases ha:τ n=a
      · let Q:Path (γ a) (γ (τ (n+1))):=δ.cast (congrArg γ ha.symm) rfl
        refine ⟨Q,hδp.cast _ _,hδi,?_⟩
        change range δ ⊆ _
        rw [hδr,ha]
      · obtain ⟨P,hPp,hPi,hPr⟩:=ih.resolve_left ha
        have hna:a < τ n:=lt_of_le_of_ne (hbounds n).1 (Ne.symm ha)
        have hn1a:a < τ (n+1):=hna.trans hlt
        have havoid:γ a ∉ range δ:=by
          rw [hδr]
          rintro ⟨t,ht,het⟩
          exact hstart t ⟨hna.trans_le ht.1,ht.2.trans (hbounds (n+1)).2⟩ het
        obtain ⟨Q,hQp,hQi,hQr⟩:=Zyw hPp hδp hPi hδi
          (hstart _ ⟨hn1a,(hbounds (n+1)).2⟩).symm havoid
        refine ⟨Q,hQp,hQi,hQr.trans ?_⟩
        apply union_subset
        · exact hPr.trans (image_mono (Icc_subset_Icc_right (hmono (Nat.le_succ n))))
        · rw [hδr]
          exact image_mono (Icc_subset_Icc_left (hbounds n).1)
  rcases hstep N with hNa | ⟨P,hPp,hPi,hPr⟩
  · exact False.elim (hab.ne (hNa.symm.trans (hend N le_rfl)))
  · let Q:Path (γ a) (γ b):=P.cast rfl (congrArg γ (hend N le_rfl).symm)
    refine ⟨Q,hPp.cast _ _,hPi,?_⟩
    change range P ⊆ _
    rw [← hend N le_rfl]
    exact hPr
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Zu4 {f:M→ PT 3} {A B:ℝ→ M} {t:ℝ}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hA:ContMDiffAt 𝓘(ℝ) pM ∞ A t)
    (hB:ContMDiffAt 𝓘(ℝ) pM ∞ B t)
    (heq:f ∘ A=ᶠ[𝓝 t] f ∘ B):
    (mfderiv pM 𝓘(ℝ,PT 3) f (A t)).comp
        (mfderiv 𝓘(ℝ) pM A t)=
      (mfderiv pM 𝓘(ℝ,PT 3) f (B t)).comp
        (mfderiv 𝓘(ℝ) pM B t):=by
  have he:=heq.mfderiv_eq (I:=𝓘(ℝ)) (I':=𝓘(ℝ,PT 3))
  rw [mfderiv_comp t (hf.mdifferentiable (by simp)).mdifferentiableAt
    (hA.mdifferentiableAt (by simp)),
    mfderiv_comp t (hf.mdifferentiable (by simp)).mdifferentiableAt
    (hB.mdifferentiableAt (by simp))] at he
  exact he
lemma ZOo {f:M→ PT 3}
    {A B:ℝ→ M} {t:ℝ}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hA:ContMDiffAt 𝓘(ℝ) pM ∞ A t)
    (hB:ContMDiffAt 𝓘(ℝ) pM ∞ B t)
    (heq:f ∘ A=ᶠ[𝓝 t] f ∘ B)
    (hpair:Function.Injective
      ((mfderiv 𝓘(ℝ) pM A t).prod (mfderiv 𝓘(ℝ) pM B t)))
    (hAf:Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (A t)))
    (hBf:Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (B t))):
    Function.Injective (mfderiv 𝓘(ℝ) pM A t)∧
      Function.Injective (mfderiv 𝓘(ℝ) pM B t):=
by
  have hrel:=Zu4 hf hA hB heq
  constructor
  · intro u v huv
    apply hpair
    apply Prod.ext huv
    change mfderiv 𝓘(ℝ) pM B t u=mfderiv 𝓘(ℝ) pM B t v
    apply hBf
    have hh:=congrArg (mfderiv pM 𝓘(ℝ,PT 3) f (A t)) huv
    change ((mfderiv pM 𝓘(ℝ,PT 3) f (A t)).comp
      (mfderiv 𝓘(ℝ) pM A t)) u=
      ((mfderiv pM 𝓘(ℝ,PT 3) f (A t)).comp
      (mfderiv 𝓘(ℝ) pM A t)) v at hh
    rw [hrel] at hh
    exact hh
  · intro u v huv
    apply hpair
    apply Prod.ext _ huv
    change mfderiv 𝓘(ℝ) pM A t u=mfderiv 𝓘(ℝ) pM A t v
    apply hAf
    have hh:=congrArg (mfderiv pM 𝓘(ℝ,PT 3) f (B t)) huv
    change ((mfderiv pM 𝓘(ℝ,PT 3) f (B t)).comp
      (mfderiv 𝓘(ℝ) pM B t)) u=
      ((mfderiv pM 𝓘(ℝ,PT 3) f (B t)).comp
      (mfderiv 𝓘(ℝ) pM B t)) v at hh
    rw [← hrel] at hh
    exact hh
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p q:M}
lemma ZOs
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {Γ:I→ M × M} (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ u,f (Γ u).1=f (Γ u).2)
    (hgood: ∀ u:I,0 < (u:ℝ)→ (u:ℝ) < 1→
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).1)∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).2))
    (S:zbF (pM.prod pM) (M × M))
    (hSi:S.curve '' Icc S.start S.finish=range Γ)
    (hS0:S.curve S.start=(p,p)) (hS1:S.curve S.finish=(q,q))
    (hr0:Function.Injective (mfderiv 𝓘(ℝ) pM (fun t=>(S.curve t).1) S.start))
    (hr1:Function.Injective (mfderiv 𝓘(ℝ) pM (fun t=>(S.curve t).1) S.finish)):
    ∀ t∈ Icc S.start S.finish,
      Function.Injective (mfderiv 𝓘(ℝ) pM (fun u=>(S.curve u).1) t):=by
  intro t ht
  by_cases hts:t=S.start
  · subst t
    exact hr0
  by_cases htf:t=S.finish
  · subst t
    exact hr1
  have hto:t∈ Ioo S.start S.finish:=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm hts),lt_of_le_of_ne ht.2 htf⟩
  obtain ⟨u,hu⟩:=hSi.subset ⟨t,ht,rfl⟩
  have hu0:u≠ 0:=by
    intro he
    have hh:S.curve t=S.curve S.start:=by rw [← hu,he,hzero,hS0]
    exact hts (S.injective ht (left_mem_Icc.mpr S.start_lt_finish.le) hh)
  have hu1:u≠ 1:=by
    intro he
    have hh:S.curve t=S.curve S.finish:=by rw [← hu,he,hone,hS1]
    exact htf (S.injective ht (right_mem_Icc.mpr S.start_lt_finish.le) hh)
  have hureg:=hgood u (lt_of_le_of_ne u.property.1 (fun he=>hu0 (Subtype.ext he.symm)))
    (lt_of_le_of_ne u.property.2 (fun he=>hu1 (Subtype.ext he)))
  have hSt:=S.smooth.contMDiffAt (S.domain_open.mem_nhds (S.interval_subset ht))
  have hA:=contMDiffAt_fst.comp t hSt
  have hB:=contMDiffAt_snd.comp t hSt
  have he:(fun r=>f (S.curve r).1)=ᶠ[𝓝 t] (fun r=>f (S.curve r).2):=by
    filter_upwards [isOpen_Ioo.mem_nhds hto] with r hr
    obtain ⟨v,hv⟩:=hSi.subset ⟨r,⟨hr.1.le,hr.2.le⟩,rfl⟩
    rw [← hv]
    exact heq v
  exact (ZOo hf hA hB he (zJd S (S.interval_subset ht))
    (by dsimp only [Function.comp_apply]; rw [← hu]; exact hureg.1)
    (by dsimp only [Function.comp_apply]; rw [← hu]; exact hureg.2)).1
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3} {p q:M}
lemma Zth
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (cp:zc2 f p) (cq:zc2 f q)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hi:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ u,f (Γ u).1=f (Γ u).2)
    (hgood: ∀ u:I,0 < (u:ℝ)→ (u:ℝ) < 1→ (Γ u).1≠ (Γ u).2∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).1)∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).2))
    (hsing: ∀ x,f x=f p→ x=p):
    ∃ P:Path p q,zd7 pM P∧Function.Injective P∧
      range P ⊆ Prod.fst '' range Γ:=by
  obtain ⟨S,hSi,hS0,hS1,hr0,hr1⟩:=Zga hf hreg
    cp cq hΓ hi hzero hone heq (fun u h0 h1=>(hgood u h0 h1).1)
  let γ:ℝ→ M:=fun t=>(S.curve t).1
  have hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ S.domain:=contMDiff_fst.comp_contMDiffOn S.smooth
  let U:Set ℝ:={t | t∈ S.domain∧Function.Injective (mfderiv 𝓘(ℝ) pM γ t)}
  have hU:IsOpen U:=ZtM S.domain_open hγ
  have hclosed:Icc S.start S.finish ⊆ U:=by
    intro t ht
    exact ⟨S.interval_subset ht,ZOs hf hzero hone heq
      (fun u h0 h1=>(hgood u h0 h1).2) S hSi hS0 hS1 hr0 hr1 t ht⟩
  have hγ0:γ S.start=p:=congrArg Prod.fst hS0
  have hγ1:γ S.finish=q:=congrArg Prod.fst hS1
  have havoid: ∀ t∈ Ioc S.start S.finish,γ t≠ γ S.start:=by
    intro t ht he
    obtain ⟨u,hu⟩:=hSi.subset ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩
    have hup:(Γ u).1=p:=(congrArg Prod.fst hu).trans (he.trans hγ0)
    have hu0:=Zbo hi hzero hone heq
      (fun u h0 h1=>(hgood u h0 h1).1) hsing u hup
    have heS:S.curve t=S.curve S.start:=by rw [← hu,hu0,hzero,hS0]
    exact (ne_of_gt ht.1) (S.injective ⟨ht.1.le,ht.2⟩
      (left_mem_Icc.mpr S.start_lt_finish.le) heS)
  obtain ⟨P,hPp,hPi,hPr⟩:=ZOm hU (hγ.mono (fun _ ht=>ht.1))
    (fun _ ht=>ht.2) S.start_lt_finish hclosed havoid
  let Q:Path p q:=P.cast hγ0.symm hγ1.symm
  refine ⟨Q,hPp.cast _ _,hPi,hPr.trans ?_⟩
  rintro x ⟨t,ht,rfl⟩
  exact ⟨S.curve t,hSi.subset ⟨t,ht,rfl⟩,rfl⟩
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3} {p q:M}
lemma Zti
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (cp:zc2 f p) (cq:zc2 f q)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hi:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ u,f (Γ u).1=f (Γ u).2)
    (hgood: ∀ u:I,0 < (u:ℝ)→ (u:ℝ) < 1→ (Γ u).1≠ (Γ u).2∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).1)∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).2))
    (hsing: ∀ x,f x=f p→ x=p):
    ∃ P:Path p q,zd7 pM P∧Function.Injective P∧
      range P ⊆ Prod.fst '' range Γ∧
      ∀ t:I,0 < (t:ℝ)→ (t:ℝ) < 1→
        Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (P t)):=by
  obtain ⟨P,hPp,hPi,hPr⟩:=Zth hf hreg cp cq hΓ hi hzero hone heq hgood hsing
  refine ⟨P,hPp,hPi,hPr,?_⟩
  intro t ht0 ht1
  obtain ⟨z,⟨u,hu⟩,hz⟩:=hPr (mem_range_self t)
  have hpnt:(Γ u).1=P t:=by rw [hu]; exact hz
  have hu0:u≠ 0:=by
    intro he
    have htzero:t=0:=hPi (by rw [Path.source,← hpnt,he,hzero])
    have hval:=congrArg (fun s:I=>(s:ℝ)) htzero
    change (t:ℝ)=0 at hval
    linarith
  have hu1:u≠ 1:=by
    intro he
    have htone:t=1:=hPi (by rw [Path.target,← hpnt,he,hone])
    have hval:=congrArg (fun s:I=>(s:ℝ)) htone
    change (t:ℝ)=1 at hval
    linarith
  have hu0':0 < (u:ℝ):=lt_of_le_of_ne u.property.1 (fun he=>hu0 (Subtype.ext he.symm))
  have hu1':(u:ℝ) < 1:=lt_of_le_of_ne u.property.2 (fun he=>hu1 (Subtype.ext he))
  rw [← hpnt]
  exact (hgood u hu0' hu1').2.1
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3} {p q:M}
lemma ZRJ
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (cp:zc2 f p) (cq:zc2 f q)
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hi:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ u,f (Γ u).1=f (Γ u).2)
    (hgood: ∀ u:I,0 < (u:ℝ)→ (u:ℝ) < 1→ (Γ u).1≠ (Γ u).2∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).1)∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).2))
    (hsing: ∀ x,f x=f p→ x=p):
    ∃ (P:zbF pM M) (K:Set M),
      IsCompact K∧K ⊆ {x | Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)}∧
      P.curve P.start=p∧P.curve P.finish=q∧
      P.curve '' Icc P.start P.finish ⊆ Prod.fst '' range Γ ∪ K∧
      ∀ t∈ Ioo P.start P.finish,
        Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (P.curve t)):=by
  obtain ⟨γ,hγ,hiγ,himage,hregular⟩:=Zti hf hreg
    cp cq hΓ hi hzero hone heq hgood hsing
  let O:={x | Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)}
  have hO:IsOpen O:=Zhh hf
  have hγO: ∀ t∈ Ioo (0:ℝ) 1,γ.extend t∈ O:=by
    intro t ht
    let u:I:=⟨t,ht.1.le,ht.2.le⟩
    have he:γ.extend t=γ u:=Path.extend_extends' γ u
    rw [he]
    exact hregular u ht.1 ht.2
  obtain ⟨P,K,hK,hKO,hPs,hPf,hPi⟩:=ZRO hγ hiγ hO hγO
  refine ⟨P,K,hK,hKO,hPs,hPf,?_,?_⟩
  · intro x hx
    rcases hPi hx with h | h
    · exact Or.inl (himage h)
    · exact Or.inr h
  · exact ZR7 hregular P hKO hPs hPf hPi
end FS
end SR
end
section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
variable {f:M→ PT 3} {p q:M}
lemma ZRK
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (cp:zc2 f p) (cq:zc2 f q)
    (hp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p))
    (hq: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f q))
    {Γ:I→ M × M} (hΓ:Continuous Γ) (hi:Function.Injective Γ)
    (hzero:Γ 0=(p,p)) (hone:Γ 1=(q,q))
    (heq: ∀ u,f (Γ u).1=f (Γ u).2)
    (hgood: ∀ u:I,0 < (u:ℝ)→ (u:ℝ) < 1→ (Γ u).1≠ (Γ u).2∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).1)∧
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (Γ u).2))
    (hsingp: ∀ x,f x=f p→ x=p) (hsingq: ∀ x,f x=f q→ x=q):
    ∃ (P:zbF pM M) (V W:Set M),
      IsOpen V∧p∈ V∧IsOpen W∧q∈ W∧
      P.curve P.start=p∧P.curve P.finish=q∧
      (∀ t∈ Ioo P.start P.finish,
        Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (P.curve t)))∧
      (∀ t∈ Icc P.start P.finish,P.curve t∈ V→
        P.curve t∈ cp.source.source∧cp.source (P.curve t) 0=0)∧
      (∀ t∈ Icc P.start P.finish,P.curve t∈ W→
        P.curve t∈ cq.source.source∧cq.source (P.curve t) 0=0):=by
  obtain ⟨P,K,hK,hKO,hPs,hPf,hPi,hPr⟩:=ZRJ hf hreg cp cq
    hΓ hi hzero hone heq hgood hsingp
  have hne:=fun u h0 h1=>(hgood u h0 h1).1
  obtain ⟨V,hV,hpV,hVp⟩:=zU6 cp hΓ hi hzero hone
    heq hne hsingp hK (fun hk=>hp (hKO hk))
  let Δ:=Γ ∘ unitInterval.symm
  have hΔ:Continuous Δ:=hΓ.comp continuous_symm
  have hΔi:Function.Injective Δ:=hi.comp symm_bijective.injective
  have hΔ0:Δ 0=(q,q):=by simpa [Δ] using hone
  have hΔ1:Δ 1=(p,p):=by simpa [Δ] using hzero
  have hΔe: ∀ u,f (Δ u).1=f (Δ u).2:=fun u=>heq (unitInterval.symm u)
  have hΔn: ∀ u:I,0 < (u:ℝ)→ (u:ℝ) < 1→ (Δ u).1≠ (Δ u).2:=by
    intro u h0 h1
    apply hne
    · change 0 < 1-(u:ℝ); linarith
    · change 1-(u:ℝ) < 1; linarith
  have hrange:range Δ=range Γ:=by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨unitInterval.symm u,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨unitInterval.symm u,?_⟩
      simp [Δ]
  obtain ⟨W,hW,hqW,hWq⟩:=zU6 cq hΔ hΔi hΔ0 hΔ1
    hΔe hΔn hsingq hK (fun hk=>hq (hKO hk))
  refine ⟨P,V,W,hV,hpV,hW,hqW,hPs,hPf,hPr,?_,?_⟩
  · intro t ht htv
    exact hVp _ htv (hPi ⟨t,ht,rfl⟩)
  · intro t ht htw
    apply hWq _ htw
    rw [hrange]
    exact hPi ⟨t,ht,rfl⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
lemma ZRI (c:zc2 f p)
    (P:zbF pM M) {t:ℝ} (ht:t∈ Icc P.start P.finish)
    (hPt:P.curve t=p) {V:Set M} (hV:IsOpen V) (hpV:p∈ V)
    (haxis: ∀ u∈ Icc P.start P.finish,P.curve u∈ V→
      P.curve u∈ c.source.source∧c.source (P.curve u) 0=0):
    deriv (c.source ∘ P.curve) t 0=0∧
      deriv (c.source ∘ P.curve) t 1≠ 0∧deriv (f ∘ P.curve) t=0:=by
  have hPtS:P.curve t∈ c.source.source:=hPt ▸ c.source_mem
  have hPc:=P.smooth.contMDiffAt (P.domain_open.mem_nhds (P.interval_subset ht))
  have hcc:=c.source_smooth.contMDiffAt (c.source.open_source.mem_nhds hPtS)
  let g:ℝ→ Base:=c.source ∘ P.curve
  have hgc:ContDiffAt ℝ ∞ g t:=(hcc.comp t hPc).contDiffAt
  have hgd:=hgc.differentiableAt (by simp)
  have hg0:g t=0:=by change c.source (P.curve t)=0; rw [hPt,c.source_center]
  have hgi:Function.Injective (fderiv ℝ g t):=by
    have hd:c.source.MDifferentiable pM 𝓘(ℝ,Base):=
      ⟨c.source_smooth.mdifferentiableOn (by simp),c.source_inverse_smooth.mdifferentiableOn (by simp)⟩
    rw [← mfderiv_eq_fderiv,mfderiv_comp t (hcc.mdifferentiableAt (by simp))
      (hPc.mdifferentiableAt (by simp))]
    exact (hd.mfderiv_injective hPtS).comp (P.regular t (P.interval_subset ht))
  have hnear: ∀ᶠ u in 𝓝 t,P.curve u∈ V:=hPc.continuousAt.eventually (hV.mem_nhds (hPt ▸ hpV))
  have he:(fun u=>g u 0)=ᶠ[𝓝[Icc P.start P.finish] t] fun _=>(0:ℝ):=by
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with u hu huV
    exact (haxis u hu huV).2
  have hd0:HasDerivAt (fun u=>g u 0) (deriv g t 0) t:=
    (ContinuousLinearMap.proj (0:Fin 2):Base→L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hgd.hasDerivAt
  have hz:deriv g t 0=0:=hd0.deriv.symm.trans
    (Zup P.start_lt_finish ht hd0.differentiableAt he)
  have hn:deriv g t 1≠ 0:=by
    intro hn
    have hgz:deriv g t=0:=by
      ext i
      fin_cases i
      · exact hz
      · exact hn
    have h01:fderiv ℝ g t 1=fderiv ℝ g t 0:=by
      rw [fderiv_apply_one_eq_deriv,hgz,map_zero]
    have h:=hgi h01
    norm_num at h
  have hstd:HasDerivAt (zcW ∘ g) 0 t:=by
    have hh:=(zno (g t)).comp_hasDerivAt t hgd.hasDerivAt
    have hval:zf3 (g t) (deriv g t)=0:=by
      rw [hg0]
      apply Prod.ext
      · ext i
        fin_cases i <;> simp [zf3]
      · simpa [zf3] using hz
    exact hval ▸ hh
  have htarget:=(c.target_smooth.differentiable (by simp) (zcW (g t))).hasFDerivAt.comp_hasDerivAt t hstd
  have hmatch:f ∘ P.curve=ᶠ[𝓝 t] c.target ∘ (zcW ∘ g):=by
    filter_upwards [hPc.continuousAt.eventually (c.source.open_source.mem_nhds hPtS)] with u hu
    exact c.model_eq (P.curve u) hu
  refine ⟨hz,hn,?_⟩
  rw [hmatch.deriv_eq,htarget.deriv,map_zero]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
lemma zU2 (c:zc2 f p)
    (P:zbF pM M) (hPs:P.curve P.start=p)
    {V:Set M} (hV:IsOpen V) (hpV:p∈ V)
    (haxis: ∀ u∈ Icc P.start P.finish,P.curve u∈ V→
      P.curve u∈ c.source.source∧c.source (P.curve u) 0=0):
    ∃ (R:zbF pM M) (e:ℝ ≃ₜ ℝ),
      R.start=P.start∧R.finish=P.finish∧
      EqOn R.curve P.curve (Icc P.start P.finish)∧
      ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧e P.start=0∧
      R.curve=ᶠ[𝓝 P.start] c.zd9 ∘ e∧
      R.curve=ᶠ[𝓝 P.finish] P.curve:=by
  let g:ℝ→ Base:=c.source ∘ P.curve
  let h:ℝ→ ℝ:=fun t=>g t 1
  let U:=P.domain ∩ P.curve ⁻¹' c.source.source
  have hU:IsOpen U:=P.smooth.continuousOn.isOpen_inter_preimage
    P.domain_open c.source.open_source
  have hsP:=P.interval_subset (left_mem_Icc.mpr P.start_lt_finish.le)
  have hsU:P.start∈ U:=⟨hsP,hPs ▸ c.source_mem⟩
  have hg:ContDiffOn ℝ ∞ g U:=(c.source_smooth.comp
    (P.smooth.mono inter_subset_left) (fun _ ht=>ht.2)).contDiffOn
  have hh:ContDiffOn ℝ ∞ h U:=(contDiff_apply ℝ ℝ (1:Fin 2)).comp_contDiffOn hg
  have hgd:=(hg.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)
  have hd1:HasDerivAt h (deriv g P.start 1) P.start:=
    (ContinuousLinearMap.proj (1:Fin 2):Base→L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt P.start hgd.hasDerivAt
  have hn:deriv h P.start≠ 0:=by
    rw [hd1.deriv]
    exact (ZRI c P (left_mem_Icc.mpr P.start_lt_finish.le)
      hPs hV hpV haxis).2.1
  obtain ⟨e,hes,hei,_,he⟩:=ZaH hU hh hsU hn
  have he0:e P.start=0:=by
    rw [he.eq_of_nhds]
    change c.source (P.curve P.start) 1=0
    rw [hPs,c.source_center]
    rfl
  obtain ⟨A,hA,h0A,hAs,hAr,_,_⟩:=c.zRA
  let G:ℝ→ M:=c.zd9 ∘ e
  let B:=e ⁻¹' A
  have hB:IsOpen B:=hA.preimage e.continuous
  have hsB:P.start∈ B:=by change e P.start∈ A; rwa [he0]
  have hGs:ContMDiffOn 𝓘(ℝ) pM ∞ G B:=
    hAs.comp hes.contMDiff.contMDiffOn (fun _ ht=>ht)
  have hGr: ∀ t∈ B,Function.Injective (mfderiv 𝓘(ℝ) pM G t):=by
    intro t ht
    exact zOh e hes hei
      (hAs.contMDiffAt (hA.mem_nhds ht)) (hAr _ ht)
  obtain ⟨W,hEq,hW,hsW⟩:=eventually_nhds_iff.mp he
  let D:=P.domain ∩ P.curve ⁻¹' V
  have hD:IsOpen D:=P.smooth.continuousOn.isOpen_inter_preimage P.domain_open hV
  have hsD:P.start∈ D:=⟨hsP,by change P.curve P.start∈ V; rwa [hPs]⟩
  let O:=(B ∩ W) ∩ D
  have hO:IsOpen O:=(hB.inter hW).inter hD
  have hsO:P.start∈ O:=⟨⟨hsB,hsW⟩,hsD⟩
  have hGP:EqOn G P.curve (O ∩ Icc P.start P.finish):=by
    intro t ht
    change c.zd9 (e t)=P.curve t
    rw [hEq t ht.1.1.2]
    exact c.zIe (haxis t ht.2 ht.1.2.2).1 (haxis t ht.2 ht.1.2.2).2
  obtain ⟨R,hRs,hRf,hRP,hRG,hRPf⟩:=P.ZOL hO hsO
    (hGs.mono (fun _ ht=>ht.1.1)) (fun t ht=>hGr t ht.1.1) hGP
  exact ⟨R,e,hRs,hRf,hRP,hes,hei,he0,hRG,hRPf⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {q:M}
lemma Zs7 (c:zc2 f q)
    (P:zbF pM M) (hPf:P.curve P.finish=q)
    {V:Set M} (hV:IsOpen V) (hqV:q∈ V)
    (haxis: ∀ u∈ Icc P.start P.finish,P.curve u∈ V→
      P.curve u∈ c.source.source∧c.source (P.curve u) 0=0):
    ∃ (R:zbF pM M) (e:ℝ ≃ₜ ℝ),
      R.start=P.start∧R.finish=P.finish∧
      EqOn R.curve P.curve (Icc P.start P.finish)∧
      ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧e P.finish=0∧
      R.curve=ᶠ[𝓝 P.finish] c.zd9 ∘ e∧
      R.curve=ᶠ[𝓝 P.start] P.curve:=by
  obtain ⟨S,hSs,hSf,_,hSc,_⟩:=P.zOC
  have hSstart:S.curve S.start=q:=by rw [hSc,hSs]; simpa using hPf
  have hSaxis: ∀ u∈ Icc S.start S.finish,S.curve u∈ V→
      S.curve u∈ c.source.source∧c.source (S.curve u) 0=0:=by
    intro u hu hUV
    rw [hSs,hSf] at hu
    rw [hSc] at hUV ⊢
    exact haxis (-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩ hUV
  obtain ⟨T,e,hTs,hTf,hTS,hes,hei,he0,hTe,hTSf⟩:=
    zU2 c S hSstart hV hqV hSaxis
  obtain ⟨R,hRs,hRf,_,hRc,_⟩:=T.zOC
  let E:=(Homeomorph.neg ℝ).trans e
  have hEs:ContDiff ℝ ∞ E:=hes.comp contDiff_neg
  have hEi:ContDiff ℝ ∞ E.symm:=contDiff_neg.comp hei
  have hEs0:E P.finish=0:=by
    change e (-P.finish)=0
    rwa [hSs] at he0
  have hRS:R.start=P.start:=by rw [hRs,hTf,hSf,neg_neg]
  have hRF:R.finish=P.finish:=by rw [hRf,hTs,hSs,neg_neg]
  have hRP:EqOn R.curve P.curve (Icc P.start P.finish):=by
    intro u hu
    have hneg: -u∈ Icc S.start S.finish:=by rw [hSs,hSf]; constructor <;> linarith [hu.1,hu.2]
    rw [hRc]
    dsimp only
    rw [hTS hneg,hSc]
    simp only [neg_neg]
  have hnFinish:Tendsto (fun u:ℝ=> -u) (𝓝 P.finish) (𝓝 S.start):=by
    rw [hSs]
    exact continuous_neg.continuousAt
  have hnStart:Tendsto (fun u:ℝ=> -u) (𝓝 P.start) (𝓝 S.finish):=by
    rw [hSf]
    exact continuous_neg.continuousAt
  have hRgerm:R.curve=ᶠ[𝓝 P.finish] c.zd9 ∘ E:=by
    filter_upwards [hnFinish.eventually hTe] with u hu
    rw [hRc]
    exact hu
  have hRold:R.curve=ᶠ[𝓝 P.start] P.curve:=by
    filter_upwards [hnStart.eventually hTSf] with u hu
    rw [hRc]
    dsimp only
    rw [hu,hSc]
    simp only [neg_neg]
  exact ⟨R,E,hRS,hRF,hRP,hEs,hEi,hEs0,hRgerm,hRold⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p q:M}
lemma Zs6 (cp:zc2 f p)
    (cq:zc2 f q) (P:zbF pM M)
    (hPs:P.curve P.start=p) (hPf:P.curve P.finish=q)
    {V W:Set M} (hV:IsOpen V) (hpV:p∈ V) (hW:IsOpen W) (hqW:q∈ W)
    (hleft: ∀ u∈ Icc P.start P.finish,P.curve u∈ V→
      P.curve u∈ cp.source.source∧cp.source (P.curve u) 0=0)
    (hright: ∀ u∈ Icc P.start P.finish,P.curve u∈ W→
      P.curve u∈ cq.source.source∧cq.source (P.curve u) 0=0):
    ∃ (R:zbF pM M) (e₀ e₁:ℝ ≃ₜ ℝ),
      R.start=P.start∧R.finish=P.finish∧
      EqOn R.curve P.curve (Icc P.start P.finish)∧
      ContDiff ℝ ∞ e₀∧ContDiff ℝ ∞ e₀.symm∧e₀ P.start=0∧
      ContDiff ℝ ∞ e₁∧ContDiff ℝ ∞ e₁.symm∧e₁ P.finish=0∧
      R.curve=ᶠ[𝓝 P.start] cp.zd9 ∘ e₀∧
      R.curve=ᶠ[𝓝 P.finish] cq.zd9 ∘ e₁:=by
  obtain ⟨Q,e₀,hQs,hQf,hQP,h₀s,h₀i,h₀0,hQe,_⟩:=zU2 cp P hPs hV hpV hleft
  have hQq:Q.curve Q.finish=q:=by
    rw [hQf,hQP (right_mem_Icc.mpr P.start_lt_finish.le),hPf]
  have hQright: ∀ u∈ Icc Q.start Q.finish,Q.curve u∈ W→
      Q.curve u∈ cq.source.source∧cq.source (Q.curve u) 0=0:=by
    intro u hu huW
    rw [hQs,hQf] at hu
    rw [hQP hu] at huW ⊢
    exact hright u hu huW
  obtain ⟨R,e₁,hRs,hRf,hRQ,h₁s,h₁i,h₁0,hRe,hRold⟩:=Zs7 cq Q hQq hW hqW hQright
  have hRP:EqOn R.curve P.curve (Icc P.start P.finish):=by
    intro u hu
    have huQ:u∈ Icc Q.start Q.finish:=by rwa [hQs,hQf]
    exact (hRQ huQ).trans (hQP hu)
  refine ⟨R,e₀,e₁,hRs.trans hQs,hRf.trans hQf,hRP,h₀s,h₀i,h₀0,h₁s,h₁i,?_,?_,?_⟩
  · rwa [hQf] at h₁0
  · rw [hQs] at hRold
    exact hRold.trans hQe
  · rwa [hQf] at hRe
end FS
end SR
end
section
open Set Filter Manifold Topology unitInterval
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma ZLj {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (hsimple: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∀ q,f q=f p→ q=p)
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)))
    (p:M) (hp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)):
    ∃ (q:M) (cp:zc2 f p) (cq:zc2 f q)
      (P:zbF pM M) (V W:Set M),
      q≠ p∧ ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f q)∧
      IsOpen V∧p∈ V∧IsOpen W∧q∈ W∧
      P.curve P.start=p∧P.curve P.finish=q∧
      (∀ t∈ Ioo P.start P.finish,
        Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (P.curve t)))∧
      (∀ t∈ Icc P.start P.finish,P.curve t∈ V→
        P.curve t∈ cp.source.source∧cp.source (P.curve t) 0=0)∧
      (∀ t∈ Icc P.start P.finish,P.curve t∈ W→
        P.curve t∈ cq.source.source∧cq.source (P.curve t) 0=0):=by
  obtain ⟨q,hqp,hq,Γ,hΓ,heq,hgood⟩:=ZQ8 hf hfin hreg hsimple hrep p hp
  have hcoords (x:M) (hx: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)):
      Nonempty (zc2 f x):=by
    obtain ⟨c,φ,b,t,hxc,hφ,he,hz,hR⟩:=hrep x hx
    obtain ⟨C,T,hxC,hCx,h0T,hT0,hCS,hCI,hTS,hTI,hmodel⟩:=
      Zhd f x c hxc hφ he b t hz hR
    exact ⟨⟨C,T,hxC,hCx,h0T,hT0,hCS,hCI,hTS,hTI,
      fun y hy=>(hmodel y hy).1,fun y hy=>(hmodel y hy).2⟩⟩
  let cp:=(hcoords p hp).some
  let cq:=(hcoords q hq).some
  obtain ⟨P,V,W,h⟩:=ZRK hf hreg cp cq hp hq Γ.continuous
    hΓ.injective Γ.source Γ.target heq hgood (hsimple p hp) (hsimple q hq)
  exact ⟨q,cp,cq,P,V,W,hqp,hq,h⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma Zwa [CompactSpace M] {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (hsimple: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∀ q,f q=f p→ q=p)
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)))
    (p:M) (hp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)):
    ∃ q:M,q≠ p∧ ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f q)∧
      Nonempty (zkm f p q):=by
  obtain ⟨q,cp,cq,P,V,W,hqp,hq,hV,hpV,hW,hqW,hPs,hPf,hPr,hleft,hright⟩:=
    ZLj hf hfin hreg hsimple hrep p hp
  obtain ⟨R,e₀,e₁,hRs,hRf,hRP,h₀s,h₀i,h₀0,h₁s,h₁i,h₁0,hleft',hright'⟩:=
    Zs6 cp cq P hPs hPf hV hpV hW hqW hleft hright
  refine ⟨q,hqp,hq,⟨⟨cp,cq,R,?_,?_,?_,e₀,e₁,h₀s,h₀i,h₁s,h₁i,?_,?_,?_,?_⟩⟩⟩
  · rw [hRs,hRP (left_mem_Icc.mpr P.start_lt_finish.le),hPs]
  · rw [hRf,hRP (right_mem_Icc.mpr P.start_lt_finish.le),hPf]
  · intro t ht
    rw [hRs,hRf] at ht
    rw [hRP ⟨ht.1.le,ht.2.le⟩]
    exact hPr t ht
  · rwa [hRs]
  · rwa [hRf]
  · rwa [hRs]
  · rwa [hRf]
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
lemma prove_R3Prop_ConnArc : R3Prop_ConnArc := by
  intro M _ _ _ _ _ f hf hfin hreg hsimple hrep p hp
  exact Zwa hf hfin hreg hsimple hrep p hp
end OAI.SR.FS
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H1_R1.H2 :=
  OAI.SR.FS.prove_R3Prop_ConnArc
